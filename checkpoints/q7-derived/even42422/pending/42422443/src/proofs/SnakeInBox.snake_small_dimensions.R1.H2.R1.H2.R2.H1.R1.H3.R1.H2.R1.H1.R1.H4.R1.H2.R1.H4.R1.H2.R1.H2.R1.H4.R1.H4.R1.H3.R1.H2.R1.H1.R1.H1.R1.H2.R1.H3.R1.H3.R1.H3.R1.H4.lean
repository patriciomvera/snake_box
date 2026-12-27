import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s26074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178869) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 981870486713761816) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 860288693024784392) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8255266891) (lf 7453367388276404027404) (lf 8255266891) (lf 8255266891))) (node (node (lf 11342585993) (lf 116559171977240) (lf 11342585993) (lf 11342585993)) (node (lf 7315169293) (lf 1117009263874179096) (lf 7315169293) (lf 7315169293)) (node (lf 1712209) (lf 1004411579561197604) (lf 1712209) (lf 1712209)) (node (lf 136905641205973) (lf 6789149506826970382372) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013723795) (lf 837769597188259894) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 9298023796645367906344) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839151127) (lf 1004410481660166204) (lf 5839151127) (lf 5839151127)) (node (lf 2105567) (lf 8707691956389057855526) (lf 2105567) (lf 2105567))) (node (node (lf 86322065875085) (lf 79172353589264) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 138546787516468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761889) (lf 8707628889501600137224) (lf 761889) (lf 761889)) (node (lf 3162419) (lf 9002902924058358759484) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 864786790262095896) (lf 1384489) (lf 1384489)) (node (lf 1712325) (lf 1004396184787566604) (lf 1712325) (lf 1712325)) (node (lf 8389501005) (lf 9002956940865608237068) (lf 8389501005) (lf 8389501005))) (node (node (lf 86321394720907) (lf 878301993364799516) (lf 86321394720907) (lf 86321394720907)) (node (lf 532527) (lf 783712100559470620) (lf 532527) (lf 532527)) (node (lf 102158438020455122562727954) (lf 1004403883113906214) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 6936777502612443775012) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 927848738507571264) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 9150548923247225389096) (lf 100617327796375) (lf 100617327796375)) (node (lf 696345) (lf 1004417079401119814) (lf 696345) (lf 696345)) (node (lf 8658067521) (lf 9002857878166480322602) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 9297915697060171284496) (lf 270351) (lf 270351)) (node (lf 8389140541) (lf 9150512907644345892928) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 7231790286609372577804) (lf 1925351) (lf 1925351)) (node (lf 3522875) (lf 8707809066472044118084) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 878297594512916496) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 138546787024920) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634058124478159274122) (lf 860278798225293332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 6789167512429386874900) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 13892722831) (lf 107213658914856) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 954848890426392604) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 1004411579963850794) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599027) (lf 7231970443788607258660) (lf 16980599027) (lf 16980599027))) (node (node (lf 2214797333) (lf 113260637323342) (lf 2214797333) (lf 2214797333)) (node (lf 35737953542185) (lf 864786793483468846) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029609626) (lf 1099000918584492112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 7453331380370105925682) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 9150404794865009737744) (lf 1564815) (lf 1564815)) (node (lf 532543) (lf 1117010363385823308) (lf 532543) (lf 532543)) (node (lf 2007269) (lf 8707601870102859120652) (lf 2007269) (lf 2007269)) (lf 3162443))) (node (node (node (lf 11208417415) (lf 1116982327450206224) (lf 11208417415) (lf 11208417415)) (node (lf 499755) (lf 963875879145439256) (lf 499755) (lf 499755)) (node (lf 59928820162573) (lf 1004423673115541524) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846315699) (lf 7305757411287486660628) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674566190327676371080) (lf 1116999921649516590) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864371) (lf 864783491727261736) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330785941) (lf 1099000916571226162) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224653501) (lf 8707755005684329529380) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627475) (lf 136352529055856) (lf 12550627475) (lf 12550627475)) (node (lf 136352328261814) (lf 1116994970222805044) (lf 136352328261814) (lf 136352328261814)) (node (lf 8389369885) (lf 6567707497755597504520) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 7453367412465659838520) (lf 3359007) (lf 3359007))) (node (node (lf 303139) (lf 7896161305839299887120) (lf 303139) (lf 303139)) (node (lf 1153027620231151776) (lf 1117010363386036310) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892519) (lf 7305712370893166362636) (lf 1892519) (lf 1892519)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 783718697226534936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504854511682) (lf 1004410478170505224) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726091) (lf 8707745985290935238668) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 119859854393368) (lf 5033517067) (lf 5033517067)) (node (lf 3154468903) (lf 1117010363385823256) (lf 3154468903) (lf 3154468903)) (node (lf 7583965263) (lf 945860936114782244) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863572) (lf 6567806592340562624548) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161436819) (lf 100066497790006) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 92366493548584) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 1004417078730031164) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056415) (lf 6936777505910978658346) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682645) (lf 6420169578360718196752) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575931) (lf 864791191529979958) (lf 4362575931) (lf 4362575931)) (node (lf 942181) (lf 6936804508817045258248) (lf 942181) (lf 942181)) (node (lf 3359031) (lf 8707809062073997606972) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 3825541159) (lf 963865983540641816) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 1004406080392364044) (lf 1663051) (lf 1663051)) (node (lf 16913375466) (lf 6272631656766815633428) (lf 16913375466) (lf 16913375466))) (node (node (lf 79174300680324) (lf 107212853313564) (lf 79174300680324) (lf 79174300680324)) (node (lf 4362461201) (lf 85767007666204) (lf 4362461201) (lf 4362461201)) (node (lf 133605361361107) (lf 1004411579695415334) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121131065) (lf 7674647265562168016932) (lf 8121131065) (lf 8121131065))) (node (node (lf 954848892909928580) (lf 107215269527616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 1134999473396514856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 1062972120894373958) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056833) (lf 8707773023381373927466) (lf 1056833) (lf 1056833))) (node (node (lf 1319067) (lf 7084333429808762830864) (lf 1319067) (lf 1319067)) (node (lf 68723570810909) (lf 963875880890449984) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 8707529812508821061644) (lf 1925315) (lf 1925315)) (node (lf 3522881) (lf 9003074065242245660740) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 837759150552727568) (lf 13221666949) (lf 13221666949)) (node (lf 828755251310133384) (lf 954863182198259736) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388921869) (lf 1004400583371014164) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852679251) (lf 9002776801278559600660) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 107214061076526) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 9298140883638609985564) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 1062972119015325738) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 7748479277853414228004) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214797321) (lf 981901280086278228) (lf 2214797321) (lf 2214797321)) (node (lf 66524279119913) (lf 927837188266770478) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241869901) (lf 1098993765584617535) (lf 6241869901) (lf 6241869901)) (node (lf 3391763) (lf 7748515314347014651954) (lf 3391763) (lf 3391763))) (node (node (lf 2214830105) (lf 9150422809263519252496) (lf 2214830105) (lf 2214830105)) (node (lf 1581247) (lf 136347495825484) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 6567806579146423091212) (lf 15906676933) (lf 15906676933)) (lf 3490127))) (node (node (node (lf 22541666230281) (lf 107213658325016) (lf 22541666230281) (lf 22541666230281)) (node (lf 2885984269) (lf 116553870311448) (lf 2885984269) (lf 2885984269)) (node (lf 59929625468941) (lf 1004393987374891044) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528306159669) (lf 9002857866071852417044) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 936836693155217544) (lf 105564055535668) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 29140480991253) (lf 1116985074618105896) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 1004411580903374904) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104127525053) (lf 8707773020082839044132) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8043618171440365453450) (lf 1135043458626453624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 1135012667535654964) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 9002677715489687502856) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522847) (lf 9002893914660080746552) (lf 3522847) (lf 3522847))) (node (node (lf 1368227) (lf 9150566924451595370512) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 122606552866852) (lf 581699) (lf 581699)) (node (lf 2040039) (lf 7231952416195958210572) (lf 2040039) (lf 2040039)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 927833887449874456) (lf 127005338443943) (lf 127005338443943)) (node (lf 14430101703) (lf 990896930509520904) (lf 14430101703) (lf 14430101703)) (node (lf 16846250187) (lf 9002902897670079692812) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 136352529055768) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 136347495825432) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965201) (lf 1062954526426628132) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 7305676355290286866468) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 864793393975787578) (lf 46731190542357) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 7896134297435675148328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 1004411581708681284) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023615) (lf 7305739408983605051434) (lf 2023615) (lf 2023615))) (node (node (lf 121506572181645) (lf 756683905725431824) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860085) (lf 1116992771199991862) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 9002857859474782650376) (lf 942187) (lf 942187)) (node (lf 3506487) (lf 7453376426261984362564) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 95668450910254) (lf 2483134469) (lf 2483134469)) (node (lf 2751766537) (lf 1135002771930857496) (lf 2751766537) (lf 2751766537)) (node (lf 50033081278475) (lf 1004413776973873164) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211023) (lf 7674584206371291693076) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 1116999920441557020) (lf 3154255887) (lf 3154255887)) (node (lf 335889) (lf 837755300114546716) (lf 335889) (lf 335889)) (node (lf 8929188018558074372242) (lf 1004423674323501094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249018101) (lf 6936804524210208047140) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838921751) (lf 1135014321366990912) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813337) (lf 95665028235310) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765561280206010400794) (lf 1004418179181199434) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162371) (lf 8707854088174666743850) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 819734300642934800) (lf 1826977) (lf 1826977)) (node (lf 139100906021021) (lf 9298276011418640646208) (lf 139100906021021) (lf 139100906021021)) (node (lf 1597603) (lf 6789140486433576091660) (lf 1597603) (lf 1597603)) (node (lf 3260741) (lf 8707809069770579001418) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 107212048007184) (lf 2617319431) (lf 2617319431)) (node (lf 102816082649227) (lf 1135007169977434136) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625469003) (lf 882810540257738772) (lf 59929625469003) (lf 59929625469003)) (node (lf 7718199347) (lf 7305712375291212873748) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361882121) (lf 878307492130979886) (lf 44531361882121) (lf 44531361882121)) (node (lf 837769598262853778) (lf 783718697629237288) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704818709) (lf 1004406082942500914) (lf 5704818709) (lf 5704818709)) (node (lf 2072701) (lf 7453367401470543560740) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 117658683834454) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023577) (lf 9150566940944269787182) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605909) (lf 1099000919389798492) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293461) (lf 7748542335944778924082) (lf 3293461) (lf 3293461))) (node (node (lf 2214797329) (lf 864770300809052176) (lf 2214797329) (lf 2214797329)) (node (lf 1581121) (lf 963883577471844430) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 7305676342096147333132) (lf 15369543845) (lf 15369543845)) (lf 3342673))) (node (node (node (lf 9740061028098481635332) (lf 13086654488) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 499749) (lf 136347495530520) (lf 499749) (lf 499749)) (node (lf 12322920481182758551566) (lf 1004400584444756004) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 68727329169461) (lf 8707773011286746021908) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570224147) (lf 116561319460916) (lf 5570224147) (lf 5570224147)) (node (lf 33538930286613) (lf 9150404808059149271080) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269653364932) (lf 1004417078461595704) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056891) (lf 9002956954059747770404) (lf 1056891) (lf 1056891))) (node (node (lf 33537050976269) (lf 79168327057424) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 136347495530548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510666338460) (lf 6936714436824497684488) (lf 121510666338460) (lf 121510666338460)) (node (lf 3309861) (lf 9003002001051137835064) (lf 3309861) (lf 3309861))) (node (node (lf 3557105701) (lf 783712100156669976) (lf 3557105701) (lf 3557105701)) (node (lf 1630403) (lf 860268901815189512) (lf 1630403) (lf 1630403)) (node (lf 16711983273) (lf 8707691942095406694412) (lf 16711983273) (lf 16711983273)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447522) (lf 1116985074618007576) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630405) (lf 1099000913752653832) (lf 1630405) (lf 1630405)) (node (lf 7584194661) (lf 8707773006888699510796) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 783715955829489692) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 756690502795198492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 1004396186532397094) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 8117333094534983532580) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840616371656237074) (lf 107214866874426) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93696104730988573316399126) (lf 954855487496159272) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 991319) (lf 1004423676336767044) (lf 991319) (lf 991319)) (node (lf 2105473) (lf 7305757423382114566186) (lf 2105473) (lf 2105473))) (node (node (lf 8117288054694580748428) (lf 7600815242275805528080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362575925) (lf 1116994970223247418) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 6051198665889813790732) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 8117477227315245695044) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 878287698908119056) (lf 4630814725) (lf 4630814725)) (node (lf 11342766245) (lf 116553870114840) (lf 11342766245) (lf 11342766245)) (node (lf 1053962173398212802) (lf 1062972117002059788) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943791) (lf 6936723450620822208532) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 864783498371137576) (lf 5301985295) (lf 5301985295)) (node (lf 925713) (lf 963856087936237596) (lf 925713) (lf 925713)) (node (lf 6241820755) (lf 860288695306485802) (lf 6241820755) (lf 6241820755)) (node (lf 2056315) (lf 7674674287159932289060) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 13087146060) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023607) (lf 9150404811357684154414) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139083) (lf 1098989372571549770) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293443) (lf 7305739413381651562546) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 1116971880478572560) (lf 1826971) (lf 1826971)) (node (lf 1135012671898730652) (lf 963886874261880908) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564549) (lf 7453223273088327909388) (lf 7852564549) (lf 7852564549)) (node (lf 3227975) (lf 9003074078436385194076) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 963877532305375248) (lf 10134560903) (lf 10134560903)) (node (lf 1053944579064422562) (lf 1116994970222805016) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928820162629) (lf 1004413777510744084) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662515) (lf 9002812830075578630164) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417976457) (lf 963877534318641198) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 783718701655769128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 1004417078058942514) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658288700) (lf 8707745998485074772004) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 119857707090010) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184567) (lf 864791188308672564) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820749) (lf 6789032397843495747592) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 8707854092572713254962) (lf 3391773) (lf 3391773))) (node (node (lf 532513) (lf 79172354015248) (lf 532513) (lf 532513)) (node (lf 141300197728441) (lf 963886876006727764) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 8117333081340843999244) (lf 6912794663) (lf 6912794663)) (lf 3211609))) (node (node (node (lf 9731907719) (lf 107215269134360) (lf 9731907719) (lf 9731907719)) (node (lf 892989) (lf 113257214492696) (lf 892989) (lf 892989)) (node (lf 8191291231262545068174) (lf 1004406082002976804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028083) (lf 8707854076080038838292) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 13087146036) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 7896071247040891846696) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 1062954527768805432) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14093889000144529899582) (lf 8707628905994274553894) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 85837127663781805736280084) (lf 927820693310210064) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 116555749425204) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 6567788562548890320904) (lf 1827035) (lf 1827035)) (node (lf 3326247) (lf 8707746011679214305340) (lf 3326247) (lf 3326247))) (node (node (lf 125355601207458) (lf 864776894657298456) (lf 125355601207458) (lf 125355601207458)) (node (lf 11953940565911115702338) (lf 860278797419986952) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925227) (lf 7453331359479384997900) (lf 1925227) (lf 1925227)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 155653) (lf 155653)) (node (lf 30239321546759) (lf 85769423388696) (lf 30239321546759) (lf 30239321546759)) (node (lf 1026937276495052932) (lf 1004403881100640264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 7674728317161321299980) (lf 7181262891) (lf 7181262891))) (node (node (lf 756683911430455428) (lf 116561319460888) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315365901) (lf 1135023662652096536) (lf 7315365901) (lf 7315365901)) (node (lf 5436465229) (lf 909832139095752740) (lf 5436465229) (lf 5436465229)) (node (lf 139104664461525) (lf 6936723459416915230756) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161207443) (lf 878307492667850806) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 927833887450169384) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839052823) (lf 891816085010505788) (lf 5839052823) (lf 5839052823)) (node (lf 2105535) (lf 8707709970787567370278) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186381) (lf 1116971880478343184) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 1135043453861691444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585337443753263136) (lf 7674647250169005228040) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3309875) (lf 7748542341442337062972) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 95662612267032) (lf 2751782949) (lf 2751782949)) (node (lf 1613961) (lf 860285394758287372) (lf 1613961) (lf 1613961)) (node (lf 138554371817700) (lf 8707854071681992327180) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 86321394720901) (lf 837759151358033948) (lf 86321394720901) (lf 86321394720901)) (node (lf 385041) (lf 7822203199355556839452) (lf 385041) (lf 385041)) (node (lf 120410953392339) (lf 1004406082137194534) (lf 120410953392339) (lf 120410953392339)) (node (lf 9150697582724241866934) (lf 7231925407792333471780) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 954848892909928580) (lf 954870336271843392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 9298122875837170237480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 991257) (lf 1004418178912763974) (lf 991257) (lf 991257)) (node (lf 8658034801) (lf 8707746001783609655338) (lf 8658034801) (lf 8658034801))) (node (node (lf 221207) (lf 783705503489703952) (lf 221207) (lf 221207)) (node (lf 68723839311901) (lf 954868681635692608) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 7305577262904345001996) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 9002956971651933814852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 89619861766160) (lf 11074117765) (lf 11074117765)) (node (lf 12416524453) (lf 837769590141796376) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 1004393986301149204) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194641) (lf 7305676346494193844244) (lf 7584194641) (lf 7584194641))) (node (node (lf 11745222795) (lf 1116999921246863400) (lf 11745222795) (lf 11745222795)) (node (lf 32439284441139) (lf 9150539909450900865052) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 1004413778987139114) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599019) (lf 7305757420083579682852) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759285257) (lf 113262784806990) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 9150449847353957941294) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956382669815962) (lf 990907379560972370) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 8707709977384637136946) (lf 3260681) (lf 3260681))) (node (node (lf 1826959) (lf 7084387473004291375120) (lf 1826959) (lf 1826959)) (node (lf 516155) (lf 1135024762163740748) (lf 516155) (lf 516155)) (node (lf 1876165) (lf 9002749775282748817420) (lf 1876165) (lf 1876165)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 1116999919636250640) (lf 13355901063) (lf 13355901063)) (node (lf 352269) (lf 105560632983576) (lf 352269) (lf 352269)) (node (lf 59929625468997) (lf 1062972117538930708) (lf 59929625468997) (lf 59929625468997)) (node (lf 16309182643) (lf 7453331363877431509012) (lf 16309182643) (lf 16309182643))) (node (node (lf 936828446616682632) (lf 1135002774548742190) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 33538661834789) (lf 92364077432872) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470319301) (lf 1004406083345154104) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664527069) (lf 9002902910864219226148) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111123) (lf 138549404860528) (lf 14698111123) (lf 14698111123)) (node (lf 136351858475176) (lf 105558217064500) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718556701) (lf 6789068426640514777096) (lf 68725718556701) (lf 68725718556701)) (node (lf 3408159) (lf 7748515317645549535288) (lf 3408159) (lf 3408159))) (node (node (lf 319523) (lf 954842293356625936) (lf 319523) (lf 319523)) (node (lf 1153027620231119008) (lf 9298276023513268551766) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911015) (lf 7748434228663000907788) (lf 16040911015) (lf 16040911015)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 92362466721816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664488512300269574) (lf 1004411577682149384) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726059) (lf 9002893890470824935436) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 10939662360) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 119854284357656) (lf 3154436111) (lf 3154436111)) (node (lf 5436465169) (lf 1004418176631062564) (lf 5436465169) (lf 5436465169)) (node (lf 1117027414004498644) (lf 6789167521225479897124) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7748434236364146507923) (lf 107214598438966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1116985074618302504) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 1004418178241675324) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056383) (lf 8117369126630537445418) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638221) (lf 702640714223419408) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026781) (lf 9150449851752004452406) (lf 35738222026781) (lf 35738222026781)) (node (lf 827427) (lf 8707691939896383438856) (lf 827427) (lf 827427)) (node (lf 3408183) (lf 9002956967253887303740) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 2751782921) (lf 981880382318559256) (lf 2751782921) (lf 2751782921)) (node (lf 50033081294923) (lf 882810539720867852) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554371817700) (lf 6789140490831622602772) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 85771571798154) (lf 963877533110681628) (lf 85771571798154) (lf 85771571798154)) (node (lf 7583834159) (lf 85769423585308) (lf 7583834159) (lf 7583834159)) (node (lf 133605361377491) (lf 1004413778718703654) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515448) (lf 7748434241857140441124) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 116558702747780) (lf 1116998271643877440) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 819750793317351470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978123) (lf 1098987173548294214) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050873) (lf 8707800044979138199594) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319063) (lf 783705507516235792) (lf 1319063) (lf 1319063)) (node (lf 8389107741) (lf 9150548936441364922432) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 6125057699778824273932) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 8707773038774536716358) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 878304191582781456) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 963870381587218456) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 860288693830090772) (lf 51132458688581) (lf 51132458688581)) (node (lf 7852679219) (lf 6789203541226405904404) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973581) (lf 819750800632234030) (lf 1140973581) (lf 1140973581)) (node (lf 92487031319405306755432466) (lf 1116978477548830748) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241820741) (lf 1099000916034355242) (lf 6241820741) (lf 6241820741)) (node (lf 16846315707) (lf 8117414159328276348964) (lf 16846315707) (lf 16846315707))) (node (node (lf 3825410057) (lf 1117009268907638868) (lf 3825410057) (lf 3825410057)) (node (lf 66524279119897) (lf 9150512897748741242926) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369947) (lf 1098993770618060882) (lf 8389369947) (lf 8389369947)) (node (lf 3178773) (lf 9002893911361545863218) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 864770298393133072) (lf 2214830097) (lf 2214830097)) (node (lf 1564859) (lf 138546787516492) (lf 1564859) (lf 1564859)) (node (lf 15906676901) (lf 6789167508031340363788) (lf 15906676901) (lf 15906676901)) (lf 3539279))) (node (node (node (lf 79790579942186610048679940) (lf 95668450738200) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315218469) (lf 117653516156952) (lf 7315218469) (lf 7315218469)) (node (lf 44535523139655) (lf 860280998322323492) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867093) (lf 7748515297854340235284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 107215269134388) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 1134999473396023336) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 909832140437930040) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445872513900345131228) (lf 8707800041680603316260) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286173) (lf 702640708586242064) (lf 1286173) (lf 1286173)) (node (lf 67624059232307) (lf 117653516156980) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103053766813) (lf 6272631650169745866760) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178789) (lf 8707755016679445807160) (lf 3178789) (lf 3178789))) (node (node (lf 1400995) (lf 1116971880479064080) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 122606687084582) (lf 614467) (lf 614467)) (node (lf 16711999657) (lf 7305739392490930634764) (lf 16711999657) (lf 16711999657)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 954855485616750616) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503843527) (lf 1004423672310235144) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 7674755338759085572108) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 138549404860440) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 138546787516440) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716465226540220432) (lf 1062972118612672548) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147447) (lf 7453250307880231714852) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 878307492936286266) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 927833889731887144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1004413780731969604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1958111) (lf 7748461266753439596586) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730837) (lf 6862945479326081286160) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094124061) (lf 9298276005921082507318) (lf 4094124061) (lf 4094124061)) (node (lf 876579) (lf 7674728314962298044424) (lf 876579) (lf 876579)) (node (lf 3522871) (lf 8707755023276515573828) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 89619861536784) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 100059182432280) (lf 31338833158153) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 1004417075508805644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210991) (lf 7748371182666264117268) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 783718705078321192) (lf 5301739535) (lf 5301739535)) (node (lf 925737) (lf 9150449837458353291292) (lf 925737) (lf 925737)) (node (lf 8929206032956583854226) (lf 1098983323579875366) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114361) (lf 7231952429390097743908) (lf 16712114361) (lf 16712114361))) (node (node (lf 12282159251) (lf 116561319460940) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 1116988373152989230) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388745191374874) (lf 990902981514461258) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3187075) (lf 9003074050948594499626) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 864770297587728400) (lf 1269911) (lf 1269911)) (node (lf 139101174472861) (lf 963883575726948428) (lf 139101174472861) (lf 139101174472861)) (node (lf 8929278100447367282850) (lf 6936714439023520940044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 8707854105766852788298) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 927831143100301328) (lf 4764803079) (lf 4764803079)) (node (lf 129205167055019) (lf 954865381221548056) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458688525) (lf 1004410478975811604) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577896691) (lf 7674647256766074994708) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435957257) (lf 95668450983982) (lf 5435957257) (lf 5435957257)) (node (lf 1089973376620322978) (lf 7084333443002902364200) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852433429) (lf 1004410480989077554) (lf 7852433429) (lf 7852433429)) (node (lf 68727329366077) (lf 7674728330355460833316) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 117660831318102) (lf 6107144219) (lf 6107144219)) (node (lf 66524279021593) (lf 1116988373153480750) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605901) (lf 1099008066416705644) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326229) (lf 9002920932959310135346) (lf 3326229) (lf 3326229))) (node (node (lf 4362346521) (lf 9150449830861283524624) (lf 4362346521) (lf 4362346521)) (node (lf 4362575929) (lf 1117005965339525198) (lf 4362575929) (lf 4362575929)) (node (lf 1892455) (lf 7453250294686092181516) (lf 1892455) (lf 1892455)) (lf 3162451))) (node (node (node (lf 9740061028098951421958) (lf 107214597963800) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 303117) (lf 138546787221528) (lf 303117) (lf 303117)) (node (lf 12322920481182758518798) (lf 860288694903832612) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 112434676557187077582389332) (lf 8707800032884510294036) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570256915) (lf 117660831105076) (lf 5570256915) (lf 5570256915)) (node (lf 64325524332597) (lf 837761897184313384) (lf 64325524332597) (lf 64325524332597)) (node (lf 990909030104334484) (lf 945860937456959544) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056887) (lf 8707854084876131860516) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569877) (lf 819734300642705424) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 963883575726948404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763703452) (lf 7674584199774221926408) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326245) (lf 9003074058645175894072) (lf 3326245) (lf 3326245))) (node (node (lf 55528894308389) (lf 85765396856856) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663171) (lf 1004384089891045384) (lf 1663171) (lf 1663171)) (node (lf 1876137) (lf 9002839847275296391180) (lf 1876137) (lf 1876137)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 95661001654296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13356277897) (lf 1004384090159480844) (lf 13356277897) (lf 13356277897)) (node (lf 68727060930637) (lf 9002920912068589207564) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1946296333) (lf 89620667072540) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664227982) (lf 7084306414808068325404) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222141603906) (lf 860285396503117862) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 8707628904894762926116) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840614172431630340) (lf 1116999922454822970) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 9150539916047970631720) (lf 101717107957927) (lf 101717107957927)) (node (lf 712729) (lf 1062972120760156228) (lf 712729) (lf 712729)) (node (lf 8658067577) (lf 7453331375972059414570) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615939732) (lf 7822176171160722800656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738221977629) (lf 927847081589702720) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990885) (lf 6272559594774731063308) (lf 1990885) (lf 1990885)) (node (lf 3440955) (lf 8707773037675025088580) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 756694357259911184) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 117653515960344) (lf 101716168335497) (lf 101716168335497)) (node (lf 981897982089117834) (lf 1099000914021089292) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 8117315071340380995604) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 878307491728326696) (lf 9731956875) (lf 9731956875)) (node (lf 7583637521) (lf 981870486714155036) (lf 7583637521) (lf 7583637521)) (node (lf 5704933445) (lf 1004403883382341674) (lf 5704933445) (lf 5704933445)) (node (lf 8389615707) (lf 7748461263454904713252) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 136352529055820) (lf 14429905047) (lf 14429905047)) (node (lf 31339772715033) (lf 837765195719196718) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675210) (lf 1099000918181838922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 7748461271151486107698) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 7084369458605781860368) (lf 1237135) (lf 1237135)) (node (lf 138551150198940) (lf 981901273039798348) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564517) (lf 7674584201973245181964) (lf 7852564517) (lf 7852564517)) (lf 3260743))) (node (node (node (lf 11208302727) (lf 981891930814890000) (lf 11208302727) (lf 11208302727)) (node (lf 1053937981793255562) (lf 105558217064472) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388872717) (lf 1004417076045676564) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880275) (lf 8117396136133673811988) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697043081) (lf 981880387217866798) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538930286643) (lf 9150368779262130241576) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135043605) (lf 1004418177570586674) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672121417788) (lf 9002893903664964468772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 119859854573658) (lf 10537361547) (lf 10537361547)) (node (lf 136901614297257) (lf 100063074762804) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241820701) (lf 8707493781512778776584) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 9003074055346641010738) (lf 3440925) (lf 3440925))) (node (node (lf 10805813393) (lf 1116971880478769168) (lf 10805813393) (lf 10805813393)) (node (lf 869299194305118368) (lf 9150548947436481200212) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1958119) (lf 8707628891700623392780) (lf 1958119) (lf 1958119)) (lf 3277145))) (node (node (node (lf 92918464454789) (lf 10939367448) (lf 92918464454789) (lf 92918464454789)) (node (lf 892941) (lf 1117005965339246616) (lf 892941) (lf 892941)) (node (lf 8781650092566125297806) (lf 882810541331480612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641320661) (lf 9003001981259928535060) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403094675) (lf 136350381572148) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 8043645199630836695080) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1062972119954849848) (lf 1761367) (lf 1761367)) (node (lf 2105595) (lf 7231925408891845099558) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 954842291477086224) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 981902372551442484) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 8707610875103090622472) (lf 1827031) (lf 1827031)) (node (lf 3391789) (lf 7453376421863937851452) (lf 3391789) (lf 3391789))) (node (node (lf 1026913085091496068) (lf 85767007469592) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11953868503918561476612) (lf 1004393985495842824) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315742795) (lf 7748479264659274694668) (lf 7315742795) (lf 7315742795)) (lf 3457393))))) (node (node (node (node (node (lf 90119) (lf 3309941) (lf 90119) (lf 90119)) (node (lf 56628540153895) (lf 1116978477548142616) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 1004406080123928584) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 7748515293456293724172) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 117658683621400) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973654683660) (lf 981902372551442456) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 62127843434573) (lf 1004413778584485924) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298276040563618513108) (lf 7674593222366639472676) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013756563) (lf 954870335600754742) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 954855485617045544) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164807) (lf 1004411581171810364) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056439) (lf 8707755006783841157158) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 1134986279256260624) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 9150422830154240180278) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 8707664918298619166728) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 8707773033276978577468) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 927837185984806936) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712265) (lf 1004400582834143244) (lf 1712265) (lf 1712265)) (node (lf 138554371817700) (lf 9003001976861882023948) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 702640716170477700) (lf 864780749122306076) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 925743) (lf 783712104586002460) (lf 925743) (lf 925743)) (node (lf 133605092925651) (lf 882810541465698342) (lf 133605092925651) (lf 133605092925651)) (node (lf 2039929) (lf 7305712384087305895972) (lf 2039929) (lf 2039929))) (node (node (lf 116558702747794) (lf 981891934036115520) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 981877085260431400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248285167640) (lf 990900782491205702) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1056889) (lf 8707755008982864412714) (lf 1056889) (lf 1056889))) (node (node (lf 221199) (lf 6715398548333900709904) (lf 221199) (lf 221199)) (node (lf 4094074909) (lf 9150539929242110165056) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 7453151215494289850380) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 8707854102468317904964) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 107212047810576) (lf 13221601413) (lf 13221601413)) (node (lf 11342749833) (lf 864791188308672536) (lf 11342749833) (lf 11342749833)) (node (lf 51132727140427) (lf 1004396185324437524) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577380161132323242064) (lf 7748398204264028389396) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745222791) (lf 1135014319756378152) (lf 11745222791) (lf 11745222791)) (node (lf 30240126951443) (lf 8043744272225569259548) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327135158341) (lf 1004418177033715754) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599003) (lf 7453331372673524531236) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677893641) (lf 1117005970372755534) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023605) (lf 95665028431918) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 1004423677276291154) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 9002857882564526833714) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627507527822) (lf 837748700628860944) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 516151) (lf 119854284357708) (lf 516151) (lf 516151)) (node (lf 1876133) (lf 6567788564747913576460) (lf 1876133) (lf 1876133)) (lf 3408207))) (node (node (node (lf 13356032135) (lf 1135014318145765392) (lf 13356032135) (lf 13356032135)) (node (lf 892971) (lf 1116998268757737496) (lf 892971) (lf 892971)) (node (lf 51132458639373) (lf 1099000914557960212) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224480056519836713138) (lf 8117414150532183326740) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155233932) (lf 107214597963828) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33538661834773) (lf 954855485616848936) (lf 33538661834773) (lf 33538661834773)) (node (lf 117112149942421) (lf 1004410481391730744) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664527037) (lf 7748542328248197529636) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550627467) (lf 138551552344176) (lf 12550627467) (lf 12550627467)) (node (lf 136352328261800) (lf 105560632983604) (lf 136352328261800) (lf 136352328261800)) (node (lf 68725718491165) (lf 8117233999950018412552) (lf 68725718491165) (lf 68725718491165)) (node (lf 3440927) (lf 8117450199120411656248) (lf 3440927) (lf 3440927))) (node (node (lf 417827) (lf 9150539902853831098384) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 1117012562409291866) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 8707664920497642422284) (lf 16577781927) (lf 16577781927)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 819747494782369816) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736546106338197510) (lf 1004413776705437704) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 7453376395475658784780) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 13087146008) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 1117012562409111576) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965261) (lf 990896932388569124) (lf 7583965261) (lf 7583965261)) (node (lf 1135041812513980628) (lf 6936741473815424745508) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1220629) (lf 1116999922186387510) (lf 1220629) (lf 1220629)) (node (lf 65424767508531) (lf 1134999473396219944) (lf 65424767508531) (lf 65424767508531)) (node (lf 999917328870719638) (lf 1004423675799896124) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023663) (lf 8707664936990316838954) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682637) (lf 9150287701274697891856) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094124085) (lf 9298023804341949300790) (lf 4094124085) (lf 4094124085)) (node (lf 876647) (lf 9002839845076273135624) (lf 876647) (lf 876647)) (node (lf 3424567) (lf 8707854098070271393852) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 95665028186136) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979623499) (lf 1004410478438940684) (lf 58829979623499) (lf 58829979623499)) (node (lf 16913375460) (lf 6936714443421567451156) (lf 16913375460) (lf 16913375460))) (node (node (lf 85771370446980) (lf 89620667564060) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583686673) (lf 1116978477548339228) (lf 7583686673) (lf 7583686673)) (node (lf 8929206034056162730178) (lf 1004417077253636134) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130805) (lf 8707664933691781955620) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237015) (lf 1116999922857476160) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 864786790262145070) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 1099000917913403462) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050817) (lf 8707809052178392956970) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319055) (lf 9150368766067990708240) (lf 1319055) (lf 1319055)) (node (lf 106115557187741) (lf 1116998268758130752) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 6272631652368769122316) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 9003074066341757288518) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 864780748316999696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3959808043) (lf 100063074762776) (lf 3959808043) (lf 3959808043)) (node (lf 59928551710789) (lf 1004403881905946644) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255332435) (lf 6936777493816350752788) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140973577) (lf 837765199141748782) (lf 1140973577) (lf 1140973577)) (node (lf 102816619585683) (lf 1134992876326748188) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820693) (lf 1004403883919212594) (lf 6241820693) (lf 6241820693)) (node (lf 16846250171) (lf 8707709969688055742500) (lf 16846250171) (lf 16846250171))) (node (node (lf 84626873552489231146975240) (lf 1135023667417153620) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953443865) (lf 9150539919346505515054) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241869853) (lf 1099000918718709842) (lf 6241869853) (lf 6241869853)) (node (lf 3195157) (lf 7453376416366379712562) (lf 3195157) (lf 3195157))) (node (node (lf 4362346525) (lf 7822284257551779889168) (lf 4362346525) (lf 4362346525)) (node (lf 1564855) (lf 1135043453861691468) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 6936741460621285212172) (lf 16443547845) (lf 16443547845)) (lf 3211601))) (node (node (node (lf 9739988966106397196292) (lf 107214061027352) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315365931) (lf 119852807847960) (lf 7315365931) (lf 7315365931)) (node (lf 43435743043599) (lf 1004396186398179364) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 8707745989688981749780) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422724115) (lf 13086851124) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 7084369471799921393704) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206549) (lf 1004413779926663224) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445872513900345131196) (lf 9002947946860493013028) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15944730714125) (lf 756683904919994384) (lf 15944730714125) (lf 15944730714125)) (node (lf 94902964506261946789871642) (lf 119852807847988) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053717661) (lf 6567779555349635563528) (lf 139103053717661) (lf 139103053717661)) (node (lf 3195173) (lf 8707773031077955321912) (lf 3195173) (lf 3195173))) (node (node (lf 1466531) (lf 1134986279256981520) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 122607492390962) (lf 680003) (lf 680003)) (node (lf 1892521) (lf 7453313345080875483148) (lf 1892521) (lf 1892521)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 963862685005709336) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893165191) (lf 1062972116733624328) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 7748542315054057996300) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 138551552344088) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 1135043453861691416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027448465) (lf 1098983323445657636) (lf 14027448465) (lf 14027448465)) (node (lf 7986667575) (lf 7674611236765148987428) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 963877535123947578) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 9150512894450206359592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712789) (lf 1004417079266902084) (lf 712789) (lf 712789)) (node (lf 1958079) (lf 8707691958588081111082) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730829) (lf 7084306408210998558736) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107771) (lf 864793388137316410) (lf 8389107771) (lf 8389107771)) (node (lf 106994141370981130044981282) (lf 7674755336560062316552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309881) (lf 7674755369545411149892) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2483200005) (lf 107212047581200) (lf 2483200005) (lf 2483200005)) (node (lf 3825541129) (lf 105557411659800) (lf 3825541129) (lf 3825541129)) (node (lf 99740291179273090748661770) (lf 1004418175020449804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 8707601874500905631764) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 107213658423336) (lf 5301723147) (lf 5301723147)) (node (lf 532497) (lf 927827290380402716) (lf 532497) (lf 532497)) (node (lf 8929206034056095482002) (lf 1099000915765919782) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018041) (lf 7305739405685070168100) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642899) (lf 117660831105100) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558569) (lf 7084369475098456277038) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765696388745191309338) (lf 1004423676739420234) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3260675) (lf 6936804531906789441586) (lf 3260675) (lf 3260675))) (node (node (lf 1269903) (lf 79169937899536) (lf 1269903) (lf 1269903)) (node (lf 105565801365660) (lf 981897974504865868) (lf 105565801365660) (lf 105565801365660)) (node (lf 1876069) (lf 7231862344203410636812) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 9003074068540780544074) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 927848735286345744) (lf 4765048839) (lf 4765048839)) (node (lf 129205167022219) (lf 963872580610506776) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551710733) (lf 891817739512496148) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846332147) (lf 7748434233061047418900) (lf 16846332147) (lf 16846332147))) (node (node (lf 79724190736521) (lf 107214061273134) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089971177395601554) (lf 783718699239850024) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045637) (lf 1004411580500721714) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329235005) (lf 7748515306650433257508) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107127827) (lf 1117010368419266646) (lf 6107127827) (lf 6107127827)) (node (lf 94298575369917379513745432) (lf 1135002771931398190) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 51133398229021) (lf 5460866824533992112136) (lf 51133398229021) (lf 51133398229021)) (node (lf 3424537) (lf 9002947954557074407474) (lf 3424537) (lf 3424537))) (node (node (lf 270361) (lf 927820693310636048) (lf 270361) (lf 270361)) (node (lf 96718788228421268288241696) (lf 1135020364117442638) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927751) (lf 7674611223571009454092) (lf 7449927751) (lf 7449927751)) (lf 3277139))) (node (node (node (lf 9740061028098951421956) (lf 107214866432024) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 892965) (lf 954876376337989656) (lf 892965) (lf 892965)) (node (lf 131405666967755) (lf 1004403882979688484) (lf 131405666967755) (lf 131405666967755)) (node (lf 112434528969722038816768052) (lf 9002947938064399990804) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570453523) (lf 119859854393396) (lf 5570453523) (lf 5570453523)) (node (lf 31339638464533) (lf 864783492532666408) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 1004418177973239864) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007735) (lf 9003074047650059616292) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 837748699420622864) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 113257214492724) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553297944732) (lf 8707601867903835865096) (lf 138553297944732) (lf 138553297944732)) (node (lf 3162407) (lf 7305793462074738245692) (lf 3162407) (lf 3162407))) (node (node (lf 3557072901) (lf 819740897712504856) (lf 3557072901) (lf 3557072901)) (node (lf 1728707) (lf 860277697908342792) (lf 1728707) (lf 1728707)) (node (lf 2039977) (lf 7231970430594467725324) (lf 2039977) (lf 2039977)) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 819750793317302296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1712327) (lf 860277698176778252) (lf 1712327) (lf 1712327)) (node (lf 8389533805) (lf 8707800028486463782924) (lf 8389533805) (lf 8389533805))) (node (node (lf 42333143965709) (lf 107212853116956) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 756690504405811228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102157552558725185994768402) (lf 1004400584578973734) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 9002776810074652622884) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840616371454885892) (lf 105564055633984) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 8043744278822639026216) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885273) (lf 1099000917779185732) (lf 8120885273) (lf 8120885273)) (node (lf 8658067569) (lf 7674692304856976687146) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 756683909751963664) (lf 270363) (lf 270363)) (node (lf 68723839311925) (lf 105560633081920) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876163) (lf 6567707499954620760076) (lf 1876163) (lf 1876163)) (node (lf 3473723) (lf 9002920942854914785348) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 878294295977984016) (lf 10000343173) (lf 10000343173)) (node (lf 12416524455) (lf 7516618776) (lf 12416524455) (lf 12416524455)) (node (lf 1053955576127045770) (lf 860277698713649172) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 8707610881700160389140) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 963877533915988008) (lf 9731956871) (lf 9731956871)) (node (lf 7583834129) (lf 85769423781916) (lf 7583834129) (lf 7583834129)) (node (lf 7852433491) (lf 882810541734133802) (lf 7852433491) (lf 7852433491)) (node (lf 8389615675) (lf 8707691955289546227748) (lf 8389615675) (lf 8389615675))) (node (node (lf 963870385950048390) (lf 138551552344140) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279136297) (lf 9150422825756193669166) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191345281055680184474) (lf 1004418179583852624) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3350935) (lf 8707691962986127622194) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 819734302119346192) (lf 1564823) (lf 1564823)) (node (lf 138551351550108) (lf 981902372551442508) (lf 138551351550108) (lf 138551351550108)) (node (lf 6778560549) (lf 7748371178268217606156) (lf 6778560549) (lf 6778560549)) (lf 3293511))) (node (node (node (lf 13355786375) (lf 89619862257680) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578863022218) (lf 927847081589604376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625501773) (lf 1004418175557320724) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577880243) (lf 8707691946493453205524) (lf 16577880243) (lf 16577880243))) (node (node (lf 114909770817677) (lf 95668451278894) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339638579237) (lf 9297942731852075089960) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330785989) (lf 1004423675128807474) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792886373586534460) (lf 7453376408669798318116) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550643867) (lf 1117012567442522202) (lf 12550643867) (lf 12550643867)) (node (lf 136902151184553) (lf 1116992771199516724) (lf 136902151184553) (lf 136902151184553)) (node (lf 8389369933) (lf 6051198663690790535176) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 8707709980683172020280) (lf 3490077) (lf 3490077))) (node (node (lf 12953329821) (lf 7896134284241535614992) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151800) (lf 1117009263874408532) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2023655) (lf 9002776796880513089548) (lf 2023655) (lf 2023655)) (lf 3359067))) (node (node (node (lf 9731907717) (lf 13086851096) (lf 9731907717) (lf 9731907717)) (node (lf 4093943821) (lf 963886874261880856) (lf 4093943821) (lf 4093943821)) (node (lf 8781650092566125265038) (lf 1004410480049553444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664576213) (lf 9003074038853966594068) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013707411) (lf 136352529055796) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299813) (lf 864783494948585512) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839151175) (lf 1098983324787834936) (lf 5839151175) (lf 5839151175)) (node (lf 2105591) (lf 7453286337776762372134) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663780156267462668) (lf 963849490866044944) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 1117010363385823284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 6789167505832317108232) (lf 1827023) (lf 1827023)) (node (lf 3457325) (lf 7748524327043827548220) (lf 3457325) (lf 3457325))) (node (node (lf 125355399856260) (lf 954848888546885656) (lf 125355399856260) (lf 125355399856260)) (node (lf 11953940561512599404548) (lf 860285394489851912) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315742763) (lf 8707709956493916209164) (lf 7315742763) (lf 7315742763)) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3342709) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1134992876326060056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834057990151) (lf 882810539452432392) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 8117450174931155845132) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033271307) (lf 117660831105048) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 117655261069336) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 1004417077119418404) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135043461982863588) (lf 8707610890496253411364) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 963877534855512118) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 963862685006004264) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 1004413780195098684) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056431) (lf 9003074048749571244070) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 6198808649475800924176) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026805) (lf 7600923349557583544374) (lf 35738222026805) (lf 35738222026805)) (node (lf 876645) (lf 9002812823478508863496) (lf 876645) (lf 876645)) (node (lf 3424565) (lf 8707800054874742849596) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 954858784151683096) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362498449544) (lf 1004403881369075724) (lf 114362498449544) (lf 114362498449544)) (node (lf 15906717924) (lf 9003074034455920082956) (lf 15906717924) (lf 15906717924))) (node (node (lf 702640716170477700) (lf 878307490923020316) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362461225) (lf 9150368772665060474908) (lf 4362461225) (lf 4362461225)) (node (lf 118211795902611) (lf 1004410480183771174) (lf 118211795902611) (lf 118211795902611)) (node (lf 8658034805) (lf 7453286336677250744356) (lf 8658034805) (lf 8658034805))) (node (node (lf 116558232961156) (lf 105564055928896) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 1116985074618597416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1004423676470984774) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 9002902914162754109482) (lf 1056881) (lf 1056881))) (node (node (lf 10551816850932691550222) (lf 6862972500923845558288) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8389107765) (lf 8043744292016778559552) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 7748299120674179547148) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 9003002007648207601732) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 819744752043212816) (lf 11074183301) (lf 11074183301)) (node (lf 12416524425) (lf 100060658843672) (lf 12416524425) (lf 12416524425)) (node (lf 59928820162635) (lf 860285395295158292) (lf 59928820162635) (lf 59928820162635)) (node (lf 1990771) (lf 8707628896098669903892) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 95668450787374) (lf 13892968591) (lf 13892968591)) (node (lf 63225610018867) (lf 9150566931048665137180) (lf 63225610018867) (lf 63225610018867)) (node (lf 46734814781461) (lf 1004423674591936554) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 7674692301558441803812) (lf 16980598971) (lf 16980598971))) (node (node (lf 3825410069) (lf 963886881576763476) (lf 3825410069) (lf 3825410069)) (node (lf 31339638497305) (lf 1116988373153185838) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241869909) (lf 1062972121699680338) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 7305793456577180106802) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 837748703044780048) (lf 1318945) (lf 1318945)) (node (lf 516143) (lf 1135026961187029068) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 8707610877302113878028) (lf 16443613413) (lf 16443613413)) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 107212852920344) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4093992997) (lf 113254932774936) (lf 4093992997) (lf 4093992997)) (node (lf 59928551661581) (lf 860278799299035172) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 8707709960891962720276) (lf 2007157) (lf 2007157))) (node (node (lf 936836693155233928) (lf 102265520603188) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325524299827) (lf 92366493351976) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470319253) (lf 891817741928415288) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664395965) (lf 8117477209723059650596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698373275) (lf 1135043456478969976) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 1116998268757737524) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 8707529810309797806088) (lf 139103053766869) (lf 139103053766869)) (node (lf 3490079) (lf 8707746009480191049784) (lf 3490079) (lf 3490079))) (node (node (lf 1351843) (lf 9150548910053085855760) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 1135043453861691504) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 6936804511016068513804) (lf 15503777959) (lf 15503777959)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 96218610196615) (lf 864783491727163416) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736550504384708614) (lf 1004418174752014344) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 8707754992490189996044) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 136350381572120) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 1135026961187029016) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448785) (lf 1004423674189283364) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982748884) (lf 7231889378995314442276) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 29139004497941) (lf 1135014320695902262) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 7822347321140702724136) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 1099000917242314812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023647) (lf 6936804527508742930474) (lf 2023647) (lf 2023647))) (node (node (lf 103914386137229) (lf 6420223621556246741008) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064504349) (lf 1116992771199696950) (lf 33539064504349) (lf 33539064504349)) (node (lf 942183) (lf 8707709954294892953608) (lf 942183) (lf 942183)) (node (lf 3473719) (lf 9003074060844199149628) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 3825541157) (lf 1116988373152940056) (lf 3825541157) (lf 3825541157)) (node (lf 50032947060747) (lf 1004411577950584844) (lf 50032947060747) (lf 50032947060747)) (node (lf 1957999) (lf 7305649324896429572116) (lf 1957999) (lf 1957999))) (node (node (lf 85771571798148) (lf 107212853608476) (lf 85771571798148) (lf 85771571798148)) (node (lf 532521) (lf 9150404801462079504412) (lf 532521) (lf 532521)) (node (lf 8043744303020015894674) (lf 1004418176765280294) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130745) (lf 9002812838871671652388) (lf 16712130745) (lf 16712130745))) (node (node (lf 3691192343) (lf 1135012670153392192) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558581) (lf 954858784151732270) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626206978075) (lf 1004417079669555274) (lf 67626206978075) (lf 67626206978075)) (node (lf 17249018049) (lf 9002956957358282653738) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564833) (lf 9297942718657935556624) (lf 1564833) (lf 1564833)) (node (lf 139101174472891) (lf 1135012667536048192) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990819) (lf 6567779557548658819084) (lf 1990819) (lf 1990819)) (node (lf 3195205) (lf 8707800062571324244042) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 878307490117713936) (lf 1105927) (lf 1105927)) (node (lf 7181033515) (lf 1116992771199516696) (lf 7181033515) (lf 7181033515)) (node (lf 42336231399437) (lf 1004406080929234964) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255332403) (lf 7231925398996240449556) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140957193) (lf 864786796906020910) (lf 1140957193) (lf 1140957193)) (node (lf 133603213631667) (lf 9298275991627431346204) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852433477) (lf 860290894866645042) (lf 7852433477) (lf 7852433477)) (node (lf 16846119099) (lf 9002857874867945439268) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 981902379597906006) (lf 1269787) (lf 1269787)) (node (lf 66524816023593) (lf 9150548926545760272430) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294605) (lf 1062972122370768988) (lf 51133398294605) (lf 51133398294605)) (node (lf 3277077) (lf 9002902918560800620594) (lf 3277077) (lf 3277077))) (node (node (lf 270365) (lf 7896071233846752313360) (lf 270365) (lf 270365)) (node (lf 1564847) (lf 7896161339924160348238) (lf 1564847) (lf 1564847)) (node (lf 16443547813) (lf 7231889365801174908940) (lf 16443547813) (lf 16443547813)) (lf 3244369))) (node (node (node (lf 9740061023700435124228) (lf 10939170840) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7315218445) (lf 7516815384) (lf 7315218445) (lf 7315218445)) (node (lf 12322920481182758551622) (lf 860285396368900132) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 66528305913909) (lf 9002893894868871446548) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570207763) (lf 113262784528436) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286629) (lf 819747498674798632) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470204565) (lf 936853738202202168) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445872513900345000124) (lf 8707809048879858073636) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 33537051025421) (lf 783705503086870544) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 7516815412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553297944788) (lf 6789140484234552836104) (lf 138553297944788) (lf 138553297944788)) (node (lf 3260709) (lf 8707800052675719594040) (lf 3260709) (lf 3260709))) (node (node (lf 1351717) (lf 9298275985030361579536) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 1004379691844468744) (lf 1614019) (lf 1614019)) (node (lf 2040037) (lf 7748461250260765179916) (lf 2040037) (lf 2040037)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 6715398561535624495238) (lf 92366493253656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489704943750) (lf 1098983321566609416) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 8117477196528920117260) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 878294296783290396) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 6420223628153316507676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027440272) (lf 1099000915631702052) (lf 14027440272) (lf 14027440272)) (node (lf 16712130803) (lf 7748398213060121411620) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980732527781374738436) (lf 102265521045562) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123407757334) (lf 7896161319033439420456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839167513) (lf 1004418178778546244) (lf 5839167513) (lf 5839167513)) (node (lf 9445859000902036996286) (lf 7231970447087142141994) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6936696433977169445004) (lf 756683907336044560) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860061) (lf 9150548933142830039098) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 8707800026287440527368) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 7748542345840383574084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 734172510832263184) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 113254932578328) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291233316286277107722) (lf 1004423672578670604) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 9002749779680795328532) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723143) (lf 878301994170105896) (lf 5301723143) (lf 5301723143)) (node (lf 925761) (lf 954848888547278876) (lf 925761) (lf 925761)) (node (lf 1744981) (lf 1004400584847409194) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284664) (lf 7453313358275015016484) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159239) (lf 119859854393420) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 819750797209681966) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439179) (lf 1062972121162809418) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 7231952437086679138354) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 79172353818640) (lf 1564827) (lf 1564827)) (node (lf 138551351550138) (lf 1135020364117164108) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315693637) (lf 7305649320498383061004) (lf 7315693637) (lf 7315693637)) (node (lf 3162439) (lf 9003074072938827055186) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 954870333050617872) (lf 9597689991) (lf 9597689991)) (node (lf 837765199679471754) (lf 102262098051096) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132727140421) (lf 1004411578487455764) (lf 51132727140421) (lf 51132727140421)) (node (lf 16443662547) (lf 8707664924895688933396) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059469) (lf 963865988708352046) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089973376418857106) (lf 7822203205952626606120) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995510293) (lf 1004413779524010034) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672658419772) (lf 8117450188125295378468) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107389979) (lf 1135024766928781398) (lf 6107389979) (lf 6107389979)) (node (lf 106115288719529) (lf 9298276001523035996206) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725718605853) (lf 6051162634893771505672) (lf 68725718605853) (lf 68725718605853)) (node (lf 3375389) (lf 9002956961756329164850) (lf 3375389) (lf 3375389))) (node (node (lf 270353) (lf 963849490866470928) (lf 270353) (lf 270353)) (node (lf 106115557171361) (lf 8043744303011894837332) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986798663) (lf 7748398199865981878284) (lf 7986798663) (lf 7986798663)) (lf 3342675))) (node (node (node (lf 92918464454791) (lf 105564055535640) (lf 92918464454791) (lf 92918464454791)) (node (lf 499725) (lf 963883575726948376) (lf 499725) (lf 499725)) (node (lf 8781650092566125297862) (lf 860290893927120932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 112434676543674628493180980) (lf 9002956945263654748180) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 82814444134824463330082835) (lf 10939662388) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864357) (lf 7600923341861002149928) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 1004423675531460664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007727) (lf 6936741474914936373286) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 864770297587499024) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 963886874261880884) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553297895580) (lf 9002749773083725561864) (lf 138553297895580) (lf 138553297895580)) (node (lf 3309863) (lf 7748515319844572790844) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414891845003001860) (lf 837755296490422296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1004392885984198664) (lf 1613893) (lf 1613893)) (node (lf 136354878750888) (lf 7305757406889440149516) (lf 136354878750888) (lf 136354878750888)) (lf 3309923)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 837765192095219736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630345) (lf 1004392886252634124) (lf 1630345) (lf 1630345)) (node (lf 7584194637) (lf 8707809035685718540300) (lf 7584194637) (lf 7584194637))) (node (node (lf 5167620109) (lf 819744752848519196) (lf 5167620109) (lf 5167620109)) (node (lf 385065) (lf 756690506821730332) (lf 385065) (lf 385065)) (node (lf 102158438002440724053245970) (lf 860288695038050342) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 6789203550022498926628) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371656237060) (lf 107215269232704) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135802102669479) (lf 963862686750916648) (lf 135802102669479) (lf 135802102669479)) (node (lf 991317) (lf 1004413780866187334) (lf 991317) (lf 991317)) (node (lf 1056893) (lf 8707709972986590625834) (lf 1056893) (lf 1056893))) (node (node (lf 270359) (lf 9150341744470226436112) (lf 270359) (lf 270359)) (node (lf 4362575901) (lf 927847083871420480) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 6789068428839538032652) (lf 1876131) (lf 1876131)) (node (lf 3506491) (lf 8707800059272789360708) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 783715955024183312) (lf 11074084997) (lf 11074084997)) (node (lf 11342766217) (lf 136347495333912) (lf 11342766217) (lf 11342766217)) (node (lf 1053962173196812426) (lf 1004392886789505044) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040714415) (lf 6567806583544469602324) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 92369916395560) (lf 11745239183) (lf 11745239183)) (node (lf 11216124835161132302352) (lf 1134992876326453276) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 5704933397) (lf 1004410480452206634) (lf 5704933397) (lf 5704933397)) (node (lf 8255135803) (lf 9002839860469435924516) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910025) (lf 963883583041880142) (lf 1677910025) (lf 1677910025)) (node (lf 66524279136281) (lf 864786791067549742) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 1062972121565462608) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 9002839868166017318962) (lf 3178761) (lf 3178761))) (node (node (lf 1826967) (lf 819734304535265296) (lf 1826967) (lf 1826967)) (node (lf 1564735) (lf 117655261069388) (lf 1564735) (lf 1564735)) (node (lf 1941733) (lf 8117306059743079727116) (lf 1941733) (lf 1941733)) (lf 3342663))) (node (node (node (lf 11208351879) (lf 107212048302096) (lf 11208351879) (lf 11208351879)) (node (lf 352293) (lf 954868679756480536) (lf 352293) (lf 352293)) (node (lf 51132727140365) (lf 990896931314827284) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846315731) (lf 7231970434992514236436) (lf 16846315731) (lf 16846315731))) (node (node (lf 720655664502898824) (lf 1116988376039227438) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638579221) (lf 819747494782468136) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206611) (lf 1062972119552196658) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067180221) (lf 7748524313849688014884) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698127515) (lf 136350381572208) (lf 14698127515) (lf 14698127515)) (node (lf 105565532897448) (lf 102262098051124) (lf 105565532897448) (lf 105565532897448)) (node (lf 6241755165) (lf 6272559592575707807752) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 9002857885863061717048) (lf 3522845) (lf 3522845))) (node (node (lf 12953329809) (lf 9150512881256066826256) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595545760) (lf 981902374027870294) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892551) (lf 6789203536828359393292) (lf 1892551) (lf 1892551)) (lf 3391835))) (node (node (node (lf 11342520453) (lf 113262784528408) (lf 11342520453) (lf 11342520453)) (node (lf 7315365925) (lf 116555749425176) (lf 7315365925) (lf 7315365925)) (node (lf 8781650092016033906830) (lf 891817740586237988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028053) (lf 6272640672762163413028) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161191059) (lf 138551552344116) (lf 14161191059) (lf 14161191059)) (node (lf 64325524299797) (lf 9150449844055423057960) (lf 64325524299797) (lf 64325524299797)) (node (lf 7986667603) (lf 1099000916973879352) (lf 7986667603) (lf 7986667603)) (node (lf 2105583) (lf 8707664934791293583398) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736230924) (lf 981863889643962384) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 136347495825460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761937) (lf 6936741458422261956616) (lf 761937) (lf 761937)) (node (lf 3309873) (lf 8707755018878469062716) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 963856087935844376) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 1004400582565707784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960523) (lf 7305793435686459179020) (lf 7449960523) (lf 7449960523)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p26074 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8660f48218843f07a410f425d83d60972168c1ed05a10b560f682d4896b0fd425a44af87ea12ba10bc1e9042d144e2bd85128a2315ec288450f8af6143a191c3cd06450c9e1e683269fa70f2c7e942d983da0b62169c1ed05a50b5e0f682d6882f0fc420b443d87e610f221fc3f3087d12ce1fa84b28a1715ec285450d8af614321eec3c907b90f7e1e483de87b70f241ed45438af2150a29fc5790a7d14f62bc853c8a8315e42a04f5f87e63d7a82dc3f120f13f562e58fd4a09b0fd482d4b8b83d641322d8c5b1171540c62e781faa00b07748184fe58af63f927f4c1ed20093f7e1e68fe88eab07a47ef44ef809213ba2f1c80f0ea90a6610b821d0bc60a62841c5e1043904a607f8128a1030a5406280bf01051d8e3b181a68f1b203c3c648058cea0ffc3d98804a0ff03b4831507d83ba0f8283dc5c908050a4e38b8293038941e603285e7082d41de06280c3004d0ffe1f383fea0eb00542ce8774a0e7169400d821a93ab12344ea507185620acc4e8506f897a134c2678e6a89630fd4258506d839a0e2c0a88178a0d7073c3f981790ebf1eac3af4a458d8e0df2406c80f10190d3e1a78a45141e0ce45064a4586a20cfc576434f86a60cf41a78a44a0d317842fb506780b600f40415035889a119c70d45d18ba240d27d1c0e90f5939be73784bf1f45418e1f38037023640dc1ff44b18cc612c21a6c34d20c541961fa83ef09ed12c608484b09717169400d821c86ff0f2c1bf4af180b6020a1a6cb8b069a0cdc5784b8b95fe0cec5c55063949e286419a8a64a0c3005400d8082a0bf0b64013825102ca0e0282ec05b0439416e2bc857b095917962f285e30e2d0b260f282c8a0b30f4c4e98bad055a2d0a82bc6c706fd415639683dea0a70fd425847458fca1d12828c1e90bc208621c0c3cb0701413e1e586c70701413630a809704b9412e38d866d0db10a6e1e7829aa0930f240ee83da83fb079c2e781fc9bb7376c6e682651bf9376e13c82611bb53f1e13b8fc6a08f0a5c822c63d0c7216ca292c4fd0a490fee1f383fa9c2f052c0a28d9e9c0f385c8228e07089a388a822ce17208a112c704504588a2385e70c8e1708c638026becd7d028a39025e5cfcd179641145ac835116b9411619b833f16cd2f2e7e68a3f14660ce451a4bc5978a152c5e550438e3a1b62820c3cb0caa19641c1503f88a6113c7d2503983ce40e281ec6890cae13ca81dc5b708011ece3f287b28ea31f943a85039808607f281bc7b50ea71e8c3a9503580961dd26cbc5e71b2d40ce05f80e4a0630ecc817c72d07c140b639083d4a057077c1f0502987ce11642db83fca04f17142df8ed8a04b1b043958716a0470fc42be857b082d3f6e35786b50e2d1e0632584d301da19dc7ed82ca81d320443c040e381d206b407141fb83ce011c0fd5021821212d218ac3c50629407e3a087aea03b145428d8a68a03717143ba5019805e0ff280bc5c51fab010c3ba4faf812210ea7cac57b026a009c0ac81c493ab124424489d482ef160c0bb8e138fd21b0e40c87588d831b0c36085b2815f077c05f80e6815702ac00780ae843707a410d4e03812210f26cbc1e91fa90f8e1e4872f06b20f8a6cacd951f3e380c7ca4d959b2a113c2268e1c9b2b3ebc2338e129b27364c6cb844d1b2940561e483e2a027054c29a4e0388aa1134701447b8afa031c23d5011812210fa364c6c9095214fa807c5bf0c12189a806c5830f4e1fbe3f887eea017010407c8026a0131afc0ab8370a00f19fc37750058cc6042416a5003817e077c06f500185da136c076811c9fff176402a840e9ffb01bc7fdc76d0e83204c3a04ff9808204827fbc0fd0082063c0904ff5819202a27f9c7330f593fc637481369fdf062c0c780f901aa02927f6c0a50302061c0e24feb80b2015c006818b06ee07120c5c18b01b202927f4c6a102760c9a3e0c7c110221eb27f3c5b9006e136c20044c9899203bc08e4fe58d4204ec287476f8ede1d3e3fc874e8d5b1ab435887169fc706b40d5829b0e1a0ca2095c5c503f1049609580110249355e6ab827504e6356a6abcd5704f635d27f0c08f014903ee1f980fa9fbf178411e831d00c208727eec0f9024103ee30a8097087903e607d80f903893f6e3c08811100111ee31f847a9fb30f3c14c4f6d83da3db23eac13503891de62be847a8e7b1cf43bc47bd8fca1ef23dbc8110f811cce39987b68eeb079c0fd44ef87de13ba39bc7370fa918b62e8813889df17342778402852b0f3c14a462990221dd209cc1e703f904d609a8139004d04de31685990c5104ce09b8133004d0f861e483e09faf1b140af853e9fab019410e4fd3875a07741f04fd18f2e209440a4fcf81fa0b52347c07700f6009a344c68f0b361a227e6cfcd1f9e0d2c1998a449f9f3f345c5833114c93f361a2832f0686293a7e5c27504e6097c6ed4fc99dea09ec6e14fc784f6098c78f4fc58a42147c28a8a889edb03f432c82d49ec329c428d8bc09ebf056c0af843e9e7f3cfc7b684671ec13cfe22a844f1ecd3cd60f4801b0b4a087a757ceaf1e6a3d7c76782dd1e893abe79f82f305b60bbc75747038e061bec0ae837e9ebf0b8417b8ea09e6b3cd479fcf3f05ce0bf474f4f3f9d7e0b8c79f4f359d623cd41758f5e9f87017c03081c49f8301142014fbf808204a27dec3e709a20fea7ddc1d907a9) (q (ReplayFast.packedGroup 6 0x1c640eb848f0c422f242ae85830fd2200c36890190dba1aec3388be517ba15a409b8f8ca1a32e6435e8bc903ae123c84b49dba1a2435c4c689db0aca186c38e81cf091a436480c87ed0dee437e3fd8644a1bb05e40d1814ca1b7043c0e48178a1b3073c24690aea1af0ae486850d58d761b6a869cb7f02f1434647d89eb15962f242b2809d0396123c85787e90d8605fc0878a90a19f198429f50cd852a094409950cb859a41da864c7c70fd9402616190088f2704c43c950c781fa0b42862c13b0a21208e80386d88f270f0c34a82c3062a1e4c41150198e3e4062861d077053514f61fa83f30a794306063829a88f711ec5c58b70a17b1f9c2c150a780320482844c671022a39ea83dc7610f9540b60b181c496fb0d5c80a86fd0dfe2df25c1c75f02f52dfe3ae879e9043054435e882102f51d662b0875896fb083414d81bb06512dc6063902c96cf011483d4b61807a2d767f68082966706d407348fb91f6429c5bf4ae981fa049a556c7df0fd128fe3ae87a6937342ac1ff48fb96fe23ec5b348fd8102037a47dd08916e22d844dc902f170615740ef83e10dfe0f6c1e48b7f0e4e23f447d85830fd61fa43c6880305660a9485e8ae916662ab41ab80bf05362d7451f823b041e1a5406f8b7d01423e560518f94a10f0544843415b82b2056c01350bf82c2071285ecb6103be0f8437f902f17060f6c15982a5075618745748b330db602fc37a8a3f0535421e1cb9086a05f077c81749b993720ae45bf50bb847240c285cc42b216f18d4238465d8cba1c5a85ac60b216716fc31350b1808e04e251fc32d03fe08345ae8a3f025e0c5a857c5610e3e160a845c151210f1af41b950478c1609623d2c8030f492d865bf8b61214e411c1d98b67856e2d9a823cb8316fe422c5b84b6196fe429c5bf8aad039e421c1c28727056e2d9c1d78b6102a22dc42af809f208d42b614a829b0c720972855c7730f6942a635f842b0a69429e2468b70a10f2e0c55683bd210e2dfa846c6cf0a85421e84382b9137242341528b33010202ba843c3850ac2187438f81cf0902421c2c150a58a8615042518576a147010405350a1817a039a847c61b0e3a15940a986bb08561b6c8478534a13f1b0c3b148218db61d7e3af8820a13b02040714dd58502375284dc05b0435426623e841f01cd425e38f855d0c42406680c8582a12b178410d509382be1502848c6bb0a69423e3d1881ea11b2dfc1598ae8a1171c9c1c2861b0aba421c2c1908983aa28fa843c7e90fda200c3fd86db0dee1912842c0bf1fb1420e01f87748d071a0c375507182a205ea82fc0910159411e0bd903f9c26160a81dc7310f5940b631f8fd8a0371cdc3d850198db6401e40187e8a003011c80d4fef8e761f9a7f6c05700b2071239cc7390ec93fae2df85f69fc7069c3fa4fbd802e020a402c5b910093eee7f080a501860a52737c03f20351e863d087f2905f1e5c1b8482d8212198c16b482b83da417a149c3cf052520a60208fec904f005c7f5482580823fba14cc1e9053120660f49082902f0f3c823478183ca1e020bbc1cf02ed204e8378e6e90230abc838434f88aa40fa1a6c34f0699203e1e0902c90130f9c81d47fd87ce40623f8c1af1fc5062e01d818a8fcb00dc80044358e56401a204c3e90811103e1f4840e862f0f1418b420983c60822103c1e3040d082e0f1820a87d70fac21a4319878a0c62189c3c506250c461e2831086df0f0c1b741f783c207da165c1e505951f8e1e08fba87ab0f041ea43fd87ce0ff23d5c0371f790fe61f383f888030f9c200449f87da127a205c3e9081510361f4840c89370fb424d449d87da12723b0c7ab0ec11ea63d587a88f431eac3d047938f561e4a0d3c7f1034d1d763f8875c8f931fc43e447a38fe21f8a005c7a300151dce3d187728e8f1e8c3a347398fca1ce23fdc7fd0ff51f1e3fe87c68efb1ff43be4787901e1e1a07bc81901ed200e40c88168fbf20643ef479990321e623c2c8190f091dee40c877a8ecf20943b3473b904a1cea3eec8250fb91f0e41287c28f2f20943cb4789904a1e223fcc7f910051f6e3fc87da8f9f20243e747d990261f623e6c8130f99165640885948e63204439847d390221f4a37cc82b0df1208e41786f88fef209c37c47f5905a1be23b4c8290df11d9e41186f88b2b1fd42ca47658fee16520d3c767034d1d863b481a68e931d940d3473b8ec2069a07bc74901ed002e39d800a8e731ce400547358e6a002a398c73100151d660e785830fd220643ac815102f2205c35e86d90fce20943cb82ed06e1012602484eb08050db61e1836c86e30f0c1b8437387860dca219c3eb086510de1f5843689430fb4250507b87de41ea522c3cb148941561e49054a0bb07a482e4fc187de3f0282bc3cb20ad409e2e19026a0f3077c8194faf87e63eba810c663204140461f990109fcf0f9c7f3500987864022095c1e70255380e1f98e029fff0fa47ff46c98af21b227ebc56b1fad0a5e1e78296853b0f3c14e41f983ce07e223fc57d08fd095e0f5825684b707ac12d425983d6096229dc5790a75100e1f7840288830fcc220443b87e610ea21cc3f308713f3e0f68fce88f315f423c44778afa11da23ec57d08f90c961e6832486530f34194432b879a0caa256c3f509590e0e1e5838286fb0f2c1be437b87960dea10ec1e90439) (ReplayFast.packedGroup 6 0x179c63f8bf5187a00bc0a18c9f0e861d3c60382a705be30046374c0781da03bc6378109191101ae63983cd079e178410f8017009e00348288221047e08e42f38cb900d616e46038c7f17ea30f4017814309b6327c80f83fe980f301c0a5814717e1301e2dc803905ee07dc3b887b30e8a01c45f884db07fd01ae63d8c0718a216ec17b802d028607dc3b8874500d6032406780a9185532e663983cd079e178410f9051044208fc11c8cb918f616ec603802d05ee07dc3b88745002e013c0068cef02963fd40354cef8b76301c01682f703ee1dc43a2804f1856033c0a5806a99730f341e785e1043e006400b804f001a4144110823f047232e42dc8cef005e0ffc67987b501921dcc0548cf905ee07da67cc0cf183933be2dc8cef17e933ce01783ff203e01ba677c2f7137300e44dc4cb9896e049a639c3cd079e414411e823918e6097c65c841587960f341e78259082a095a675c5a10c45339e0c98122996718247014ca589b641fa64fc05300e1326e3118c5f8b4e1a1a625c4b707fd26e64dc81f6982f014c0a1807098030f2c1e683cf05a60b442d18019043d2f063b887b307f906f62e181bc8c072f048818a6a842f180c1f541bd842e07cc0de83cd079e41442fa8bc189f614647b047118a522aea0dec21703e6179c0de83cd0e220f3c288905114d617d42918bc0842f07cc10b84211801304639b87ba98030f341e79051079a0f2411e85f5179633ba4f3c9e70a36260a272c4fd1511138e05c81a6882705140384217879a0f3c2098403001a085c2f6821e882712041e683cf0792104c2728c111936138c82884230472178411e85f5043e005c21e86091796300467e8c4b18e633e40a283010c8628f2271c70b036e138c274853e9823139460b857f1821179e1e683cf0bce019410f4c1789ca120420981bd038206bc1e68711079e13a426e850f20b64144211823d0bea039c87b8c170d5233cc6008ceb19ce312c27e814508d629da60bc1af090207040738d4b1a7234ac60b80d309fa11ac4ee4c119a66317c2408413038206bc211841918223494073814508d6034c4bc44e58902104c0de870b036e1c4402484e50a7e143c82d8c9b0afe350c6928d3309fa11ac2468bd099370f341e78439087610562d08017043d104e38a81c1079a0f3c23e8413082a087a633c609202131060a5807097f3170c0244b598b9a13a47e0410987960f34084866305b12cae5d6833f17112b7e1e583cf208d0cd62e5903883e70cd40f983cd079217d41b04a358cae28362e0868a8f0706447df476f811e095a2e8c03502361dbc0fb433b8ca203d424f4335993e07cc1e683c90bea2f2a153c4d1023507ce0f98c9b218e0a9a0f9c1f318ce0f341e49143054f0f3419a83c916b22b7c1e782a683e70cd41e683cf079228345958c9b0ba232940f98335079a0f24659900118820cec01b84db146a2d6432582c90f0603a43a88801023619d41a8913e96570f2c1e682d305a2166c0088774946b431c1768c9a83e707cc65985bb0b7228d20f9cb2b18ce16f40f98ca509de3102595c335079a0f3c1e48a0da2822d6456f82a7854e2caa0f9d08317f20cd41e68145141a07cc51950838b6a420c63385bd0846329251acc670ba2329219ac3cd07920d7c19a433b87960f3407580ed05a2326a19ad1450792327c8a38335067628d28a3ca0b066e2b828a2d0c719364514633914119660bb48008c40a28b431c64d83cd0792450e16e913ea283431c64d83cd079240c462082df227f0d7c64f403f807e173c3ba50c787960f3416982d1218e166c32c801118821dd4659830118cd203e1ce880e87870f0c35e87668cc307ac0f482968cbb198432e513d8d260b0c1998312a2771af436d51398c16188a85bc0b9216d44de3f787a30b06067429a48238a961aec38f81cf215e0ea44115135805a08cc2dd82f71ff701c47fd81f6a26701440178071203e0fea898c72b0cfe1ada897c0bb017a009a896c1510d7a0dc2895c71f0a96160a894c69502620c5a893c1df222f0d7488b5125853642b437f8fd2a1170eac126908aa24715840bd51218f1a1e6a88fcecd0462363a3ccc7990fed44562f09114a23b19143fd86f8a23716f41ff5119a00e1b7288bc72f20291d260a883970e9120861cb88208e931d248455115843a0034056500b811e07ac8055113811e02b2888cd8b028a3972887c27b04ea36c2886cdf104e63af2885c4df0a85442630e9018a20f187436e45138276144a503c54b140d441635d90189f33381c1a78f9908ce3eca881c5231ec1041e083810303892b262ae855f0a922b22880c27b1de543fe87f855d0ac227ea87fca730abe281a87ec09f159543ee0068017015943e60e9839d0e420d0c1ea50f7891e120c4ef50f5879605740e250f38e4e187435d854b0db543c687889eb09162f4a878c4910912277a877c63f018e11f2876c13d038943ae04790e6a1d3020407350e78c16096a872c25b0126023c07250e382ae1e5c1b950e19792120c5e950cf82ba415a5bfc6590d151d265bf817a829b00ec05240cd8946143a065c1510786072c06681750196033c3a485e3029903363ad87570bc61cec066814c82c7433c0b182d093b70ae44ed50c18c7e430286bc29503760caa867cfe9219e0b4a868c61304b9276e4ed88fb175a2f2486883ad1fa6))) (q (ReplayFast.packedGroup 6 0xa3c10d801704b5448e1478258904b00744124633806618ca882c54b2209441e38e9106a113073c89145638ac642223acc3910eb11e061768780a2ef0a8c8bb517b899e45ca7aac5b71ea9455e2a6915689c70f1c27150b9817242e2854c157215145e62de9178988f12dc623512d872e44b2857c1cf215d1f8e39487e29faf15e47eb517980720ff278ec27104be3c7245cc2a1053e22e28bbc29f1075417e022905ea2eb13441ff51738b720ffa413c537087d015e047805700b6209c8b8d0ad04ad431635090c4a2df176c2ee8716a2cf15a48b3516d8d260c528b5c5c5049145a6047808b1fb143262c190c908e5459e2518e74a1b31c9c30d911921b13d5622683f89ceb057c29f4e539ca60ba41808f549ca739d41758e52a2cb091473751638cba0b5a443c57d01820712442c885110e16ca183c2c3060d458630a80970ad610fa31bc6370b65457e32c8684a2bb023c12e515b8dfe1c1c375502d8af240b28acc1dd07bd311e25f84d309a234746238d16a2af054c8aac1cf02f5332e69d8cb919952f5e32582c8977b0c041768c70958b15ec2bc855f0a9a2ef255cc57b0af22ae42a48ac497a313f45e844b989fa12e45eb42d980720b628a9c7d3093d454627e833aa29f195c25a47398cb21ce28a6c6590d0d30861358c20a2970dd412b4b0f8afa2c3c2448b18a29340dc08e514786ea0c9a8a2d14518e20bec668514585d20b9463c4ceb96ce33aa60bc3751fb118b60158c168097012c316456f8af615f42b7452d8af615f4296514385f6328a8a0c18f214507ce07784bf03e515c60c88570a27f15ec2be8caf20b6348a88ec57b0afa33a482d8ca0a1ef0824314873ea18f023c12d4b95972a0b741778cd0972b338c1718ccc898313042258b949ff701447fd50838af641fe28c8523147541ee16a8382a0b3137c6234cc9850209a4664502181fa0482692c6e90ae91b462358d248ae705ac3688572991b064c2bc84ed19194006305825c895f1384257456f98d2416c640436b8cb213b41b544ef8af213a42b784ee9feb146c2474fe38dce1a327dfd07b08e114b6653905b1a2114ae296852b1fc5349e2bd857d196a416c6964c558af615e462a4cb19962416c6934f61988e12ec6a24f3584c631126b6c0fd05ad35862948bbd1a97146c5364d438dca44e269cc5790afa3eba61ec5790dc615d2277cb59036206e42bc84ef187915be373856e9a671c040d88d2b87c20d7a692c0550bb2103239ac7370e6933f61f0836499f305ac63f4ceb8e121c042bc856f0ae206543764b6d8b2e33aa554caa90a9a2db2625c579189533be2e48048999f1c2c3da4cbd8af215ba65cc5790afa325604b86150881323637385729913196416b4c838af231fe368857498f7120c2448a6e94cf299c2468a7894eb15f453a848914fd31de2e79038951f15ec2bc8c22940328042a68561151d2f0e80a8fcc976715ec2bc8bbd0a962f0a4eec57b14f9275e81b8116891f15ec2be848f13ae120c4ee448f8af615f4245848f176531ce35f8799201131be047860b026e0ebc12e4c6b83b21ca435d854b073a203c3d2c7a50db1319e25b84bb095e30d262ac0ff096931462bd857901d603bc0768c35184a198c25a4c4b8dc615ba257c57b0af212ba623c657209930f60cb8570895f03fc2574c2b986a3094611c3f5204130762e590b08c1315e42be84398c1210e2503c71f0db9193e32786bd059528065038a00980f148c4f34c0180aa08225fec5e113792fd61348d8097e32fc417582ed1ab92fc66b083011ad92f06305837504b92e562948bba938b182c3134085810a069a4e1c15f0a8526d604385fb136926f618d821c936b11541f5473986360b52385c753023518ce23383fc8a271a842894415803a02b21e5c039223508160f18203040a1ce21dfc03b01590dae37185c70d190da63148208861b007405342d987fe406c24f42a78dd218aa0f9c147023506f615182b5168106de32b9052824703bc08d4109978207da035c1f3079a0f3c0de9051047208fc639806b02120a9c0918039005e2fd2091c3cd079e178410f8019001a414411f823905b232547b68c6f136a31dc1e9830d079a0f3c8288239047e178410f800d003226d463b8f6d18de0f2c1e48123172a0da420a8c6a82470f341e790510b8208e42f0821f003200341b581b709da048a0dbc3cd079e3cd40f4870b036e3234231844b1922320c63386090a7e195c2d9436b83223234231844b1922403c641430d87a62fd41e581c1077e06bc1e683cf0792037c67c8c1d137626a44e189cb061a17d41b5846708b641644e887230c6644724dac3cd1eda31bc5fa83cb038206bc090818f0326037c67c8c1d191a11944da89c5058626f216cc3cd079e178410f8019001a0b6417782dd1802333c090818f04e6308a16cc5bd079a0f3c828822105b207da2f3c18f01590b663b887b3079a0f3c2f0821f003200346258126854f0f341e7905104720a9a084c06b18e60f341e7905104720424153cc7b04be105465e4109879a0f3c828823f0bc2087c00c804f0442179c15385bd007204245f88c5505b207dc3b887450ea3052c64f42d985ba30046234109807216f417a81f70ee21d443a284d1028e046c07680ef021201c45fe410987960f3408482d90cb2352a153c3cd079e414411f82210472) (q (ReplayFast.packedGroup 6 0xf5c4128083084a41e2041d115048e2b5c10d902b07ae170c2e085990b6a1c5438989ab050e107c21285ef240e47bc8d785d900aa2d84041800f04ba0dd41b183092366082c8c987770f66484a56bd1eb23e9020e1eb87150e262bc404191af1fd9209609a919b07ae35cc12385c30b8244542ce85990b2e1c54389870d0076107c21285ef237e035403c8fa30c8211e40488027104a041c28584f71f8a2f7415282b315ad3e8e1eb859d0b320d8c8d3830923963e8c10d915d235e432a7d1c2650b2e12c47148e9d137a3e8c1768e88a37f35cc09a8247239a26aa8cdcd73048e46fa7d1c2650b32086c8f3919b1c523a2474e84591fce03b47d18bd6a0f316642cb9079234346840725217973a0a845a2521585da38a2909d21304f636d43d58d98a4273b643d58e34a337466c76c521196aa0a8c4f649db93b627aa8e3c08d238d483e4f582b5175948369068ed897bb478c5ee4dc19db237042278ee8a41b09ec6da520b942e2ca48c28b252413075488252079b6e09ec770502b9d0e09ec6d54b19942e148458c49ab93560ae415282b3131d20468158811056e0ae44ca5205807646f28e6c03b15e24732901c0c3015147be775827b1b7544561208e6e9ae704d42e28d730be644528cdc2651d1d44562e185c10b3216d42cb85ef2406125420e8641204e466c1eb90031c0644542588fb322ba01041ba83af06c60c2486291b30c0618845f38523152544561eb85c30b8216d4386875504363b4c2888183011a46f488a804106120c6c8d9860304ca3a3c2268e92a33717bc901841d0b32165c24a8641204e120419683850ab20abc5d6852314c5409e2e180c90b3216d415b82b3204e099430e861f161a2bd41d7900322ba466c8f750278b8216d48138d751dea3b8426791b8a40716642cb92030c82030407381df15b32b6415b82a505662b4a901c0af06c948068f18a9123ff14845ee51fd973a120c5cf519b9d1e466c74851fb82ce0e0a8fcc49523451a0e2918b268ab31c1c37f8afd16121f8c39481d90f4e1fbc2c185450ab2157458c868316512ebe5d78ee91db2112c7794b4189062c2256ccb4115fa0a8456c51f3a03e01d28e0c0612381476630e861f16193b4e38387130dfe1c343aa82929ae704d42e28ed31ae617bc8ec4ed38be617046b985990bde0ac44d5863f162640ac245849723ce47ca742c681142e044c58c4d7385720acc15285f3131e18fc24b82b3054a0ae42cc85c30bde17cc4cf898f0c7e26642448d731dd6479c76985230a3e187c8998e84a3ef014436a51f59d36098c6e051f39ae63a1477691f304560ebc5938ae70cda2ca28f9ceeb23ca09ec8ae8dbaa357030c8d551f196320ac44f151ef9aea47b61328d6aa3d709ec1328daca3d32fc46bb51e79dd6479413d828f218e36ea8f2ceeb04ca3a525d4ca630a362ea28f1c5230a3e29fa8d7c1b5235e0a524edc9db17cd47860b3815f077526ae8f0899d053e26aa8f0c2a305622b628efc981054628b2866c9b705462cc2865d0cb03764332865c7150e261c340e290cb065547765b282b5136d476e5a989d18a4628b20dec1bd13a20a844d551d993d6475e291898096830abc14f8b40a05740ac408899ca3ab1af43c951d392e2474629188faa39f176487bd0f700dd473638a87130076020c02b9080a3970f5c2cc85b50b2e02fc83c91a7236626f425891c986ea45728d9ce351dea3ab417691b2a38f060c05251c5889a1ff2186c0410619468e2cc85972345470e3bb87bd1ffd470618e821ca37f17bc1b251bd811a060c05651bb9d7a1aa477a51b980a633ca8dbc7ad0e66103a8dac0d319e546ce76c8ef51c6a3ab401b84db0c9603b416491b19f460ffa8d7c377012a42b27d9cfb31dad46b60c98124a357023c14a51a983ba02aa8d3c7150e26063c7ee4ed79dae46960dd80dea34702bc07391a1818219028cfc1df2029466e02986d49f6716642cb8fb30c8203048c0c49501cd3ece2cc84b122ba023c1d680ac861b063c18681209dcf154c566c42b1f6504d609a85c115993b5e2cc85970e2a462c06f8887017e19025d7cbaf1dae11447684baf889a118c7734acd8b8a1c1c37f86ed230617cc56646d5805e1b52566c6ff159a0f8483e81df01552b3637f8acd23022ca41578baea3031bfc5668621173a0abc8c2502b856a0ac457e4acd856e0ae430e82b3134240ac58046d580de407c3fe41358b8217cc09a44b1817e0a5209ac7070dfe1bb48cd859d0b3209842e291831dea3a6c047915d04b618fc1488acd04c23a6c8c1808f0e2a1c1c38986ff056e0ae4159918120fa057457a80fb132a2c0457b837f1dd2028c0ed86d5085607147798afb026a150c2b484b0a33b437c3f6519b8b8a3b328cccbad05422d4a6fcc2b7054a2d0a57fcb27056e2bfa6facdf9089a37d28cbc0bf03b6039a8cad1951da211546da519588ce11346dc519388b211846da5191889e37f28c7c08f0151463624a8640a31706a40da80de9f6b3ea47da844f1c4d462601d80a8a30f076c0cb518596121884594447588ea380a5c0c0e905952b3656683a707420eac555907d16c92b365c083a507322b3483e8baea307460c13c82771b81460e6d9827b1d99086e2cc85970435460615b82b923020f840ef89a10756261a8c0cb0107562a6a8bfc1db01bd45f60768bd68437) (ReplayFast.packedGroup 6 0x97c02c8159044608c410a81f50aaa3e8a0fac5990b2e431c84d8ef882b31bfc02c899303be0f8402b825f04ea16642cb82931612056432090c7018207d401d80db1e560afc05680911e5211e4221841b1e450afe80281951652157479841f583be47e20acc6ff03be0f848cf83d104be09d406485990b2e1c1c143863f057e380c5898ae70efe07d43a28555153e2fc40208ebf02b23e8c3274159953e2c248ae8377075e05642bb910b0ae9193e6c08e47021e01d22aac6ff03be0f8405081831eb50a4e02c805704be09d413889930b32165c15282930c82431c56a848d092a3caa149c6ff03be0f842cb829300763e8c8de80a11eb50a4e37f81df07c2467c06485990b6a165c8d18481052612c48d78fb322ba023c1ba8f5b005201041d7855510561db46b3864f1b091db62cc85b500a201bc3a0876d03ee170475f482b9c7a3bfc327c2e901da07dc54c8aeb0ed6073c84b80e90c9d155654e8b0d15c626843338ebe85271bfc1f0859703fe086c1498215237a003402089bd1c8e3c341748145141505662a08b250aaa2b32031c1451ccd016656c805700b2018c0ac82af03e22d9210acd81043635ea0acc05715b20164031863f04e2026457e8b13153e07643948b090abe120c2c185590fd21b0c0be82f515cd018e31f82750c5e0adc159806315361c9c0e78af50abe3aca031c2b71ae501664c98ad9017e18fc02b825f04ea09c42ce85990b2e1c54383871303b6028405181591c06016410a8eb7030606540e2854115de018c415822f04463c02415cb131612120c9054063856e0acc57b8a0f16022bec244920880b3028c0ed80bf050e03242ce859b0b321c1c3898f1f0436457478190f502ba088c1bf81011056013c03180591efe363c2ec802d21ed2fc605691bd011e0a4c25841ef83de2fc46b482e91b0d3e8e37f81df07c2467c01d80ad237a023c14990809ee747842a04f5b83be1bfc8cf80bf0526449275bc0bf0b3a165c38a871303b602840518183076207140ac8aef21593ace8ce858282fb05f40ce817e9bcb19b438e875b0eba203440f904b0dea1aaa417c61b0e3a1af4246855d203244ec73c819d102a0ba44174215817e16740ed80a101460d7c0acc7150e2604cc87a81c5215a056410a80269327015c4c98de5044609d47e582730436371a2f1c1cb0ac242bc70987eb0fd2033c2f186c321b937962e08e85132209d47e582731d660dd471382eb1bc93ace2cd859904ea3f2c139825d1c4e007417582d71bc926464c88ae69d0b09c413a82731bf9264e4c9805685271c1c38986ff0e1a4704149499393263a140f889b69d0b0acc4c9ceb310220c3475b899315ce09d412f80ab0cce0e142cc83b3075a2ca48ae8af31c8e1af474282e906de2c9c3cb871b0daf205436b49939d6e199c7598811061a16644c8827504be0ae44c980aa934315848579007220d264e1c283b3075a26848ae89930e3a391c35e82e90dae3f441b74eb79d660c342cc8eb715ce09d412f8ebf9d7e0c041748f3323923d6a75fce7d1c8e0bac8ae83751cad3ade75b80aa9c2715848578e1302fd3ade4c88eb3102216641d6818f22ba09d412f8e4706023cca4dbc2b1136d264615c89909d67204437f907d0155261e15982b9130d1d6638f87589d03451c10f4e6f95222e0628d8be0936326c415c899c968340cc8d04aed95da3dcc8ee4aed856e0ae41a989bb066626ca02bc5f300ad209615b82b913991a3e9078353856e0ae44e9434d84ca3a2a06ac1610d1d020e01d92030076463c14a40579682020c37f805701aa467c7378ad71d02086c81582290b8217bc7e486a9133d035656c863f0b8a2b5c10d842501a904d641282b715d90356740902b0452204456c80bf23de03945c087f11049015e5a08083026a16742cc86ff00763adc4088ad901b6035406c85c10b86171402b8353096246bc8ae90cb06990d4e2e28ad90c7e16648f38b8106a617bc1054b81856e0acc6b94057807616742cc87150e263af475c8ebf1d66099422c8e8b22ba023c02b836706ea009c8058e9f01d638ac3258fe705da2e043d64eb7807640548cf8fbd03152d0604181350b32165c37f870d16823adc80a81ab1f4645ac2e28ad7051e448c12d8375002e0c9c10f4fed96a60a8c4f549b19fda26c44b8833312e526c619f834b13613fb64e088fb0662260a7d1ceb70dfe467c2e28d571d0208d47d1814b142d3e8e11a82b9029625b24cfc99f05722c9a75bc5f31d6d3dce7b982b5065e26fa7b9cbad06662e226f9cdf304f63dca75bc81115b23b5c2e28ad704361fc4740834d8bde0d32740d10f1d792d0604186ff168240548cf91a8931326244b7810f134526764ce88fb16b60cfc51e499d933a0d2c1998a4c933b2e441988a9093370ae4159899a933326742448998968317cc5a041bd837a0adc15c82a513512d060418135070a16644088ad90c7e17042e185c50bde082c5a08481083a46ec8138e0306a63acc2ac8eb7055e11345ce4b418416204456c80bf0c7e03242cc80e716820d341a987f1056e0acc8f38d7389122bda5a0c5b51d7a3acc6b78eb904ca1164745821b1d0208ac8fb4aed95da283c1988ae095ff2d04589435395fe0abc1a98a6295ff285c1a88afc95df018410e4825942e2bf419b8aee84172bfc15782b31759020e09a8d732336)))) (q (q (ReplayFast.packedGroup 6 0x15c37f832d16f21604297920f21e227ac5c88a91025e23ec3648acb074a043c06585e317322f9c1d783e10352415c32c86ec8d930f4436b452f8b02475c392858116f204ec31f862f0e1a075c2918a4d14f20f14349848b016614648f18a871df21294202850f08e6432409681b30f961f1c2a287610df21b242978a8a8b032de409d863f0e0e1bfc317870d05721c9c2c0835321e2260c4ef89c123a607544f3852113ca129477c850f080a06cc0d583e11046160c2a286c913d244ac2a689ef200a2632411c3850fce1fa43cb87c3100611bc214854313d2402487989c9075e27ba2c0c2b9056e20ac39382b916f20cb409d863f0dfe18bc386852312e225cc4bc84890a3e14644bd897d094a3be42878405025a06cc0d583e1070a208c76981a1039e1604239896b0f8a401440189850cda441a769c5830a8a1b244bf912b0a9a2614802896a90471c1c37f862f0e1a1fac3f3878d0f8645b423782c1058610a433289750a86199c33e8fd312fe2614411896a96f3198c794868f0cc63ca44db8523140d26de15b82b91055198e43c866313020ac450b46638a46198a43cc6630a462de215fc879067e240a09dc6ff136e04ec15f919f00ae3c3486590448277015c09d89b71e1a4114010801507e60fd4040863f0e0e1bfc4b08891128a434c0ea848903be400c1f091bd015a0e1449d8543200a187c4ae910512d10afe09d89b721ae015c1b08f0d208a005404080bf0dfe077c80182bf07c246f476950d780ae26dc78690451e52434c79490caa1a724b415b8960a197434c15b852310f126de02b89b7208a432c4b082b910c5432e86590d38a462232865c2b92137148c41a49b7936e257c15c8860936f26dc291888a936f0ae429188328277015c09d8f0d208a26464c889610566230a45dc8bb12520abc46048bb85660adc45d413b80ae198c09d89b7208a26462918990936f204437f81eb03d20a540d68363202904ee386813b133e41144c8851b136d20f641e82b9118126de42c82b912a5267e0f581e903da435a4c8c88d056621a24c5c991056626da4c3c9871315198e4cf8afa82771c3409d86630a260fc482281e903da0caa331c6390c7a1c341fa8663208a07a4195499b933647c2849c1cd07360f52320c1e903ce09222d1c5a30b4e19027ebc4ab1fad41e60dd80e6a0e306ec072506b894a143a825c1a907c11f5638a871301be028c0c180a10fa940ce38386ff0ada19f437550278c0a1892806c60f218d1bb638386ff0dd9176e2ed85f6a00f44b41cb815121a51bb63768fe78c0a189a31dc357233d18de31d86369fcb3e148c88f789f97005401080ac9ceb12a473a4f5b841a3d6a7d9c3f507e2142a7d1c2c106fd3d6e09d832b1fca198e0f683f50cc616ca79fc6ff03be0f8405f8f290e2a1c4c15f91af001a00448764f2986ae2df410687f0857f12c40409003011e0afa791cef9094a107420f850f0356039a786c1eb03d212c2780c6e70d113bfe1ba82d09df312942854eed894a3f92089c11323c92cb659682a31365165e0ec839b0b2d3b5e3108db49d0b47842a14bcd8126096a550c5231799044e13a8e848223044c0888aa09d7f19ac3368a389d6f1aec0a986d90ebf1d7c0bc4eb38ce223ea742cf2b04be3baa729c1db0159156604f85589c7b096c04980de9b03097c6c04ad79f962b5a718d183218e3a6a6f6c96f054225da6e3c72903a6157480690f88ad715ac8494565813e043c2b24ad386ea09622b2c6210aca05f43af86dc9353043c6e349958e4a0e9c310866d0aba1b724c7cad3131e0abc14f89a8931f2b4c4c782a113292b4e15882b505462b4a6f4c13b0655371e1d48e129b6b1c943368d7a87871a4c1e14d87945a0a7c50b4d85875e04da504c2b3054a28226b4c1cf0abe35a2560c3a5158135ee2b090af075244626b9d1ab215935a681f876c96f30acc15c896c958319b44d0498b93162a7a4edcac113b62aaa560c10f02222de24edc11315811b5e83e9005070a276a1e1c6bd07861b5a639c3c518e5357e835858293470a9415c89a298033a741318dc293170ac44c5499f8566267a5f8cd5d04be357a580ce531dda38c41768ea895fb146c59041ef83de47a257dcb27056227aa4dbc9b713212bae5758db104be372a575c27304c63a2a56ac98b05462a92566c2631b6926b615282b913592a6e15282b913492a668e181589417401409b4a0794c60ad44c0499386a20cdc5c847998f320dba415c52312ed1dfe097916c8edb073c1c990708b2f157c2cb464f8e52165e80687e280af16fc02b4559821e05f220dc41b054a0adc510441b94c60a8451644018a362f6215fd12501590a4e01c840081f303e409e421b8082469a02bc59f00ad041608281c4842b3cfc6f88de9089a37b20fac62902b1071e01c81f680af17cc02b41598bb2300202cc2d506fd015e4c9805900ae077c0ac907880af01644c980570e0e09c413a8fcb04e63a1456c821b0c7e46bc6e380fb044638640e38afd16122c4c2158b250a8215140fa84810ab2076439485830fd2200c10a85ef1c4e1aa459342158a8a199c3738a07165107d62418e1c838f09cc13a8fcb15b218fc07d8e1904460a44383862f056e2bdc57a84850856387457d85410a8a1c9c32284250ffe037c3f781c70b0505662128ed680b3264c02b859704ea) (q (ReplayFast.packedGroup 6 0x1e0415081770516069c3c081770dda1bfc0ef83e10c76148c1d7838515962e445cc88fb039204bc126815105860db43cf86d709c62f4a0d3c781053e05dc37680cb00ae1c1c37f9027034e2b645738b29164e07e40ef83e10cda0dbc7e9859715e64614584867115ae09343438689032a3cc4297855316490dbe3c0829f02ee2c9c594866d074e1c6c54f85651611069e3c082a102ee069c145c5231759069e3c083c702ee1bb438386ff0c5e077c8cf83e10c760cb41c284751fa61f542918be717222e6447d81d50e3e1af409782c3049a1e4c1b78be10f361e7c8b3878d17ca0c440ab828b034d1f560bb852323fd11d637f86ed03be0f841c281770a462f9c47d86d71792438487e84748f973c7476382611d2901ee09c903900f6038a3c7c1b507051e060bb80cb0a462d4a3b0c1ab20e11bb63b086ed05460a944c046f98ac2422c37c879f04f61d743b6476181961bb44b782b914591d6e6f682a3056a288237cc3ab0de7422c7e8913a8ddb032c0bb85231fd919c602b86708daf030404091808d93120c84b45598132462a2aace2904ca38d20bbc2b7054a032c0bb8523168505de2ac80cb0aaa0a948179005075e148c47d8aa7167a043c0a88727168e12342af809f02ed15660658555054a0acc38386ff0c5e148c56d8df9233e23ec31d8b3903be0f841c2832d16ae1c742908b4d0d922a9c5a3848d013e1562364c71d1fa62cf435e8793169e459c5a890f31fa24022338cf3304be098c77a90391c4d165e30782588aab148c4d6453f80ae3f9a1a9c27504e636a209fce3704ea39f209dd00510cd03360218fe08197015c386813b019602fc1a980cd152204fc53182af142e02042aa853f01cd155631c863d0e1a12047f38a6f0aaa293419c8519150e28f40ec87250e0e0e642cb87e323c6280c3d3903322ce1fbc549912b151515567ad820a827f0d4c0668a91019604ec2d785ad0dfe467c09f808106c6147c53f8eed04171464543413f8dfe467c19681df07c228f439280bf0c7a18bc057900309020264537813f140615548028fd30faa3ca45498a57150e4754526413f8e4a073c2af85830fd21b0c401876d132a295c1d78a92819b0d4c06580bf027618e431e80570e1a04fc2918bad04160204338899311f61ca41cc87e30f4e1fbc3ae86c901ce038c0d581db01322b2c8ab852117ca2f7428d80cd17c11b260ea84810b062f2428d855f0a9215745f08acb17ca3f5c5f346719eb62e022f1c5e304f2098478a45e39e1e09947ae45db84ca3a322c0cfc71bb5086e887910c827f032c02b813f0102176a09fc0cb0a4623ec37f81df07c20e148cf832d06a602fc09d863900ae02bc8018481013240e410d8bc908ea2f9c80283af15962e648ae810f0abe05443b684b117e204fc0bb875b03fe1bcc3c683170a422f7428d8b911dda2f8223ac1d5212e26a435e8acb1fa62e621a9c0cb017e04ec31c863f00ae1c1c37f82b3056e1c9c1a98581143229ec53280810912077c057900311f60f8404c84752072086c7f38a710bc640141d78a051ad229622f1c61f070a2a542ae85e3140a3f4c0ca8a59105e3bca2f1ca95070a12240b589a1211e0eec3388a8d02ce2a0425485428b0316041a9813b019602fc15b870d0a42146c5d28f23175516061a982b3019618fc2c08481091202bc0408b148b031bfc065919f03be0f841a9813b0c7216041b180812006178c1d7915d047a12c233ec27504be391a2f1c63901961bfc8cf813b06a616041b18081015e400c23a809903be0f841c2832d11f6075439380bf0b5e16b42ac85e3025e19f47e987d51e7e07fc36487910fde160c28d91030aba2f8a364d12906220b0c5cb467d870a07543838acf0a4218748828ac3158e12a474245e3971e2e4c55790971fa61af45c2455983aa26a4550855f207e15622c0c6ff056618ec290851b16363bb459043538276032c05f852306a60adc386851f0a32297c7918a6086a7148c1a98727019604ec31c80570dfe18bc0ef919f06c60f841968081070a02bc801848101323f9c2c09005075e457425881ff0bc619f44f989f713f644f430f90df0f1d19f634987270a3e18642a2855f22b619f45344619839e160c3f587e90f1a1b0c18b81a322a9178e52389f51ad2290a2c0c639010202bc80184750132120437f81df07c20e148cf832d0e4e02fc2d785ad0e0e18bc38685810d26178c28f85190c323f4c3ea819514aa41fc7b98c73150918664fe8f2313fd178e34983850e4e05ac0e790ff0776160c1b387eb0fd21fb43c6880d0d861fec0bf817b034645b432286ab0c3a18643c045819466294456089f50faa1464525452f8ad239d21a9c2b70566032c09d86390c7a015c386852306a6283c7ad851914c10d4e37f863b0a3e14645098eed1429032e31f86ff0a5e0d4c2c0920f15f643c480a83dd1e52077456589eb01362a445c8812f070a075c90789b111f6043c4d480cb17ce0ebc5cc458186a614bc09d86ff0e1a148c4c082b514c6405429fc1ab0a32478c8358a8686a714bc09d86ff0e1a0ae429f8353202a06ac4c1852113ca41ac4f3453f85720adc297813b0c7e1c1c37f862f0b02148c4bb897312f240541ee8489035207744b58971070a1a4c3938ac1130a0ebc4ba8c730a3e25fc4bd84a90ace14fa2c0c9b71e5221e2297c13b0c7e) (ReplayFast.packedGroup 6 0x14c65845e7958e1dac2f385c704e2350c68645e78bce1dae12f8cc68bcf179c1398c368bcf35442f3830110162b0c4ba808f15962bcc66e876b01d20b2c1b38ace8ed70c0401a85bb0ed607dc118842318252bce0478af29597023c5618d1915963374579c375159f40045634acb8bce35444058975158e136c18080350b7640041b391b10595179e5618c6104e630dc04780410bcd2b1e13a8d4e958709c4686480b81de03b440549758c961924405ccdd151e35123c4c97312ea0b0c4b8437186660b0c34986bd0e3619b41b8880b0d550dc63c4879706e11a060d590148cf71a0433d85b29563077c8744aaf97061b62555c1df07b51e961ac915887ab1e941ea417f868605fa34fc167211917762ee869f0b652a9e02180a48cd319a42ca4aa1a0360ffa545c7db0f751f4603787470fa1194632882c8950f1cb41ee464f8bf610da0ecc1d90c9d0f361e6869d0e2d2a16348870d062e07fc14d4a7b980209cc12f8ddc94f3004c00f80a894ab3f0c10f4a5186f24342337c65d05a5197e32f894d12d219bc47f465f8cbe252c33688f0949739e4736844b1ce1031614b8fd9018a087232fc66b1d6510f607d8a4b0879196e32f865b0e2d292e0618fd8948f386c7128e0b0982388232ac2430255194e32a86530e2d1a663598f008d2f1a6434b85b293c71cbc8cf48258bd217bc3604411882243ba3ffcd9905da36ba03ad2151d1101ce34d8510800301d400080728c8b1984013907700b60a6a14ec1e90539154e27c914f09e512b632b84ac823f154c15a811e8aa7273415b89e2823f20945d14119873a1c843d290f88007047c0018118834b10ac318871d0c36154c35d86450ffe1e8c3e48535034a11c2521c02b22e918ce2db863282530644094477f867e1dfa519c69f1df128ae017917a8d8b2d64675456b8d8a15aa514c3b1219d28966ca84498892116423084471c011b5e13686d693e727cc5128e1d04d23baa4f4c63b055e085a136c26d13d11126514844908b63e6a514ce0908863862136c28304da09fc6d649e993d236cc1358dcc93d30a044f44813902641bc26884bb1ced04262de80390211085e57f848d042d28964f98f2a8803100453f8515150d10062908400944327dc50c8519142927de2918afc93eb285c28d8b1e93e727cc1358dd493e736ec1378e9493df107477049eb855e0acc5ce49e984de0a0c746421789122c0a044c089042d26de2dd89b693cf03bc263906293cb00bc40249b7844e26da094c04109c204a220ac0110829277e324867693a7023405649c99ab62fd46ba49b780a226da4e0c28f078526ee0a289b2936f00b47fe81f693671ff401791f2935326a47d484bd1f4126a625d84cf1f6d20be0f6882e934b014c0288f04934300dc26d8804932b47bc13a8e1d04e647ba4c9d18b0a8525e602985bd19e51c562a68bba86a30d444bc46d79bfa3c7c1348ecc86a30d4438a42bf8026007c056416582ca1b5c1a882be931b2f6c28d8a8086df148c28f836e8ebf1af40a8875f0db525e65578337140925ae1fa801507de009409084f28f4342bc3d0908682cb059444844a9895215da1b8d16d03460dc21a7ce071f320d3c23484651f35208e2918a6e85530aa4411417f821e05fa43cca991e0d20ae5b4833317190aa641582bd055120be0828026868b20bc1a289d3069625da1a2c343068a260a417c8fb13660d444b8482b90562e22411c9bb104626fa415c2ad16690aa61548b3690470aac4d247fb960223ea38ac9f9067227d236bc2bf067221ca0b2c92d066e2432082c7150e26040408240d582ca0352105c20b1cdd19c633886d70417148c10546d78ce22e0436b46718ce2148c28c8a61055628a2338c6d70a3619c23f6c44f1cd91f5630d91048f3338d41768eac88f3030423c479385d6395a033c0bd00cd1e06526833914c51dee4c98b2a8ddb06ac8d246d7952229941558a2e8d0706ac83c4671969e0aac5d5417f8736424c51f817e8c7747f4244848d17351866226860d8b6e1b521c5c60d15560e2c5af460d87360e1c55845978c1a10f2045c08d011607122b2d125015514be80280aa88eb36046ba43c38c1e096a145c095038905de13a8f1e81970604056407b819605dc03d81639412361a03dc6ff0dda05dc065841b0c760a2c0ef83e1070a015c317807b200a0ebc2cb83c3145a286c4f88a1f143a1c8c34982c318e6147c5158a270ace058c7f38a230c3e157c7ac43c38836401431782a5149a28f45018a570d260b0c392824d18e6147c5458a7f0ace058c785855f14dd0a2e54882a5145d01ee37f86ed02ee032c20d863b03be0f841c2862f00f63f4c1458a2d143628c450f8a1d0e4619b430e83c285170f1c1528a4d147a2a4c52b869305861c9412686bd0f3101ee02b90270dfe1bb40bb80cb083618ec0ef83e1070a467c196828b090201ec2d3860f0d0e11d432182a50ce2286c3368a3085170a2c5168a1b14622b044f8428b854a293451e8a9314060a2c537407b80ae409c37681770196106c0ef90e500f611d415286d70912289223ac6ed02ee032c20d81df0dae29e42418a6e86df146453e428b8aba188438f81cf215e027c6bd8e13212e1fa418086f50ef60a141448618834f06a459941778f020a7c0bb81a70d0501ee03d8112834f1e041508177034e0dbc802828a86df))) (q (q (ReplayFast.packedGroup 6 0x213c05390050aa1291e392872712c1154653381dd222e1a142a8493784ba1894499c13915ad1a162d6859d07de0fd434384f08cd707741d990548aa3299c0af81dd200a445c2d6859d0d0a00842d483ef002a0fcc1fa80a90c5624cc1a78937127a24ec2a8866b1f7209ec52340a7804200540538a5894d3146c4334a67856220f2363c0210b521c1c363825d1fb129661f783f30572296452fc59d0b52189a52cc34f1271294e39683af2096415a427c9290572213a527c0250036008400a8a49885621f234dc63f07e20fcc063847e8a7b1a6c7d9415f82be14f2499c3ef07e60d3c499481d8b3a16a41f783f3103a24ca50cc5230a3628644a5869b128d286628d8fb3128d1c0e381907c940b0d641ee49fd86b21a7419381ab07c527763368a7a937346546e0497b96120adc57a488f9cce3b341808f8e9103077c1f144b38cb612ca40ec627069d203e0e7854d1abd20362b081cf20311f863f08db900663b423f0c03100723802303cb05161a2b8c2b18a9c8c0b181430387168fab2b64408807b06d91f1e14690bf20011e7682285b30c163f623bec9db1406045451e47638d3a44c23aec20b0566288237ac6050c1642122cbc52315650d0e860859706851b6e2cc8c5e8b9b29441ec8716868703ec14b43318686173419b833116c91a8617a84d106e5184675c82751edd173651e832f14c514e686080fa87fb1bfc842434396b629341a18b888483116c01983fc807f090401f448580ae409a049c60b012510fe0ba8a5e8127400412c8093053510ee1598108877f45a432243738b7a26e21b6c0bf05350c860e7854d0b05069624281a4863b182c8ae4313870a09c48c143118d4237a2142c051045a3102128c6110a7210fa125c017087503de07b876283470bac17e83011c99067e0cf82e905f63d120cfce6905c639620ced03d0d0d05f654881a304a22a440be819d205e1f1a0cec07b017e3f64125829b03fe2a440be83cf070a0acc50c820d149e0674802919f075e067c50288fb065a08ec52c81510586400c1b691690f3629443c68717225215ec5444251952205f439687c683470ae44c1419f870a01ec05f8fd904960a6c0be9005233e0ebc50288fb14b2054419681ff0d220c7c52782c306da4484189417d82fa06762e68a6482fb2a5403d83cf1122223c3ea8983017e077c14d8fd90dea05f435c86bd0d76296454682510af2059c0e2819d140a42bc24080e5077e039a0cec06103be02fc1e783ad07b60dfc18e810106c604f411d8f95200505f603d80bf1fb2092c47d829b03be2a541d3880f02fa28143ce881b102a20743c687970efa068c24087e103fe067c0ce837314b20eb47e983db0e021c0c19690f505820c841888a4e8347203c47d83a700f602fc7ec824b03be039404c828503e22ac450c417d874e01ec05f8fd904960a6c0ff871f079e22444478561215e1b6c240881b103e207407280e70f1a1d743be809922d200ec02d908922ae05f4142802703462a3417482f5062240b40998a4e8deb1f544c18a950fd61fa43c68803101a281437a879d91f62a5438f83a7101e1e7436d46f58d721af452c815d075a3e8c37a480d8fd2200c3f387970fd61e3403d87d5130602fc7ec824b11f62a5438f8561210e0ea452c880f21aa1b6c5468167101a1bd2407c62114e11bd603d80bf053607fc0ef83cf0dea1aec5468579038a04b418c8a4f16fa28641598a90901b2a5447d83a90ac21fa4361880d02fa027c538480d8fd2200c176910715211f8684b8a708fab0ae454847c7856e29920d0c42b0d7e055c85483170fc206843e384708f3b1574538472387a223ec5e5880e8b9b0adc548440389d21734201471d889e0fea36ec77b15211aae2e381388d2712343ea453598f6299a199c54908560c5e2c18aad0a6905d60ba897b057229fa0bac31702ea092c1998559817e01ec7ec4317862e29fa0bac1750667289c1528a7e82eb05d47948ac282eb29fc0ba8317a24e0acc509417583be0c5c541872d150240541968a490666294c51c82c3159627f40a8839306da1e6c3c6916d033e1e743be879f0eba203439186930d5629a404f861f050a0c040ba4333862e2a0c39681df075e0f8218bcaf314fe1c7452481df159627f41e4888111060eac30e82b3054a284c5139127017e2a0403d8a390d260ccc48e866d0536294c0ff8de50dba206c3c68317033e068c4ee817b01aa1562579cacb0ac227f24eec12d026227740e24acb83ba2b2c540911715852b3e05f84b11fb2071431e8aee95971a948028a8314721a2475f83a71596292448e8a53075a29fc30e81371f1d2b2e53f82b314263ca41528a269587284c1598a7e923b0e441b847a58e5e1e92145c25701260a2a43ec91f123a009a43dc87d10f6009a328c0f50ca103e607c81c48c4716fc31189758b4216642fb480b8b56167c311476b8b521674311429d83d60a722f3c9751a32179c6479165182600bc5618d351596353c19a8c37089e202c3b583fa901725d44058d188ed71ed43a385e7191e45943b58c1295972b0c69a89751a32179c6479165182600bc2db91c50f6a1d1c3b5cacb18c204ac3b585e7191e08841218071028633da565c5e7191e2b1e2e290b0958732e469c8609198e30dc1378d4e92eb179c0258c8e901712dc2678f611aa11dae2bd857d00a2) (ReplayFast.packedGroup 6 0xfcc05341a1a0261bc4190413b9252026c15288d0814f125423c409b8136029c09d81a111d6026c053813b03420fd41f981cb0d3e2494453893107521a6c49080250036008400a8929211e21f20e5c0a7013604ec0d088a712620ea42ce80210b5200541dc813904ba18947e586d68343077c11d8f29046e42140e580bf079e06841ed837703dd068611d80bf046e068414d41ef804a077c00d90150dfa1c040f781c4847708dc00d80bf0536169410e8881132108de1fa83f303961a7c0ef80bf079e16b42ce83ef002a1c4c8138fdd1f9615d4279834f103a1a3445488ed0ac624f20f7cfb30279072e0ef80210b520eec12e83fd07c104ee053809b017e167401085a9002a0fcc1fa813b205e04e436383af04ba297c0e58543237a2b5a0e5d02f075e00842d4825d210a1c4c05f90ad0e5a467c0ef83cf004a16940b481c52382068611d8fcb200504ee52f80a7114e1a6c490809b017e008400a83f307ea247c056809f1252187c70c842b1176249436380811325029e04d80a7034224c409d869b124202fc2ce80210b52005449486250c3a07bc10684b106da42b4386813903960dd4192835b00f507be04d80a7117506862ce85a90c4e1a6c04d80a71242247c09d80bf004224a430f81ef076222ec10690ac827704ec04d80a70d3624842ce85a91252068448f86270c3e07be1f9856b124a247c2158f8507e6167413b82711c3240e477441a18136029c494813b0b3a16a449886250136029c34d89210c3a0fcc1fa81a1072a244c34f8925034a247a0d0c09b014e1a6c49080210b520fcc1fa8f8503de09748428707138606820f7c69b0136029c49080250036008400a83f307ea1a7c5248924839700842d483f307ea072c7668f8504be07bc78f41cb87e60fd413883951dd2072c48941ef84ba072e34f81a1949e249209dc09b014e22ec04d80a7004216a41f983f50276097434f83b1124a026c05389310d3624840ed80bf0b3a16a449486250c3a06840ca88fc83430fcc773891e8277026c05f85ad004a421414a8707034204ec0ae907a8343076c2ce85a9032a037c11b82a715ad04ee04d80a712260fcc1fa90850e0e270c49280bf052a07fc37f838512061a6c49088eb076e40243cd879f0f1a1e8c89e892d027619fc491891f0a9e42a209dc59d0b52189c37540a783b602fc2d68025004216a489280a705aa16c40e591170275029e01085a91e52220405383ad027709742ac40a7817e008489281db003616a42d283e107b61bfc4de90850396097204dc84f014e026c09d81ef0b5a0c2401282d50341072e1d687028343167400a81390d3600842d481a11452097424b86270152072a0d0c1a10d3616742d4862500420fbc00a83f3092e02a451282b9127107be0d088af03de0aec44b41ef90ce148c2fa88b08277026c427813b014d072e1f783f3144a27cc4ea89388277167401085a9002a072c09d886703de0f8c0ca83ad126d0f8e2d6859d002a04e44398f2906b22254438886911221a1c1d3866d03e23b3a0f7c59d0b5218942ce8015027200842d49049032a0eb412e8ad6827704ec0e5c1a103960f8c3b69061090e18c41ac81ee8c63167400a8775004a19ac44e8121112e01a41a38d631ade0bec1808d890dce3632243d00511610f8e0e583f107ea07bc289900507c507be80288a0839706842d6859d0d8618c43528687090e072c79482b91215072e1a586a50b3a005409c9061039622dc1b1806903e235ba0e5c3f107ea144c0f78069039507be336859d002a04e42d680251aee0e9c0f88d91112e064c1d682d703dd121e1f883f5121e144c24346318d86167400a813903421db48308631121e23144b481f100d20d1c1ac8d6e8edb3ca4450890d0e4f077488b4631834241843188069107918c62ce8015027200842d482b1112e230c45b87a5032a0eb4312863111811b0e2ce80150272068401085a907e20fd444e88ff11ca144c79488f320c222d4034851d11f61e940ca83ad0c4a23e4318c25d0c3a2722243c51d12ad0f8e28e88aa8137213c05383e30135072e28e88bc82f7148c28d89450a7a24fa097c12f078a427c86d409b8342151434d86311e520ae404d83f307ea250c4b2890b090e0eac0bd895b0d3e246435e880d04ca1e820bdc3c50166072c0a9817b0eae1cec097888c8c6318c40d04487890e24e2318c2b9056223022a8c16b0ae90f8e42780a702d6008400a80a507c615443188359132118c683a872d0b5a009400d80210b52169416a821d14a642b412e81ad15ae1ba41f045518b5a00942ce80210b52005479482d50272294c12e862715ad0f8e0b58021002a0294396859d004216a400a83dd075e1ba412e89328343217c2a8884b0e4e15140d08839039e1a6c42a84890b061fa436183e30ed915460d088390d36215424483f507e61a7c42d81530e4e15140e785830fd21b0c4228545074a45541f1c09f10a106862a8854507c6077488b859d002a1dd42d6802505aa1cbc34d885507e6217c31887270912215c514856b10a2212c0d0885a90af167401085a91fa641f4312825d032a2b5a1f1c1dd10ae0f8c431485787e20fd4289851910b1029e42780a70d36215442f8551106a1cbc24481d510ae057c8028fd320fa216c432884b070a1afc2a5910890af20d4290896b10ad154684d8862814f)) (q (ReplayFast.packedGroup 6 0x221213ec53305f618c204ec1a1013a099e0b781798a2a0f8a0b7c5ad0b3a16a42d280f7928e1484442409d834215141f983f5013a03dc4a781cf0d3e159c48a89570d7a44b438f8397200e1e5c086881520ca199c36c40f7813a055407b8527004216a41fa816f09fa36f41cf82670136096c6eb416f804216a41f88db704ce0e7c1dc8dd081ef05e407b827d02dd05c67cb84fd1f2105be1f883f307ea3b7427e8ee481ef05c41f880f709fa05bc276827d1c5d05be1f783f509ee05ac24340f7896e0fc41fa84ff09da03dc13e8ede81ef05c40b781cf0a060eac1f783f501ee09f476a40f7810e0f941fa8033089e0fec3d687b10f6e1fe421b84330b0e16442c9840708da19cc3988d4901ed13fe0b883f504fa38ca0bcc1cf096e15141f883f50632021c1e38033089e0fec3d687b10f6e1f4c3fc84370c9e10cc2c385910bfe18040bc8f7d08d640643398f8b127619fc49e4179839e12dc2a284fd09fe128468180ef01e605e4730875709da1d9c7c0871f0ce50f1e1f783f107ea3ddc27e8f74813b0f1c0d08501013a0e6e49f82ab8d3623641558952813b05540d083c70a02146c150839b0a4e21fc34d80a71082027446a439b8736153a293c3f107ea37dc27e8dfa8a03026c237851b10da21fc0538835055a2232237c09b11b224fc0538859055a254a1fec3ef07e2109c2fa9060878f149c0b581a10a8a02e42ba431987e20fcc1fa8f7b09fa3e0a05cc153039e0c642d680250036167401085a90b4a0054442887b0856120c05c886d01361ca42c183170fce1bdc3e187dd08de13f429840b988560f1c85c863501721f147df87df0a0214c218cc16b004a0fbc00a83f50a36255433f83fc834305542a283f107e60fd42898fb30a1a14f434886fd0e0a1c3409681b3035606ec2a1847f02ca0ccc18a8791063225744a285b1116224ec2158483034116c629e83f107ea14340dd83f31f661c3423f894503661c142a1895d11221a440968333062a1e443f7833d8a42075450c856d127625a4241912a863305541f883f50a263ecc28681ab03760fcc386847f03661c142a185ad004a006c01080150a46147c444887f11060c64433819710f613b416a833d10e10c662a2816b06310cf62158f531e820bf4753433387e20fd429e851310e6148c4864165865a05920d0c7ef0f46068218cc52307e20fd428681bb07e63ecc386847f03661c142a1812d0d2214f428984fb004a006c0108015111221cc448887f10ce21ec24181cf02a61c94215858306661fac3f386f70f1a1f0c8b68319217211bc19e8a9882ab15141f783f107e60fd41c2869d02aa144c7d9850d0a7a1c140d9826b0a8616c437384f707c516c62d6859d07de0fd434384f7120a252c4418949129a197c3bf86bb0e361b64401878a82ab1a740aa83e39432220a0aac025002a16c40aa41cd87e60fd483681cd122a1a7c4a743d58462088c6bc41cd839a054c0bc415582aa16b42ce90650dce1acc34342a78a36222208cc5ad0b3a16a42d28885129e255c35d811882ab05542d6859d0b5216941ea86c3110a16b401282d706ea0fc415386e707c61b1c385871d04d237ac17a8da28e3b3c4417a8e428d8f16742d483f509fa1b1c38e8dbd1d2e09bc3158eee8e3b0fd417a8da704d23912153c5ad004a0b5c1ba83f5054e1c7427e8e211de209a4797471d87e2384477182691e4d0a9e1f882a70e160bdc6f582691e211c2e1f886f19d22098c6db42a78b3a16a41fa84fd0d8e0bdc6de8e9704de0a9c77746c787ea3aec6f782691e251b0e0aa83f107ea1bc4363863109da1c0c17b86c28e070fc41fa8f5709fa3d3a378c3d50b5a16742d485a511091b1e1f883f50a6618c417a86c39e7213f479d463187e20fd475584fd1d490f562d6859d04d6419433386e70d0e146c1ea453387e20fd472a84fd1ca10f560aa83850a8a16b401283f307ea0f5416a82d70ec61a7c4ab894f0d76046409d83ad1156043c0e4871f1d6d0f560aa83ef07aa3a8c79b8f4b05ea0f8c72743d582aa0e141ea88ab032615a449a894f03aa15b44ab85331bbe367417a8dae8a67116c233910487ab009400a816b021e048472583470bea22f20aac15504d7064c243415582aa1a7431841558d3a0e142a285ad004a16741f983f50cce1b9c1f1868711fe1b0c16a82d70d3e0dd447a86bb02aa0cb41ac887102761c840e983d482ab14f447983f102aa13f42998eb504d638ba299c53d11e613f41f885331bd609ac6d1453387e209a414081371e4905561fa83f30d3e23d41c283ef02aa3d8c735826b828e21c20aac8ff0d7615141f983f511f2410c135881f1d7636f47728e330f46051c019871d0a661ed40aa870a84d716742d483f50d8e375c312826b1c3d1b1e2ce85a907ea09a414086251e591b0e2d6859d07de0fcc1fa86870a7a23cc36384fd1e92378c3618f508d8f0fbc1f883f31e9a3d1c6f086c3889e23b234ec4b7004a0fbc00a83f50d3a339c409469d896e16b42ce8fe28c63419447845b1832604821f1c4ed07c5071e2de81c68ad71a74192456388d609043e089b48ab305741bd416587be05922a7c8ef0d362322243c025002a04821fec12109ed0f8e012801519cd0ee604d825a876f1cbc1ee435b8472087211dc6e709e508de2db91c483df3fcc1ff41cb8e0a1bec35b40a787e2) (ReplayFast.packedGroup 6 0x7b40f3819f1d9d04660f681eb00360464522837b035206d40dc837d0df60f7c0a888e3025a07a40d987050656232c44c88c70752026c46d8557027505461e480131fb904ee46388310b5e07b40f3859f003e07a40098e651cd239347168e3904a21a1c20182c7058a234c731835d1cbe10b421788b3007216f4102412d9132231c1d481ed0046079c009886b0242043c0d18e2c823307b40f5801b075e079c0f582bf10162b5a04dc167013503de29c84b081eb178411f905c8173005441240b786fe0dec30990c6816b28f430e8a40813b00dc04e40a7806e03bc04ec9d707fd026e0f681eb0d9e0e0a02ccfb5206a3e7422a8e0a804b1cb48cf40219c5238fc1758e4880370eb42ac4015804a0fbc00a83f50036026c1f184f3021a04841fa801b07de008404d83e309e614f402c8684813702dc0104059804214f41f883f50a26006c2d6802507de005409382d509e228a43338059065a19ac5e5405987e20fd4010850d00363ecc38683f3037611fc07b87050a7604b4348853d0a260164448890d12ba23ec48d81d502ae0b0c18a87910f16138c3c288e1060e0e1c04d405987e20fd4010850d00363ecc38683f3037611fc07b87050a7604b434885130a461c94439888910e221d41e286bf058645b43c5878d0f0a1da41838635070e03d2010c01b07de0fd413384f10cce016428d80b512d619fc0af889510e20a9c2a5871f004204ec63583410bea21a2010c6bb0cce0f440ee809b034221b41c283ad0db2008443a405980360fd41f7826709e2199c2d6859d0b521694442852312aa25ac33f815f12ae23cc4a7854b0e3e1aec08c809b027623640ee81a1070a0eb436c89150043205412690e28037016405c80250036008400a851b016a22340a880a701ee027443d4151911a0ff441a82ad092e1a6c436409d80b202e40bc809d0b3a00842d480150c3e02b431383b90ad210ac15340b58a3202d207bc17b10fd01661f883f50a1a144c7d9809d01ee06543868705036616b401280210b5200540548151210a016412e41519f661bf404e80f7032a0fc41fa850d0356144c29e83e10042297c0b285a904b60d842f140f79f96027205cc09d00420054056809d031a06440ca80f70276099c83280b90e5e1acc1ef40f7813a05440c880f702de15142b4906511e6199c08c40f781ee054645585a90b4a16742d6888503a6027404c85450e5205fc47940b98b5a16740c8856d080d02d628d8890813b02742ce80150271027605c809d14be02d207ac09b10d902e618c809c816b0fbc1f883f5017202d407a845502a2381205cc3f107ea02e41dc844f1c3e13f4707415189fa37fa07ac3ef07e20fcc1fa8170816b119c22680b481730fbc1f883f51f4213f47c940b587e20fcc1fa8e0d09fa385204ec0b90a7a0274012801b0042005443d8523127502761f880b91f661c341f983f50a1a06ec23f81b30e0a150c19983c5025a14f404e854507ca0fbc52380b702a206240e4852312ba25144b0848d064210ac3f387e10fba02d205bc53d02a902d60a981e5202614c437b80f506763efc3eb80b5016e002a0c4c1e507ca0fbc1f98891111221fc39281cf02a6120c21583210fc21f9c3ee873b0a6202d405b80f50e6a0cea0aac5210a3e22420a8c3f11f661c341f983f50a1a06ec23f81b30e0a150c19983c5025a1a4429e854502a2219c4418891111221fc392856d090610ac44a86bb226e1e443fa863510da026c19c8a8482a3148c1f88fb30e1a0fcc1fa850d037611fc0d987050a8614f4289894b116225744a281d50ada0cf4241842b12d21f9c3f987c30f5242dc4708723013502e60b780b902aa255c1c285ad0b3a16a41f785a507e622140ea826b11e641943338151115615a449a862b129e1884224910482a3075438f854507e60fd40878eb7129e1a7c48a893502a21af43ac875f08c22aba0aac3ef07ea1b9c13584f6817305540c488ab0a8a1a94100813b039a255c2b3894f01720e6a0e6c5ad0b3a16a42d283a311e6221408790f9147e0732100c6a5031222ac2d680250b3a16a42d2801507a21cbc04d888511b209f44ab871f04da06a41ef835d06b223cc09088bd20e6241c1d4810f040238e2136c18911561a941e8827d12ae026c46c809d0582151401085a904b60eac1bd826d0de6245213ec5450ace253c05c846e831302742a280f70ad2255c49a894f02aa23cc0c4843283431cbc1f0418987e60e74155893f090610ac0ec82dd1d8905562d6859d0b5216941cb409d8b5a16742d485a502aa068404e827d115606241cbc39712a906261e3893501ee255c2d6859d0b520fbc2d283f511e610dc27b8189110a11b41558dc7090624fa236c5ad004a006c1f785a507e6026c09d88d90f4a1cbc1ef890705aa087c1ae88bd04023bec77e844f1b8910de47985690a8a199c08c843382761cbc83e43c781ee16b42ce89470d1a255c1f783f512a61dac49a861b135103de2d6859d0b5216942b680f684fb09f418cc0250036008400a851b10f509f628a851b1106146428d8891078e055404e831914d221c42d6802504fa0b543d2813b073a225213ec63104fa0bf42768702878f0274534856d02f10ee61f883f307ea3ec427e8faa813b027428c83b886330c64293844f078d101e3439064877302740d085ad0b3a16a42d283978a46))))) (q (q (q (ReplayFast.packedGroup 6 0xcf61838315066e0c5c69b85bf067a31542d38626867b0c5418383371a26115c69784651862107468f87010af606c42bc8d3109fa0b1c2a4818f07c22e9c15b8bde866f0c5418384210afe34ba18ac44b088a0c5421184251a290c562258315088a345420e8d1108a2346c2df857b0af2189c2d38337209a345c29484b8866f114422583151a3616fc31385a7026e1c4c19b81c31fb21514380857b03620ce4372867f07c219c219cc4f918aa13c218ac30708420c54229844518660cdc38981c30af606c40738fd9026e26ac05585f5200a19c219bc44b08a2114c22281c303620cdc2108c33008a039c8c74337a16a346a183c609060d0cce2be832b828a14d2192c33519090c862e48626863319243258d17151e334a18bc46308a2344a18ac31508ba114469743159a6e111469f43078af215f47d78307062a1174234842118650c561838c3908be108469f4307860e346c2348c2c860f118c2328c38858f2b1455c42c58182125484c42bf8f320c043c942bd801e3ef215dc03b16b90ab61568a270a462d32156c51f0a4228ba0fdc5c503f50aae07784c7093d0a9e2e086b322990a763598a0c852b1704346427d86de3f144c6426d8bde17a40b84097812e185412d426b944219fc58b85211429054e0a981cf062d07ee12181fa84cf139c51a424d8d76103c20585d508d61fdc3ef9090840b03bc25040cb8b2e27e2046c08d01950806701869e83db17840f485c10d621ab4329861302e1079e0158412802b00543ce41e5802a430a0e9c0150cf5074600a85dc839b005432241b3802a3e520adc01502b5068e00a86968343005441740d5802a03520cfc0150c6d063600a912e83130054805417f802a41120bdc015102d05e600a902482ef00543604133802a04ca013c015004d05c600a85b282df26b47f6413182623f220b3c1f102cb41fc47d415f9b360c046ee415d8ffe370a03ec01500fa0efc0724155851e2b5a0a7c27304ea3822098c27304ea389a097c3e7048200cc81d412d80660fea08cc5b70ac5031e3978a04816322e4010409b811e2942034c3d106a1008e38f86f88037157486c40138232006c0099005004607b40f58013148a01a41cc88e680d30e24011c1ed03d6004c5228911071a23a200dc1ed03d6004c52280c7057e0552009c0210026093400d81eb101601a478f40138046004c01082a1122101a60f581e70036008412682751d19008e01181ed03d60dec0ae82be8047055400dc023002607b40f583a1075605942ac88a48027006c0098021003f0a7c45f40138026449c00f40238036258a00fc01b1116148c4af401b854a0082009c02103da167c2d581eb0262059c0af80231212004c00d89010c4a18741ca824d1e3d004e0af80230262059c44f81e70b3e007c2d581eb0026189405283ab0dad008e0118069004616bc0f681e70b3e3abc1db868680d30f7439781708047057c098802106ba026c01182ad1085008e098815f06ba167c2d786870136008415681ed004607ac009806910c20dc43368849025a006c090409b91ee217401080b103da07ac445895f03a2247448b809b00360dec4ac88ad029e155c1d4812e82bf057c098416783da07a41ab832506461bf40d583de82bf224c0af852312cd057e1ae83b6826345dc010406983da07ac42183910752212400d8836804300840f481eb096201a2063c0c7071a0e9445140c791ce0e4c44d406980d20084063849680d300840348f0d02ce05bc245885c80d301a4010813103d207ac7868295107621740d6815f222e20cc291886082bf0adc426413180d204c415c88be82630084098815f10ee148c2fa892a82bf07ac0f48295035a445c0af4171a3a221ba0afc15f0572257a0afc5230572222a098c02102e20af41b383d102de057c05981d703d207ac33082950e1a18bc38381b50376267c4848131066e222a098c72907821f8c0ec87a70a8a1f242398471080a10a4288854112a2256434a81310a5505c601082bd03da07a40f58661052a1c1c3c7891682df031c4a040698042031c786806902ce2174245894080d307b401086610e0e07ac0f48295036a0e0c386899f1e1a08840f38013210201a415d8849108e210c16183d51d5101a60f6885d122e242444588f7058601a46c141678042031c248848910a5059649783951221057e4938389122d031e063863f0539008601088dd056e233a0abc5ab0b3e189c0f381eb14f22b5a08cc1eb0232055c12f817682af079c0f585db1d9905560f381eb027605466d982631d1904ee12f82731b9904662cf85ab0c4d0086463815702aa232c435815111be0cfc09d802102322334161891d0efe238c3c583b30f0a2264087830682af0554465813b023223340f681e703d6231c1618ea104be3c220a8c1511166449c41f82b911b9055643581ed03d20c4446b815506b2147446f415583da07a419283230dfa1a0209dc119119a231c1c783910276238a010c8c70042238c33688df02ae0d740aa4157918e0084471866d11be046446681ed03ce167c2d581e90ad6232c16188dd0c4a187479e82f71d590556459815185662372010c0210277401444c4021918e21ac0b5866703da008c0f381eb0026043c09080210276098c15f8d98827707ac0f6866703ce097c010411983da07ac00d8899118e0464087886a825b) (q (ReplayFast.packedGroup 6 0xaa2135c1b1037e0cb4387826b03fe0ca438090150d6e3f32135c2250b8a04ac8588239196a0be4621422582e6179c141905904d60cb40df857b0e1e15f416e822505e60b8417783c1191a342c19484fd20b63412170c1730bce0a0c82c82dd04d6089417982f50af615f41e8905b18ba13f462b4225845a08946458bf709fa107c64042dd84d60d041a3832d0e0215ec0d8901514c10a0e1ea828305ba00f4196826b068e0d041a4870f0e021adc170902085e7322c27e856e85c305cc2f387010362064c1ef8a6485bb09ac16e8bf7045a15bc0b985e707aa12bc6458349068e0cb4380857b0e1e1adc27242dd85ee08cc60c426b84d60f540b985e705c2325c1798c7903260f1c2b784af19160a0c19687010af61c3c35b84fd0d520b745fb814b15110b8613583d5050605cc2f383c7065a1c0438782f705de349c68781930d6e0a5425b84eb1a3a16f401c83ff0f6a1d1c3a88c1905bb00f481042958af609f2141c2e107523382135c3c70b8205cc2f39059065a06fc2bd870f05ba0c9c135810d05ea0ecc645856f0dce051c1f2426b865a1c3c0df82dd064e05cc2f3826b187e13b464680fd06d631e43c18c930506307a135c57b0afa0cb438781bf05ba0ca482d83270cb205cc2f390590af20bbc1f1826b052a13b462e8c5709fa2c8c5888b1d142a075435d86c9160d09ae0b985e720b215ec3738d051a1613f413543e3865a1c3c0df82dd064e17040b985e707c61b9c1d984ed0bea2dfa1f1c5c10bea453216ec3c70b8205cc2f39059065a15ec2be83c107661b9c1e8905b01ea0fbc62e8c3f18ae2fcc16e84fd02960f8c62443ef878e0f041e880f502e6179c19683b30dce170482c857b05ea0b7c645856f18e20cdc1f2c4fd07c745342fa8a1487a3310c17a8c68878f0cb40b985e7037e1c3c0ff832907a20ecc1ea90590dce0f1c17a82dd18ba31242e086590d1a0b5425b84e90032314c1d185bd0072315c0f78392878f0cb438781bf03fe0ca41e883b302e6179c1ea86e720b2322c61f84bf028e0b7c638865905aa00642e083a3229a320435283c687ab0f5464b82f9187d0f5617a82f718c90f46196870f037e07fc19483c10e021adc196870f037e07fc194832d0e0206c45e143c787262a2c29243c1865a05cc2f38f6d191a2e5463882db18f10efe63b8c2487730bb465243b7876e00dc0178bf2876f314c0158c0887670ecc1db8c4d05de313a1dbc2f505f6338a1d9cc75187e0bc463c41239916048c61f43a38af615f41d1435b8bc20d6a1d8c147006e333c3d543ab828e418a1d4c2f718e10b8617082dd192d0e9611591b48747177c20b433b89fa0e4c608833a8743308c691438d871a343c1718ce0873b45a4013439b9946089c60243979886089c5f9411d806e047481b83fa872b2fec607839389fa3ffa1c8ccaf181e089c0ac438f8af6059c510438d85d60bf466843898af215ec1928c2306c231721a8c6490c960d4464543878bf617f46428cb918d90df62bd857919ae308c698437b8af615e466f8c231a8d0d9e14990ab038d0d465478c70867b32e467643398af609f43598337189a052c5f94337828a051c601433599ae33642358cd4862b1adc13e430799b613f466a42c798760bac61241999a9a0bac66d417382e605ac1838579058e15346a54173860e15e41b3819902e60cd42a28307062a1c24380857b0e1e15fc30191310cfe10d40fd86eb0762066c6b68337067210846438d4105d6336219ac3070af64074535852117710c561838579200a0d9a0ccc30713f6146c55c4173860e15140d881b902e6066416383150a3627ea18ac545037206c40b981990af20c1c2a68315066a0cf218bc351157e152c55d431582e6306c18a85bf0c4e182c79a431584f6318a0b9c31502e60c5c38487010a8a1bac63b8c3f06e309d4631431782e60c5463183070af22f145d9861d0a3629ca18ac579060e15140b98315062e0d9e5d9851b14e6152c53643518a9a15845e343178e121c042bd85790dd612b433f857b0c050c5618a85790afa3ebc38481730e02151469b83170dd631dc13a8c84862f15e42be8faf060e2f1430e8bb7091234bc24b80db062e303218ac173062a0c1c2bd85791ac10cd60878a6c862b151438487011a8e0cd418a86ea867b0c1c2bc8aa8866b0c1c2bc857d178a18745db84891a7a125c06d8c0f062f0514539431598ee09d464541738af215f47d783070a8a1c24380857b026e05cc377831507660cd419b832518460c5c5b3833d06c20d4469d830119090d866a6830119150d4629484c317750cf62bc8c5918ba13046294325864a319461f82eb18910cde5b782b716c50c965de8ce105d2325a18bc54502e613d218ac19b02e615142bd8579082a12d427a83070af20c542ad8714862b2aec2a38ab68337169c2cd862682e704dc2bc85450af606c40dc85c70dca189c0cd85a10b4e182c20a90fb096a408c2a281b10372066c20a85790afa3ebc1838315062e315c6828d2302e61c4218bc545036206e40cd832508d60c5a192c3070af215f45da854d15690c5e2a281b10372066c16383070a8a15ec2bc84fd1a7a10842a9901c862b341c1308cc2860f15f41838315066e0c5c6898d3708ae11946978c31092e107421280c91a3e3034029802f09960cf462c814500da1d1c3da911b0649) (ReplayFast.packedGroup 6 0xe4c2db803703dd07f602380e10332049c8a28207228631a2093c03102e6179c07884e909da12dc070841f008e06640df812d187e315c62e8c4918a600e42de83ff0f5a1ccc1c98207188503c601880470d660a52070c0310332011c09681730bce03846028bf717fe0bec32c8bf309da0a72070c0310332011c09681730bce15ec2bc857d0d6617040708c71054e2dfc37184e9192631f4301844d08ce32147d78c1e81c308c402380310d661c4c0e187010af606c4510823d07c20a6c3384031833200c464b82711a1d00c6078812d19a2066463c8301189e03f40fe804702e6179c25e80e1007a107c8108d05024e06442758c291a0200c488d87ad0e660e4c651820780b6075a070c1fd097a03c40cc8c790602313c0b985e7038615ec0d88c05040e340427584190d8a10846828c291a12038427e80d113c1081e0788c0503fa12f40cc8c790b76011c51587ad0e66081c11e8ca3072601441d28d05083a3422103c0f1033231e46028a2b0f5a18a40fe84bd0b7604b4668804704d60c2418d8ca30736014410382a319e509ae699804680e300b4028822700e103c60fe819905fa09ac63e84c505fe30fc0968c71008e0b1c3d68733050631a411e85e10636075c82e800d01e10b1e2dc812d18e205cc2f38a2b17ee00f48108191183e00cc1ff428383320bf40fe82c701e2107c14142c7801a0e8c141c3931901075e11e8bfc81e30bf40cc8bf703fa09ac63e82ff187e04b4638804702e6179c38081b114561eb43da87330e8e40840c880f118d208f418d8d2a81e3307c5fb802f038606c41c982831902107464380e11fe902ce5f4864902e615bc17980530a4a127c205806d0d4e03c407980b30916075c7f78582850701441c9806d1902034420e8c8684d70bf417f82db187d07f60cc81bf1916353417e8d0a837f05cc2f3849920b212bc1c441b9951e33820ccc655008f07e40238cff0332338c17e82ff18ea2b1c626419983f206fc67d81b9197606641378c26833307e40cc8c75025a33340238cff06023fdc62641bf83f205cc2f3804719fe066463a8301189a064c13541b983f2011c67f819918ea0c04626812d199a0dd40b985e703261c040d89015076906660fc812d199a1c4c0e185c503320dd409581390472003c14d8256833307e42e29039197607e41318c26814f0b5400881fc808f07e40968ccd02e6179c384857b0372170402380a7229a09f437186e70c0613a467d83b319ca06fc226833d0701029e0fc85790af604b46668c2319ea011c62684bf01de05cc2f3870f033213a48988ce5006e0a0c63a80a7083e33a427e911b0f5a1ccc3e9849f0b1e10242128cf1090612245df40a78b7a12fc0b985e70af20cdc2a880a6850717d409541bf8b8219640df870f19120b4c008832904721dd20ccc1f90af215ec0968ccd184633d40238c4d097e170432c81730bce1a343738ce30766459419b8399087d011e0fc812d199a05cc2f380fd06d6011c276878319f631d41408c26825b07e40b985e70af604b417382e505c60a0c0cc8c4d18ea13b481885f504f90a0e1418c6483331acc1c28701036206641218cfc83331acc0b985e70af630fc276827c825b0b040fc819905da04b467191451a1e1acc1218701036233f2096c19905d20bb416081f902e6179c0df870f025a0c9c67f8c7520b2173c67a84bf058e328411c835b001a1dd2163c1f922ca300c0b985e720b233d402882c7067633a2163c1f922ca300c63b8c270b9e10641d18ce5083a003467887750d56034422d82210c1a33ea096c12d03310aa6521901f03cd04b632a82e9021a0b040b985e7064a416434c8c8b096e13a463e81fb183e0aa420f8c81084a4544643873708b61ec409642a9983e1acc0e1857b03622fdc0a280df019e08964be8519130507ee0b985e70dce15e40ca857483330b040fc81730bce08940cc8c4d0caa0c9461f82731836065461e8370833307e40cc81fb158e31d20fdc1f902e6179c64681990506064c25781fb191612f41638c1f235a13ac63e85b900660b741d182a919010b7600690a685b705cc5fc85e6858f05cc2f384af03f6322c25e81730bce064c1358c93095e322c2bc857d235a3fe4275801918fa0e8c64091510e6e1ec47aa8faf19090a0e67f81fb192d06660b985e70326323425782c105d606648d684b709d634742de803905060b1c7fc8019074634b4154caa122a10a0e0b985e7191a064c2bc85750dd20a046a9426b82e6179c2bc8d24844b07e46718c4f044a0e340fd8c78844b313c0fc8ce302e6179c2bd84ed0d6609f2023c04709da2ba20fcc70103620cb480a822522ca070c0df870f05060b6c06f81f9064e09ac5f98c1b0552052c067832f12e509ae0df832d0e1e0c9c135822522ca0b7c1df8bff019e050c4b9832f12ed07e611285c505ba08e40fc42dd84d619640d88225037e0cb438090150b8a1c3c1948fcd05aa00442fa877485b709ac63b822485532fcc0d8832d0e0240540e1857b1836037c06789cf0a3625da141c70103620cb480a826b044a45940b985e7038615ec02384ed15d20a0c16d83d317fe0aa406f8c25019e273428a89ce855305cc2f384ed0af215c2141c047217605cc2f384ed15d2070c389829b065a1c3c0df8329191a45942bc8ca319a20c2c2b8870103620cb480a81c301be))) (q (ReplayFast.packedGroup 6 0x3bc25f811a83f305cc2f387010af61c3c82c84dd0629034601681730bce01c488e805300da032421085c319e203446138fc1091e137427e8cf483df002c0b985e70b7a279c67a9059151e33fc0d28ccc836306c462641bf805a089c7fd41b182e6179c0968c750e0215ec38781b104fa1adc6468ce302e6179c13f8c4b19f506c60b985e7095e33d40968c75180600b4005857b096e13b42758cff19ca192483f8804834b16e41dc412d825a15ec005907e825b1c3c32a8701025a1adc00588fa8333306460784c5181104b6096857b04fa052419c85f52061054e0a58149801615ec51c8515147504b60b985e720b2195427684e9076e04b46018bf31812303c0a38148825b05cc2f384e909da0edc25b90590caa002c2bc857d025a33d46728c4d07da0cdc077811b20c61d2c3a7858b0b1216dc3e987b10556081467d87ab09fa10e488e8ced00a210bc398412d82e6179c27484ed076e12dc82c812d18ba345c0a18153050a44fc11a862c82a705cc2f39059001615e43a187470e9e1ed40018a4302d616dc2ba86e31a8d04b60b985e709d213b41db84b7025a054c0b2c22d001615e42be814b050a44cc39f87430e8e1ccc3a787b5072607cc1ff8c570b6e10746318c5b0872110c62c41538caa05cc2f384ed09d20edc0b985e709da04b4005857b0afa052c0a48c4320b6315c27e8a3a829312dc005857b0e1e15f407781f320c60ec43a585890fa6081451b907f11f644c452081a5147904b60b985e709d213b425b800b18a6050c0f9874d0e821f64142852d21061492079c74703cd03860b98cbd0bcd033e63f89de80ab002c2bd8164808f002c60488051831002e0238655001500f65478cb6806315ec2bc8bff1846303a00cc1731906179a005c1bf019e00f40058019071200c464b8c8117ee30fc25e8145083a106464384f714e900c600c800b007a06fc067857b0afa0664018905b083a1064070881309ee09f42fa8a75161e05141cb4031819e315c1808d2c8033002c01881730bce064c16e80190746320200cc00b006205cc2f3819305ba04b41d18cd51fee4084617800f050209a46948bc11981002e01e81bf019e00c4023812d02e6179c00c800b19b60e246078193235a0b742758ff7204200b425b8d17186a003c88d87ad03ae18a41c8828704d2452c662400b807a006400581bf01e613f4067803102e6179c1c9814903260c940a980550332014c205846b084203820ccc0cf18320c045f9414980160e4c0df803d003203cc0188047025a05cc2f38149235a0b742758cd303ae329a0a4c00b072606fc01e801901e613f40678047064a054c21080e100aa11ac205804f00a6052202ac0470af215f402a83011886316412581d680ab033c2bc857d00aa092c69d4153819e34741808c5281c3038462d40f389fa033c2bd83f7097603cc27b827d0bea07c458b40f3872600c4023812d02e6179c086819305ba01540798bff0293075c1ca40f389fa12ec01c911b0f5a1f4c324849f000e102c079849b0f621f6c3fc87b50e8e0e4c2de8031070a011c0968153029206c40eb823d17da0664352838e8333103c2eb85d502e606620d8c40f0bae17540b98beb0a46066633986bb0e3e1d9c12690bc82a713f42bd89ff00da149424586a7101d01560678047025a33840eb8cb48017006401e803102e6179c39987ad001646b402a84b70795002e3dd87db0e6e1efc3a3875309fa00640f083e9007a033c0b9857b0afa0c940cc8c65183203bc25f81450056045c029800b093e127453b806d0a4a10c4326848b0e4a054a0ccc7bb0e6e13f401880470e26070c18085bb0c9212f45f9849f01d60664621831b047a0b4460b90508333014c3df873d0f7a07841f485d9044e1d9410485f9050e093c5698c4480ab1efc39e87bd03c20fa40678031008e04b40b985e7032646b416e84eb1a3a302466985bb0c92014c0eb8ca70bb2089c3b282090bf20a1c1278ad3197d00660df80cf006205cc2f38c9706a2322c27e84bd00aa31f400c87bb0e6e127c0778c3f09d646b200cc03d17ee014c0df8c8b09fa04b46388031008e1c4c0e18393081e31a42e9831b047a075c10c80191dfe3f6202ac03d17ee06fc64584fd025a31c40678c9706a200c402381730bce28ac3d687330fa60e4c1558c69187e075c0c982dc807b06c40cc80cf008e00f4192838918ca30fc25e841f040e315c62180550bb2108c6298039236e446a01ec1bf019e00c409681730bce064c01e91ad0242408425b84eb01d633846388cdb19a619242dd82d8836306fc018812d02e6179c0d88193007a408420f830683630664067838909fa107c62b4199837e033c0868361083e108c27b819909fa34b41808c808333033c0df8361097e15ec2be8bcf084a03842448bd881c3033c070412789ee09f2078c57b144103866a08301190d033e018804702e6179c37382a70cce04b40fc8031070a03c41828787103603840b985e70dce011c0e181b10af231c41df803f18ee2ffc06f8145019e26144bf86bb0e3e1b62078c03102e6179c02386e7054e03c40968273184903c60fd803081c300c40b985e70dce3234023812d054e3122018c1fd006205cc2f380470332049c8a282a70dc603c427484b701c2107c0df826b006a0bec6858d051a020e4c2de81ee84d7322c6408c9318fa) (q (ReplayFast.packedGroup 6 0x69407687e5059619dc0e48748803302cc02485b9006e136c1ff87b10ff21eb43db87330062107c02e800b007a32e41be85fb003219dc2c7814908d600161f580050819006605980550092136c00581730bce1b4c10c801902d60654628811c80ab0a041378055010a02cc018841f00ba012408d8cb906fa04648b28c80823700c48b28c6c810b078c02485b9006e136c1ff87b10ff21ed43a987ad01d2011c02e800b0c9606940768bd70fca0c3c165867703920f14101816d210e04bc042879e816701242dc803709b60ffc3d687d3001619244f3811b0555015613780490b7200dc26d83ff0f621fe43da87530f5a03a43338031083e017400580b30292046402a80f5061245f41be8cb9007b00f466241658092017422d84590c1234e461c41238af215f46a984391a75011e023812300921eac02e80310afa0592023c12300ba00c42be804702cb054c122821682a70174024844308b215e42be8c9308723212023c031008e054c352916502c9054e023803102a605941228b0a82cb1eb4399812302e6179c64b9059191600c420f8c810af628841c9823f18d1054e02387b50ea6048c0248037001605cc2f38153192e41643598c8b03e631d20a9c031048a15f410b805c808f011c078d165006101566558cb91931011e0918055029201242dc87ad07ce00c41a8815319260e1c078823f18d2078c02340f180160124091835113421a94078415382461ccc02e80310af215f421c8c8508d61b44634823f1605015602a8030829301242dc86670f621fe43da8753001602cc6918a8f19aa04b632581a50a462682091c00b0092071c3b887b30b7a00dc02e9029048204240918c39088634e469b41238afa15e40b985e70872002c024805d06e6042425b84db0886312c69d410d848a3f52059c04909b600dc08683f7001605cc2f38579093213244ef84f70ae5017601884250166017427e8d3d01660174024800b02e6179c82c84af151e350466c8c5b0c96069408dc51d134102ce018841f1a421094018405d81660174018871303861094697811b19723f64068411b809202cc02e8d2f195a182469c8fff1a7e30cc39987ad0c65034602d823f212902ce005857b0afa2dca02ec05d001615ec5b5405d801615ec2bc842b16f5012602484230061015602e83a2809300c420f84251a223454024846b1a2632e43048d39197e346c1378c2c8093002c2bd857d146e146c5b940478bb21652018c055006202cc604403180aa00c419681730bce1c042bd870f07ee012460c86b70d5209f402384af04090126024803900aa00c400581730bce416460784bb22361ed43a981f317e613b411340b382e6179c277805500620cb4380857b0e1e306435b81fd04f9011e02a8c19181e0664324804680ab1c3c018832d0e02015435b8049046604b400581730bce15ec2be80d1096e052c301837301663474275811b14ee120c2108d40816700c40248233001612dc1b981730bce16ec89a81bf000e014c2e8852d083213ac62b405582e6179c82c8031009208cc016800b0166034425b84e906e60152068c153006101560058d1700aa314c3a1874f03e502ce018814b02e602cc2f34055850a1d442964049806204b40b985e717ee052c0248c3f00aa02ce276814880ab04b40248c3f17ee00c4196800b02e6179c380857b0e1e1adc64b827d1f8a0d4435484eb13ca31f2024c12d17ee05cc2f3810d0092015482c8a8f03de325a02ac12d17ee00c40a58049188e31f4015810d0016322c09180ef13ce05943a5858905e6454a024c12d17ee00ac018814b065a002c0b985e70af607e464584bf03e61d2c3a687330fa61d043ec828501660bcc64b84e914f900d621d82b1092500c6068804900aa059c0968bf70af607ec5f984d3006a0dbc20081f70c96192401841f7825a2fdc2dd800b0cea201c3b982b303ed07ee333816702e6179c2578c0f0c9212f40fd8047025a2fdc0b985e70d8a33bc5f782811829011e0968bf7181200e402341fb82e6179c2578c0f097a07ea0b3c12d17ee002c0b985e7096e015433381fd181200e41b98205095e303c32480470d4a04b45fb857b02cd08160968bf7096e199c0fe8c0900722fcc27b84990062192c0d28523008d07f60968bf70b7612dc0b985e709d613745f98c0f006a192407781fd093e13f420c8c0a83fb12dc00581730bce15e43eb87d30ea620042648cf913bd015660c86b300a9046e00581730bce13742748d4d192e319407784fd005a051408d8d270e9a1d04038404981a2012402a41fb801615ec28c8b7683df31c461f8c7d028a06920d8c1730bce322c2578c3e80931a9400586b30bde07ec0168049040a06c42dd81ef063207f210ccd0b151e33420d8c00b03623472102c1730bce311c1028d1d18ca12ec2578d4c840b311c0b985e7099e12f462984af1a2d01260fd8421040a3504024833318c908160b985e7043208143248049044e137469e833318b9089e005857b16ee146c0a44219896e14840a442058b7600b400581fd8cea201c3b9823103ed01260b980490bcd07ee096800b02e6179c64b835103f630fc2578c8b097a279416d8c7c83f704b41a8800b0afa05144d08a37147a31f42448421190d07be00581b184620dca068c1b1180604b463a8337005a002c0f78ce501a21d0c3a781f919ea) (ReplayFast.packedGroup 6 0x4c1248d75038a1d6c0a18e35214601040c080b701d206e407641c58626023c13c827119220f4c0d581ad00aa38d41788b2c829b0c4c047827904e206fc82490a3029a38d46ba82f1028625c41518a1a8387052c20d40d1845208d474380d11ae906fe0df827104c209e413b8e8b1d7a43ac6d841bf9d62097c13a82731e1e3d748758de683730b3412a8026836344046df41a58dbe033a065c2b505722d92034c069019506663bd87810db9064613a82651d3100660e98018816702cc16a4189828608d44d9417986ea20b2074c06100be00ca01bcecd006e0ba41038f42806f00dc1ff87ad01d203d4184831b0ca23d0a0b9cf8f111e136c1b9416d89b6399c26284d51f1204a47c6416781ba021a0b2c1650296051471541659ade051c6ae4005800a2d720a9c0050575052600281ec825f0014337412d800a1f1a091c0050c09047600284b2823700142e640f9800a03e208cc005051504360028ace820f00148b1408b800a022a078c0050cb503be002865281db001452a40e1800a0f32067c00522dd02ce002865c8113001487a4087800a0622042c005020d01760028b6080ab00144144049800a1792023c0051fb500fe0028178807b00147ee4035800a1c5a019c005038900c601885210a362c5a018ca130a2a285200cc1a30d6d002e23580530fa2124a004cac9062d0016018804900ba002420f800b000a03c46408119190a32e41378c6c800b002c018800522ca324a002c00b0afa00c40028009083e012402e845b006615e421c80f1006a32040d88c8507f613f4043846b0f5a1ccc3db84090b1a0faa005c2730013001402480090016319c60d400b800a01740248031001634e420f803d18b2315c221846b007e042400c9178807f00140189165187d00f60b985e70af212dc2b84035800a012425d81b080130024018841f02e6179c69c803d006a12bc02480390076002c389837322361eb4074803f1a46088c65481e900b603d406883090ca2011c66a403f807a012401c911b0f5a03a439981730bce34e401a84af007e34c402a8393195501560b985e7095e34e469880310076002c38981e900b603d406883090ca2335c023c0fd073900fe01e80490072446c3d687b70e6605cc2f38d39006a0644018803b00ba110c23586d1011200fc8898c98807f01740248443007a00e488d846b0f5e1f3469c803500621c4c0e180d11fb200c40b985e7032200ec02e804900163f84064843b092500d602485bd000a0174018800b18b2107c221803518ad00f60028049006200f42db85b9007e30fc0868c62807f00c40b985e7032200fc1228fd52062354a01fc1730bce324c61e8c96807b00c420f8d390076001402e804900161c4c01e80f501a20c2401f81531902321461f81b107f211ac3d680e90f6e19440448c7118da03f404781cc807f00c411f9016807b00c420f803f007a03c4640403f81e231a201ecd3901e201740248153190a0fe47f986d0801300c40049165183d002602e80490062002c2bc857d0b7a002461c84391862107c2218c2f006b0d9c149846b00331ebc3e680348013012401c85bd02e6179c0028c1b095e30d402e800b0af2116440487b104fe1fe46148c8d0326033c61d4005800a32e43048d39001233246108c38801303c40028d390c1232e46368c9304de307a002c049003200c420f805d001234ec69684430009002600480ef0092131c01b805d0062002c0b985e7007a116422d84431a6e30c40868c3d02a605ac8a4911a807b012400484c70062107c01b800b07f61eb43da87330fa61d4c01e8d1f03e60e4c8a88ced1956081c66b403d8016012401b8009098e0fec3da87530062107c023822103e6001467486b3007e0e3c640400580920024263803707f61eb43e987b70e66017427e846b000a0aaa004c0190062107c024803700ba0fdc00581730bce021401e85b720521eb439987b700aa02cc82c8d231a6211ac36885fb000a0fac657811b001203d466d831b19ea311c1d540b380aa012401b805d007a40a43d68019010a34ec6a680b30371015600c84291a72015466582631875015669c8cb902e6179c82c8cc504c630d201ec01902e6179c02a8123007a41643048d4680ab0064042804900aa35345478ce101661eb43d540b381da017400c8031083e34b4235800b0e6603a43db86d1000a32d405982c880ab00640428031083e01740b985e720b2348c6a3846b01c21eb439987b7000a015408d8cda800b16442c7800481c305cc2f386e300320214024803707f612dc070411b81da00c420f8d2300ba002c39980e90da20b2465780b3861203d201ec173007a179a042c05d009205cc2f384590886059401ec12320b234c200cc05d009202cc00c844302ca02141be4019803201242dc803709b60ffc3d687b70e6615f4018841f008e088402e800b0af20154042837b19aa10e42df837d02361b4401e8c9d03d6182c2f081710c8e2684352906880ab1ccc2be8031083e011c02e857b0af20b04611837b1a4610e41be86d1195e016c0eb8cf5045e45946454019809216e401b84db07fe1eb43db8031083e15ec2bc805501660064042811b1a7230aa08dc05d090215ec2bc837d01120cd423583a0810b0124005812c8033015402485b9006e136c1ff87b10ff21ed43a987ad01d2002c0b980190c96)))) (q (q (ReplayFast.packedGroup 6 0x71436a89b30bc2013c0298f1902963c3c11e89bd10223fac4fe8d96805b097c138841f1e321b4477b80f5047e178440880c71fd500ae02280a8801702cc06480b5005a01dc06a81df205e0f8435a80fd2306002c13082791aea3a6c04b90c7011e095c77485a712ea088411e8e8700ce1b6c02884211dea3b642dc84cf19e5002e01680fd230601dc06a80b303be0f8435a80c9016a35c476682651d1a025c863808f04ae3b142d38975044208f41ab8e8300a2002c21086191d81002e6b880c9034e3b1c05b8643088e3f3c3068e2d1d8200ac20c800b1d8503f606a81b90165035605980c9016a00b403b8ad9044208f42f985f501aa071c0f1826104f235d474d8e871922025c863808f04ae014477485a700ce108420e80d701ba3b6477081e1005e2ebc037873f0e8e1ccc3da8fff072628ac27d8eef1dea021426f905280cf35d4743805100263bac34181a7016e072476c804508323b8403386d1004e1efc07e874703ce38d20f1c1c7005a3b341328e8d012e3b140f184211d8211340f041e3805a071c76682651d1a025c7628ec7088e07820e3c02d01662b642f980d500ee08f411080c9016a43ac0e382611ad639fc02881e3084204dc068900f03c200bc749844b00de3a643a386e30f6a28ac74e41e3805a02cc56c85f301aa43ac05a81c704c217d403d81a70f96078c747841916ce403c23b813703c23a4c82784450c763a6415b856d0715078e875900f1d26110c0f0d217056e0a9459f41c7805a02cc2f980d521d617d403d8077047a088406480b51ae23a0c74680510512071c210841d01a23b0c01791ce838f3b1c0e38ec10832403c761847702da2a6428c8b4a838f0144017806f0e7e1d1c31487b5041216143fe8443201e3b1206ac0d502a102ce05a802d00ee26ac110823d0bea05bc0599183038e098413c8d751d363a1c04b90c700a23ba42d381d31db200bc0e48eeb083a3b840f082a3057227420f0c05100de475c39f82a503e9072606981c883a701148c741c9805e110c03786d50e8e16e43da8ef507f612dc50641c7816626ac2fa816f00ee08f411080b5005a35c47418ecd00a2099474680971d8a071c7638421083a3b04761844d046e18343d682a303e9071e069864323ad02ce4d58077037a17cc01680b3037e054205ac02d00ee091c0e4826104f2071c05a81df205e0f8435a89750c4638c20e4c077048e00b40e380b503be40bc1f086b50c4625d48c18ecd218e176a05ac0b5038f01dc12389aa83033b34132807f1d1905b6762846b1d8505460a8826104ee36b2068cec104c23a3a059c60b04b2439c00e89ab016644e2016c27504be09c403b81810392074c110824706ba08f42f9802d084210740e38f791efe3c7c6c78f030b7a014c2ec90c70b4e0344064902f19e61a1c2678f8e81a3097c13a82711e3e431c2fc816f01a23e3c29786da81a316f41f381e102da28ac1b986690f5900b60e98077047a091c1108181039209d413881c5012e43ac7c28f871b1e3c0c01680d301a1071612f82710f9635fc06981c483a701dc0c081c90792074c80690c70b42166430980470bed074e03b818104ea097c1388f1f1356077c81783e116da1ad47f541c984e609d4138813b1bfa439c30585bf003a096489c80b3205e26aa059c35d06ae01ec05941c7837206fe50580aa81670f2439680b314a506e6817813681cb077c072418184ea097c138807703722b641108247047a17cc2fa8421083a06f40648181037e43ac8638d8f1ef2169c4d285bd19e612dc267868b1f1d06fe78f8d7f1dee3c5c0cd80510b7a33cc25b84cf0d163c820c0c27304ea09c40c0813a837309d41388077037e06e456c8221047a06f406481c5012e43ac7c28d8f1f0e3c0c01680d180a201bc39f87470e661ed43688f7f083203447bc41c584ea097c1388f1f0f9635fc77b802d00a201bc39f87470e661ed40e18f17201e106478d86d11e31070e8bc8443201e3c6a0dfc1b901c606f20dcc247016a263a068c44322f101fe01d918e80ef01dc03f80d1038503564e2918281a301fc55580b480ef01fc55580d500ee06fc13a8273016a03442f9818121d609d40e28d8e830327146fe40d181a201fa05ac08115b101fe06a8077037e26ac0c0807f1ae217cc2fa81bd20922a1c89c91831d9a431c04785a7214638b40a18687016a0be4767407f830226ac06a807f0be606f48248a871fc244e48c141819356035403b827504e617cc0de9049150e44e40558dfc81ab03540c080810372070e03b8d711556070c0df4181837201dc7468263030236ca0dcc07704be03540df81b9010235fc0e2caab038506e60c0813a80ef07140dc8aab04c209c403b81bf0102070c6b541c581a206e613b826104e201dc6d68181837a41240554077a16a01da0a6cb43054a2eb203bc07701ab26ac068caab15b101de189808f04ae431c2d0900d037e09c413c80d1012e0f4c2fa814d01922aac03b82491aea03540068041043e38d418482f102860d543ca87450001035613c82711dd20c4c1e980d5017a084c032806108fe3b840c080890159060606e8eeb08d62e845c3833f14b903560098027043e058416680b680ef023c12b90c7002600ec03b80d5030202da0a6c313011e46240a6418183722f2a0a6c14d0626023c12b90c70b4209e41388c91037e) (q (ReplayFast.packedGroup 6 0x3b1c029841d1d85001e015800b000602fc064805b006e00b41e7826104f23a6c6ba8ed9051e00bc030800700c6015420e8ee1028a014c036873f0e8e1ccc3da8a2b14863bd42c28149081e13ec105406381ba02ca003c061006e09e4015802d04c23a6c0478ed900b6002c00180bf034e02bc0738eeb03b602b487d80070082110c22b8ee91de62e2c128837f03ae3af40b283d314c50186016802b04f23b6402d8d75005e00dc1308e9b011e002c00180bf01920f3c00982b300c205ac0ed80a301ce125407d808d00aa1074770800109a205145d78c9f030a1d0c074874f004e03ac08b4061856600b401582791db2016c6ba802f006e098474d808f00060324056841500820154030849501f61074770800109a205140298baf193e33cc39f85850b721ccc2078ef509f613f477784df036d01866ba80c91dd61234000402b8016000c00ac6f52165001e55e839f1739000e01b800b0056000c0e9807c800700ac02d8037005a002c1e780ab02d600540328055083a018c1588061051e463c014806704f235d476c8ee109a205140038c9f0b6a16e43a18ef50e9e0524001906905e208f475e40679ae23b3476085b7000d018e015800b006e019420e801500aa02ac0b5805b005a0f3c0318061051e463c014806704f235d476c8ee109a20514029806d0e861d1c3a787b5000628ac52182f11dea16d475e8149047a41a2033cecd1d82187c226862108c63b144f691611d9501960208086800f13440a28a43013a1ed400380f280c301f40054055805a38d413c8e2c802b00dc015800b002606fc0cd8811042201f414685bf002900ae01b800b015600ac02280a922d21bfc03d907d0bea2042015c037015600ac02d802d00160f3c030826104f23bac74d8d751db2023c146918f01a601540068e3500c6110c22b8ee91de618545c590111ebe209c12885691dde0dfc26381d72092047a031c9d9056e0acc4e58997047a4122030c037015600ac0168ec71d9a018422c8ec080c300b402d8d7100160f3c01b802b1d9a0994746828d00aa38b40478ec701a63b042db81891d6208f43aa881103ba41f4044872f12ea0972000c1450f56407c000402ba16a1f2c00580370a7e2dc4659802d22d200ac068805b00c6098474980611ad5018e6598d711d8a0186069844313aa276202dc0370016029401b803b0016004c02d91ab00c600dc005808300b7019413c8037007600b400583cf0026016c05a80bf01b2020420f90ef00c2023c03380271dd63b8404280711dd211ac05b82b70566284457b80f5218a031c4fb40b796260abc5cf902f16ea0e9c5ea40b5806e00ec8c7806180ca09e4130802d00162dc474d80610f95019603280370016029606d803b010f463c03ecb71092d019601b802d00ca3b341328e8d011e00ec005801300fa021c031c0bf01b201e46b9829b004e05843838062810f00b401b8065030101f601b802d00ca3b341328e8d011e3b1c321803b00160f3c009805b051a009c20f80f5016e43bc76190c5026603648168085192a3b240b68bd080e3023c30a8b8b04021102032c02d1d8e00dc00582870846107c76090ef1d8632cc762816d088601940308e8280cb1b443df87b90e7a1f3c0ac82b10566124a030c5bf0bc203d411f85f7018e27a201cc06f0daa1cfc2c28368806f00b40a890b5230500b6005801304e2097c13a8273005a37f478f8061017e00dc781829b0446015c01c817e80c706841bf4039817e0a6c383808f22e23c0c06480391ef201142108423034e039c6c7837f03b619648108f8f111e26da01cc08f1e06430406482870b7a00e40318d8f00a21b54037873f068618a47c2815908863dfc20e8f8680c7036c20f8f871efe05643bb87bd0da201c201bc00b00c202fc13a827104be00b478f82731bfa023c01b8f79008a108421180b4806f0a3c06483cf006e363c88f80630b7a10747bf805319e6133c26884bb1f1e399c7c4814904cd018e01b911f1b1e02fc0d380e703b63e1c2de828f017e023c031847b0ef211f41298065015a404402086cf1cce0dfc35081d71eb901c607d8f8480c7032404780ad01f601047c28e67088626ea01bc5bd051e02fc04783cf0076016c06c81cd010e02147338f89014a131c11780371eb9018613a827104be00b478f82731bfa002c14380611e06088c03184211ef201fc6c78039083a3dfc0ac8a990eee1d143d980710a2e446a031cf8700c63c0c111808f0b7a01fc6c7805101a61b5422183431f0901861e7828d016e363c88f806108423de42de841d1efe014c05580550552399a030c28d051e02dc88f8d8f079e3e1c030806383a63de2030c0d300c6023c221845701563e147c680550c2a40445c58f5f04a24584030856906fe05242e0915e80c716f40478109136601f402a8062816f00ec11f8af0816b394c07340b3808202360b3808d01d102962638373006e0bd47ae406182e6399a02ac08f00aa061c030808680fb029485180111cce223c17a82e91eba1ce47a1407795c20adc5734067811e0c7414780bf079e004c01d80d900fa0584096813302022bbc82b8b6c805b42d42df800b005a013e37a8626805b16fc138813b00162dc412f804f1e2e125c016404f80563f9c8b4402d8f96097c138813b00162dc46598f1b0b7a070c22187ad0e6600b46bf823101a6) (ReplayFast.packedGroup 6 0x355c03d836d047a083410d806903320adc00083850296002c0be809f0c3e157c3548e230262006c37380d0808308e41b685f500f5000e04085f5021a01ec1b6820f041a08f411c9169210a02fc1e7815d0442032400083850006120421080dd00c6070c005817d083a2f2c0378041056e082c0ec81b30abe280a020ca630c3e147c75e8f6712f2362a001c10d00f60db4106823d047245a41108003008201140e1800b038a184429a8411091a082a0e2c1990c3e12347cf8e730d423baa0e1c16504ea031c888410d8bea106c08685232331050e06281b7028601f2017d0e7005e2b7c05d8032836306c413a82731c45057601082a502b9070610d81bf869605b2011ca0314ae28b40118a928343184c0d0415d80420a8449340758d9e47ea01bca7b006e0574131807483731bc412f82731ba106de0db8f1504be3af20dbc275069906d67f0808f075a095a0a9c03b238e054a0d7c5c7193505a615981688357022c056401f80420a9400f41a984c639fa06ac0d504be09cc6e741a186f209620cbc1af0382037a0c8c91d031306244e382a31675062615c82a5134d05ae54d816a830f484415c82a5135d04e609c82b3053e06045aa8aa516a63b5c598418183022c220c2c823054a148c5114181853e2d120bdcb47054a2f220b9d1df05720a944b7416d9346433209dc13b219a477c0878ad482d726fc1518b3682770ae41528988827304ec09c4169853e476a0b3c2170225058603e80c5028a05360a682a515262a4452b8a3d123a29320a6c14d1435057e09b80c500fa05140adc15914de2a4c5488a3d1dae280a0acc2a5144628c45178a1b13e2187c6da415183aa148c5a38b570d262d420a7cb2f021e2a8a0a6ca2f143a28c448e8a1e8293282450b413b82762a7c5938b29230a36d209dc2a515b62a5c5608adc82732b441528ae6825b017c0458168821b0adc291814c818b11d413a91ec80bf037406b803280930004062872d0dbe0f3c14b8fd900be0122062cb6d090a031202dc3ad015500361e780bf0962077c8018299021a00340c1805a823f19b409840eb81d60ac41598980822f18e415e825c80d73af40358e5c82130dd4080cfdf0eb903f6862875c81f70ef400040e18e560382079c4151ff101de03b82af05662d92075c96d0572285a024c0490439036612f82731ba637642258dce81ab2b34747406580ca136426b8fa904ea3b6a032c19100ca3ee2068c82b176102163328085094a04f2065d0850dfe467a053d041014d031e0a581471acd02de70b81471aa902a66f9809d05da3cf413d8dde814b187c05480a4816b014c291868e816702cc13d91108167385c6ac40a98fda39c2052cda11b5211346d2409d9b3e09ec72e4095812a135c26c8f68812b3d9426d8f70811b02346be814504c63562049c4d109a613347d3408d9b3e098c72040899e5226c2043c20b0572301c112407f80fe0a5a041c8791f5900e601c897080fb19f42aa40718cf20ef2037cf6b04ea3ad2036c14f241901ae1748f3c80cf0d4c6cc827b1c69019626d84d91f4901860498296808702143324039857228f201bc25f04e6057a017c377012a4002016c9db0efa05d2008cc6f21090006000812b00020044021904900ca00b42e29165037a42c4017402d80ca00440219049005a00042e291650bea42c4017803700c200e2032c00100ab171481c40438486000201bc5cb00aa3f9c14d402fa316461a008c02d000200dc2e282430bea2aac1ed83dd00f606a40d581ad0dfa1bec14d8329207204e40078011008626c40174043a2e2096c1bf85a705a900de01680010b8a090c2fa807b006e06f4021829700c2271401c406180a61a3c1a2834b019500de2fa807b0002090c8b285c5005a0db4025903902721bb48c5801103c2106c01b8581005e066c09b8bcb209e0b5c191403780c2025c4e2803680c309dc13c89c50072052c6ad404380863eea02dc9d3231500b6016800080ab06d40d68c1d032d00e601c827904ee37c2017c02f04c209dc6e5405380a60adc503405392ee0ae4531405193d625ea01ccde704f63d7201bcfe504f637d2017cde704c63c3a016c239025500ae0ff806b006604cc0764013843a056c09980328017296c15b8a6e800f3f9c14b40038152465c056400180b600dc00580012356000c02280a9015a02fc0154003806e002c00091ab00b600b40018007015602a40b5804100aa004c6b88e830456019a009c037001600048d5800700060d0c860805b005a0a1c13c8ed91aea3a1c7748013092e3baa009c22b0886034c01780510071001e001800b0002430402d802d050e032405f829b00f603dc00382791ae23b047418ec500a208ac30c40079db235d47438051045600bc037873f0bea18a410b815913de3baa001c0010016004c0cd85bf0c4e182c0bd400180b600dc016800b000602fc0008045000e0184766826500a63a32030c037008a002c05f805b005a098413c8e9b00a7023c056802b83b6108407340078dea0c82000c00b000602fc064805b006e00b41e7802b000e35c47668ec104ca3a340298001092a018c07d80551d8a11340a28a6e8003000c0648007005a00ac7668ec100a600dc1328e8d011e016c6b8800b017e02bc0738ec703b611640568b9d00820abc000805480a716dc016805b1ae2187c32182b30daa))) (q (q (ReplayFast.packedGroup 6 0x1b2c13640318792023c806811a8057000c56c81df0792007c0119017000201ec4ba8363058a431c859802b0142060c051813300be05a40b3402b800643ec84a802306c601ec20a8ad9079200041ec802b075e041c188875c8057000c56c81df00f60b140158138805f06947f5402980f24282012c14502e9008e011800313c625d48cf86ff03be0f240008025017e032c14d916904ba17841bb83750066040457740258046000c4f18975004a188c80b90c7036e00bc06d8028805f008c4f18003004a188c4ba90c7202e044c0ef919f0dfe0b14015c169042d00a6062823502960522011c023017e0f3c00180b1202e000401481db014206540c78183014600cc0098133053643046b980f70962015c7f3805106ea01dc01589e900d6184413a8421175d00ae19882b3026900a60118015004602fc00180b1202e00a406d841d21f600ac84284b1036e031437f805700f618f431c821d046a006486280308057000404d808f005617844e0821d218a00bc3ae402b81620a6c3ea870d0dfe015c01540298046000c0588001005200ec88990850e1a1bfc02b807b005705fc03886b68053008c001901700522dc44f48112805343ec00180010136023c0568045005217844e0821d005600be07083bc805700044ba810904b900a60018051004602fc0739017218203dc3f889e91b26184411a81348027178407480128047000c56c401ba40a069a005d01700fa051c0db40038006449c03d802b0036077c1e480010082090c12386ed001640141d6803680170104015824701c61bb40018357001600041ec823d0486449c03d801b03be0f2409285ed0be6108420e84b7009a008c01781370c4e066c8078ff101aa06e437281230d46036453d84f109f603fc090802922e61eb43998fff035236aa011c00303be00ac12380df01761bb41ab82430016449c03d83c90002008c56b85a70c2a046c351834f09c21432026c18502f50106001912700f600ac00d800b03be0f24000802500820eb456380810dda00de09b80368083000c8cf86fd004a077c893807b0056006c00580010bda020437680df026e02f456383bb15ae3a04124403782322b5a015c0010016063c079400b8006449c03d800b003600040158243048e0d5c071842100822b5c06a813703363fc41d786e505a613e401b8a7b2402133c1528b2e808300ac123800b0486000c0718421009a17b40ef80df0176462c3768357224e01ec00d83c9000207ac873825b04ae046c0c680670b4e0eb41ba810b0022129c351402b8006449c03d800b0036077c110919f004a1bf437d813701024274376918b01be1204210841d017614440158ad700ce086c03680970c061a844dc402b826e000411c8329005601041d6814d011a018e05b827b018d010600083bb07063fa40538126805704dc000809704ae0eb4015809d133a0a940528185168d00ae09b820b0c0605640a382148047000c893807b0036077c12182471c7a2b5a00dd003047e0db2008c02d054a00440a78174802304444f881151435002e00180111416000c893807b001608f41b68011000200ac1dd86e90dca008c21084f90035008e20a80110002000c005802b07761b7c37286e903be449c03d8247058a32cc11e836d07b20f240d386830a8206ac02284f9023a008a015c011000636140004023902601045ee40118006449c03d800b047a0db41ab8001048e090c0089005075a1dbc0b040218b8203bc34340118006449c03d800b047a0db41ab800107b2091c12181df0792008c3b783bb018a01f40a28021005610842f685f3058a05dc20a803500c61b9c077868b09e61a8c0b884a30021018e1e48177006a077c375804f01e21a8c0b885090c2e14dc096404f89ee204c0ba402b8016090c12380c500fa051400181df0792069c3418113110e14d2011c003224e01ec005823d06da091c1218001075e008c240815f004610840008003075e449c03d800b047a0db41ab83d907920e1404d808f0236431c04b8377019e169c36d805f0d46142485284f70055008e001800b048e090c0ef83c9034e1a0c4438023018a01f4195811280430084152888a8047000c0ef800b048e039c05e83c90d06022c0d38001075e449c03d823d06da0d5c1ec838503d6026c08d90c7012e0dd406785a70db61a8c0118027008a429421385750a0a13e4015c813240205d415281508047042c253801b80824802008cfaf0c2d002e001912700f6077c1e48001004a002c05f8f0d1e52032c1b69169047203d410780af0022108400d8183075a028c019915d004e1b6c08184f71026070c0ba401b8016000c794912700f60db407a80af084200040ef8011041e084411c80cb1e1a02fc8cf86fd004a0f241dd825306ee00cc20a813d038605f42f9841d02e2142c51984ab0cae15dc0ba8a010036025472d401b8d52024c73d400b8102000c01281df0002190402a82490bc2002c0508183075a028c09b876f0056050c06b80c10a6a044a005c0550006009489381370386002c240815a80170004001809903be00948cf871900aa449c09b81c30036092437e83c9034e1a0c443800b064e0dd429a815e8037008c00d82a51462287c0e785610c3a2082020c2a50559006e01182a513e1002e2f080ec8007000c2df804f0219000e04085f50006043405f917f0082) (ReplayFast.packedGroup 6 0x4ac56b80eb079e03d48d7805d000a019c007810f0236261c1d681168043002c00080110026008c00a812b003215fc0d8800313160d64075814501a6019c0c982dd103243044cc81f1045640aa00cc023002a1cbc80a81ad0022004c095800b0436000c07581570296051c2908d5700ce266c83385ef0bd2006431c829a802b00440018662801700440018001202e008400983cf00160c3400a807d00460f5c0a980c5028a03aa00ac00100060f3c047809b008e0a3c14885651021002e00a801100060004010801300461cbc80a80eb035a0f3c00b808f2356002c14c8ff713f9005600880030002004c07583cf202e450400a81c2804700440018810804301ec008901700060004010802307920f5c0a9801322d245040758025018a051403e402592ea000c000805b22b9008e0088365004301ec00890170006000400983cf22d2450400a81c301d500560c581528027004400189aa802317d40018013002208f48608243002a125c4ca90f1132a148c29a40158026004403d823d052e000c0e98013002208f400190c1092e004c00a8f290bda0f3c000801100f608f414b829b0186046c00191410be6008c8ae85a70d460f6409790c1048e090c21385050042013c29180248043008411d868a8047004c1e78001002201ec11e82970536030c08d800302ae094c0e880868023004401180150006086c0448012804b43c43fd402380f6004c0018023047e01fa011c0110006004c00a8f29136206dc000807b22d245040e180250072008c8ae85a705a601ac13a8e9f0f120b0c15c8a568047000c02d8000802b000c05a401180f6004c00185c522ca08e4858829b052e06b40dd80231e52405437e872d002a012c4d880030002004401c80870a1e05e4054868909be0672012c003149a0ae44b94023a2ca1714858800300a600448b282390029007e00181bd00460002009c5f50026091c8b2801f0036086a00fc0030026091c8b281bd000200ec0da81b70037000c0b781bf02e5004e00181bd00360d740b980250026009400181bd003605cc2f8835d003d009600181bd003605cc2f8835d0e4e17ac00080250492070c8a08ff7002e27f410f4025800606f4397815718ee2a9c06680910d6e072c38686170345006e00181bd0792000400d802504860f5c1ec8ad7004e40141d7811904ae06ec007803d0276019a013c00302da05bc03d81bd0792061c010811e804b006c001816f02e6070400181730036171400fd0b10021006e001816f037a000400d824306ae05b4186816b003e01f409d8023a00a0eb40c88186803f0004001830d02da05bc0de90c70ede16642d383ad075e1a1c09d81870cda04fa00dc00302e6000c00080150472070c8a0808f018a052c0db4015849245ac81c40139aae052c10d401180c602ca004c0ab000700040018009001a004400a8ad880230f244f1872f0d5e006a006c5bf0c4641a437087d507920032004c00900060044009841f004602fc212876101ca007a011c0090026459456b80110006000456c81a10792077c4f1872f019e011c307918d1681004e00880090006038c37680132006107400fc0730049004e00481970022000c0008ad903be278c06f86550d5e02ec56b83c302350046001897500f600240089165084a107c56b8013017e0a6c2f080fd20b9004e004800315b22f340724011800625d403d80090192038c210841d092a004405f829b200610f483480510b6a17142e080591372355c036827504e608c426791b91c1d0046001800912ea2b640ef80df179a04ac56b400d805e188a004c009002a0042004c0010006008c0088013017e002401483af004e35cc440801f051e03d400640298002000c011801100260024786901706ca1acc357801f0e0e015c31f817f22b60ed403b835f059e199409489e9160210748628025804a0abc1598ba8803f0f3c842809b008d004e78680bf079e076c05081830146004c019912502660d7a004c0111e1a02fc1e782870046000c80b8001082a43ec07d81df01e60eec01386b30d5e220440c829b235e46ac25880f70e0e015c0bf8033015a0dd43328085027a141c01d8045003e13ec2558029056600240168e3b04563592014c60716324764525808301260afc572402780f645a405f83cf00f60d8c14d9085063e046a012c025056e27d2012ca0f0a362be200fc4a90ae90046011800300022b641e483d900561abc008801b824642ca008c00302c62b64012900501e60004011802b0d5e00c480b807d0022051406d80c4802300ac001801f15b20f2401186af0d6600040188025200a03cc80b807d002217a42f7803f017222041d7841505a243ec0ef801b02260104060819f010a221a012c0010046000c56c802b0d5e00c43599017026e00d40ca818f00fa009c21080db09f2019401280c4804f00ac00180230d66000456c86af006204dc01a818f0bde405c03e80a30142077c1e4801f022600a401380370e0e0104060819f020a010a020c21705660a7c5a48483030100de0018ad903be0f240008385008e0b1435c82170a6a0acc14f8141169206043648b54806b04dc000802300062b6401586af0062220435983d90792007c80b80f3077601f40088037006a010421084f909ee15d47f480748083105400d83831fd20b5427b85a30832417c23c40378d9a)) (q (ReplayFast.packedGroup 4 0x3c003800300020014006881113561cbc80a81ad1fb21c3424286e50d6d001e0028009001608fc2df800f000d002e2fa80030012091c00080050b7e004c8b2816f0036107c5758087218a05ac005830d002d002e001816d003e04ea004c0050b7e00042fa807b002a0024005823d052e01841d791388017005400485f500f6003c7ec81ad202a1cb409b8004801300541e485f500f6004400285bf000600041c2817302de004c005832d07b20d5c0b5816d003e04ec0048019075e062409782c30efe1e2c3c2830304be09cc6e44019800605b400080050b7e004c0b781af13ba061a005c001000600142df80130bea05bc0b98011001606fc57540179c82097c715400b8002000c00285bf002605bc0b9816d061a0d2c0054013802644e200ac5f500f600440018001037a014c0078fd9052e030c11e820d15da2bac8a0800a8027411c1d781bc8023001400186550472307400785f500f60a5c0b9801b00aa0232007d0b50009002e6be825f02c9001600983cf0002008c00c83d7002a0d6400580110256000c07580051aae05140338ad702ae1abc007829102aa46bc00b80f900ae05fc0108521132a266c20e8a32802f005c89282dc801f0f3c08d800f002e007440c81e4800b00440018015004600644c5835900020f5c357800b0026) (ReplayFast.packedGroup 0 0x1000600142df800713562044006800f00120d647f380488013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26074 : (runProg 6 (evenMask 217) (s26074,get4 s26074 0) p26074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h48 h76 h86 h88 h90 h100 h102 h108 h112 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3842,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,(R Z4916 u76 76),Z922,Z922⟩,⟨Z1737,Z5982,Z1737,Z1737⟩,⟨(R u49 Z2717 49),Z6993,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4094 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u22 Z1095 22),(R Z5040 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2030,Z6200,Z2030,Z2030⟩,⟨Z3005,Z7176,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1308,Z5267,Z1308,Z1308⟩,⟨(R u44 Z2193 44),Z6496,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3251 127),Z7341,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z702,(R (R Z4748 u76 76) u120 120),Z702,Z702⟩,⟨Z1497,(R (R Z5585 u90 90) u120 120),Z1497,Z1497⟩,⟨(R u48 (R u44 Z2467 44) 48),Z6791,(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,⟨Z3553,Z7704,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,(R Z4955 u76 76),Z970,Z970⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6044,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u22 Z2773 22),Z7026,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z275,Z4140,Z275,Z275⟩,⟨(R u24 (R u22 Z1184 22) 24),(R Z5088 u90 90),(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2108,Z6248,Z2108,Z2108⟩,⟨(R u127 Z3063 127),Z7216,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4524,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1381,Z5301,Z1381,Z1381⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6576,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u63 Z3268 63),Z7443,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4783,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u22 Z1515 22),Z5730,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2530 113),Z6891,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3596,Z7757,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1010,(R (R Z4978 u76 76) u90 90),Z1010,Z1010⟩,⟨Z1923,Z6106,Z1923,Z1923⟩,⟨(R Z2855 u120 120),Z7070,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4244 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1235,(R Z5175 u120 120),Z1235,Z1235⟩,⟨Z2141,Z6316,Z2141,Z2141⟩,⟨(R u127 Z3151 127),Z7238,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4638 u120 120),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1405,(R Z5461 u120 120),Z1405,Z1405⟩,⟨Z2345,Z6652,Z2345,Z2345⟩,⟨Z3352,Z7580,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z754 79),Z4836,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5805 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6915,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u22 Z1078 22) 24),(R Z5006 u76 76),(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z1940,Z6156,Z1940,Z1940⟩,⟨(R u113 Z2956 113),Z7119,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z401,Z4364,Z401,Z401⟩,⟨Z1292,(R Z5224 u90 90),Z1292,Z1292⟩,⟨Z2169,Z6448,Z2169,Z2169⟩,⟨Z3218,Z7263,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z656 79),(R Z4724 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5530 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u48 Z2364 48),Z6735,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3460,Z7644,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4883,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1656 u88 88),(R Z5860 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6962,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R Z4922 u76 76),Z940,Z940⟩,⟨(R Z1786 u36 36),Z5992,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2732 113),Z6999,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4104 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1130 24),(R Z5045 u76 76),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u48 Z2038 48),Z6210,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3014 u90 90),Z7189,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4458 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R (R Z5282 u102 102) u120 120),Z1341,Z1341⟩,⟨Z2231,Z6508,Z2231,Z2231⟩,⟨(R u127 Z3255 127),Z7412,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z710,Z4753,Z710,Z710⟩,⟨(R u22 Z1502 22),(R Z5605 u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2511 49),Z6818,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3572,Z7721,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨(R u24 Z975 24),(R Z4960 u76 76),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1871,Z6060,Z1871,Z1871⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7038,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4156 u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1190 24),(R (R Z5106 u90 90) u102 102),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2115,Z6260,Z2115,Z2115⟩,⟨(R u44 Z3087 44),Z7220,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4544 u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1392,(R Z5311 u120 120),Z1392,Z1392⟩,⟨Z2300,Z6596,Z2300,Z2300⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7466,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4802,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1519,(R Z5740 u120 120),Z1519,Z1519⟩,⟨(R u113 Z2535 113),Z6899,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3619,Z7768,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1017 u88 88),(R Z4984 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1928,Z6120,Z1928,Z1928⟩,⟨(R u49 Z2920 49),Z7081,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,(R Z4316 u90 90),Z353,Z353⟩,⟨Z1259,Z5186,Z1259,Z1259⟩,⟨Z2146,Z6344,Z2146,Z2146⟩,⟨(R u127 Z3162 127),Z7242,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4656,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1409,(R Z5485 u120 120),Z1409,Z1409⟩,⟨(R u48 Z2350 48),Z6669,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3403,Z7591,Z3403,Z3403⟩⟩,⟨⟨(R u15 Z759 15),Z4847,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5814 u102 102) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),Z6933,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3686⟩⟩,⟨⟨⟨Z158,(R Z4056 u76 76),Z158,Z158⟩,⟨(R u22 Z1082 22),(R (R Z5022 u76 76) u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1944,Z6172,Z1944,Z1944⟩,⟨Z2969,Z7127,Z2969,Z2969⟩⟩,⟨⟨(R Z405 u88 88),(R Z4378 u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1296,(R Z5233 u90 90),Z1296,Z1296⟩,⟨Z2179,Z6460,Z2179,Z2179⟩,⟨Z3223,Z7270,Z3223,Z3223⟩⟩,⟨⟨Z669,Z4732,Z669,Z669⟩,⟨Z1452,(R Z5541 u90 90),Z1452,Z1452⟩,⟨Z2381,Z6747,Z2381,Z2381⟩,⟨Z3467,Z7651,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4896,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5886,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6972,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,(R Z4929 u76 76),Z950,Z950⟩,⟨(R u100 Z1796 100),Z6014,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2743 113),Z7008,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4116 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1171,(R (R Z5054 u76 76) u120 120),Z1171,Z1171⟩,⟨(R u48 Z2050 48),Z6226,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3018,Z7193,Z3018,Z3018⟩⟩,⟨⟨Z472,Z4470,Z472,Z472⟩,⟨Z1362,Z5286,Z1362,Z1362⟩,⟨(R Z2240 u108 108),Z6536,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3259 127),Z7425,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z715,(R Z4770 u90 90),Z715,Z715⟩,⟨Z1507,(R Z5650 u120 120),Z1507,Z1507⟩,⟨(R u49 Z2518 49),Z6838,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3578,Z7733,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3915,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z982 24),(R Z4965 u76 76),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1886,Z6072,Z1886,Z1886⟩,⟨(R u63 Z2814 63),Z7046,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4184,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 (R u22 Z1194 22) 24),(R Z5135 u120 120),(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2133,Z6280,Z2133,Z2133⟩,⟨(R u116 Z3108 116),Z7227,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4552,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1397,(R (R Z5428 u90 90) u120 120),Z1397,Z1397⟩,⟨(R Z2317 u47 47),Z6608,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3317,Z7484,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),(R Z4813 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1536,Z5752,Z1536,Z1536⟩,⟨(R u113 Z2539 113),Z6905,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3637,Z7806,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4016 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1063,(R Z4990 u76 76),Z1063,Z1063⟩,⟨Z1932,Z6130,Z1932,Z1932⟩,⟨(R u49 Z2932 49),Z7098,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z366,Z4328,Z366,Z366⟩,⟨(R Z1282 u90 90),(R Z5208 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2151 44),Z6408,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3177,Z7249,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),(R Z4682 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1413,Z5501,Z1413,Z1413⟩,⟨Z2354,Z6700,Z2354,Z2354⟩,⟨Z3418,Z7606,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z763 15),(R Z4856 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1606,(R Z5825 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2577 113),Z6937,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3696⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4068 u76 76) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 (R u22 Z1087 22) 24),(R (R Z5027 u76 76) u102 102),(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨(R Z2001 u47 47),Z6184,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2984,Z7150,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z421 1),(R Z4396 u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1300,Z5245,Z1300,Z1300⟩,⟨(R Z2183 u108 108),Z6468,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3232 63),Z7282,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z688,(R (R Z4737 u76 76) u90 90),Z688,Z688⟩,⟨Z1470,(R (R Z5557 u90 90) u102 102),Z1470,Z1470⟩,⟨(R (R Z2396 u102 102) u112 112),Z6753,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3495,Z7684,Z3495,Z3495⟩⟩,⟨⟨(R u22 Z875 22),(R Z4906 u76 76),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5958,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2688 116),Z6980,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z965,(R Z4935 u76 76),Z965,Z965⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6028,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u22 Z2766 22),Z7014,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z247,Z4130,Z247,Z247⟩,⟨(R Z1179 u88 88),(R Z5059 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨(R u127 Z3049 127),Z7198,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z482,(R Z4504 u120 120),Z482,Z482⟩,⟨Z1367,(R Z5295 u120 120),Z1367,Z1367⟩,⟨(R u48 (R u44 Z2248 44) 48),Z6556,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3264,Z7435,Z3264,Z3264⟩⟩,⟨⟨Z719,Z4776,Z719,Z719⟩,⟨(R u22 Z1511 22),(R Z5705 u120 120),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2526 113),Z6884,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3591,Z7744,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3980,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1000 116),(R (R Z4972 u76 76) u90 90),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R Z1918 u102 102),Z6096,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2847 127),Z7057,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4210,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 (R u22 Z1198 22) 24),(R Z5159 u102 102),(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨(R u44 Z2137 44),Z6302,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3124,Z7231,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4612 u102 102) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1401,Z5441,Z1401,Z1401⟩,⟨Z2329,Z6626,Z2329,Z2329⟩,⟨Z3325,Z7569,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),(R Z4824 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1549 u90 90),(R Z5796 u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2549 49),Z6909,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3645,Z7851,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),(R Z5000 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1936,Z6140,Z1936,Z1936⟩,⟨(R u113 Z2947 113),Z7106,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z390,Z4348,Z390,Z390⟩,⟨Z1287,(R Z5219 u120 120),Z1287,Z1287⟩,⟨Z2155,Z6424,Z2155,Z2155⟩,⟨Z3200,Z7255,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),(R Z4698 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1427,(R Z5510 u90 90),Z1427,Z1427⟩,⟨(R u48 Z2359 48),Z6719,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3452,Z7628,Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z4873 u102 102) u120 120),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1645,(R Z5840 u120 120),Z1645,Z1645⟩,⟨(R u49 Z2610 49),Z6942,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4080 u76 76),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 (R u22 Z1091 22) 24),(R (R Z5033 u76 76) u120 120),(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2025,Z6192,Z2025,Z2025⟩,⟨Z2992,Z7168,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4412 u90 90) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,Z5262,Z1304,Z1304⟩,⟨(R Z2188 u108 108),Z6486,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7305,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z694,(R Z4743 u76 76),Z694,Z694⟩,⟨Z1482,(R (R Z5569 u90 90) u120 120),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6766,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3506,Z7695,Z3506,Z3506⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z4910 u76 76),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R Z1733 u36 36),Z5966,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2700,Z6984,Z2700,Z2700⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z925,(R (R Z4918 u76 76) u120 120),Z925,Z925⟩,⟨(R Z1763 u102 102),Z5984,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2719 49),Z6994,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4096 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1096 22),(R Z5041 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u48 Z2032 48),Z6202,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3008,Z7177,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z447 65),Z4428,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1309,(R Z5277 u102 102),Z1309,Z1309⟩,⟨(R u44 Z2198 44),Z6497,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3252 127),Z7351,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z705,(R Z4749 u76 76),Z705,Z705⟩,⟨Z1499,(R Z5586 u90 90),Z1499,Z1499⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6811,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3560,Z7706,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z971 24),(R (R Z4957 u76 76) u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6050,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7032,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z284,Z4142,Z284,Z284⟩,⟨(R u24 (R u22 Z1185 22) 24),Z5095,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2110,Z6252,Z2110,Z2110⟩,⟨Z3068,Z7217,Z3068,Z3068⟩⟩,⟨⟨(R Z507 u76 76),Z4528,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1388,Z5302,Z1388,Z1388⟩,⟨(R u48 (R u44 Z2261 44) 48),Z6580,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R u63 Z3269 63),Z7451,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4799 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1516,(R Z5735 u120 120),Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z6892,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3613,Z7758,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3994 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1011 116),(R Z4979 u76 76),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1925,Z6108,Z1925,Z1925⟩,⟨(R u24 Z2875 24),Z7073,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z340 79),Z4248,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1236,Z5176,Z1236,Z1236⟩,⟨Z2143,Z6320,Z2143,Z2143⟩,⟨(R u127 Z3152 127),Z7239,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z579,(R Z4640 u120 120),Z579,Z579⟩,⟨Z1406,Z5462,Z1406,Z1406⟩,⟨Z2347,Z6658,Z2347,Z2347⟩,⟨Z3355,Z7586,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z755 79),Z4838,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5806 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6916,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u22 Z1079 22) 24),(R (R Z5009 u76 76) u120 120),(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z1941,Z6164,Z1941,Z1941⟩,⟨(R u113 Z2958 113),Z7120,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4366,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1293,(R (R Z5226 u90 90) u102 102),Z1293,Z1293⟩,⟨Z2170,Z6452,Z2170,Z2170⟩,⟨Z3220,Z7264,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z657 79),(R Z4726 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5533 u90 90) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2367,Z6736,Z2367,Z2367⟩,⟨Z3462,Z7646,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4886 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1657 u88 88),Z5862,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2633 113),Z6965,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R (R Z4923 u76 76) u90 90),Z943,Z943⟩,⟨(R Z1787 u36 36),Z5996,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2733 113),Z7000,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4110 u76 76) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1135 24),(R (R Z5048 u76 76) u120 120),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u48 Z2039 48),Z6212,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3015 u90 90),Z7190,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z455,(R Z4460 u120 120),Z455,Z455⟩,⟨Z1343,(R Z5283 u102 102),Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z6512,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3256 127),Z7419,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z711,(R Z4765 u120 120),Z711,Z711⟩,⟨Z1503,Z5606,Z1503,Z1503⟩,⟨(R u49 Z2513 49),Z6827,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3574,Z7722,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z976 24),(R Z4961 u76 76),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1873,Z6062,Z1873,Z1873⟩,⟨(R (R Z2804 u86 86) u102 102),Z7041,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4168,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1191 24),(R (R Z5112 u90 90) u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2121,Z6264,Z2121,Z2121⟩,⟨(R Z3093 u52 52),Z7221,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4546,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,(R Z5418 u90 90),Z1393,Z1393⟩,⟨Z2303,Z6598,Z2303,Z2303⟩,⟨(R u127 Z3291 127),Z7472,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4810 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u22 Z1520 22),Z5741,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2536 113),Z6901,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3620,Z7774,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4004,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z4985 u76 76),Z1023,Z1023⟩,⟨Z1929,Z6122,Z1929,Z1929⟩,⟨(R u49 Z2921 49),Z7095,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z356 24),Z4318,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1260,(R Z5190 u120 120),Z1260,Z1260⟩,⟨(R u44 Z2147 44),Z6348,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3163 127),Z7244,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4668,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1410,Z5486,Z1410,Z1410⟩,⟨(R u48 Z2351 48),Z6670,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3412,Z7596,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),(R Z4850 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5815 u102 102) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2574 113),Z6934,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3688⟩⟩,⟨⟨⟨Z162,(R Z4062 u76 76),Z162,Z162⟩,⟨(R u22 Z1083 22),(R (R Z5023 u76 76) u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1978,Z6174,Z1978,Z1978⟩,⟨Z2977,Z7131,Z2977,Z2977⟩⟩,⟨⟨Z406,(R Z4380 u90 90),Z406,Z406⟩,⟨Z1297,(R Z5234 u90 90),Z1297,Z1297⟩,⟨Z2180,Z6462,Z2180,Z2180⟩,⟨Z3224,Z7276,Z3224,Z3224⟩⟩,⟨⟨Z671,(R Z4733 u76 76),Z671,Z671⟩,⟨Z1454,(R (R Z5553 u90 90) u102 102),Z1454,Z1454⟩,⟨Z2384,Z6749,Z2384,Z2384⟩,⟨Z3488,Z7658,Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4901 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5890,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 Z2682 116),Z6973,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,(R Z4930 u76 76),Z951,Z951⟩,⟨(R u100 Z1797 100),Z6016,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2744 113),Z7009,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4118 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,(R (R Z5055 u76 76) u120 120),Z1174,Z1174⟩,⟨(R Z2053 u36 36),Z6228,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z3025 63),Z7194,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z475,Z4472,Z475,Z475⟩,⟨Z1363,(R Z5289 u120 120),Z1363,Z1363⟩,⟨Z2241,Z6540,Z2241,Z2241⟩,⟨(R u127 Z3260 127),Z7428,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z716,Z4772,Z716,Z716⟩,⟨(R u22 Z1508 22),Z5652,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2520 49),Z6841,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3579,Z7739,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3974 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,(R (R Z4966 u76 76) u90 90),Z984,Z984⟩,⟨Z1893,Z6076,Z1893,Z1893⟩,⟨(R u63 Z2815 63),Z7047,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4194,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5146,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2134,Z6290,Z2134,Z2134⟩,⟨(R u116 Z3112 116),Z7228,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4596 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1398,(R Z5429 u90 90),Z1398,Z1398⟩,⟨(R Z2318 u47 47),Z6614,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3318,Z7488,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),(R Z4815 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1542,(R Z5790 u102 102),Z1542,Z1542⟩,⟨(R u113 Z2540 113),Z6906,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3639,Z7813,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4018,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1064,(R Z4995 u76 76),Z1064,Z1064⟩,⟨Z1933,Z6132,Z1933,Z1933⟩,⟨(R u113 Z2940 113),Z7100,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4334 u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1283 u90 90),Z5211,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2152 44),Z6412,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3195,Z7250,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),(R Z4684 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1414,(R Z5506 u120 120),Z1414,Z1414⟩,⟨Z2356,Z6712,Z2356,Z2356⟩,⟨Z3420,Z7611,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z764 15),Z4857,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u24 Z1617 24),(R Z5835 u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2594,Z6938,Z2594,Z2594⟩,Z3697⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4072 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 (R u22 Z1088 22) 24),(R (R Z5028 u76 76) u102 102),(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨(R Z2002 u47 47),Z6186,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2986,Z7156,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z424 1),(R Z4400 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1301,(R Z5255 u120 120),Z1301,Z1301⟩,⟨(R Z2184 u108 108),Z6470,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3233 63),Z7288,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z690,(R Z4738 u76 76),Z690,Z690⟩,⟨Z1471,(R Z5560 u90 90),Z1471,Z1471⟩,⟨(R Z2397 u112 112),Z6757,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3496,Z7687,Z3496,Z3496⟩⟩,⟨⟨Z879,(R (R Z4907 u76 76) u90 90),Z879,Z879⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5960,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6981,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R (R Z4952 u76 76) u90 90),Z966,Z966⟩,⟨(R u100 Z1848 100),Z6032,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2767,Z7015,Z2767,Z2767⟩⟩,⟨⟨(R u22 Z261 22),(R Z4134 u90 90),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1180 u88 88),Z5062,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2104,Z6242,Z2104,Z2104⟩,⟨(R u127 Z3050 127),Z7200,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z483,Z4508,Z483,Z483⟩,⟨Z1369,Z5296,Z1369,Z1369⟩,⟨(R u48 (R u44 Z2249 44) 48),Z6564,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R u63 Z3265 63),Z7436,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z720,Z4777,Z720,Z720⟩,⟨Z1512,(R Z5717 u102 102),Z1512,Z1512⟩,⟨(R u113 Z2527 113),Z6886,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3593,Z7746,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3982,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,(R (R Z4973 u76 76) u90 90),Z1004,Z1004⟩,⟨(R Z1919 u102 102),Z6100,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2849 127),Z7064,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4212,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1201 24),(R Z5160 u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u44 Z2138 44),Z6304,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3127 63),Z7232,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4616 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1402,(R Z5451 u120 120),Z1402,Z1402⟩,⟨Z2342,Z6628,Z2342,Z2342⟩,⟨Z3327,Z7572,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),Z4827,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5797 u102 102),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2550 49),Z6910,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),(R (R Z5003 u76 76) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1937,Z6144,Z1937,Z1937⟩,⟨(R u113 Z2952 113),Z7114,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z392,Z4350,Z392,Z392⟩,⟨Z1289,Z5220,Z1289,Z1289⟩,⟨Z2156,Z6428,Z2156,Z2156⟩,⟨Z3201,Z7256,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),(R Z4700 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1429,(R (R Z5518 u90 90) u120 120),Z1429,Z1429⟩,⟨(R u48 Z2361 48),Z6729,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3454,Z7632,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z786 79),(R Z4874 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1653 u88 88),Z5841,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6944,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3729⟩⟩,⟨⟨⟨Z179,(R (R Z4086 u76 76) u102 102),Z179,Z179⟩,⟨(R u24 (R u22 Z1092 22) 24),(R Z5034 u76 76),(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2027,Z6194,Z2027,Z2027⟩,⟨Z2994,Z7169,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z437 65),(R Z4414 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1305,Z5263,Z1305,Z1305⟩,⟨Z2189,Z6488,Z2189,Z2189⟩,⟨(R u127 Z3248 127),Z7322,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,(R Z4744 u76 76),Z695,Z695⟩,⟨Z1494,(R Z5572 u90 90),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6777,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3528,Z7697,Z3528,Z3528⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4912 u76 76) u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1734 u36 36),Z5968,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2706 49),Z6986,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3848,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z926,(R Z4919 u76 76),Z926,Z926⟩,⟨Z1765,Z5988,Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6995,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4098 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1101 22),(R Z5042 u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2033,Z6204,Z2033,Z2033⟩,⟨Z3012,Z7181,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z449 65),Z4444,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1310,(R Z5278 u102 102),Z1310,Z1310⟩,⟨Z2229,Z6500,Z2229,Z2229⟩,⟨(R u127 Z3253 127),Z7368,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z706,(R Z4750 u76 76),Z706,Z706⟩,⟨Z1500,Z5596,Z1500,Z1500⟩,⟨(R u49 Z2509 49),Z6816,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3564,Z7710,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,(R Z4958 u76 76),Z972,Z972⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6052,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7033,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R Z294 u86 86),Z4146,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 (R u22 Z1186 22) 24),(R Z5099 u120 120),(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2112,Z6254,Z2112,Z2112⟩,⟨Z3071,Z7218,Z3071,Z3071⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4536,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,(R Z5304 u120 120),Z1389,Z1389⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6586,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7459,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4800,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u22 Z1517 22),Z5736,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2532 113),Z6893,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3615,Z7764,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3996 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1012 116),(R Z4980 u76 76),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1926,Z6112,Z1926,Z1926⟩,⟨(R Z2880 u52 52),Z7076,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u79 Z343 79),Z4252,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1238,Z5178,Z1238,Z1238⟩,⟨Z2144,Z6328,Z2144,Z2144⟩,⟨(R u127 Z3153 127),Z7240,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4644,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1407,(R (R Z5478 u102 102) u120 120),Z1407,Z1407⟩,⟨Z2348,Z6660,Z2348,Z2348⟩,⟨Z3357,Z7587,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z757 79),(R Z4840 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5808 u102 102) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6919,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u22 Z1080 22) 24),(R Z5010 u76 76),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z1942,Z6168,Z1942,Z1942⟩,⟨Z2961,Z7124,Z2961,Z2961⟩⟩,⟨⟨(R Z403 u88 88),(R Z4372 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1294,(R Z5228 u90 90),Z1294,Z1294⟩,⟨Z2171,Z6456,Z2171,Z2171⟩,⟨Z3221,Z7266,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z658 79),(R Z4728 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5539 u90 90) u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2368,Z6744,Z2368,Z2368⟩,⟨Z3463,Z7648,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4887,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1659,(R Z5866 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2635 113),Z6969,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z948,(R Z4924 u76 76),Z948,Z948⟩,⟨(R Z1788 u36 36),Z6000,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),Z7001,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4112 u76 76) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,(R Z5049 u76 76),Z1167,Z1167⟩,⟨(R u48 Z2044 48),Z6218,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3016 u90 90),Z7191,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨Z1345,(R Z5284 u102 102),Z1345,Z1345⟩,⟨(R Z2237 u108 108),Z6520,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3257 127),Z7421,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z712,Z4766,Z712,Z712⟩,⟨(R u22 Z1505 22),Z5607,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2514 49),Z6828,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3575,Z7728,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z978,(R (R Z4963 u76 76) u120 120),Z978,Z978⟩,⟨Z1879,Z6064,Z1879,Z1879⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7042,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4178 u120 120),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1192 24),(R Z5113 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2130,Z6268,Z2130,Z2130⟩,⟨(R u116 Z3099 116),Z7225,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z512,Z4548,Z512,Z512⟩,⟨Z1394,(R Z5420 u90 90),Z1394,Z1394⟩,⟨Z2304,Z6600,Z2304,Z2304⟩,⟨(R u127 Z3294 127),Z7477,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4811,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1529,(R Z5750 u120 120),Z1529,Z1529⟩,⟨(R u113 Z2537 113),Z6902,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3632,Z7796,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,Z4006,Z87,Z87⟩,⟨(R u22 Z1025 22),(R (R Z4988 u76 76) u120 120),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1930,Z6124,Z1930,Z1930⟩,⟨(R u49 Z2929 49),Z7096,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u24 Z359 24),Z4322,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1273,(R Z5191 u120 120),Z1273,Z1273⟩,⟨(R u44 Z2149 44),Z6404,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3165 127),Z7246,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z586,Z4672,Z586,Z586⟩,⟨Z1411,Z5492,Z1411,Z1411⟩,⟨(R u48 Z2352 48),Z6672,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3413,Z7597,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z761 15),Z4852,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5816 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),Z6935,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3690⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4064 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u22 Z1085 22),(R (R Z5024 u76 76) u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1990,Z6176,Z1990,Z1990⟩,⟨Z2978,Z7135,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4388 u90 90) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1298,Z5236,Z1298,Z1298⟩,⟨Z2181,Z6464,Z2181,Z2181⟩,⟨Z3225,Z7277,Z3225,Z3225⟩⟩,⟨⟨Z676,(R Z4734 u76 76),Z676,Z676⟩,⟨Z1468,(R (R Z5554 u90 90) u102 102),Z1468,Z1468⟩,⟨Z2393,Z6751,Z2393,Z2393⟩,⟨Z3489,Z7665,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4902 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5902,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6974,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,(R Z4931 u76 76),Z960,Z960⟩,⟨(R u100 Z1798 100),Z6024,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2745 113),Z7010,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4120 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R Z5056 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2063 100),Z6230,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z3037 63),Z7195,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z478,Z4492,Z478,Z478⟩,⟨Z1364,Z5290,Z1364,Z1364⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6544,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R u127 Z3261 127),Z7432,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z717,Z4773,Z717,Z717⟩,⟨(R u22 Z1509 22),(R Z5654 u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2524 49),Z6856,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3586,Z7741,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3976 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z987 24),(R (R Z4968 u76 76) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1894,Z6080,Z1894,Z1894⟩,⟨(R u63 Z2826 63),Z7051,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4200 u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 (R u22 Z1196 22) 24),(R Z5157 u102 102),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2135,Z6292,Z2135,Z2135⟩,⟨(R u116 Z3115 116),Z7229,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4600 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1399,Z5432,Z1399,Z1399⟩,⟨(R Z2319 u47 47),Z6616,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3323,Z7567,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4817 u90 90) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5791 u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2541,Z6907,Z2541,Z2541⟩,⟨Z3641,Z7817,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1069,(R Z4996 u76 76),Z1069,Z1069⟩,⟨Z1934,Z6134,Z1934,Z1934⟩,⟨(R u113 Z2943 113),Z7101,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z380,(R Z4336 u102 102),Z380,Z380⟩,⟨(R Z1285 u90 90),(R Z5213 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2153,Z6416,Z2153,Z2153⟩,⟨Z3196,Z7251,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z631 15),Z4688,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1415,(R Z5507 u120 120),Z1415,Z1415⟩,⟨Z2357,Z6713,Z2357,Z2357⟩,⟨Z3434,Z7617,Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4868 u102 102),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1629,(R Z5836 u120 120),Z1629,Z1629⟩,⟨(R u49 Z2606 49),Z6939,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3703⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4076 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 (R u22 Z1089 22) 24),(R Z5029 u76 76),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2006,Z6188,Z2006,Z2006⟩,⟨Z2989,Z7157,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z426 1),(R Z4404 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1302,(R Z5259 u102 102),Z1302,Z1302⟩,⟨(R Z2185 u108 108),Z6472,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3237 63),Z7292,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,(R Z4739 u76 76),Z692,Z692⟩,⟨Z1478,(R (R Z5563 u90 90) u120 120),Z1478,Z1478⟩,⟨(R (R Z2398 u102 102) u112 112),Z6762,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3498,Z7688,Z3498,Z3498⟩⟩,⟨⟨(R u22 Z881 22),(R Z4908 u76 76),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5962,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6982,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R Z4953 u76 76),Z967,Z967⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6034,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u22 Z2768 22),Z7020,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z262,(R Z4136 u90 90),Z262,Z262⟩,⟨Z1181,(R Z5064 u102 102),Z1181,Z1181⟩,⟨Z2105,Z6244,Z2105,Z2105⟩,⟨(R u127 Z3051 127),Z7201,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z484,(R Z4518 u102 102),Z484,Z484⟩,⟨Z1375,Z5298,Z1375,Z1375⟩,⟨(R u44 Z2252 44),Z6568,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3266 63),Z7437,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4781 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1513,(R (R Z5722 u102 102) u120 120),Z1513,Z1513⟩,⟨(R u113 Z2528 113),Z6888,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3594,Z7747,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 Z1005 116),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R Z1920 u102 102),Z6102,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2850 127),Z7066,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4232,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1202 24),(R (R Z5162 u102 102) u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2139 44),Z6310,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3128 63),Z7236,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4620 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1403,Z5452,Z1403,Z1403⟩,⟨Z2343,Z6632,Z2343,Z2343⟩,⟨Z3328,Z7576,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z752 79),(R Z4829 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5802 u102 102),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),Z6911,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4038 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),(R Z5004 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1938,Z6148,Z1938,Z1938⟩,⟨(R u113 Z2953 113),Z7116,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z394,(R Z4358 u120 120),Z394,Z394⟩,⟨Z1290,Z5221,Z1290,Z1290⟩,⟨Z2167,Z6436,Z2167,Z2167⟩,⟨Z3203,Z7257,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z647 79),Z4704,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1438,(R Z5519 u90 90),Z1438,Z1438⟩,⟨(R u48 Z2362 48),Z6731,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3456,Z7641,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z787 79),Z4877,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1654 u88 88),(R Z5850 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6945,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4088 u76 76) u102 102),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u22 Z1093 22),(R Z5036 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2028,Z6196,Z2028,Z2028⟩,⟨Z2997,Z7172,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z440 65),(R Z4416 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1306,(R Z5265 u120 120),Z1306,Z1306⟩,⟨(R u44 Z2191 44),Z6490,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3249 127),Z7324,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z696,(R Z4745 u76 76),Z696,Z696⟩,⟨Z1495,(R Z5575 u90 90),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6781,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3531,Z7699,Z3531,Z3531⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4914 u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1735 u36 36),Z5978,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2707 49),Z6990,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3849,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z938,(R Z4920 u76 76),Z938,Z938⟩,⟨Z1783,Z5990,Z1783,Z1783⟩,⟨(R u113 Z2731 113),Z6997,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4100 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,(R (R Z5044 u76 76) u120 120),Z1129,Z1129⟩,⟨Z2034,Z6208,Z2034,Z2034⟩,⟨(R Z3013 u90 90),Z7186,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4448,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1311,(R Z5279 u102 102),Z1311,Z1311⟩,⟨Z2230,Z6504,Z2230,Z2230⟩,⟨(R u127 Z3254 127),Z7397,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,Z4751,Z708,Z708⟩,⟨Z1501,Z5600,Z1501,Z1501⟩,⟨(R u49 Z2510 49),Z6817,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3566,Z7716,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R Z4959 u76 76),Z973,Z973⟩,⟨(R (R u100 Z1866 100) u108 108),Z6056,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7036,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4148,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1187 24),Z5100,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2113,Z6256,Z2113,Z2113⟩,⟨(R u44 Z3083 44),Z7219,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4542 u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R Z5310 u120 120),Z1390,Z1390⟩,⟨Z2295,Z6588,Z2295,Z2295⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7460,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4801,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u22 Z1518 22),Z5738,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2534 113),Z6895,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3618,Z7765,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1016 116),(R (R Z4982 u76 76) u102 102),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1927,Z6118,Z1927,Z1927⟩,⟨Z2912,Z7080,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),(R Z4314 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1239,Z5185,Z1239,Z1239⟩,⟨Z2145,Z6336,Z2145,Z2145⟩,⟨(R u127 Z3154 127),Z7241,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4652,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1408,(R Z5479 u102 102),Z1408,Z1408⟩,⟨(R u48 Z2349 48),Z6668,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3359,Z7588,Z3359,Z3359⟩⟩,⟨⟨Z758,(R Z4846 u120 120),Z758,Z758⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5810 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),Z6930,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3684⟩⟩,⟨⟨⟨Z139,(R Z4052 u76 76),Z139,Z139⟩,⟨(R u22 Z1081 22),(R (R Z5021 u76 76) u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1943,Z6170,Z1943,Z1943⟩,⟨Z2965,Z7126,Z2965,Z2965⟩⟩,⟨⟨(R Z404 u88 88),(R Z4374 u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1295,(R (R Z5232 u90 90) u120 120),Z1295,Z1295⟩,⟨Z2172,Z6458,Z2172,Z2172⟩,⟨Z3222,Z7268,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z660 79),Z4730,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1447,(R Z5540 u90 90),Z1447,Z1447⟩,⟨Z2380,Z6746,Z2380,Z2380⟩,⟨Z3465,Z7650,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4892,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5872 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6971,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z949,(R Z4926 u76 76),Z949,Z949⟩,⟨(R Z1789 u36 36),Z6008,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),Z7007,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4114 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,(R Z5050 u76 76),Z1168,Z1168⟩,⟨(R u48 Z2045 48),Z6220,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3017 u90 90),Z7192,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z471,Z4468,Z471,Z471⟩,⟨Z1355,Z5285,Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z6532,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3258 127),Z7423,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z714,Z4769,Z714,Z714⟩,⟨Z1506,(R Z5623 u102 102),Z1506,Z1506⟩,⟨(R u49 Z2515 49),Z6837,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3577,Z7732,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z981 24),(R Z4964 u76 76),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1880,Z6068,Z1880,Z1880⟩,⟨Z2806,Z7044,Z2806,Z2806⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4180 u120 120),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5125,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2131,Z6272,Z2131,Z2131⟩,⟨(R u116 Z3106 116),Z7226,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4550,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1395,(R Z5424 u90 90),Z1395,Z1395⟩,⟨Z2305,Z6604,Z2305,Z2305⟩,⟨(R u127 Z3297 127),Z7478,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4812,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1530,(R Z5751 u120 120),Z1530,Z1530⟩,⟨(R u113 Z2538 113),Z6904,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3633,Z7801,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,⟨(R u22 Z1027 22),(R Z4989 u76 76),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1931,Z6128,Z1931,Z1931⟩,⟨(R u49 Z2930 49),Z7097,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4326,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1274,Z5192,Z1274,Z1274⟩,⟨(R u44 Z2150 44),Z6406,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3166 127),Z7247,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨Z1412,Z5497,Z1412,Z1412⟩,⟨Z2353,Z6696,Z2353,Z2353⟩,⟨Z3417,Z7604,Z3417,Z3417⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4853,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5817,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2576 113),Z6936,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3691⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4066 u76 76) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 Z1086 22),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z1998 u47 47),Z6182,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2981,Z7136,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z415 1),(R Z4392 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1299,(R Z5244 u120 120),Z1299,Z1299⟩,⟨Z2182,Z6466,Z2182,Z2182⟩,⟨Z3226,Z7281,Z3226,Z3226⟩⟩,⟨⟨Z679,(R Z4736 u76 76),Z679,Z679⟩,⟨Z1469,(R (R (R Z5556 u90 90) u102 102) u120 120),Z1469,Z1469⟩,⟨(R (R Z2395 u102 102) u112 112),Z6752,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3493,Z7671,Z3493,Z3493⟩⟩,⟨⟨Z864,Z4903,Z864,Z864⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5956,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6976,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z964,(R (R Z4934 u76 76) u120 120),Z964,Z964⟩,⟨Z1817,Z6026,Z1817,Z1817⟩,⟨Z2750,Z7012,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z4124,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),Z5058,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6232,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u127 Z3045 127),Z7196,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z481,(R Z4502 u120 120),Z481,Z481⟩,⟨Z1366,Z5292,Z1366,Z1366⟩,⟨(R u44 Z2246 44),Z6548,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3263 127),Z7434,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z718,(R Z4775 u102 102),Z718,Z718⟩,⟨Z1510,Z5696,Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z6867,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3589,Z7742,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3978,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,(R (R Z4971 u76 76) u90 90),Z999,Z999⟩,⟨Z1896,Z6088,Z1896,Z1896⟩,⟨(R u127 Z2846 127),Z7052,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4204,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z5158 u102 102),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2136,Z6300,Z2136,Z2136⟩,⟨(R Z3120 u108 108),Z7230,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4604 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1400,(R Z5440 u120 120),Z1400,Z1400⟩,⟨Z2326,Z6624,Z2326,Z2326⟩,⟨Z3324,Z7568,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4823 u90 90) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5795 u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),Z6908,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3642,Z7842,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4024,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),(R (R Z4999 u76 76) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1935,Z6136,Z1935,Z1935⟩,⟨(R u113 Z2946 113),Z7105,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z383,Z4346,Z383,Z383⟩,⟨(R Z1286 u90 90),Z5215,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2154,Z6420,Z2154,Z2154⟩,⟨Z3199,Z7253,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z634 15),Z4692,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1425,Z5508,Z1425,Z1425⟩,⟨Z2358,Z6714,Z2358,Z2358⟩,⟨Z3451,Z7622,Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4870 u102 102),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1644,Z5838,Z1644,Z1644⟩,⟨(R u49 Z2608 49),Z6940,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3706⟩⟩,⟨⟨⟨Z173,(R Z4078 u76 76),Z173,Z173⟩,⟨(R u24 (R u22 Z1090 22) 24),(R Z5030 u76 76),(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2024,Z6190,Z2024,Z2024⟩,⟨Z2990,Z7162,Z2990,Z2990⟩⟩,⟨⟨Z429,(R (R Z4410 u90 90) u120 120),Z429,Z429⟩,⟨Z1303,Z5260,Z1303,Z1303⟩,⟨(R Z2186 u108 108),Z6480,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3238 63),Z7296,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,(R Z4740 u76 76),Z693,Z693⟩,⟨Z1481,(R Z5566 u90 90),Z1481,Z1481⟩,⟨(R (R Z2400 u102 102) u112 112),Z6763,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3505,Z7691,Z3505,Z3505⟩⟩,⟨⟨Z888,(R Z4909 u76 76),Z888,Z888⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨(R (R u116 Z2695 116) u120 120),Z6983,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z4954 u76 76),Z969,Z969⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6036,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u22 Z2769 22),Z7025,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u22 Z267 22),Z4138,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u24 (R u22 Z1183 22) 24),(R Z5070 u120 120),(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2107,Z6246,Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z7215,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z485,(R Z4520 u102 102),Z485,Z485⟩,⟨Z1376,(R Z5300 u120 120),Z1376,Z1376⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6572,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7442,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4782,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u22 Z1514 22),(R Z5729 u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2529 113),Z6889,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3595,Z7752,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3990,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1006 116),(R (R Z4977 u76 76) u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z1922 u102 102),Z6104,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2852 127),Z7069,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4242 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1207 24),(R Z5164 u102 102),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u44 Z2140 44),Z6312,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3140 63),Z7237,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u44 Z574 44),Z4628,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1404,(R Z5455 u102 102),Z1404,Z1404⟩,⟨Z2344,Z6648,Z2344,Z2344⟩,⟨Z3351,Z7577,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z753 79),(R Z4835 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1553,(R (R Z5804 u102 102) u120 120),Z1553,Z1553⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6913,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4040 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u22 Z1077 22) 24),(R Z5005 u76 76),(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z1939,Z6154,Z1939,Z1939⟩,⟨(R u113 Z2955 113),Z7118,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4362,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1291,(R Z5222 u90 90),Z1291,Z1291⟩,⟨Z2168,Z6444,Z2168,Z2168⟩,⟨Z3212,Z7259,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z648 79),(R Z4722 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5529 u90 90) u120 120),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u48 Z2363 48),Z6733,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3458,Z7642,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z792 79),Z4881,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1655,(R Z5854 u120 120),Z1655,Z1655⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6959,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4092 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u22 Z1094 22),(R (R Z5039 u76 76) u120 120),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2029,Z6198,Z2029,Z2029⟩,⟨Z3003,Z7173,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z441 65),(R Z4420 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,Z5266,Z1307,Z1307⟩,⟨(R u44 Z2192 44),Z6492,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3250 127),Z7330,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z697,(R Z4746 u76 76),Z697,Z697⟩,⟨Z1496,(R (R Z5584 u90 90) u120 120),Z1496,Z1496⟩,⟨(R u48 (R u44 Z2465 44) 48),Z6782,(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3550,Z7703,Z3550,Z3550⟩⟩,⟨⟨Z917,(R Z4915 u76 76),Z917,Z917⟩,⟨(R Z1736 u36 36),Z5980,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2712 49),Z6992,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26074 ok26074)
