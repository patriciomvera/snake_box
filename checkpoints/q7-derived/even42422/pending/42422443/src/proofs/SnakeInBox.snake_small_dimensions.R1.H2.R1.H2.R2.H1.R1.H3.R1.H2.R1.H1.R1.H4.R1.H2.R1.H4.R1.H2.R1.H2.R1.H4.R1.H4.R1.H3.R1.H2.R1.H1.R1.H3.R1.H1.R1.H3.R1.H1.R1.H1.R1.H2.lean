import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34863 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 9003056054142271029322) (lf 57349)) (node (lf 15570641062) (lf 123159530176596) (lf 15570641062) (lf 15570641062)) (node (lf 51132995624981) (lf 909834889686761540) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664576213) (lf 114354578391076) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301739535) (lf 8855391997673941401616) (lf 5301739535) (lf 5301739535)) (node (lf 7583703057) (lf 8855446079352376918102) (lf 7583703057) (lf 7583703057)) (node (lf 9224371956933029675210) (lf 846758097832804360) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889492541) (lf 8117450189224807006246) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12416458901) (lf 100066832859176) (lf 12416458901) (lf 12416458901)) (node (lf 9224227823600260169882) (lf 891794096455729172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 891816085010481160) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 1098981670956531760) (lf 3211529) (lf 3211529))) (node (node (lf 2214830097) (lf 8855392013067104190508) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694858) (lf 882798991828877354) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 15772246187) (lf 1098959680723877908) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 7305793462074738245692) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 9297861653864642740240) (lf 1044956067077619804) (lf 2483101701)) (node (lf 102816082649227) (lf 138550679928886) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470319253) (lf 1098986069003329604) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130775) (lf 909830483788398628) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907429036952849072136) (lf 100066027552796) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 122606686879752) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861204) (lf 108856349065224) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609606779068) (lf 990885382684278826) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698111115) (lf 116559507521576) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198940) (lf 81371108990996) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 936857579513495560) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 945870276460675120) (lf 3227941) (lf 3227941))) (node (node (lf 1315106069726666756) (lf 138550143057966) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 8781650092566125297862) (lf 122608834625584) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194287) (lf 7748515297854340235284) (lf 16175194287) (lf 16175194287)) (node (lf 3293523) (lf 945859283089244220) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13356032135) (lf 8855211853688846254096) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 138552290541646) (lf 59926672416805) (lf 59926672416805)) (node (lf 16577650899) (lf 945866978798223434) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 108858899480612) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013756563) (lf 131951865233436) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 111057050353672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520860) (lf 91266713174024) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 8560226092389193351210) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730843) (lf 9150666016837537234984) (lf 121508719730843) (lf 121508719730843)) (node (lf 1459221260487139332) (lf 108858027065380) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16040911015) (lf 115455969345544) (lf 16040911015) (lf 16040911015)) (node (lf 3244337) (lf 8117414167024857743410) (lf 3244337) (lf 3244337))) (node (node (lf 127005338427527) (lf 9150593962542034059310) (lf 127005338427527) (lf 127005338427527)) (node (lf 132506252353743) (lf 1004411580500721714) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419314385) (lf 945837292856688660) (lf 141303419314385) (lf 141303419314385)) (node (lf 3375457) (lf 8117504248913009967172) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624500363) (lf 131951059927056) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 136354475212896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2040033) (lf 115455969452114) (lf 2040033) (lf 2040033)) (node (lf 8389615707) (lf 828753594659766310) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295408773) (lf 7600833269868454576168) (lf 14295408773) (lf 14295408773)) (node (lf 67623924949035) (lf 105013292859412) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095471648) (lf 120952453464072) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056881) (lf 891813885987192880) (lf 1056881) (lf 1056881))) (node (node (lf 1319067) (lf 131952938975276) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442438) (lf 882810541465698342) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136905372803241) (lf 81371108507668) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178813) (lf 7674728341350577111096) (lf 3178813) (lf 3178813))) (node (node (lf 57727112241161) (lf 138550948364346) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512453668838203410) (lf 990893079467360312) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16443662547) (lf 93461709930532) (lf 16443662547) (lf 16443662547)) (node (lf 3285391) (lf 936857581392625734) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3416479) (lf 9002956978249003581520) (lf 155655)) (node (lf 1400875) (lf 131955757547606) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 945863686705791044) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513108) (lf 7248150564) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745239183) (lf 92369446043676) (lf 11745239183) (lf 11745239183)) (node (lf 1378133375436873746) (lf 9298276037806919712880) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 9224371956382669815962) (lf 936830091722391560) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 9002902911963730853926) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101165808402580) (lf 116559507521576) (lf 101165808402580) (lf 101165808402580)) (node (lf 8389107771) (lf 1004413777510744084) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 990895278289027080) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 990899676335603760) (lf 3178773) (lf 3178773))) (node (node (lf 6509830161) (lf 9298167914032467279916) (lf 6509830161) (lf 6509830161)) (node (lf 128656686538890) (lf 990896932791222314) (lf 128656686538890) (lf 128656686538890)) (node (lf 110016824881924623630630956) (lf 8117396136133673811988) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162443) (lf 882808888305942588) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 92368640737296) (lf 4630814725) (lf 4630814725)) (node (lf 1053944579064430763) (lf 8855446061760190873654) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16443416773) (lf 945864779774967878) (lf 16443416773) (lf 16443416773)) (node (lf 16577781975) (lf 1044938474622779428) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 116558702215196) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 105015306240008) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218715) (lf 127550328438792) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 828755797172748330) (lf 1056879) (lf 1056879))) (node (node (lf 33537319477269) (lf 131952670539816) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564859) (lf 105014500835364) (lf 1564859) (lf 1564859)) (node (lf 134155989721284) (lf 1098987168514752520) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162407) (lf 1098992666072973360) (lf 3162407) (lf 3162407))) (node (node (lf 10846928735012546469894) (lf 9150404811357684154414) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8781650092016033906830) (lf 115455096930352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 7674737328758622568468) (lf 16040911023) (lf 16040911023)) (node (lf 3424599) (lf 9003002003250161090620) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (node (lf 12617883818) (lf 131955623329876) (lf 12617883818) (lf 12617883818)) (node (lf 135804116164759) (lf 1098989372571549770) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130745) (lf 990906273405468708) (lf 16712130745) (lf 16712130745))) (node (node (lf 1220629) (lf 7896161312436369653788) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 115455096930312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 882798990016725000) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 1044928579286925354) (lf 1958111) (lf 1958111))) (node (node (lf 14832378013) (lf 8264925065921484406828) (lf 14832378013) (lf 14832378013)) (node (lf 125358554259588) (lf 120959097602084) (lf 125358554259588) (lf 125358554259588)) (node (lf 9076870068535266164902) (lf 1098999263142838280) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309875) (lf 9002902918560800620594) (lf 3309875) (lf 3309875))) (node (node (lf 1035927981128999046) (lf 1490998) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131956429430990) (lf 1044932977064927282) (lf 131956429430990) (lf 131956429430990)) (node (lf 140753663541456) (lf 9003001981259928535060) (lf 140753663541456) (lf 140753663541456)) (node (lf 3490145) (lf 8117513256112264724548) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10537279621) (lf 8043600150440423374864) (lf 10537279621) (lf 10537279621)) (node (lf 8781505959233624260750) (lf 7896161339924160348238) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357961242) (lf 1044957723861254236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 945847186716229670) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237139) (lf 8264916056523206393896) (lf 1237139) (lf 1237139)) (node (lf 138001394393267) (lf 860280997248581652) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890896033) (lf 882803388063301640) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249050849) (lf 990893079265738800) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826977) (lf 7822257251347178405932) (lf 1826977) (lf 1826977)) (node (lf 7047094343) (lf 1004418176765280294) (lf 7047094343) (lf 7047094343)) (node (lf 1117020816129425576) (lf 765693303735009300) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408193) (lf 882806689282687032) (lf 3408193) (lf 3408193))) (node (node (lf 31338833158153) (lf 1785946) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410819158163) (lf 882810542942093372) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 891806189405683748) (lf 16846315731) (lf 16846315731)) (node (lf 3482023) (lf 8560280150977884684358) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1044949470007853136) (lf 1138821)) (node (lf 10994736874783114616842) (lf 138553498501216) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14832804051) (lf 990899676537126980) (lf 14832804051) (lf 14832804051)) (node (lf 1135041812513980628) (lf 882806686598234148) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745222791) (lf 8855193845887406506012) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 105013292728328) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 81371108376584) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067049149) (lf 9003001991155533185062) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107389979) (lf 138549740404776) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 1004418175557320724) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 909834881834975240) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 936857579513495600) (lf 3375389) (lf 3375389))) (node (node (lf 15100813469) (lf 100067235512366) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929432590) (lf 1098983323848310826) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314358828) (lf 7453331363877431509012) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359055) (lf 9002920938456868274236) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1105927) (lf 8855193839290336739344) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 123157785346106) (lf 1417261) (lf 1417261)) (node (lf 134705007206549) (lf 1004423676470984774) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 936856480001851428) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 131951865233436) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957927) (lf 105015977410568) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 828753594659684360) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 8560172049193664806954) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 8265069178910537269288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094042145) (lf 6375735332) (lf 4094042145) (lf 4094042145)) (node (lf 7449927719) (lf 1098989367538040840) (lf 7449927719) (lf 7449927719)) (node (lf 3506473) (lf 1098993765584617520) (lf 3506473) (lf 3506473))) (node (node (lf 100617059377319) (lf 116559910174766) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465169) (lf 7248535600) (lf 5436465169) (lf 5436465169)) (node (lf 62129722695761) (lf 9002920916466635718676) (lf 62129722695761) (lf 62129722695761)) (node (lf 3391835) (lf 7674737355146901635140) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1171595) (lf 9297942718657935556624) (lf 1171595) (lf 1171595)) (node (lf 61026049810471) (lf 123159664394326) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711868629) (lf 1044949469739343952) (lf 16711868629) (lf 16711868629)) (node (lf 136905641238713) (lf 990907372917112868) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243039678052057092) (lf 9298167905236374257692) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8120639529) (lf 122610311200776) (lf 8120639529) (lf 8120639529)) (node (lf 1843423) (lf 1098971775351734280) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 936846584397054000) (lf 8658067577) (lf 8658067577))) (node (node (lf 14832607389) (lf 100067101294636) (lf 14832607389) (lf 14832607389)) (node (lf 12027736550504854511622) (lf 127558314950692) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7584161833) (lf 747678904554389524) (lf 7584161833) (lf 7584161833)) (node (lf 3506487) (lf 9002956961756329164850) (lf 3506487) (lf 3506487))) (node (node (lf 31338833174565) (lf 131953610063926) (lf 31338833174565) (lf 31338833174565)) (node (lf 1080987069898670224) (lf 860290895269298232) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8255348851) (lf 91262686642212) (lf 8255348851) (lf 8255348851)) (node (lf 3228003) (lf 9003002007648207601732) (lf 3228003) (lf 3228003)))) (node (node (node (lf 774704907479498884) (lf 116557896908816) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 7583703087) (lf 8855446074954330406990) (lf 7583703087) (lf 7583703087)) (node (lf 121510733439131) (lf 127556167499880) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 9002812839971183280166) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 95668786282536) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 1004400583371014164) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 891813885987192840) (lf 843877) (lf 843877)) (node (lf 1157563659344281824) (lf 882808885621522480) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1826971) (lf 123156845821996) (lf 1826971) (lf 1826971)) (node (lf 5436383241) (lf 105014501408806) (lf 5436383241) (lf 5436383241)) (node (lf 7449976939) (lf 846758097833033748) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 8560181064089500958776) (lf 3522881) (lf 3522881))) (node (node (lf 57728186064937) (lf 2064508) (lf 57728186064937) (lf 57728186064937)) (node (lf 1089990970954121427) (lf 990896933999181884) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2007157) (lf 93465736462372) (lf 2007157) (lf 2007157)) (node (lf 3277173) (lf 1098987168515063878) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204363) (lf 6715317483540607893520) (lf 9003002015344788996178) (lf 1204363)) (node (lf 129204361732267) (lf 117659958689846) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510330785989) (lf 1044957722250641476) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 101162317971492) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 9150359765465805717532) (lf 1187857) (lf 1187857)) (node (lf 133053390700723) (lf 6375637000) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725987057749) (lf 3221520392) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 882798990016774186) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698127515) (lf 102265856147496) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 1044940126843371540) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 1044942872669356040) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 108858899480624) (lf 3490079) (lf 3490079))) (node (node (lf 1315075283132653572) (lf 116559910174766) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 131405666967751) (lf 107764957872176) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 8560136008302017871892) (lf 7449731119) (lf 7449731119)) (node (lf 3162451) (lf 936852083834486844) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 94567664025616) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898341) (lf 117661569302606) (lf 33538124898341) (lf 33538124898341)) (node (lf 65426781003799) (lf 108864469827654) (lf 65426781003799) (lf 65426781003799)) (node (lf 13872496543863466164280) (lf 107759387836452) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013707411) (lf 8264961085922410414108) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 122608700391432) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053717661) (lf 909818389160312840) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105535) (lf 891806191956049962) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186389) (lf 9150539916047970631720) (lf 103914386186389) (lf 103914386186389)) (node (lf 1441222253529727008) (lf 107764957872164) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16577798375) (lf 114356457701384) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 127550597431344) (lf 3309867) (lf 3309867))) (node (node (lf 127005875314855) (lf 9150512897748741242926) (lf 127005875314855) (lf 127005875314855)) (node (lf 7584096337) (lf 860290894866645042) (lf 7584096337) (lf 7584096337)) (node (lf 62129454063665) (lf 936830093601931284) (lf 62129454063665) (lf 62129454063665)) (node (lf 3277149) (lf 891820485607211076) (lf 3277149) (lf 3277149)))) (node (node (node (lf 11476787339) (lf 113259361976336) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 123159932829786) (lf 96218744414351) (lf 96218744414351)) (node (lf 2040023) (lf 1044950575089516626) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 1098999263142838308) (lf 17249018041) (lf 17249018041))) (node (node (lf 14295408787) (lf 94569274638376) (lf 14295408787) (lf 14295408787)) (node (lf 16711622825) (lf 7248535560) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 107756703318024) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 97863783039024) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 116559775957036) (lf 270351) (lf 270351)) (node (lf 126458200178887) (lf 105014500917286) (lf 126458200178887) (lf 126458200178887)) (node (lf 136904835915945) (lf 909808493555646484) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 7231970454783723536440) (lf 3359035) (lf 3359035))) (node (node (lf 26940786663433) (lf 116560715481146) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033618214931) (lf 891817741928415288) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 936839987327189028) (lf 8255332403) (lf 8255332403)) (node (lf 3244397) (lf 8560199086184591867974) (lf 3244397) (lf 3244397)))) (node (node (node (lf 94568470102148) (lf 131951059927056) (lf 94568470102148) (lf 94568470102148)) (node (lf 3288702993) (lf 8265123246295321624660) (lf 3288702993) (lf 3288702993)) (node (lf 138003407855819) (lf 1099005860212703327) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 8560118003799113007142) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 7895990182247599030312) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 882810540257738772) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 1044936275599491080) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 945859281344233520) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 7822347323339725979692) (lf 1564815) (lf 1564815)) (node (lf 1477237857751449608) (lf 860285396771553322) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040943819) (lf 945837291111579668) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 8560226100085774745656) (lf 3227973) (lf 3227973))) (node (node (lf 89464347826477860678582280) (lf 131955220676686) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1089990970954113170) (lf 1098983325056270396) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13724918087124272316500) (lf 103358119936036) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3375481) (lf 8560235117180634153034) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 8117513262709334491216) (lf 90117)) (node (lf 127555698237606) (lf 131955623329876) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327135158341) (lf 909834883244310596) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 115454224236580) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301985295) (lf 8855446040869469945872) (lf 5301985295) (lf 5301985295)) (node (lf 91882494582086001678942224) (lf 9150593984532266614870) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191345281055680184474) (lf 882786895388639240) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 882796793678037030) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319061) (lf 102265856147496) (lf 1319061) (lf 1319061)) (node (lf 1548349) (lf 1004411578487455764) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 909830483788398600) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 891820483057057840) (lf 3293449) (lf 3293449))) (node (node (lf 270365) (lf 9298113870836938735660) (lf 270365) (lf 270365)) (node (lf 129207314800843) (lf 891817740988891178) (lf 129207314800843) (lf 129207314800843)) (node (lf 1126030764498567338) (lf 9002812830075578630164) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3211591) (lf 7674728343549600366652) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 6346436645261274316816) (lf 9003056064037875679324) (lf 4630585349)) (node (lf 129205167055019) (lf 8265069186607118663734) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832804037) (lf 909835989198389318) (lf 14832804037) (lf 14832804037)) (node (lf 16712130743) (lf 936852081955274788) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940559) (lf 102265050841116) (lf 14026940559) (lf 14026940559)) (node (lf 31339772796967) (lf 105014769303560) (lf 31339772796967) (lf 31339772796967)) (node (lf 105181121531399715726983196) (lf 111055640756232) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1139548161054572732) (lf 1044928579018031146) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698373275) (lf 117659019165736) (lf 14698373275) (lf 14698373275)) (node (lf 1135011022429847708) (lf 122605479493652) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16443580645) (lf 990900775847247880) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 990906273405468720) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 7822239238048180518958) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 111063492804656) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943823) (lf 8117450179329202356244) (lf 16040943823) (lf 16040943823)) (node (lf 3342675) (lf 9002956967253887303740) (lf 3342675) (lf 3342675)))) (node (node (node (lf 891803995751956615) (lf 9150359758868735950864) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 59927477755949) (lf 117661971955796) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430134423) (lf 990902975072010314) (lf 14430134423) (lf 14430134423)) (node (lf 136905775554745) (lf 1098987168514752548) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 114355585286152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763703452) (lf 1098969576328445960) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023663) (lf 936842188229836842) (lf 2023663) (lf 2023663))) (node (node (lf 10805813397) (lf 95669054717996) (lf 10805813397) (lf 10805813397)) (node (lf 15302557893) (lf 122608834625572) (lf 15302557893) (lf 15302557893)) (node (lf 16577781959) (lf 1098993765584617480) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 9002857882564526833714) (lf 3162419) (lf 3162419))) (node (node (lf 819750800968704134) (lf 9298167915131978907694) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 123709085573265) (lf 945860937054306354) (lf 123709085573265) (lf 123709085573265)) (node (lf 1153054011731804368) (lf 9002956945263654748180) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3408225) (lf 8560226106682844512324) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10537279627) (lf 138548129792016) (lf 10537279627) (lf 10537279627)) (node (lf 1071961176664260774) (lf 138553498501216) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136354475983060) (lf 1098993770618060882) (lf 136354475983060) (lf 136354475983060)) (node (lf 8389615675) (lf 846767993437683750) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848892909928580) (lf 7822194198753371848744) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104750433446215706) (lf 122605478903828) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12987084341976450596896) (lf 127550328537096) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056865) (lf 909828284765110320) (lf 1056865) (lf 1056865))) (node (node (lf 1319063) (lf 138550008840236) (lf 1319063) (lf 1319063)) (node (lf 5436399685) (lf 882796792805621798) (lf 5436399685) (lf 5436399685)) (node (lf 1117024664621465828) (lf 1098959680723779604) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277117) (lf 7748515317645549535288) (lf 3277117) (lf 3277117))) (node (node (lf 31339370061861) (lf 1687630) (lf 31339370061861) (lf 31339370061861)) (node (lf 12470512453668972421138) (lf 1044936275599810616) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16443662515) (lf 828755793682972708) (lf 16443662515) (lf 16443662515)) (node (lf 3375473) (lf 9002947965552190685254) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 8560280156475442823248) (lf 155659)) (node (lf 32438747504683) (lf 138552827412566) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995510293) (lf 945863680263340100) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 134148203610148) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892722831) (lf 92369446043676) (lf 13892722831) (lf 13892722831)) (node (lf 1378164161762451474) (lf 105013293342740) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1810525) (lf 945837291111350280) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 7748569350945473429542) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 117659019165736) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 1004417076045676564) (lf 68723570860061) (lf 68723570860061)) (node (lf 133056612319460) (lf 1044938474622779400) (lf 133056612319460) (lf 133056612319460)) (node (lf 3277077) (lf 1044942872669356080) (lf 3277077) (lf 3277077))) (node (node (lf 794657) (lf 9150666019036560490540) (lf 794657) (lf 794657)) (node (lf 128657491845258) (lf 1044940128319766570) (lf 128657491845258) (lf 128657491845258)) (node (lf 13429734148749317144620) (lf 9002839851673342902292) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3244363) (lf 7674737350748855124028) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1220741) (lf 7600815242275805528080) (lf 1220741) (lf 1220741)) (node (lf 1053937981860438154) (lf 9150593966940080570422) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14295802005) (lf 1004418178912763974) (lf 14295802005) (lf 14295802005)) (node (lf 16577781943) (lf 103361341259812) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 117658213859356) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 105015708942344) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709890977949) (lf 7248052232) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 846770195682263082) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 136350717116456) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 122606686879780) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 945866977925742600) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 990907372917112880) (lf 3211559) (lf 3211559))) (node (node (lf 10847144912193109426215) (lf 9297978763947629002798) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1712209) (lf 120959097602096) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 8560181044298291658772) (lf 16040714415) (lf 16040714415)) (node (lf 3473751) (lf 1044938474891575356) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2885804043) (lf 7822203192758487072784) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 945870277333106768) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283625) (lf 1044949469739221028) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1243008891726479364) (lf 8265096193911231774748) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1515577) (lf 122609640030216) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 891806189405683720) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 9003056036550084984874) (lf 1958079) (lf 1958079))) (node (node (lf 121508719763613) (lf 8855220876281263800364) (lf 121508719763613) (lf 121508719763613)) (node (lf 125358554259588) (lf 120952655151140) (lf 125358554259588) (lf 125358554259588)) (node (lf 1908841) (lf 127550597431304) (lf 1908841) (lf 1908841)) (node (lf 3326259) (lf 9002920932959310135346) (lf 3326259) (lf 3326259))) (node (node (lf 1035927981531652230) (lf 116560447045686) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123159329751184) (lf 1044957721042681906) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153054011731804368) (lf 1044916484659019796) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3514795) (lf 8560235113882099269700) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11611021445) (lf 9297978747454954586128) (lf 11611021445) (lf 11611021445)) (node (lf 3288719405) (lf 8855392031758801862734) (lf 3288719405) (lf 3288719405)) (node (lf 104576584825608357357895706) (lf 120959097733212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 990883183661023270) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237127) (lf 8855211866882985787432) (lf 1237127) (lf 1237127)) (node (lf 103916399583387) (lf 1004396185324437524) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248821457) (lf 1098976173398310920) (lf 17248821457) (lf 17248821457)) (node (lf 17249018097) (lf 1044936275599491120) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269911) (lf 113261241024556) (lf 1269911) (lf 1269911)) (node (lf 5436399625) (lf 1004423674323501094) (lf 5436399625) (lf 5436399625)) (node (lf 1117024664621465768) (lf 6936741465019331723284) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3440961) (lf 9002893914660080746552) (lf 3440961) (lf 3440961))) (node (node (lf 57728185999397) (lf 1835104) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 882808887433527356) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 936842186350477348) (lf 16846315699) (lf 16846315699)) (node (lf 3506545) (lf 990900776921169990) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 9003056057440805912656) (lf 1204357)) (node (lf 10994736881380184383498) (lf 138554572243056) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14295916741) (lf 1004423676336767044) (lf 14295916741) (lf 14295916741)) (node (lf 1135043461982748884) (lf 891813885987192868) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13892706439) (lf 6420241642551826022428) (lf 13892706439) (lf 13892706439)) (node (lf 133602945163411) (lf 81370235961352) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718605909) (lf 1098959680723648520) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 1044926380263669798) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 100066832859176) (lf 10537361555) (lf 10537361555)) (node (lf 11658900734477227884572) (lf 990896931314827284) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047258181) (lf 936856480001851400) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 945864778902454320) (lf 3391773) (lf 3391773))) (node (node (lf 1319057) (lf 102266258800686) (lf 1319057) (lf 1319057)) (node (lf 114912858300615) (lf 105015306240048) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 7674692292762348781588) (lf 1957999) (lf 1957999)) (node (lf 3440975) (lf 7748569363040101335100) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2617319431) (lf 6420241635954756255760) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 136351925076026) (lf 26941055131685) (lf 26941055131685)) (node (lf 134704470204565) (lf 1044943978019749958) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 945863679390810148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570453523) (lf 138548935098396) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 122608163454984) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218709) (lf 846767993437601800) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105591) (lf 882798992701292586) (lf 2105591) (lf 2105591))) (node (node (lf 10478164998020239958042) (lf 8855364989270316662824) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 3825606689) (lf 105015306240036) (lf 3825606689) (lf 3825606689)) (node (lf 7986798631) (lf 945870276460675080) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 1044956066809086000) (lf 3162411) (lf 3162411))) (node (node (lf 96218610196615) (lf 123156980039726) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192783) (lf 134153237332016) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 7748569341049868779540) (lf 62129722695729) (lf 62129722695729)) (node (lf 3490139) (lf 7748524331441874059332) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1269899) (lf 100065222246416) (lf 1269899) (lf 1269899)) (node (lf 11142328842871013457934) (lf 131955757547606) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1761493) (lf 1044957723055947856) (lf 1761493) (lf 1761493)) (node (lf 16712114361) (lf 115455969345572) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182981046450943836164) (lf 9150666010240467468316) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405189058262908968) (lf 127556167467016) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1827035) (lf 97859890708488) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 945853783786012720) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615939732) (lf 102266124582956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 12818677796) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032745) (lf 81367081975828) (lf 8121032745) (lf 8121032745)) (node (lf 3522871) (lf 9003001997752602951730) (lf 3522871) (lf 3522871))) (node (node (lf 22542605918217) (lf 138550679928886) (lf 22542605918217) (lf 22542605918217)) (node (lf 131956429430928) (lf 882810542673657912) (lf 131956429430928) (lf 131956429430928)) (node (lf 7852679251) (lf 828753594659684388) (lf 7852679251) (lf 7852679251)) (node (lf 3309923) (lf 1044942872938086468) (lf 3309923) (lf 3309923)))) (node (node (node (lf 85771571773572) (lf 117657408552976) (lf 85771571773572) (lf 85771571773572)) (node (lf 62125695688721) (lf 9150593980134220103758) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003542139083) (lf 127550597431391) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 7231952430489609371686) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 95668786282536) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 860288693830090772) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 909828284765110280) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 891816085010481200) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 131952938975276) (lf 1237135) (lf 1237135)) (node (lf 7046995977) (lf 1098983323579875366) (lf 7046995977) (lf 7046995977)) (node (lf 7315742795) (lf 882786895388868628) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 891813888537444408) (lf 3547567) (lf 3547567))) (node (node (lf 57727649128457) (lf 116562057658446) (lf 57727649128457) (lf 57727649128457)) (node (lf 981902380739747986) (lf 1044940129527726140) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727597867093) (lf 1098971775351734308) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309941) (lf 8560226109981379395658) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 80273610948740) (lf 85771570872336) (lf 1044950569519480914) (lf 80273610948740)) (node (lf 102815948431499) (lf 123157516910646) (lf 102815948431499) (lf 102815948431499)) (node (lf 134705007206611) (lf 107764958199876) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986667575) (lf 1098979471933243428) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175854089) (lf 95667980976156) (lf 26939175854089) (lf 26939175854089)) (node (lf 133053122240658) (lf 14965571592) (lf 133053122240658) (lf 133053122240658)) (node (lf 53332555767837) (lf 101158828146696) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 891806189405732906) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627475) (lf 7822257249148155150376) (lf 12550627475) (lf 12550627475)) (node (lf 139100905906333) (lf 1044916484390510612) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693605) (lf 107759387836424) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 1098987168514752560) (lf 3522847) (lf 3522847))) (node (node (lf 1315106069726691365) (lf 117659421818926) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 114912858267791) (lf 107758515421232) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194347) (lf 846758101054357524) (lf 16175194347) (lf 16175194347)) (node (lf 3195219) (lf 9002947960054632546364) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355835527) (lf 7600833256674315042832) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 123159127523406) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856248672278) (lf 108858899685446) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 1098986069003108388) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 108864469516296) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520916) (lf 936839987327189000) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056439) (lf 9002902914162754109482) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 9298113868637915480104) (lf 121506572230805) (lf 121506572230805)) (node (lf 1441222253529661472) (lf 107758515421220) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 15638257863) (lf 1098992666072973320) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 1099005860212703280) (lf 3359023) (lf 3359023))) (node (node (lf 127004935774343) (lf 8855392014166615818286) (lf 127004935774343) (lf 127004935774343)) (node (lf 6510223377) (lf 882810542271004722) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991999184976) (lf 9002947938064399990804) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3293533) (lf 9002902928456405270596) (lf 3293533) (lf 3293533)))) (node (node (node (lf 13624270987) (lf 116557896908816) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 136354072559706) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711950549) (lf 1044950569250971730) (lf 16711950549) (lf 16711950549)) (node (lf 16712016057) (lf 127550597431332) (lf 16712016057) (lf 16712016057))) (node (node (lf 117108525670547) (lf 6715389554328785485864) (lf 117108525670547) (lf 117108525670547)) (node (lf 136351858475176) (lf 134153237331976) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450695248) (lf 108856349163528) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658034785) (lf 1098976173398310960) (lf 8658034785) (lf 8658034785))) (node (node (lf 221199) (lf 117659287601196) (lf 221199) (lf 221199)) (node (lf 117661570228358) (lf 860285396503117862) (lf 117661570228358) (lf 117661570228358)) (node (lf 136905372803301) (lf 936830091722522644) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 7305757431078695960632) (lf 3391803) (lf 3391803))) (node (node (lf 57727649128487) (lf 117660227125306) (lf 57727649128487) (lf 57727649128487)) (node (lf 12470512453668972429395) (lf 1004411580903374904) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7718199347) (lf 990883183660941348) (lf 7718199347) (lf 7718199347)) (node (lf 3260781) (lf 909835983628353606) (lf 3260781) (lf 3260781)))) (node (node (node (lf 94568470151300) (lf 136349106503696) (lf 94568470151300) (lf 94568470151300)) (node (lf 7583703085) (lf 8855419056655101018196) (lf 7583703085) (lf 7583703085)) (node (lf 120410684874907) (lf 1099005867393450088) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 8560136018197622521894) (lf 2072701) (lf 2072701))) (node (node (lf 12416376981) (lf 8264925063722461151272) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150620029098) (lf 882786897200971796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 101162317971464) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 990895278289027120) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 8265069181109560524844) (lf 1826959) (lf 1826959)) (node (lf 1486246157188972619) (lf 860288695306485802) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16040943787) (lf 990873288056373268) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 8117513249515194957880) (lf 3260741) (lf 3260741))) (node (node (lf 128105521160359) (lf 138552290541646) (lf 128105521160359) (lf 128105521160359)) (node (lf 1744981) (lf 891820491177246788) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 107756703318052) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3424633) (lf 9002956974950468698186) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 8560235120479169036368) (lf 155653)) (node (lf 127555698237606) (lf 138552693194836) (lf 127555698237606) (lf 127555698237606)) (node (lf 46734814781461) (lf 936856481008582724) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 120952453464100) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731956875) (lf 9298239956233342550032) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 9298167937122211463254) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 891794094777597960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 9002893904764476096550) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1515669) (lf 1376296) (lf 1515669) (lf 1515669)) (node (lf 4094124077) (lf 909832138022010900) (lf 4094124077) (lf 4094124077)) (node (lf 1925351) (lf 936852081955274760) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 936856480001851440) (lf 3457297) (lf 3457297))) (node (node (lf 6509830173) (lf 8855446056262632734764) (lf 6509830173) (lf 6509830173)) (node (lf 128657491869899) (lf 909832139498405930) (lf 128657491869899) (lf 128657491869899)) (node (lf 68727060930605) (lf 7231952420594004721684) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375433) (lf 8117450201319434911804) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2483200005) (lf 6420223621556246741008) (lf 1098999263142969436) (lf 2483200005)) (node (lf 129204361715851) (lf 9150539923744552026166) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443482325) (lf 909835982755938374) (lf 16443482325) (lf 16443482325)) (node (lf 16577880279) (lf 945859281344233508) (lf 16577880279) (lf 16577880279))) (node (node (lf 14027071633) (lf 1277980) (lf 14027071633) (lf 14027071633)) (node (lf 31339772796951) (lf 12818186248) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492372788973043740) (lf 114354578292744) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609204125884) (lf 93465736511530) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8043618171440365453450) (lf 119858042454056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135011022429847708) (lf 1098983322371915796) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15638241477) (lf 1044943972181000200) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 1044949469739221040) (lf 3309861) (lf 3309861))) (node (node (lf 56628003282983) (lf 7896026214343152943150) (lf 56628003282983) (lf 56628003282983)) (node (lf 8781650092566125297806) (lf 114355585286192) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943791) (lf 8560172037099036901396) (lf 16040943791) (lf 16040943791)) (node (lf 3359063) (lf 8560280145480326545468) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2751602697) (lf 9297933711458680799248) (lf 2751602697) (lf 2751602697)) (node (lf 59927477723173) (lf 119860995244116) (lf 59927477723173) (lf 59927477723173)) (node (lf 16577650887) (lf 1044946171204460618) (lf 16577650887) (lf 16577650887)) (node (lf 16712130793) (lf 990902974870536228) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161436819) (lf 138548935098396) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 122609505796104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232471708) (lf 93461709930504) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023647) (lf 8560280135584721895466) (lf 2023647) (lf 2023647))) (node (node (lf 121506840682645) (lf 6862972516317008347180) (lf 121506840682645) (lf 121506840682645)) (node (lf 14228693124) (lf 115461539381284) (lf 14228693124) (lf 14228693124)) (node (lf 16577781927) (lf 1044956066809085960) (lf 16577781927) (lf 16577781927)) (node (lf 3195187) (lf 7748515314347014651954) (lf 3195187) (lf 3195187))) (node (node (lf 1035927981531660455) (lf 9298239972726016966702) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 132505178595473) (lf 990896933328093234) (lf 132505178595473) (lf 132505178595473)) (node (lf 140753663541480) (lf 8560280123490093989908) (lf 140753663541480) (lf 140753663541480)) (node (lf 3440993) (lf 936856481880997956) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11611021451) (lf 100065222246416) (lf 11611021451) (lf 11611021451)) (node (lf 1071961176664260750) (lf 136355548954736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1794139) (lf 1044956072647655516) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 882796790993518630) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 7895981175048344272936) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 860278798225293332) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305041) (lf 7248150536) (lf 15101305041) (lf 15101305041)) (node (lf 17249050873) (lf 936849882931986480) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319055) (lf 100067101294636) (lf 1319055) (lf 1319055)) (node (lf 7047012421) (lf 1004410480183771174) (lf 7047012421) (lf 7047012421)) (node (lf 9150666052579048063144) (lf 747678905225494548) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3350935) (lf 8117450199120411656248) (lf 3350935) (lf 3350935))) (node (node (lf 26940786647049) (lf 1736788) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410953392339) (lf 105015709368376) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 846770192460890148) (lf 16577880275) (lf 16577880275)) (node (lf 3441009) (lf 8117513257211776352326) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1161938600137375748) (lf 3383707) (lf 990906274479308880) (lf 1161938600137375748)) (node (lf 58827831894059) (lf 131956025983066) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045589) (lf 1004418178778546244) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863572) (lf 1098976173398310948) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11745222795) (lf 7822176177757792567324) (lf 11745222795) (lf 11745222795)) (node (lf 1378164162030886930) (lf 107764958093380) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 53332555817045) (lf 990873288056143880) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245789) (lf 8117504232420335550502) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 123156577386536) (lf 3959660571) (lf 3959660571)) (node (lf 4094009373) (lf 945860935041040404) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 103361341259784) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 107759387836464) (lf 3293461) (lf 3293461))) (node (node (lf 1319069) (lf 9298239971626505338924) (lf 1319069) (lf 1319069)) (node (lf 1053962173398212746) (lf 1044957720505810986) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13429788193594314407980) (lf 7231970434992514236436) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260747) (lf 8560181066288524214332) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1613957) (lf 7822176171160722800656) (lf 1613957) (lf 1613957)) (node (lf 1053944578930204810) (lf 9298167919530025418806) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16443416725) (lf 990900782491205702) (lf 16443416725) (lf 16443416725)) (node (lf 16577650871) (lf 1098981670956531748) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 119857237147676) (lf 5570207763) (lf 5570207763)) (node (lf 11437512781245968695318) (lf 101161445556232) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 139103053766869) (lf 134148203511816) (lf 139103053766869) (lf 139103053766869)) (node (lf 974959) (lf 7305793452179133595690) (lf 974959) (lf 974959))) (node (node (lf 10478020867438799962132) (lf 138549740404776) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564847) (lf 105014769303588) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 1044946171204288520) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 1044950569250865200) (lf 3326247) (lf 3326247))) (node (node (lf 10847144907794660253702) (lf 102266258800686) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6510223439) (lf 127556167467056) (lf 6510223439) (lf 6510223439)) (node (lf 8855513644349823500462) (lf 9002902902068126203924) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490135) (lf 1098981670956924988) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2885902347) (lf 8264925050528321617936) (lf 2885902347) (lf 2885902347)) (node (lf 26941189349415) (lf 138552693194836) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798001593970114710) (lf 990906273606893648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 114356457701412) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182981046450943836164) (lf 8265105201110486532124) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3825655849) (lf 120959097602056) (lf 3825655849) (lf 3825655849)) (node (lf 778327) (lf 1044928579017981960) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 828760191729549360) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12684861589) (lf 9150368781461153497132) (lf 12684861589) (lf 12684861589)) (node (lf 1630279) (lf 127556167467044) (lf 1630279) (lf 1630279)) (node (lf 8121098345) (lf 1099005860212703240) (lf 8121098345) (lf 8121098345)) (node (lf 3359031) (lf 7748569357542543196210) (lf 3359031) (lf 3359031))) (node (node (lf 1384489) (lf 119858981978166) (lf 1384489) (lf 1384489)) (node (lf 131955422773392) (lf 105015306715186) (lf 131955422773392) (lf 131955422773392)) (node (lf 140753663492304) (lf 9003056024455457079316) (lf 140753663492304) (lf 140753663492304)) (node (lf 3539297) (lf 9002956971651933814852) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11611119761) (lf 102264245534736) (lf 11611119761) (lf 11611119761)) (node (lf 3288719401) (lf 8043744299713359953998) (lf 3288719401) (lf 3288719401)) (node (lf 121510733439179) (lf 120953527591004) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 1044926379994775590) (lf 16980598971) (lf 16980598971))) (node (node (lf 1499287) (lf 9150359772062875484200) (lf 1499287) (lf 1499287)) (node (lf 138001394393259) (lf 105013292957716) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101206689) (lf 846777889042399240) (lf 15101206689) (lf 15101206689)) (node (lf 17249018081) (lf 101162317971504) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269903) (lf 116559775957036) (lf 1269903) (lf 1269903)) (node (lf 7047012361) (lf 1044940128051331110) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621449384) (lf 801722100888240148) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3473729) (lf 7674737348549831868472) (lf 3473729) (lf 3473729))) (node (node (lf 57727112224777) (lf 1966192) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953375891) (lf 891817742196850748) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 990885382684229668) (lf 16309182643) (lf 16309182643)) (node (lf 3539313) (lf 1044943972449714246) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1138823) (lf 6346382602065745772560) (lf 1098992666073202768) (lf 1138823)) (node (lf 102816082665643) (lf 102266795671606) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443416787) (lf 1044942878508122180) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 936849882931986468) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 94568469331996) (lf 13892968591) (lf 13892968591)) (node (lf 133603213598867) (lf 122605478772744) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398294557) (lf 91262015537160) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719037) (lf 828755793683021866) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 7822239234749645635624) (lf 10537361547) (lf 10537361547)) (node (lf 103916399599773) (lf 990873288258060308) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047258149) (lf 945863679390810120) (lf 7047258149) (lf 7047258149)) (node (lf 3440925) (lf 990900775847247920) (lf 3440925) (lf 3440925))) (node (node (lf 1843361) (lf 1425454) (lf 1843361) (lf 1843361)) (node (lf 131405666967755) (lf 105015708942384) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 7748479269057321205780) (lf 7584211023) (lf 7584211023)) (node (lf 3457359) (lf 8117504244514963456060) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764803079) (lf 94567664025616) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350187) (lf 138550948364346) (lf 33538393350187) (lf 33538393350187)) (node (lf 9003002017000365523092) (lf 1044943972181205062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259515496) (lf 990899676335603748) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 107764957872136) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890928797) (lf 882796790993436680) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105583) (lf 7453376411968333201450) (lf 2105583) (lf 2105583))) (node (node (lf 10478164998020239958036) (lf 8265096200508301541416) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8657510449) (lf 105015708942372) (lf 8657510449) (lf 8657510449)) (node (lf 6912794663) (lf 990906273405468680) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 120953527566384) (lf 3195179) (lf 3195179))) (node (node (lf 127005338443943) (lf 131953073193006) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412305) (lf 134148203995184) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926084186161) (lf 8117504222524730900500) (lf 70926084186161) (lf 70926084186161)) (node (lf 3178845) (lf 8117459212916736180292) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1400971) (lf 102264245534736) (lf 1400971) (lf 1400971)) (node (lf 11142328842871013425166) (lf 136353804124246) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16711950551) (lf 990907379560972370) (lf 16711950551) (lf 16711950551)) (node (lf 17249018089) (lf 1044956066809085988) (lf 17249018089) (lf 17249018089))) (node (node (lf 1243039678521843716) (lf 9298275991627431346204) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12416639145) (lf 127550328922120) (lf 12416639145) (lf 12416639145)) (node (lf 1827031) (lf 101158828245000) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 990889780730806320) (lf 8658067553) (lf 8658067553))) (node (node (lf 270363) (lf 1409068) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 7248535588) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 846758097832935444) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211577) (lf 9003056040948131495986) (lf 3211577) (lf 3211577))) (node (node (lf 57727112241189) (lf 1523770) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 882806688410271800) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 846767993437601828) (lf 7852679219) (lf 7852679219)) (node (lf 3342691) (lf 9003056050843736145988) (lf 3342691) (lf 3342691)))) (node (node (node (lf 94567664795780) (lf 119856431841296) (lf 94567664795780) (lf 94567664795780)) (node (lf 3288703017) (lf 9298167932724164952142) (lf 3288703017) (lf 3288703017)) (node (lf 121510733373595) (lf 127558314983528) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 7305739406784581795878) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 7600842277067709333544) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 1004403881905946644) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 936849882931986440) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 909830483788398640) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 136350985551916) (lf 1564823) (lf 1564823)) (node (lf 7047094281) (lf 1099000915765919782) (lf 7047094281) (lf 7047094281)) (node (lf 7315742763) (lf 909808493555744788) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 9002902921859335503928) (lf 3178821) (lf 3178821))) (node (node (lf 57728185999369) (lf 117661569302606) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089988771796639890) (lf 1044957721713770556) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 112434676557187077582389332) (lf 97859890708516) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3342709) (lf 9002947967751213940810) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1089541) (lf 7600761199080276983824) (lf 9003056058540317540434) (lf 1089541)) (node (lf 129205167038635) (lf 131953610063926) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510330785941) (lf 107759388057668) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130803) (lf 882808885621522468) (lf 16712130803) (lf 16712130803))) (node (node (lf 44533509398537) (lf 95667980976156) (lf 44533509398537) (lf 44533509398537)) (node (lf 133053390676114) (lf 105014500835336) (lf 133053390676114) (lf 133053390676114)) (node (lf 68725987057693) (lf 103358119837704) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975676) (lf 936842186350526506) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698111123) (lf 8264979106917989695528) (lf 14698111123) (lf 14698111123)) (node (lf 103916332482716) (lf 1044957719029415956) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852564549) (lf 1098986069003108360) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 936859778536783920) (lf 3178789) (lf 3178789))) (node (node (lf 10773348923201055662084) (lf 123156980039726) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 113813078204559) (lf 122608700391472) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 7305793440084505690132) (lf 16175194343) (lf 16175194343)) (node (lf 3227987) (lf 8117513251714218213436) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208417415) (lf 7822194185559232315408) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723179) (lf 131955220676686) (lf 59927477723179) (lf 59927477723179)) (node (lf 12618104422856248573974) (lf 1098987173548294214) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 936857579513495588) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013723795) (lf 119857237147676) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 108858027065352) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008927827197329564) (lf 990883183660941320) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056431) (lf 8560199070791429079082) (lf 2056431) (lf 2056431))) (node (node (lf 12684861595) (lf 8855446054063609479208) (lf 12684861595) (lf 12684861595)) (node (lf 1441222253261226016) (lf 122608700391460) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 15638257831) (lf 990907372917112840) (lf 15638257831) (lf 15638257831)) (node (lf 3408175) (lf 134148204101680) (lf 3408175) (lf 3408175))) (node (node (lf 100617059360903) (lf 9150548926545760272430) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965201) (lf 882803389875388466) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991730552880) (lf 8117513229723985657876) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342685) (lf 8560199085085080240196) (lf 3342685) (lf 3342685)))) (node (node (node (lf 11476885643) (lf 117657408552976) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 138553095848026) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843413) (lf 1044957723190165586) (lf 1843413) (lf 1843413)) (node (lf 9445854497302812360888) (lf 1099005860212703268) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312389) (lf 6862963506918730334248) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 134148203995144) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600452128) (lf 111055640854536) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1056889) (lf 846777889042399280) (lf 1056889) (lf 1056889))) (node (node (lf 188431) (lf 119858310889516) (lf 188431) (lf 188431)) (node (lf 126457663250566) (lf 1004400584578973734) (lf 126457663250566) (lf 126457663250566)) (node (lf 132506789388457) (lf 945837291111481364) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506491) (lf 846777892263657528) (lf 3506491) (lf 3506491))) (node (node (lf 31338833174537) (lf 123157785346106) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470404365078758055954) (lf 909832140437930040) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16577896691) (lf 1044926379994693668) (lf 16577896691) (lf 16577896691)) (node (lf 3309933) (lf 7748569368537659473990) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (node (lf 3288670225) (lf 9298140914424935563348) (lf 3288670225) (lf 3288670225)) (node (lf 138003407855771) (lf 134153237332076) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 7453367402570055188518) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237141) (lf 8855220874082240544808) (lf 1237141) (lf 1237141)) (node (lf 9224227824150620029082) (lf 1004410478975811604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1594336947366314084) (lf 1098979471933243400) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3326211) (lf 1044938474622779440) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627507527822) (lf 9150512896649229615148) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1486246156383641610) (lf 860290894329774122) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16846250187) (lf 1044916484390125588) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 9002956965054864048184) (lf 3293509) (lf 3293509))) (node (node (lf 12349415590) (lf 117661971955796) (lf 12349415590) (lf 12349415590)) (node (lf 51132995625029) (lf 891820484734795844) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250566740) (lf 108856349163556) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3449251) (lf 9003002010946742485066) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 945870278205522000) (lf 90119)) (node (lf 15570763945) (lf 123159664394326) (lf 15570763945) (lf 15570763945)) (node (lf 64327135158293) (lf 1004417079266902084) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 127550328537124) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731956871) (lf 6420223628153316507676) (lf 9731956871) (lf 9731956871)) (node (lf 63225878470707) (lf 9150666047623862812768) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029609626) (lf 909808493555515400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 891803992932794406) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1515681) (lf 113260972589096) (lf 1515681) (lf 1515681)) (node (lf 4094124061) (lf 909808494965243924) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 945859281344233480) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 945863679390810160) (lf 3490065) (lf 3490065))) (node (node (lf 270353) (lf 9150593961442522431532) (lf 270353) (lf 270353)) (node (lf 119860593516682) (lf 945860936517435434) (lf 119860593516682) (lf 119860593516682)) (node (lf 13429788193594314408036) (lf 7748461254658811691028) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457353) (lf 8560172059089269456956) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 92368640737296) (lf 1099005860212736104) (lf 4630683653)) (node (lf 837765199746654346) (lf 8265105215404137693238) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832803989) (lf 936857580520210502) (lf 14832803989) (lf 14832803989)) (node (lf 16577880247) (lf 990895278289027108) (lf 16577880247) (lf 16577880247))) (node (node (lf 114359947894926) (lf 113260167282716) (lf 114359947894926) (lf 114359947894926)) (node (lf 65424767508531) (lf 14965669896) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709890978005) (lf 120952453365768) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056887) (lf 9002812842170206535722) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (node (lf 138551150084252) (lf 1099000914557960212) (lf 138551150084252) (lf 138551150084252)) (node (lf 16443547845) (lf 108858899480584) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 114356457701424) (lf 3326245) (lf 3326245))) (node (node (lf 56628540203047) (lf 8264961095818015064110) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125265038) (lf 115461539381296) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 9002893894868871446548) (lf 16040911055) (lf 16040911055)) (node (lf 3408215) (lf 990895279363031100) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740061023700435124228) (lf 95667175669776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12684992683) (lf 123159530176596) (lf 12684992683) (lf 12684992683)) (node (lf 14430036119) (lf 1044957722653294666) (lf 14430036119) (lf 14430036119)) (node (lf 136905775456441) (lf 1098989367538040868) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 9298086840443081441308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 115461539381256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 846770192460890120) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 990885383758381098) (lf 2023615) (lf 2023615))) (node (node (lf 12684894365) (lf 95669054717996) (lf 12684894365) (lf 12684894365)) (node (lf 15302434948) (lf 115455096930340) (lf 15302434948) (lf 15302434948)) (node (lf 15503777959) (lf 120953527566344) (lf 15503777959) (lf 15503777959)) (node (lf 3227955) (lf 9002893911361545863218) (lf 3227955) (lf 3227955))) (node (node (lf 1035923583082487942) (lf 102266795671606) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132506252353681) (lf 1044940128856637490) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124957392) (lf 990873289130475540) (lf 132507124957392) (lf 132507124957392)) (node (lf 3473761) (lf 9002947964452679057476) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11611119755) (lf 7896026197850478526480) (lf 11611119755) (lf 11611119755)) (node (lf 1071961176664227982) (lf 138555109113976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278219) (lf 1044956066809110620) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 936839987327270950) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 8043555127638289121320) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 1004393986301149204) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821469) (lf 134148203610120) (lf 17248821469) (lf 17248821469)) (node (lf 17249050865) (lf 945857082320945200) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564833) (lf 9297978762848117375020) (lf 1564833) (lf 1564833)) (node (lf 4765294601) (lf 945860936248999974) (lf 4765294601) (lf 4765294601)) (node (lf 1080992019110461608) (lf 9002758786880050085908) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375425) (lf 8560172056890246201400) (lf 3375425) (lf 3375425))) (node (node (lf 57727649128485) (lf 1753174) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605361361107) (lf 1098983324787834936) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 882798990016725028) (lf 16577880243) (lf 16577880243)) (node (lf 3457393) (lf 8560235114981610897478) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 9003002014245277368400) (lf 1106053)) (node (lf 10994736881380318609451) (lf 131956428636256) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 64327135043605) (lf 990899682979577924) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498644) (lf 846777889042399268) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892706443) (lf 8264898035527627112476) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 127556167467103) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057755) (lf 1044916484389896200) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245757) (lf 945847188461338662) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107144219) (lf 131952670539816) (lf 6107144219) (lf 6107144219)) (node (lf 8389107757) (lf 945837291984273428) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 891820483057057800) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 1098986069003108400) (lf 3326229) (lf 3326229))) (node (node (lf 10805813393) (lf 9298276000423524368428) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 105014769844266) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590572) (lf 7305757411287486660628) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293515) (lf 891816087560699964) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221666949) (lf 8264898028930557345808) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422538) (lf 116560715481146) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134705007206597) (lf 990900776048754758) (lf 134705007206597) (lf 134705007206597)) (node (lf 9150697582724241866934) (lf 891820483057057828) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570224147) (lf 123155772080156) (lf 5570224147) (lf 5570224147)) (node (lf 11437512781245968597014) (lf 122607894986760) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 121510733455517) (lf 91262686642184) (lf 121510733455517) (lf 121510733455517)) (node (lf 14093889000144529899614) (lf 7674728333653995716650) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10478164982626875818004) (lf 7822347321140702724136) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4094107697) (lf 12818186276) (lf 4094107697) (lf 4094107697)) (node (lf 7047274535) (lf 111057922768904) (lf 7047274535) (lf 7047274535)) (node (lf 3424553) (lf 115455969345584) (lf 3424553) (lf 3424553))) (node (node (lf 10847144912192706764806) (lf 9297996778346138517550) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7583965263) (lf 12818677808) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 8560199058696801173524) (lf 1974385) (lf 1974385)) (node (lf 3359067) (lf 7453376426261984362564) (lf 3359067) (lf 3359067)))) (node (node (node (lf 5033517067) (lf 8855220860888101011472) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 119861129461846) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101255893) (lf 1004423677142073424) (lf 15101255893) (lf 15101255893)) (node (lf 16712114409) (lf 1098992666072973348) (lf 16712114409) (lf 16712114409))) (node (node (lf 1243039678521843730) (lf 8265123215508996046876) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 8120639543) (lf 120952655151112) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 93465736462344) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 882803388063301680) (lf 2105473) (lf 2105473))) (node (node (lf 14832345237) (lf 9297942734051098345516) (lf 14832345237) (lf 14832345237)) (node (lf 5839118407) (lf 127550328922148) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642281) (lf 134148204101640) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 9002947954557074407474) (lf 3424567) (lf 3424567))) (node (node (lf 26940786663461) (lf 123157516910646) (lf 26940786663461) (lf 26940786663461)) (node (lf 1080987069898670224) (lf 1098983324385181746) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1990771) (lf 1098959680724369428) (lf 1990771) (lf 1990771)) (node (lf 3162467) (lf 8560280149878373056580) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11611119749) (lf 113259361976336) (lf 11611119749) (lf 11611119749)) (node (lf 3288719377) (lf 8265105228598277226574) (lf 3288719377) (lf 3288719377)) (node (lf 138003542139091) (lf 1098999268176199772) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 1098969576328527910) (lf 16846315739) (lf 16846315739))) (node (node (lf 1761431) (lf 9297933724652820332584) (lf 1761431) (lf 1761431)) (node (lf 138001394393243) (lf 860285395295158292) (lf 138001394393243) (lf 138001394393243)) (node (lf 9445746397716005126304) (lf 882806686598234120) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17248952545) (lf 1098979471933243440) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564827) (lf 117659287601196) (lf 1564827) (lf 1564827)) (node (lf 7047094341) (lf 1044926379995160614) (lf 7047094341) (lf 7047094341)) (node (lf 1925227) (lf 828743699055116308) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 8117459206319666413624) (lf 3506497) (lf 3506497))) (node (node (lf 31339370061833) (lf 2031736) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605092909203) (lf 945860937725395004) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 1044928579017981988) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3178869) (lf 9003056051943247773766) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 8560280157574954451026) (lf 1204359)) (node (lf 96218878664843) (lf 113261912113206) (lf 96218878664843) (lf 96218878664843)) (node (lf 14295916693) (lf 1044942872669577284) (lf 14295916693) (lf 14295916693)) (node (lf 8121147479) (lf 1044936275599491108) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842263877932630150) (lf 94568469331996) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102266796662930) (lf 12818087944) (lf 102266796662930) (lf 102266796662930)) (node (lf 68725718605853) (lf 93461307228168) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 846770192460939306) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550643867) (lf 7896026211044618059816) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021037) (lf 1004423673115541524) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852630117) (lf 990899676335603720) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 1044943972181000240) (lf 3490077) (lf 3490077))) (node (node (lf 15100813457) (lf 113261375242286) (lf 15100813457) (lf 15100813457)) (node (lf 114912858300559) (lf 105015977410608) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 8117414150532183326740) (lf 7584210991) (lf 7584210991)) (node (lf 3490127) (lf 8560226102284798001212) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4765048839) (lf 6862963493724590800912) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416811) (lf 116562057658446) (lf 59926672416811) (lf 59926672416811)) (node (lf 1761367) (lf 1044957722384859206) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 1044942872669356068) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10403094675) (lf 7822239228152575868956) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 107758515421192) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218653) (lf 891803990382395400) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 8560181056392919564330) (lf 2105567) (lf 2105567))) (node (node (lf 10537361557) (lf 8855392010868080934952) (lf 10537361557) (lf 10537361557)) (node (lf 1441222253529727024) (lf 105015977410596) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16040927463) (lf 1044949469739221000) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 1098999263142838320) (lf 3244331) (lf 3244331))) (node (node (lf 100616656707719) (lf 136351119769646) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843434513) (lf 860288695843356722) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 8560226080294565445652) (lf 62129722499121) (lf 62129722499121)) (node (lf 3244381) (lf 8560181070686570725444) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1663115) (lf 1179664) (lf 1663115) (lf 1663115)) (node (lf 11142328842320922066958) (lf 138552827412566) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1843415) (lf 990907373118521426) (lf 1843415) (lf 1843415)) (node (lf 141303956185273) (lf 120953527566372) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312403) (lf 6420241649148895789096) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 12818677768) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 103358119936008) (lf 1827023) (lf 1827023)) (node (lf 1056893) (lf 1044932977064558640) (lf 1056893) (lf 1056893))) (node (node (lf 270359) (lf 113261241024556) (lf 270359) (lf 270359)) (node (lf 127007486173319) (lf 134153237332004) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506789404841) (lf 882786895388770324) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277113) (lf 1098976173398786098) (lf 3277113) (lf 3277113))) (node (node (lf 31339370061863) (lf 113262180548666) (lf 31339370061863) (lf 31339370061863)) (node (lf 50033618231379) (lf 1004410481391730744) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896947) (lf 882796790993436708) (lf 7986896947) (lf 7986896947)) (node (lf 3178861) (lf 1098986069003436100) (lf 3178861) (lf 3178861)))) (node (node (node (lf 94568470151306) (lf 123154966773776) (lf 94568470151306) (lf 94568470151306)) (node (lf 26941055115281) (lf 8265105231896812109908) (lf 26941055115281) (lf 26941055115281)) (node (lf 138003542139035) (lf 1099005865245966440) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 7674674288259443916838) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 7822203205952626606120) (lf 14429642887) (lf 14429642887)) (node (lf 138001260044443) (lf 860290892853379092) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 990893079265738760) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 936852081955274800) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 138550008840236) (lf 1826967) (lf 1826967)) (node (lf 1477237857751449668) (lf 105014769352746) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 7181262891) (lf 936830091722620948) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 7748569360841078079544) (lf 3195205) (lf 3195205))) (node (node (lf 89464347826477860678582308) (lf 123159127523406) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1089990970819895442) (lf 105015977803836) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13724936103172250681428) (lf 101158828245028) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3252619) (lf 8117513259410799607882) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1409359877) (lf 7895909104260166680592) (lf 1098993765584830546) (lf 1409359877)) (node (lf 129204227498123) (lf 136351656640566) (lf 129204227498123) (lf 129204227498123)) (node (lf 134704470319301) (lf 1098986074036666436) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130791) (lf 891816085010481188) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035389090458612408334) (lf 9150368772665060474908) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1089973376620322962) (lf 91265840758792) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725718556701) (lf 107756703219720) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345000124) (lf 945849385739485226) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627467) (lf 113260972589096) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198956) (lf 105013293449236) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852564517) (lf 909835981346619400) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 945866977925742640) (lf 3195173) (lf 3195173))) (node (node (lf 1315106069458231300) (lf 131953073193006) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 131405532717199) (lf 108864469516336) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 7674728321559367811092) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 8560235109484052758588) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355901063) (lf 8264916043329066860560) (lf 13355901063) (lf 13355901063)) (node (lf 33538393350181) (lf 136353267253326) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134471) (lf 1099000917913403462) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554793) (lf 1044943972181000228) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161207443) (lf 123155772080156) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 122608834625544) (lf 135801968320663) (lf 135801968320663)) (node (lf 9298167940976811344028) (lf 1044926379994693640) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056415) (lf 7748569353144496685098) (lf 2056415) (lf 2056415))) (node (node (lf 14832345243) (lf 9150593959243499175976) (lf 14832345243) (lf 14832345243)) (node (lf 1613893) (lf 108864469516324) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1044950569250865160) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 9002839868166017318962) (lf 3506479) (lf 3506479))) (node (node (lf 127005875364007) (lf 8855446057362144362542) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192721) (lf 891810589130145842) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 8560235087493820203028) (lf 132507192074449) (lf 132507192074449)) (node (lf 3318163) (lf 7748569367438147846212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624369291) (lf 123154966773776) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 131956428636256) (lf 131403384938639) (lf 131403384938639)) (node (lf 2040021) (lf 115461539594322) (lf 2040021) (lf 2040021)) (node (lf 2056315) (lf 134148204101668) (lf 2056315) (lf 2056315))) (node (node (lf 14295474325) (lf 94569274638376) (lf 14295474325) (lf 14295474325)) (node (lf 33539064487979) (lf 134155384815624) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 114354578391048) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 882806686598234160) (lf 8657969249) (lf 8657969249))) (node (node (lf 10551960966120767406094) (lf 123156845821996) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 126458200121478) (lf 860288695038050342) (lf 126458200121478) (lf 126458200121478)) (node (lf 136904835899561) (lf 990873288056274964) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522875) (lf 7305793459875714990136) (lf 3522875) (lf 3522875))) (node (node (lf 57728185999399) (lf 131953878499386) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512451469814947858) (lf 990896933730746424) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16846332147) (lf 91266713174052) (lf 16846332147) (lf 16846332147)) (node (lf 3342701) (lf 8560226107782356140102) (lf 3342701) (lf 3342701)))) (node (node (node (lf 3154255887) (lf 7822347307946563190800) (lf 3154255887) (lf 3154255887)) (node (lf 7583703081) (lf 8265123247394833252438) (lf 7583703081) (lf 7583703081)) (node (lf 138003407790235) (lf 81367081844744) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558125) (lf 7674728331454972461094) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1515671) (lf 9150368779262130241576) (lf 1515671) (lf 1515671)) (node (lf 9224227824150619963546) (lf 891817739512496148) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 882808885621522440) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 103361341259824) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 8265096202707324796972) (lf 1318945) (lf 1318945)) (node (lf 1486246157188947978) (lf 882810541734133802) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16846250155) (lf 81371108605972) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 9003002001051137835064) (lf 3342661) (lf 3342661))) (node (node (lf 127555698237606) (lf 119860995244116) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327672045651) (lf 1004411581708681284) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 111055640854564) (lf 139104933028083) (lf 139104933028083)) (node (lf 3506553) (lf 1044946171472969802) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p34863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c27e471b8faa13f238cc7d309f9057e38c815e8dfb1c6c0af400d8dfa0032379c6f30019426e28b909a88d3132c234443b899a10ea21ec4cd08790e462678390a2d3132426f44db8992136a26ec4c909b944fe0c5913ea0e7134c8394d5f8652357a8b3c5251c7143562a390d4a1d3062487450af8dc642ba3bbc5ed0eed42e626990b8a0eb0cb483a5165805a0d1a82cc52520b14136258904c8e8b00bc3a24263865a098a134c32d04d10ea626b83a88903134c24043a389ae0e8a1d0c4d707410e9e26b83a685870cac16142c786560b1a164c32b05910c06194830085f70ca417d42f986520be2824c0592091113626a844c85830cac16042c586560b12244c4d30911121626984848907134c241448789a6121a277c4d109dd450616b9140a1030cac8405163805a1e3a219c02f08654586291860aa2bf029c8aec039038d456e09c817ca2b3141c305472f8ffa1cba8abc7510f5b1f2c3d6474f8ffa1d3a8aac03902f9454e2d085c4a2a3085417c514f8326029a8a6c70d0fe5452e01c9143038d45262a2853d0cb9451e366825f02f94516020854706c1450e048808d00354506195862301da0b1289fc4c90dc6137a81ec11f207944f624d8e34a2470cb404490749f93101c7e450bf881e101c7e54131821a133471983d70f5e1ec440688090e221e9c0988157087538d60c591229c67044433283d708d135760c98108825f42fc0974d579aba38cc6ab84011c69138e26484e2a27713542688462a27314f42b451378b3a166c2855135865603b416051338f8a1fee3fe87faa26313240c2849b09bd44be29e8564a25b37247e88405203144ae35986bb0d3544962f69124a2531b9c34e51279e1e36042028f30a24b03141fa512389921b8c26f90b3067544862c0850a85fb0ca417e511f82c205ac084511d82d205dc084511ba22244660c6816b02a5445e05d83f6a22b134c26a83f0a22715142a086cca22306340844e5181760fd26afc66d05f935767288d5d07fa357a728c40b080a3942887c8c3060e28ca854c6e721511c0e3df8702a21b03b4163510b8a760d72831c53d03891cee831873a85ff0ca417f5109865219b417f51078b0201841165105896e0f4a133c32d04cd440e13191018b52169428550ff8a320d023bec7bf0ef943f60568025080e41ec87dc70b01a11c363df870ca1f31a6487bc4250c1943d63bf870f8eca1c3a879cd3d1a92100c68b50f18a0a141c33c50ef8a02140c33c504b8a8e412a876c59704e601fc12950eb8dae0ce2874c4c90dbe0efc27046a580da019c35280390035439e28b80212135439628b86850b1d1c263a18708a1c7431437286cca1c3065c86150df8c8e195c36650dd809e08423a1c8030e853f5e86e851f0a363f5a86ece390a2e38ea6ebc1e503b2375a86dcdfb03a6399286cd0d91f8a147480a50d98a2e14647e34777818a0fe2380c7010eed435e01d809506c14356158904aa1a7006c82882930589434602b8386a19f046408a8386a19b1354829801b022605f2865c80d0e7543266a981d31ac9431e3e1871390121c4a862c6690cce142a861c089014d01ee7008e6703a6337a03bc077002201ea860c057071142fe0ad809ea17b19ac25886a0874b135c04a83a4a177015c1c550b98cde0f9c24250b789620c6c35150b58992062c85784e121671dbc3e4c7cb0f9142c616690af83160cf2856c02b016a006a855c3290cea42a62cd86cca14f134c19486770d9942962f680c50535428e20780ab01a5428628a819ea13f1c7c380c8050e0142762d085c8a13709140d050998cda1b3284bc6e70d3542563ec8720a12707b40ce509189fe0d72847c683081a17ea846c5730b15422e0388137028605f2844c2eb02f9421e39487d6a10b1de43ecc7f70fb1420e34285fa8df31be43f885faa10318b407c82c48f131e244018774a0ff1474013840f068141f620380ad01a541ee28f81a0a0f3034c385c7230c971f84385463f8c7e192c36650778b3e172283ac5a104cd41ce3358484a0e30154038506f8ac641b632286550d9941ae29e81fb0b9b0adc2c8c03d039116362c884f30b19171e2e386b50b9941a62b9858ea0cf16040308388816b02dc05a817ca0cb149472d43a58b560e92132c32d04c940be26b85ab075137b611e8dec8d4b04dc0a1806702fa02d481746a38d461ac4352502f80e6006c09b8143205d1cb626b83a48dff1bfc3965063901a1f8a3c0c8030f111bd637a87808e67200c39950618006417e2ba82108f3f03bc0be47838df21e7a37bc6f70f051d1621583448e571cac40287448df71bec39c505d900a1caa82dc5230a4a38ea219c52708651e3e2928346886710cc1a44261865a098237dc6fb0f1d1cd639588050e69416621583488e53200c39450578e8e1cde3fb8736a0ab02ec20b80e28e0b1f1c3f48704a0a703cc07b801aa0a303d4078801aa09f03ac074801aa09b19ac08c8484a09701040e4461381720a6a306c6130a061832824c259044d411e05c90458bc60a6a821c11502320e2a820c6b90d6e04ec0a2817ca07f141c14881caa07b1ae4358821b05fd40ee35c86b1022e0bf281cc0b9003540d681a903787720ebc51d503594be0eec43c50338d721adc818c039205f00f40be434b805a0d2a816c02b01c540ae11e8243048a3782814c18b0671) (ReplayFast.packedGroup 6 0x49bc4c84b598baa17e2485c329065602a4055829716b50a9615282cb165249c432d845916da2a740f6836d1216186c073925122ae10f2152d27102ea1ae40b386c716b2197422f82a516c21494153c349005e0422152cb5f24e22d6422f91eb08c211645b98b2906520cac207840308122b9490a8b5b153a0a9415381e9121642c448651eb859a24225accb5f165247ac0f18b58a3d72d7c195832924a648545ad82a7054a47aa939c5e1222d47ae938864f08b211845b68a9d121624340c586e306da0dd48f5843ca4a705d40b38108a16342c489f47058e0a494a938c32b13de0b6c1678b5ea4df09b45ac526da36a0672935c50706ba49a61f7844ca4cf1bac2b085c48bcf17ac2f351ff8036450c8ff5265804a0662931c52722c949863778197078e13ba92fc26504ce08640da850aa4bb185c31a47958d661b0c2e246a981021eac3d287950f820e443549252a13f427c0cf525b824619dc24250a98daa42a292cc085010e006a8bfd17f0679495e31582c8a4ab1b8c92950338d6a40cc133525383120eec27152518c36039c157524f893a04ca926ce2b1a1a079477f524ba46a01e2924cf1706ce3c2a923cf391a96079472d524583d2381a921d243248a385c0f28eeaa48b07cc0f68df6a487335467c81e7193516ee3e287c70ff61f9c31d86ad0b75490605f801aa15b01548565179830a043c248917922d148fe07c844ca47b185c31b40bf818602fc0be523b87520f2291cc00f002a01e291bc55d0b8d48d6194811702f948ce25584eea463045c17f51e18d62172281fd03f23c146fe073861b237e1daa917c5ab012a0e9a905c0e72415477e171833b0eb61da2332c31923bd11ae332846aa45b0eec43d522b822e357a876c5e30c1d15b633290ec8ad715ac27f856ca4531c1404f42ad86be0ea20afc0e70c36057c3a882aca44f02440de8266a44b0364070801aa44700cc0d7522181be054a90fc3cd240716ac901521da21a0f3290dc57f045948661e98ef68583298424e88c281e303c416052178f2a1f1a90ac0b9052d42a68b490a90d151d4e3a986aea427020403f89b8a4230fe421a520fa286099a901c09504cd43b610590ed24060b8a906c11702a5482e30d82aca4130e94883910ca40f46fc3c952058d621ad4243816d0e59480e3ad873ca40300ac03851ff842e09928fec215221b0254886480d901a07f28fdc6c10d4147e60c891c6a3b30ca48ec51f782da029a8bac18b22e947d628085090c1d20360538207010e155c0e5850b0c4e20328f2c21b23c947ce3d487c4a3e31ec43e151ef867604cc38b876ea31f1ba48c751ed8dce42728f5c7a523d31f0427151e781de11328f2c28f0035433603490cca39304348e451e38226045400d51c9861647228f0c2bb0535477e08b910881b7044c06d8152a3bb1acc35d86a0a3b7189436651d98ce20bf42f3c5e70d99475e2cc8252a3ab15fc11751d38cd612a435051d1842a46540b691088daf0c4436b833aa39f06048e691a38616468a8e6c49d0daa13828e5c2150d621ad417f816d2329472633182e2a38f1bbc27751c58a4e0d228e1c18b0dc6138a3cfc4d50f3d470606e80d7003546fe3d4843ca37b1f2426d51bb805a0d128dcc26104ce169411651b7821a04cc38987c309b946d6393877ea36705cc08451b1859604228d7c083072146b60ca84eea35719dc24451a980d6019400d51a7869e469630d80e70879468e086849d030a45e28d0c0ed0589467e040839106da16f28cec02b00e5466e19d917f013d465e3389196a333021c053519782360a541805195842a09928c9c1110cca0b8a235c11108d5464629e81c6a31f064425b84eea31b0464243518b880e3efa8c4c54706bd461e0918677090d46160c19180a2f745ec8c1c76f0f92138a8c0c6e1067545fe383876ea2fb0224132517b8dc60cea8bcd0c702651cfe3e4873ea2ef02248a351758dc60cec85984e0a2e7148c2b451718fce16f28b7c05700f145b63358486a2d71f243f55151811208548a3c5a104c944362d58264a20714ec2b450dd99b2339c2078c7ea1b714941a150d38f061dea858c7c50f5210ea854c7f10f85428e0f08e06a11f1dbc3e4913e8fab057c3ea508b8b3e172a841c6d5093a45a283dc4031ae538ce2d082628ebf1d7c3e64dd7818a17b414e4813801e005c07146a580561a92408c32d228d04c624a8130901f00ac845480d8656434a405c32b221920261969102900f375c86d44df8db6137a402c517211d200e28f90828ffb0ca48a847f7899638ca3f4c66921511f2e2bb90dc8f7f009483d47b38dc642c23b9c0272145138626484e088d7132c23546fd8ee61bf23b8c7730ee11d7e3b9875e8ea71dcc3a9415f8f96057a38bc7cb0e2d1e5e3e587968ecb1f2c3d947078f961c1a006c76500191c9e3b287268e971d943a547bb8f7e1eea3d0c7bf0f411f9e3f487e68f2b1fa43ca47878fd21e1a3d4c7fd0f511fc640488068f6320243d8475b90121d6a3e8c80d0fa11ebe40687ae8f4b20343d24791901a1e423acc80d0eb11d36406874c8fc31f843f847b98fc21ee23b1c7e10ec51d5e3f087568f6f1fdc3db478b8fee1e2a3a0c7f70e811d5640287548f9f200c3e746f390061bca3ccc8030f311abe40986ae8fab204435747d3901e1aba3e8c80b0d5d13f63e884fc8f9f)) (q (ReplayFast.packedGroup 6 0x4b56014928525aa0d043bf87270cb62a460148a91033d4b56202864f18c502c694280b1080a103c97f8c62816300a40588a91033e1c9438692d5024e035296cc01500e94b56194832b052e2bce009801900e52a46977819882bf0d04842858a81630cac05882db25aa4bfc0148199039a2ecc56d803302be0674118823324de2e420afc32906561c7439286f30e1a01240668127052e004c03940b186520cac05885cf053102c619582db00524a1419481cd033e4be439187e10bf619ec62f8803100a2fbc62a81510641026e194832b16320a649428b0d25b22bcc97f8b250ba6100c142865b15da14249768ae90a06141c54580290332073c1268233033a1c7439087330e521e643a087cb160a42ec2b184650b5e0f841ed82831522002405881870136057c0d452d9a50a0ca41958a9d033207445868029164a100c96c530186520c7c0368320a5ab02a496a4ac7a5e64bc497e809900524a140cc93032602067c392870325f24bdc5635301a5fe0264014819915b600cc5d9930118f94be697c819ea6072a445768099005206640198b1f26030904968c19d25a21c9297fc32906562a7297ec19903a6073c55252f3a5e24bcc57c52fb839e2e6297cc407015a43ea97bc033008d4bce5cc8285250a3024979823121fa4bd61428c32a5e749bc5bf823321fa30ca978c32906564852106c1a7041a1f3a977c1cf03a22e52976c329065a4ae2975c1a303f92e0e194832b242a2e0a973c4030bf12e0e9738b8325d30dcc5484b83a5ce00a40cc81d5250a4284392870d25d2103c1b98b83158d4ba697492eb06520cac1968055045e142414c52eb86e62a8a974c0290332075485081990a5e0ca419582990b9e178c38e87cf0aea31f2973c1990a5e0754194832b065a0a5c90a829900322be42e78509004a08bc8508b7f0e3a1f3c2ba8c1aa5cb0e4c1e652e3849a2e6296fc19b259f42542c552cd848208ec5bb505785be415a965c5e107e930b62918bed88520d225c1c0ad01a12b5e2e48562959b02b483e85fb092e0f8255dc68320d10a96344929a83330a945c18abb259a2b34965819915ae2e7e0148023152d2b5e95192cf25462b5c59fcb9f06ce2a9256bc52106560cb483181cd033e14f40e58015001e2b5c118823f04664a745be814d00f12b5e392870306560cb429e81cb002a00c40079063039a4a8c56b8c2d029a0d9c1978bec95af14f456d87210fb2148c216864f0ac618342d7867b0b1a2b5a0ccd2cb259a0cac196853d03960054018800f20c6073459c8ab51732008496f81990e4a1c0c59f52e18a1208ba96fc23104664a745bf52dd8c9e158a96ac0ad06520cac942829f0bc6318a616c047013201ca566c32b065a418c0fd9253259a0cac196853d0396418c0e68acd1672147c55a8021033e1c943818b99002a00c40078b3f808e0264039814d065e2fa2566c32b065a418c0e692a325aa2cfc2048acd06ce30b259fd2dd004614741b392d9167d4b7628e8a9725b700a496cc19f25af1c943be8340a5ab0cac196853d0396005c007814f25a7109c07152d18e06011a967cb3f06ce2a5a966c32b065a418c0fd8bd306560cb483181fb15564a8c1b38bd8a5970cac196906303f6494a964c41507e94a76194832b065a08a494e822695772e0c55d82a4a58f09bc46b4a25859a2892962c0ab01a14b0e31989eea583141c0e252bf8efa43fa95ec299052e141c00b81ca98670ca41958c1f153a2eea569c22f04912aee55d8c1518662b4a95cc055045d30ce9518367186530f627283d2957730f455d8ab498e300949544abba5460d9455d4c3da5460db41b98bfa98730ca41968c238b0201841174b8b804242825c1c2a52546459428685250a4e0cb419584ff038a07340e583290a0200541178503002e0a7c95c800f068a2e2c1b68b3f187a30e45c18423254a008411d8c2d07161a0c94d8c2297172d3463b8c711716104c215823b18b243f458c52bb96b6201295ccadb15ae2aec5698a9715462aa42ba852d047617543e792b78e3a066a95ac01306914ace38e819ea56321241388878a55f14141c452ad8f5a10f2955c0ad0ba60f7a954c0ab24e94a9e3d08724a54b1b040b7841308461212951c32b065a4a862a3804103954a7e0129274a53b141400a81caa537146c0d0909520d14a6600a8072a52f10fc1af5295849201e2949c39320cd4a4623690baa51f013c2bb837ea51b149c1a1528b8b661622944d0fb034110be293842ea50f1784304442f885e0d2a942c329065603142f6829ea0b300bc82c52838fb2162282bc003000a084c82b828ca4f70f14053526f86520cb493c4b2981a245342fc42a5854a2ca28d8c17502ce46c25b9c1510d352d9e137899e96c3143c572c5b30b152a762f1829893c30c1c4f0490b8cf61842152d26f24f62a740108b6716c214940828ae512160a94392870d01a20fec1a14b71800e011a152c2a5153a00840e6819f0a362dc25b3d26f054a49ec54e8021039a14840cf87250e1a196c0828ae51216034420283fb081e2d9c5b985e12503148c307527f829e40b293ec8a3061222ca93dc201054949e602a8226a4ef15344f7527581a21c2c8505271804a2d7a153c52502ea059c153526f83fa0a928abc43f1ca142c621f8b6d8a760d7a5afd0fb033d2d6e3f08722854b0cac1528901065a) (q (ReplayFast.packedGroup 6 0x1f743798b7b16fe026c5dd8025151a0664194832b065a0a8c1558bd30b162aa460f865313260b6c4f782e1050e073436e8c1b0c6e146c2ba87f9033e1f4438e85310f9d2aa60cc8b7b16fe101c2068c09181e054455482310f7e306c5cc871d0aea073c39987290f9608446008007252211b40d6850907e214d421f8bfa95530ca418e46f38b160cb44cc458b96f62dfc9718198841b04a43ee809b041914ae32990f8841b08342958aef0816103c5e2858b179d14ae1068aa916fa14ac205840907fa2c645928adb161914ae1068aa916fa14ac202840f0de631bc6328c5515b7148c2f0864f0c1d1bce207840501562aa4290802903321b2c0bc815115fe067c38e858b18c62b6c01986f3009e3124236929121a212f428484e507e210fc1d34aff8332073c2c58bb28a570664589858b164a14ac0e78aec8a57100c5868521005206640cf8b850e3a13dc29585350f022bfc21f835906be0e3c00b83f308ca11b4582804f07012df65be92e8970b148401485d50806067c586871d0f9e15bc2bb929116092df60cc81d50a4200a4055840b081e067c392870d16fa049c0654b7d833207542908029033e1c843ec871d0e521ccc393832916fa0c725c1c18323dd2df60cc852f04622df463e8bb30aea093438d820f050e06aa5bec3290b160c846358bab0cf615d49454aa996f62ba4205840f1712162c5c8420d841a2dec554832d133225641358b76955314840148aa896f7091c93747d5815643ea106c7d5179a1484014820d0342271e1198bae851302cc144490b8a4200a40d047d584761762106c20d0e39176629085d78052242a2c5c32902a21a6419042898bb60f82094c7dd013604a45f480290a420944392877d17ee43fc5fb80290a422bdc12887210fb210142078bef17f217841448b7d24de271c976428995ee2fdc01485211772094439087d9047615d42c7867b081e2fe42028bef0bc200a429082510e461d5c0cc86110c1a148c318865317e62f440ea824e841b0664194832b065a272c4ec8999050e0832128c199033e073c5cb41a792a60c1c44a41298fba026c2c58af9025208c411c926f16fd04a604d8bbb03320ca4196812916fe0b7c9718992825302ac01286c10d724bb460d856f0a0214245cc851b16ae1c7439087270e861f640d3867b0d3a162409485b30c9e3052127c2a305a5069e0cc832d0c22307c2ea86850e360a2c0d389a082530094546851b048a2d5c38e87230e421ccc3a187630fb204a45bf92ed0ade14145cc85890b6616bc2b18c14825302ac0cc82df0aea083c109828d06260a242c48251049e01342eb85d90dc204a415487d496e7002c1464b578332067c0d081cf046208e49378b76969b09345764b458a4200a49378aa98462242e96b81a08b170ca42c58aa915de276416f890a95531484014832913b20c1418381a10e4a1c3406a458b8b162bbc202840f17862f3c2f091b1176e194c307852315520dcc5e34ae18aea163a4e3c2310ade140497a86108b171484014819906520cac570890b01561014207840b0b160a8c0e889c7033e0c1c599c7250e1a032a2c5c52100522d14599824503421c843ec858a966731f45f28c5f171e17843298b3325d9162e2b9858a968b2d1461c92ed18922f7428085090ca6183a5a2cb91170e2dec5c48b850bc24a443298b338a02183a2c5c58f0cf6162c5c88b7b15cb194c306458b8b1e19ec2c585af25da141428085090c222f9c5d98ae518ee2cb632d8562921714840148ae924de4bb41188b1f0ade140428481a10e421f64872858f12162c92570c2df06522752563c77110011f7604d8b3316722b1c59a87dd25f22b8459683fb080a103c5a28b570bc2194c3078523152e0dcc5a64b2d966e2ce40cc8329065a2dcc59682df17052dce59b80ab16e54be604d8ac7020a2cd25c1cb8313254bce3f087da96e749bc1188b72a5e31b7419e4b73a5da2d4c2b7851916e51f7604d8b39158e2cd419492f3063a05343ee8ae0a42b119c4ff47dda42a4bc43ee832925e649bc18f8b2d0cf62d4c28c85750b1e08dc59752f58cf6163a979c199048e2cb4597824d065a2652978c0270efa43fc5a952ef8e1e034290ad2ef168a0fec194921516920544190869916ae103c57080bb20594bbe202810515c148562058ae10056485296ac5010a12182290ac14d20a93166021801a9867119c1f04ac79666066415182cb0332068c1958b2f03fa075c48040b1835613e4145409b813602c45634b73804e0d043bf87790e1e1f6406983110b1d26b6194832d061226b2563d285168a2ce4194832b065a0a5c90a829900322b8428385cf0a12140c2f1822f16ae2cb45638b7306420c7c0a88c3316921a0c5a94b7396ae2d1459c8ae10d820ca435c867b18662dcc18e4c33880a08c45a98575186606643ee87f30e3216242fa852f0b5e18c42b18b4c98671df483f4ac786521424196822f165a2d1459c8ae1080a066459b8ac7170709345974ac786520cb44cc8993086a0c2418389a10972226a54ec729035902c6058851d0a2e306a058c32906564bd428c8a9d18f9026e142809b0a42147c619409b97064bc49798ac7250a066404d80b118b24b5497781cf17594bbe01492f8a5ab4bfc63b40b1816218c4014928503324b54207907f0efe1dec39387e1033e17e40e785d3174d) (ReplayFast.packedGroup 6 0x53c25e4b09978245145ae4af189aa135c5b4914518552bae10381c89543135426b8abf228a2a82573c05504552b8e0a6902c87b30f6459144fd85620a621eccb09164e2bc4575800d15c6145457384fd0fb22f2c57e878907b22c5c58586830b62161a584c00d17962c442938afc95d715cc2ba8b0922e22baa588cbcb15fa00b45f64af189aa134c2e985d516221ddc5784c49829e13442698427097905ee0bd8169014d311e0a68326987f0a6c1804be7882a2f9a20dc41b17cd17d634185f4986f14548494c198a2a0672595cb2b228a2d0a5fac18b0dc6423c19e4bcb86e62a52573c4d509ae14bc2968ae7228a2c0a5dccb65228a2ffa5bac4d509ae2dd48a28c3e8d8b1adc362913a971b119c1444b518bc62c7605c829c94fb174c63b907c8f13108c96643d98d921adc26884d70b8a0f221bed1330c750336093914c801b46246238c750ae629f460c800d18d20df462e846707fa0f640668c7b0ba60f84005800506fe1afe3c490fe819b03345a843d98ae61e743c1878b0ef60dfc00190fe819b033458e8a7d18320034634837d18ba0ff48c48c4708ce31d428c8573005243fc3ba87790f021e643ec837f0512013c5e58b8d0bc602e414e82e517ea1a24122858e819b29f460c800d18d20df462e83fd2312311c2338c750ae6009c05690ff0eea1dfc3c087990e1e0dfc14480cd009e2f2c093812b171a2fd4123909886fb00346348c7514fa306426a84d30eee2f2c0d58b1d004e102c05591d721fd06ae20b8bee801b1afc5dc800d0016000c62f877f0e1e06ac35f400d98be1dfc53e8c1925122c740138c492312311c63a85730eea1e041bf92c518ba0f641be800d069e30da006c4d509ae0d6c018800ca58b29f460c802718be1dfc38786bf07f613542698777258a2f2a944c4270d7d317e35f83fb18ea29f460c90ff004e2ee62138b1c8d7f31d453e8c1918921afc35b84d109a612ec25e8127029e054458e869d004e317c5f390ff148a31743bf83d9177129f694492c914fa4b3635f86b709a2134c25d84bd2523054434e513b820a197489d4a7da5924a4462e928918f631d48c48c470d7e1adc2698c690d360ffc233868314f94b269488c5d251231ec8c48c4718ea1afc35b84d3084631a434d84670d06297295ac57308ce0dea948c41309a613541f991152517140c95a5289885210cc936d11d0ca644ea37cc6f90ef548fe4f588a5092227a2911c42306854856283829aa3df14241fc51d7a5de1dfa8c4c4d309ae43428b8c4d309ae01842c0838ca2d7178c14e514d8cf6130287dc01500e143e6212869ca1cb1fec31d4c1f8502307a84cc2e506394176014926d068131f60688c77a29a17ea631c08323ad31266248c538d921adc2e24c4989a213545288c530772134426b8c4898bf103c2028c7b17ce3172629c4d514a531261e48c5298730c6c3504c1f8dc216540c383b7182b2fe419e4c0fa2d616f2604c15709c52fee370833697f345c43b64bf386b60d6400784ff068d2fbe26a84d317c92f9e2f0911497cb02ec1f94bdd8cee048c17f4bd38ae6057e28c815e97a301048c444df899212642f984df226618da5e6c6e721312f1e16a82c68e1302ac2ea80d10e120a325e1c0bf25912ee638780cc976f00dc0d64ae98a7a2ba25c8c66b09012e3e1158b8b8a0a071a5c3c58107152e160f98e0a96fb13941e44b79806a011a5abc107169b03fc0be4b4586ea36ea58fc4bb0232131258cc4bb098a04642444b0d83da2e2a582c2e505392bfe1b68dac95f31a0c2504af7a142154c2fc4aef86da3902574c2b103912aa6336869c952314bc9114a8b85620a6a4e3d2ef0f451dce316923e8e57140427f839306ba19fe00a8388855702cc14682ab034119f601580e30617006403c4287a1a60d02128c1cf0339083682e871e82530ff490a40b18fba026c0588129041a0a1c290802907f60c2c96b825086170c2c290802907f62d5c392870d258a06641fd8329065a19f2185c52100522bbc5dc8b570e4a1c3433f812b0e550a1e290802906162ee45ab87250e1a2ee457783fb01a2035457780ad178604ac143430b8a4200a41fd830b17f24b5c5ab430b83320ca4196830b15ee19f65a28ae905be2d344c9430b8a4200a4055830b21f60942185c0ab0baa14840148b570e3a1c9439187430e1a1f841468773061617ea106c12901621f74106852100520fec96b867c8e5710945e2467f87f6034c0568415178519f62908a90841b1f7409480b101362dec165852100520fec0cc820d0e562bbc5458ae9163e2c9411d85750baa0684974871d0e461f3c3f085330a6217ec2fc867d0cfe1f563e887f90c751cae1068b7b07f61cac29080291552271c3ea81a0938f2dec4e38b8e95532dec29080290faa4b340d0472b8a4200a41fd8b79179a2f3c11d92d70f7d0a1e2088bc4841b148401483fb25ae0ca419581a1033e08c40e6831f0c0a0b6a0d5c3fb01a104a605883fb0fba026c5dd8af9004a02ac0948b7b16fe06ac60d823b251104a657c802517d204a45ab81ab8a36306a094cbbb15f202ac01283fb21f502c63ee809b033204a41068bbb15f22dec01280ab16fe0a1c0d592e301611bce00c80748b17147c2ea819f05160aae3a1871c83574bec0cc40b181621c740cf84f509e20a2c39581aa81631ca43a180b0850f)))) (q (q (ReplayFast.packedGroup 6 0x9c44c7894f059e259c5e3c1b1178d260e29193191c591a0634085231c52090c4aa4837850220e2340c2cb0d7a1ad434e898304864c7441b898d0d021a243428e591cba416c2af8cad13160dc4727863d09ca1ffc8de8984a62b4c5c27148378d7a1ad434e8983106e1a1498a531f8c3218ea98bc7c50c32439298ac2430d7a1ad434e8976906f090c4bb931d1cba07ec2db8e4f04861af43448e5904e20a0441b9315262d4c761218961048641924c1c6bd0d6a1a7428086c91c5238b42928e1d130608dc6f28b5f00aa08ac2d5825d193a09ec98e827906e20d9c4428e231c3e0294925d10b001e00fc925531d8d06389c1b88b7d1c45262613d82751251260e2928e1d059625842db8e230b6a327427f931906ce387c1cc8359087e38942018983089e2624814818b23054c662db8e230d06389c1388947262b16ac5be530d84fe23ba985c28104fe208a977c97320cb09fc46f44b5a5ea38ac83284b5261941962918e5a896b38ac35e86b50d3a4bbc25a47d58c321f5225ad2f51c5632ac8328e391cbe1af435a869d096a2634343837106ce395c7268e4109ca0e641e444b5a5ea38ac35e86b50d3a4c5472f90651c72396c2af8cab03f609c41408837262e16ac12e84b52616258c188931900d2225298bc50115cd20563fd87e4896b21144218687062217cc1b88e57102a20f472684b507a120de41b9231262e224c188894e906f20dc98d894f0612251298dc08904c120de4228309106d4c661888835112a063c98280a6a62f0bfc0b68260a62b4bd472d93138cb615aa987c84104de252a986c32f1c314be6475854d11d94bd62a5850125f24c3c97a8243046e4c346f253118112063c053530fa5f2152c28089551c5608d46f8930d80aa08ac12d8200a613015403a53058a06140435e86c9260a0154115807900ea097408b80a526114c2e35e86b50d3a4bea984c2fd246a0acc983c0bd05354c1617f9231023e01e297dc9630612254a97cd2fb0b664be297dd2fb03e632aa97dc6bd0d6a237c97d869d0a4e4c0e71c92ff86e632aa97dd2ef1c554be6494827512e54bd62d98972872b0e5486052ef84f60c3c50952ed8a0213fc9764b2381562c8a976c25b038e005411552e984b608a296fc113018d42d601090b498d30ef46344be78a364b7a155c5db05552f0e5f38bc2a4bf440492f51e18d7a47828cdc1872335137624684dc964f100459345f58a2e17d226fc6d109bd1aa61d886a8a53f07d494f503f807a40fa927c185249d424e060909297df06245f752e3804a067a585c40116152f361948bcca5af14648345033812240ca899c0f5226530de0108c368f1310bc3c44a9183c22a425e3c0ed178d49a63129268a4e7105c8ab5233832248ca36bc1830dad47360c291cca0531b8c8144421884249ca826c4d320994b4618f92cd864e045c18052c9805a45ba2ebc5210816175a53ec40714f94b1692181e303e232a2954c91f076a249a945d1b9044d4a2605a80e2a4eb14dc29c86cc849f07441275245895e4912936c05524d70144132524587ca47c2914c019002602940a48072a3e3046424251eb8d861af42f79136a33f00fc1ad5189802e03cc93551718a7e0d728a6c03b02f945168a28877076228ea8a2c3bb075a21ba89dd13b07760ee443c513b90ee0ef452f5133836e0b1a7dbc1ef03ea49127d8c18f010e05f2692c409081e3712690cfb11a423edc1b68d249a433ec46908d1306d234627d8d1331f6e3ec469251339a42343a7d8cfb706ea3ec2692cd251f853ede1b88fb6a22b02ac55050e98a5e06b27efcfb91f761a0c7da4fb786e60d9c7ef4d2586ea0dac7db4d219a4a34dc1b28d209a4b0dbc1b18d24a16b074c968509382e205bc847c5e7053941e626b808b02f931ee3db879c98ef0c1c4574c758b020184258838a98d31654040876f0eda1c1c3cb87e7233e028262fc5cb040216740e54c5d8b46142a619c4ef02c2059424386bd0e592fbe139807f077e48a48744bc180d2018c8274b758dc642d25b5c05f08ea0e2a5afc05504592d6e35a86bd0d352cae827810889bb1fdc8f884dc94fb009453e4b238baa0a2a585c0ad18652c260a68055048e4802578c5e30c152a860129079033d1dde05692708d8b24bc49a83b3126d0f668f589ca835706ac26a84d7165506ae584877716ea06ac5788aa1004207b428a854b0d8a0f645e0840716bd2c2655080210a2a2c8c0d58af10eee2dd455080210a961c94386837316d610ac5ad83d88eef2a840f6854b0eee0f64585842d020a081c484477781921ddc1fd926c8eef2a840f68bc1004249d20d5c1ab17ce2dd20d5c4d509a61ddc58481ab17de0fec20783f3222a4a2c5b54bef954207b401092a88357152c0d583d897730c6434f4b6b89aa135c5dc4b658172038a585c54b07b2134426a84d309ae0fec5f78af116ca45145b58bff07fa2c2c6184b6b8a960f641fd8bef15e2135c26a8b65228a10cc5ba83ff080630c43c48bfe96cb152c1ec83fb0d8a152c1ec83fb17de2bc426884d318ba2d941fe8b0b16d531761fd928c978302b40558bc115e217b45844bed85620b6a5e5cb3303412f0626a84d3015202b41fc8af096d305349004b5d927a0eb44994b0989aa135c5844b5b815a101c0684b2782561a1c53e4b2383da067a58bcb5b033d2c463ec85869617) (ReplayFast.packedGroup 6 0x4bfc0d1850d04b625142d98ec10042067438e87250e421ccc38687d91b5e3adc75e83671d62149c01683451d96108c55d8ec49b5f00842ba87cb04223f6402483671f7a149c01683450e8a400403c84131b5e049c83e8ff89d83333469687cb0e661c740ce8029004a34643a28c8e928b14041ca850d128a4a0c6978c3f8f961ccc95b49458042067438e8733128a1f2c99149459ffe0db47ed48938a0213fc35e93071d8216b457389490116029c0b0818f1126062c61f8303060e0bfc4a24ec184020734280850d0b5606cc12d91711d82404469c836d1fc120de41b930e841b2edc106819ea6cf03e4163483784f620da9b2c029033d2a7654e871ca6c73b2475983651d714d866688cc90be643fa9afc5f306813a1e1ba83711d0d4a0e667825b19813fb66a58fd306ce3fb2830c3190d413fce94187208fbf1f5c3ef87330e4e41840ce4ec18b6634dc7608021033a1c7439987cb21823fca9add35b10f209ec9ad530b84b64c2a9aecfc506ce3f825dbc535176d4d6e41b8960a6ab05445ad535181824d1a9a6d05b263223aa996c3b311d13a1e76485251d6516e632d85b89d073a0c7438cc0a6473ae41b68ec8a5df4bbc13a92ef04f624a2743c3671d0d4c2e97f8ccf1d660d9c75c5089804a067209ac49d239a431c09a4de9881e1762420cb4d261623ac13e88409bcf0d7404882609bc72d7402085ab22e112fe24484be930708dc6f1482b906220ac25ac3b3105d05fe4c1817f0a0213fc25a81fd040e14946f392ff21122b9c6f4508989fe4bfc292825b1bd1379e292850126a24d3412d935506e2379a832c27b211112d60bf8b4d20b602242d584b520ca15aa6f7c193267537a69aa8de706ce37a20ebc1ef03ae325225ac17f169a416c04485ab096a140c36586c90326029c6f7932d0f3e05f4991802d00560f24294845d09ca2f0c6ab827b14914c0e9818e5aa68b14ac29492ed88460d126f3cde71c7137a66f482371c81435e02b8074969b09ec86b4983859605fc25a83030a0213fc9768b4d130616b499f934d075609ec9a2534d8a4a140457393551bd64d341b88de7846e379a4c1c4b525da2d344c19312a69b459c65583711c99416e13d935a969b4bb40bf84b5169a416c13d82cb0606140427f934d0b5a4cfc1d59345a62e4d129a6c4ff0402416c97f825b15dd416e28084ff269a416a9abc12306012d369ab92ed02fe12d45a6935b84ea09ac47e4b5d8082071a5a6c6cb0d9216ac0448b5d265a064c5a65359992a076c6544b5d9bde1404983935104ea2d729abc27b02fd4bb69a7817e9bdf13fc97692ff15df4d5457782371bde0db46f45321811a4c829aaccab26a708dc64b53519bd6096c5734deb9c9a08dc6f5534f84f621e613c88789c7b329471e8e30a69b16ac10081b304b645c457782371bde37ac1ba8c9689bf186426f532d82da4cb4130534b9a5235341b28d1ca69300fc223835ea68f0b9c14e534584d626fa9a1c26b133d422613c826b109d259e4b39088a1af09e413a8830a11316ac36586c906c2435c00a9088a68316ac1e449678b561b2c364844722e200540488966a67f0f0c983533d9b4a34946e6533b8792029a998d06b02f94c3617282c8a1f7003c87d49838112064c4c180a682ff05fc4b950658326029c23083c882ff05fc99d86c320ca157c9869330a65f38449978c9aa677081c8325089807e259e8dc908904c11cd600788ec835b1cd40d645b98ca614a20bfc5b9096a20dc98981fb12ce05fc999898383f6148c35e86b50b56260c03483270792139434d417f8b6e0b2c181850109fe4c1c6ec8e5915ce16b46f5808b049a029c4a4817f187d259e0fd850109fe459c655836706e239047268399221616b400789828b7312d427f85b90b6e16cc7258ca920ca080497f8e3f06ce38dc4b39332a673108c8dd49678a4e140c4b352ff873201041ae48ed80a604f403c45b99cb616e472688ed25fe38e499c839915dd4ce629382010a06140427f85ad12cf00b44b353378e9e4942476ce5b195613fc98c85ab15de15341b9835906ba23b471c8451001e0d1299ac45706b12bbe72d8aef195538f61b38e3ca66338642928e1103fa326c99885b71c2a140427f85ad07324cba999c271128d4cc62d581b322164cbe1b38e12a6534ca44705307832e140427f90e1260d0abe3fc88010e9a1dc4157815706714cb6175805d23714cae175822ca6530d3c47250e5867243943b5532783160df2992c18506f94c8e0b9904f26430154130531d869e10f298cc27104fe235a98bc18b187d4c364f78271059e250c5e38950a60f029c04585aca5eb0db41b98fb8a37b396482dc5ad0116453a72cc089229d393e89f90b3205130fe37191832051259e35e86b50362096c4b3869b02a20c7461f807891db09fc4764e2d8b560f3a61fc01900a630fa4b3c25b0d7a1b2435a86c3063e0c9c08b814712ce204270dc01900e1260e28086c9263602245af805500f2051c5e0923492cf4c1c180468182a201da25ac50125ea12d43408967048608dc7078de500aa08ac12d827b03fa090c11b8de50a020154115825b1baa075c4944967a5ea12d44b086b50d021af44b389830a461a7470d897686fb0df42714e1b8a461a141978e1a9307259c340832f1c2d259e35a86810d7a1b0c7148e0f0a461a744c1930d0abe)) (q (ReplayFast.packedGroup 6 0xe443c987910f521f04604931ca70b164c229931713ee281c6d789cea6ff1b2c364937980a601440be4e879d0e20a29b1c2e7052d3ef601d835c96e3185c1a78b71087921e643c8fbd0b424bba7dec8791f7a255275dcebb19553b262bd822a9d73022c1cc914e95df2bbc11982411d923ae41b68ccea55301740be4879a6f2255413d887912aa05fc9bc92a918ba4dfc2d585a908ae0d64100916504b62bbc119824126c54e0e4aa934384f64d0a9c0d11303954aa69bc92a926ff255413d826b26f2267a954c08925514df629b854104094db69b69258a6f701a400d53798b4226541358954a6ef09047555375826e01e29b9c29d059147de0b091f6a6e30a5c9b7c60123d610445ad536da32e44da8f4c0bb23d546262cf86cb0d921b0c89b9053231247a29b5c5f311514da62f88638a49f123c4f44e7d893a39f492751b9802a02448dc45858b0a27c29b0c2371bc94ab625792aca6bf1b0c899908101f245c4941844ca023494430d90110ea14d7665d81e51bb14bfe29f92fea42f0eb41a7921709c54d3629b8566a68349648a75217a42e46ba7f8c3bb1fe14c9604183ad1b5d48f630c923ca58b06241da84e2a1d7060c18890eb158e4b12991c5070a1216b285cc4ad21714c8616282c301ea071a98cc173014d4c1635e86c305224c14164530f83960812985c0ef08c54c1e1849316a60b05ac18052f78c021a6a963c57b15cd47a692c817c98bb14dc2b146a98b4e3172353c081069e1aa41c8843d0f221a9c8f452c58da217cc31b52b7876236ba956c3e723e148f6073931c8bdf1fec2f785f124794aa62d58deea50717b428545ef8c36039c35e86c30f521d3c2f7524b9c7e0d9c71b5207876202046d751bd8a9a154c47545ef8876482c1ea82850bdd18f62f0860e8c7318f43538638a2d34b140f792429fbf09ac7ef50c78c321b7410081a3055e18dc2f890c716b53b0e1358279109137ae7618deaa18f13fc29482070402108c16a8345001e072a84fc3c70b8d3ef61358fbc82ff25540bf85a120cb09ac4ca468b8be61a2a82fc09702f920ce2cf8832a0230d3c07392ac9fff1b6c9924ff1875a20ea7f5c05904553b0e1208ec29fc3020c6d7c0e71b5d3f7e13a88f69d873b0c1198e4c9fb717cc4844fd984d609d447d4fbd84ea23ca6d7c34f0c3636ba47fc27504d623fa7dcc1e7039e32fa7d7cf791eda0d947b04ecb815a2a82762c6c325fe072c01e844c8ea719843a94ebd83e607640f28ddc9d7708cc6674eb589624632759c59f079520ce1e585c690473acc411827504da20ca411ceb3104609ac4124eb384fa09e49634e8981f20b22743c4d925513a16073843a9d074c848dc4e7da18e45a24a0c6db12811d4e30d875324a136be90383909a7312741888e4e9a6f0b3c98f4d199c6e079468c4d0f9a1e07cc0f38ca49a5f121c240811d07e9343e72581e51a6d33a61a78617087930fe36f84e296f30b641034b7182ba0e4241bd065106d252e9a6905b263209b44a5496786e60db471746ffa13e011a106c3ad262d05fe5bc935b02fe4bbc37f8b71263614045af9321040214942918241011216ac125823f039a143427f86c9229e029461f8967041a0f2261fc5251a1a3e241b3924b1f1d2dc6120823316e207ec12d8c3e96e3081c0fe852504b62dc2661c029068132e69ae8d3896f305fc37f823304824bbc2808b7904022b9c61fc4ff199e3b241b68e871d724bfc7614b798a0213fc2d6817f0dfe08cc12085250a022b9c6678e871d660d9c76183991d712dc627f8ccf1d0e3acc761836725fe3ae2106ce8316e2346c693802904192dc6010819f0e3a1c94394877d1b5d251e060817c928b1a243428f7e8dff25cc4a3894507561bfc999494789fe25140bf92ef03fa4bfc103855f0a4a148c9ad8099039a140428683952666092c2d5825b03620f244a38b711a2230fc6644b7184b6092c27f850d0052067438e87250e421ccc3be87d916e24c2c3e58d2e96e32dc496b87cb26c225d25b8ccf3157725d41678964928f0734010819d0e3a1c9439087330e061df43ec894716f23ebc3e58eac928f07341b3894715762dc482f4abb9d6a3aec96b935f12e925261388948928b25149ad4893806642d238dc53506a11bfe280817f25de4d6c4a28395014a028c44981fb0a4a148c0e6850d0d92092c2d5931b26422d7c75e8abb2682492c65c8cb51a2234746878573176e14d439486ff0e361c742ea819d19d200741729304997300a40ce871d0e421ca43ec84e51d0a2edc6618cb91cfa32f2742cd291a3e348c73ec68325ad2aee28092ef03f64d6c98d8b5f264216ac1258395014a028c2af85250a4602640e6817f0a1a1b24010819d0e3a1c9439087290e061df43ec9341249639f47428bb709ca2aea742c4e51d8939f64ba90ff09ca39f2740c5f325ad39f61b386bd0d6a1a6c4bb85f325ee3a2255dce851cfa2aec7404ec59fbe41a47d74ec18246046c1fb4ebd8a02224c0fd931b16be082499085ab0496251405280a30a4a073428686c91d7a4a0c68d8029033a1c743948bb72496349a75ec50126362d7c99085ab0496029405185250a4614343648021033a1c7439287290efa0f249258e831b5f251c5db8fb8928f0d9c27283411fd610247f849458a0213fc8de4893859609c410081cd1126251c280839509fe) (q (ReplayFast.packedGroup 6 0x9bc4ce484d84e221324d1c00f2531267e579829c928f1af435a92f684af020c12b48d38d961b2436182c902fa4d1c466c6cb0d9202f44a348c18d7a1ad425b8c3886731b7419c42c18582299a1b0c53f06c122e636e90e491630ce43b587fb1a6e18e44d185f3135522b630b89a4913f021c021480d8d7a091c17e874e8ea700f49c0474f8af608ba39fc52318b916b629f8358866313fc2d6413582c64c62099cc7713b9043e198813310f20194035806d03261ad436586bd0d921b0c087854b18ba1cfc28085030a464cfc827808b20f23ae4231914f2482042c22683ab03f602fc08491a907ee03240db812308e208bc34d824906061d3c3a98183025a1c4c3e1813504e230fc4e04135950e04d4544474f8e9e09c444e86dd030604b438a87130ff61f0c69b8c3f134d1d3e46086dd030604b438a87130ff61f0c69b84e31451043e43c819300da0cc4361880d021e0eac3a7480d85aa03b48d081090f5f02e4816410f93de21e40c9806d06624c3c45682cb00d60d1409980650d961af436486b50d861b7444f8457101a11341ea938703164c5c69084e30606028c1e487c102fa168c3d78249045e048c25e86a1141a09c4087489f90f20cc403583450266164c231889f1a420f0c4588271132922c64cf89f901062822456c109040a204c9c0489f8a7e3ae41ac480d8a7e3ae47de8dee8ea7227c13888d2866304cc0c983310756029c043808b263a1cfe36586bd0d921ad493a8c5d0b5b14042d6433188ba04cc43c806500d601b40c986b50d961af439f937d0ea6203462e85010a462cac0fe904f0b5a1a749129079036e042c4f78331270e28341978271271622c2406c73f040d1d4e39f937d08ba04cc43c806500d601b40c986cb0606081c0fe8c5d0a022cac82785ad084e489483c88cf036e042c4f783318dba0cc41678333139e274c73e88a08e7f21e439f82cb08ba04cc03686b50d7a203421286a10ea5203639f82cb08ba04cc43c806d0d6a1af434e8753866228341388a13062222c23a7c0a7010e4c7239fc303059611740998331a62e4e1a099c87900ca01ac03681930d7a167c2ce859b1b5e04cc3a782cb06620eac05385c702da152c2ae875324c22034124873f045d203643c806d0606115c4f786dd114a279c0c1861721c91d4e1d580a702da4624231474f80ca166c0358193040e16fc2ae880c866304cc43c80650b3e36bc2cd859d00da064c35e8753049208bc19883c724c2029c2e3816d0aba1cfe17e90ed250644a424484c2866321e4099806500d6064c2318331014e171c0b6874e866304cc231887900ca166c3a98249045e082407f82d5059616742cf806d03261b2c3648593014616fc0be82010236048c0d18ec507ee12f42f086a313de233436e8331115a0c4439f89a1010627ea456c8af115222cc26f88a08e7f0c445028a11134244c439f82568ea70b2c43c806b026601b40c982470ea60f1c9308457014e171c2ae88ad26da0c82456c5c70a960c0c4f784a90dba279c30b863b0ffe20043d687710672055c0c1843b11520f5c4564753860603fc16a82cb10f201ac09980650b3a01b40c986cb0d92118c3a9914f02fa16fc1008ec5117227bc466d3171422273c45790eb140122e698e801708c60c0c1658317024a0fac89b88b9262e298245cc2d505964c5c86389ce8ea7064c35a816d010e028c62f874f8aba4622099c87902660eac2e3855d22c6152c0c980a7010e05cc0b6845d00ca167c6d7859b0b3a01b435e8753020a1d3c1248c09045e0bf49418af10912485a3a7c0650b3e36bc035806d048e1d3a3a9d22502111d3e181816d08ba114c35e82cb05aa1d4c9b6874f06411d4e4618a610dc6393c8bc848b090e296a3a7c3030bde1b7489b936f050a294430b863b0ff220043a6877124160ce40c188b88bdf393c814848b0ed62d6c3fd9368826721e409985c70aba458c0c980a7010e05b422e80650b3e36bc2cd859d00da1af42f78249181208bc17e9283091213045789225086917be43c81330b8e15740c980650b3601ac2f782d5101917be43c81330326029c043938103fa0b2c03e859f060611749c2413388a611742cd859f00ca01ac03681930d961b242c980a30b7e081c100931d05960b5407f81a3002e05f408585ef04923024117812313de1b743a787530306233418883390ede1c5c9b88132919b2a1451689c31fc229d23a7c18b09c61f143d4874f1a72228445591a7114d1d3e4e98a0b234e27ea2f7c2cb0b3e164c18193170bde28ac54189c11fc229ca2f7c30302160b2c2c986dd0bde4d14467832102461d4c0c183390ed61dbc3a7871702664dc45429251145917be36e83030216164c89b88cd0642048c3a9818306721dac3b78717026617bc9b8c49714b117be54285ef145923364669136919f181c5ad48cd862e4dc23a9c8cd119e22e446884cd0ea54e2e69c89f0a1d7186487552418d961b24361804324821132987c0eb01fe4c3a506c89b13bf0c444d0446991620c1c4ef410f940628344588a13021e19842468468a63b1b2c35e86c90d6a4c729c0c6cb0d7a1b2435a93809b5f15e41c44a0993f228246d789d0a71315346a28fe99fd20d9c7e75387941e09c44ce531d840e080416a9380a61f4df49875217898210d2604c6bd0d6a44a421286a08f27062c90b4391869e) (ReplayFast.packedGroup 6 0x33047498e5b03a6352a660cddf195607546604ddf83da377a7dcc88f061a23a27beceeb1dbe0dcc66a4f6d88120d0278bc37306ce3fba6a1c40907fa350a75ed04f1ab93a8e75e8fb926b123de47b8271126d385e0118bd29bbf377c0f08e5a9b0f36146c584031b0d32be0f48cae992b147c79e41df9bba32fc6548c9503be326a65fce1703d6074465f4e179d4633e26eece1703ea07740f48ddc9c2f39e46e981e11c2d39e60f681d31cf13b2628c85131cb53b1628a851b0a423f4a75cc541038d3a8e0ea8cb09d373a6c20784051ef93a6e7b584071ec53a5e74b8c831916100c6494e979d2e103c2028d429d2f34742038d149cfb17542fd4def9cfa338c6f78c989cfb39f48518dd09cfb07b40e98e6c9cf7338c0f58c989cef39dc8934d759aea35ec6b981291af139de203840f1e0d0c2e009830a9bdf07b40ea8cae9bab174c2fd4cb39baa342c64e81d5196537566f78e2903c237526f7c1d303da39ea47ac26b11e937666728cdb993208ec6624a8995123c146ec8cd895132a246ec836319b52a265448cde9bb30dac1b88f029b473c9c11d8e9c91f724f413888fa98ef31dc67eccdf1e4a0dcc7824c7798ee0dbc1ba8cd898ef338c1b88f0a98c704d48fb80a720f23ef262fcc5f19c6336c1b28cd898bf49241b683731e0531768f38462821b0c1c0864c3998ba317c61c8ca498bf07740f48dd898bb39dc70a81d319e930e60e88cba98133d8467a83731ef12fe62a9855114c92d9e5b38d0b19fe0dbc6824b6796ce0dd41b98f8296cf3e1c1b88f969657096c76446618bda1982578c51b033d2b1e28c8fd695130d9c7884a859dbe3b841b38cd494eb3c3478c836719c928265098a0894b7381c751823b1e7128b674c823b1bf528ae6fe823b1d35265e51589971e160d8c78b4a2b9e0a3c441b28f24942740ac75282391c11282674b8eff047637e2502c185236d27e63708bf92309277e3e090cb18c527162488a44821b04345c149c383061f4a4e0d30b021126f67d7836f06d23d7a142c6dd050a0cf24dcc0bf07e526ae2a685bc935336f42018da2934b1b8419e458b8156162a4cdd07b1af1265e1b4836f1e0526468c190ae919b062c371917a9163085408b831505fd220e10a831704911d7e8e6875f239121ae1d585c690d30c6c85e48538502214a256c4ad0d351e4e2f9849921510a165638638806f00dc0d7410f821e270c142879310d2081a3c9c9c3050a043c43c8067031a081c1248793022e1d3a434c18d027a1e4a3a9d2b90491043e08782850ea5219e255918c90bf09bc4ca485d9f8e13947e8484b8502212a429c26f1389212e13789ba908f2204138884a8f270b542ce85ef04011d4e4d1931c8d4f233400d45ef8d961b243a9915503950cd68e09110850b0cd42f782850d8644cc07691a1032a4dfc084845d005602e48e080e28cc303141fb443989521a6a1c8ccfd06ce3daa19ac2850d8617bc89985370a96043c2c989c30aba16fc2cd859f0cc20d743c991a12506211c0c3826f066a10e44ce899b132e0eec30b8081072110e690989c1137a26e4916834f0d4e0e4421c8fdc908f167c1378847133a266c30b837c908f27044de89b9245a0d3c7b64793850a17bc4e1859f0cc2043c2c989ef10be211c42c885d0db61e4a40ecfc71fc60d9c69d45ef8bde214c2cf881d08ae164c13789971336481c4c84853910a20722f7c81d0a9622142f789ef04de0b3c4c845ef8b3e17bc0c3826f0dba26744c88997076a4c5240ec54b021e214c40e88830b3e115c43d86dd1426219a40ec10f10a6152c40e92b090a727bc1678852903b167c40e481990ee219430c8818903f3ef422647d38c320b3c45c471b806e1c6a330c5370aba166c2cf935e850b270c2cf82cb0a96164c14282d50cc2115c4d4826f13221b7440f931e8cc30b2c330437d83120df2330c54b04de17bc3308619132119860c3837d133917be13789b6850b21e42f78067138616fc165854b021e1ad42c982d51162230491991f908ae04fc0a8887b0492203414286dd10ce1fe43fd874d10e6133430b920b0fa621ac33088689163167c165881d90f6214c30c914510ee206636e93268bdf270c2df854b021e0b542f7881886fb1b6c1dd837c8bdf03fc083937f0b3e0b2c43c86cb0d7a1b2435a859304de17bc22b845d09de26a440e84a915e6268c04b817d024a0c5c89485f10c72207e3ff87ad1336264491e8996903b09bc50688b08bdf061c13782cb13de20742f78303103d17be45c85ef0c32269a40fc2cb0d7a1ad489486a10be2122c31c87ff0f9244fc4ce481d9136207430c89a71a7226aa40ec9df117120662a58a050606167c16589a508ae21ec36e89f910ce060c3ff881f103a20643d6923c934b27bc4d285ef10bd2816165854b140a115c2cf82cb0d7a282489485f110f618e4509c7ff0f5a217442c923d10a528264f786dd10ce1ffc3d6881713f2060c40f881d247a206240bc8630622205a502c9ef0d7a1ad44d291290d4217c424586390ffe1f2489f885e934b26944318d39102d22c60c386dd04de22c24d4c26f242626a44dc92b7137927e636e8339158e219a4eec3550085270e441888585022d9a441c10f256121464288271110921364268281138521364268882938309bc4e049c384de26fa433c63b263e185c43349a590be))))) (q (q (q (ReplayFast.packedGroup 6 0x15f4282828d0b861f6c1a185af07020a3456e84cb098e1f6c2d884e708aa158c5478c170d9a1104522840318b51f6e26584c9089e29622e1c4cb099229642e185790a0a0a341d584e708aa2b5a2e1c5790afa0e041468add0996131c1d58a8f0b62113c27385c30d9a29ec2208c5b0686100c60b45b18996132452c43818f3a0e043ce85b106ea2b3a2d8c375051a2b742d883fb081a0d240178a928b632b742888af70b621a0c57c87b90f761f6c3f9858709f617ea3cec36f0f394e36016805700e54a5e35483a1074e015c61fc093003515de5868b4a87030a34911404f899e132c027857707012bde146836f22ca3072146cadd051a149457b8c7306ea2b6257bcaf70a4a140c61f8c5b005a1e2c9768c66987f104c1a2801315aa0fd41b5843f18692d1e63c8c3f15f12bde1ba836909fe2bdc9598345001e2af494b8ac895ef14340168345168e4bb457b52b388262b2257bc3fb0ba6271c3d187990e4e1fbc3c58af708562c5257bc02515ed2d1e976841316961e2c5a3516f873a3ef285ad0e717d50a361468adc98f7103c067441d883a445a57cc4cb09922be24e3c4cb099a174c1ed479d86ea2ada146d38d051a2ff41b58ab68f17132c26685d307fe1e2c63d83da8f17132c264868307fe1282146d38d16764e3c605828d15f6101c05691f3004a271a146d38d271e302c60e8b3b0a1a13fc55b802126920a340208b6303a64acc018802b0ba6132c26687810f3231e41ed8c0307fe30440a7916f134608c404c90b4851b00842e98a8d0a1a131c01593910e3a0a3400d810326f10a362e984cb099a02a405c83e3177a1e8c3ce874b0f1606841468c79046208ec16e8c03220e2e029c8c4cb099a1e043cc8c7907c6300c054805700354e3e9c68c1d271e2cea2dbc5b717354e3e281850d09fe132c2649273087e2bec1af8bd1004a2adc00b8b6307ea074c1fd8411033e304439286830f7612829c6c37106c62b6428184ff0996132454c8abd0052434c5649273087e2a4c1af840f20fe005c3bd83f50f72104457c8acea1a7132c26684030ba643fc86983daa70f014402b872c98f3133c265857306f530860f592e295bb31e4610837115b931e656e837522c631e28f9c4cb099a02b41ee4c3f8f021ed2145c5db05150dfe2b9837e84a31484128443d987e47cc21e53858d0a145c2c4524b8bfe180c354521b8656188c366433b84f20cea5c3c061170d40c61e2808920ea3ac6020921a9d5b156c2aa850a8de7004c3794cc9a062072a654cead1d620db466449679952259c925521b8a8e0d72654cca9193e0d9465042ed85da486a9acc5a120ea4d64131537d8a0a14042b4536f8bce0a62998d33120e94db62f989eea6d3419c9358388a6cf091c03b45e58bd21794366535f8c4a1b342f4844ca6b302341165347a21614ec7de804120e94d1629e81c8a67f177c2ee86cca65b182c22d8610a64f07ec89c531d8cda0c0298cd0bb0cea160417f433b830e0c3c19d53158dd64272987c18704f20c1419d530b8dde0f1c84e49918dc2062c1dc89908c3b187c30e850aa5ef168493340a1830e02828bfc2d7101502868bf80a0a5d3188c5e352b785022692958c3c10b3e1bbc2e548fd8dbe23f2956c6e50d354a6635685bc91fb06241df84e290971b9c2e44825904a23f41378830908f212c423526986b216b4924c5430d99484e93a85629eeb484c2b5439187223dd2920c3671e1d221644292b0904b0a041388824a47b2f4413385ab0b5940761fe8409203948ae06e80d7065a450c0be8115238131a60c3833a902b15342cb881524b91cee0c386e118d20cea12ac59704aa1cec4d5c6d9135516562ca86d90a9a16f43f287eb0f5248aa919c0ed02112cce0128b33033d48b67e784011f9548ae3cb8b70a42f3c14791840b1aed484e0fe853d0ac5482e2838562907b20f414082791301481e4ac830513b120f6440827b1079479e2a6863a9cef39dc7ea51df8a0e3ef28e6cfe31e123cdc2078d7aa393102c78351b78562031a40ac8150b7946be2ca9206a3130d7c01d872ca30b3c241b98ce0a3073cb478584051af946067848f2b080a35ea8bdc02f06890e162be83848eb712e4351473d8d7a1ac42e242e38d7a1ac48b885c484a71b74105c18b1321056e2ad85552189056607682c882ab09ac182820b0dc2165c0aa825302b2056c8ef41558e7a432c3ad876705c605548c051718aae157486251558a4203562028776819f035400280cea27f14ec2b34faf83f64c4a5b0c57304822d827a2c0ad01563d12751c53725b923ee75188fa937b3ebc4de8f6706c63dc253ec51f14f940fe05e903e9d93148476451318b3246ba893c57b25d143ae33792ac9d6b19ac75a50e58c5a4d9a5aec54716b90e562bc839481e703cc93450c7863248aa854cfd3059a0b4450f4de38a82378a851cbf9124141ee1cc9170a06f09fc13888f28e5f065c27743b392d625c41d9897283f307e4397876aa05715e41c24a3da05640dc1d68a3ca05740dc52f49b584da26d23dbc7b70ef1352e02f847b024923ae6a588ea9cef40742028dcc933739dc4cd91269fc73f8c6c084091ae53f8e206840b1e1d26ee136827f1375245616789149fbb15040e24ea384da09fc4df4def9d4637ba7e9c92b059e244a749cce503da38226efcb75124d352e99688e09983) (ReplayFast.packedGroup 6 0x188c161914926414ee62f483f0a7474e8c49353b784f220ba9dac18d24694ece3d38264a7630c4493e49e193c249f29d7c2cb262d4eb613e8870a75709f443b53a9893e22fa3c9c3090f254e9e4f78901121a0b3c98b44798d9a11e49d2c5e507ed4e8e4458d3912594e861e285c6a73f45ac1644ec99d92252a82fd37920bd4e66413826f11e13b264208879252d2186764939910c13b2613f8281104d36be9018daf1d914e7649983b512793b2683382629d8b17841fb450f9d8a3b2471c850f1c6d4e6e2ff86030a154e6613e890ea72f1acc164515b8a12456a427c27f04da213a424c27d04da2122427c27d109d4e56045808507114abe46f827d10714aa62d0810ea53301541244b7385be2dcc10952978112099a911c08b0b3e0f1439651e78a7a45fa8edc6e722a545fe07685909d1318b474451738cea0c028adc21910112e2e1c590af171511ce2be84730715440e1c98eb0a15f2e1c8868386a06f141c28185629fc30724831803904c93f6e3958393068e003c00892af06b93a6e1c9835c9cc314949114d878362099a657c62322fd314e30b91e68c23117c3084c4f8b3e0d541d34c318a0214243084c1b89aa476a609c5070a0615a2594c5d3015a2ca208ec11d07d2120a071c0b501c603f48ad4c0f9d2a3b3416f8edc98031b643b5876d0ff61f9c94c863a97d3066454b81d9165d2f9e27f85070c212eee113805925512e6613e82d1215d2dfe0e881d319a92ce66578e6091fb09cc2cb86df11fa0efc6074b1788de0fc256ece9b1b0d2ad62828509053a4c82546cfdb12210fae1f589e4946b19843b9428b81660a2a4d6c5610b8d1f7e2ac855f0a151bf681b89b512511abe97d830f060a28d22dac5190a26147481345338a0a14042b2453189fe0d7a170c505055314042b141ad865a1bbc2d086cc83531494881404da26e1712025cb9903322ad40ec803301362eec60d89ad16fe15d456e8b1704622a34194832d167202c4124851b0fbe00840a681ad033a1ec4190804d00961c7429985310cf61ccc3948589041e06a42da82e105521abc44d81830df926b660d832d0652308c6008573167226b45cc8199039e2c5c1188c1b04e22f9a4d6cb9903322c5c59c81cf16f62fa41188c1b0a36066c39087d9065a0ca46118c010ae626b42c74b17a4de306c5cc8b7f15ba08dc1968942835b2dfc0cc8add039e06b256ec199049a2dfa56bc64f22e52b462cc8fe0951f22ec526849d148d293e26884d7151e2b5c527800d06ea2b4256bc3c9189d2a7626a84d706a52a3e6298a4f949e458c6094a4f95a2135426b837306ce00341a98c309477147c58b8dd4947302b420385d307c113de016807289e7047406341ad89ee13cc27881ad042113de0ce87b10e3a13dc39982108f632a740ce47a796ba0254758479d91fa42cc95b45c38232064425581528b6f124c3fb45b18f621e9a2d4c32d0b521b321a9c53b06b10a36547828c8243048456b428d899e132451d828d0b6e19345478a390d6a133426483ab14a2114c1a9843f074e022c2d886090dce44ea2d8c4cd09922a3c5288353087e0a342938adc86a7132454783ab051a16dc35986b10d6a28e42d884cd14a2114c3ed85c307064a341a9850b0a461e722d8ca4f0b6148162918562949f132c2668457149d28e62db828d1472193494692050dce1832902c5030a0e158c3ce4a8f8b6e0a3451c86ed8dda1ba43064a3988ba1334264845314a11f6e1d08a530e59170e51c83a68b6f170c3ed85b7151d170e2e187db851a1f6c21284570b6e133452147db875646b22dbc3ab0b6e46b43ed85b7252e132c26684a9149d1f6e3ed863124094e4609184a7224a4e429c9c123272319dc17e47db899213343ed929714a11f6e94b84cd08c229523cec79d0fb6305a56ec52315b94a5e22b85b6a40b0fec306828ca357149c2854c338a46182256ed39106de0da45fe4ad7823a006a52fc7d314c1294e0b6839d091128e60b9844c8cdf05b4244428d851a16de26489ea894f048c8d5428d88c2115c56e84cd051a16dc25484a714aa295c2f98a428b6f132c2668a4e851b115c26584cd149e0a341d585b7240a30ca2dbc45714710fae1f5936d14cd0fae2f989f0870319bc339850a851b0e0422b8381051a0fac23ac45306850fae146838108ea2b741d585b7099e132451d84cb14b2294c21f83ed07ca0fac5239297272610240158b1494a713242298a470806102462b45b795ba11d426484cb14b2304460e868314c619ac34d86e70b6e297a263c51f07fe1a1c6ea4381899213345288381099a11745214381947211d41c0828d15ba132c26384cd07560fec56b9395149e29541c186ed0c8a13bc397816710e60ef4529859f1d5a19bc3665395875617cc0ca84ef0dd2295a51cc4cf099a28e29c9c40f081a30429c8cc3506c6305a9c7c08b074d2bde21f8b0095af319c204840d182e2c6c520c02f0691170e26684c914a111d623a84cd13cd11d623a85c3217511d622b84748fb70dc456a447588a62b7423a846d1482100c1b88ac888eb115c56b83fb08ea11b42e18381051a2b741a18c171816101c57d87db151a1164081879f073a317453dc53914f52b5e22b8a8f88a6290253dc6250a1529062648a468b872b742e183830fb7133c2648a3b089e12a422a8a37148217cc51f45c38af2)) (q (ReplayFast.packedGroup 6 0x340d58373180d06ae0b484d502e2293c3c481aa89af05c46248a4e835700340d5816909a2135c08294270b9607b458687250e06011c04c83ca8b970dcc59e44d582e2293c3c48a9d09aa2cf41b38b4289ab196c0828171149e1e2426884d50b962bf42318b9d07f6109420881e51fae1ddc60645cb8cb6041454e8171149e134426a836708c62c0c2088c2b174207948aa417b87561b2435b84d109ae05ec55785cb20692abe1d58171149e1e2454e8aaf158a2ffa557ca9d075605c4527878906e22b1455f417b875605ea2b2c0cd1ba905de281856482d305a40bb8aaf01920422557caaf15ea50b454e905917b60d9c5eb542d82e2293c006878906e62f5aa15c5070c1d50a632d932695d307ec5745427a84e009c0118a94a84f2bf400f8ab895c308ec5705425848207949e551ef8a7a159a155c2df05550e368f7838c958b5094603836715892916522895ca84b0d8c1b58ab8948b29144af4e7d8a3e39f2a11c45f05b5475e83f802723ad46d69738521236a330a512c2d1144905c6268817113d5297643e848f10e905c626994252846122c0b4817101be054c1818a5d262e135c1d689e294bb134c52e942593d212344f24a5d859605dc0b480df021122f68ae84918922231424788bc8923124424e8a5ca337466c4f8542389a2134c91f4a45891e25da4e2c4670802291245dc8bb0936271245dc8bd091a22ea0d5c033006a06aa8aed15d14214b6600792d8a1230d141a1800f2121508691b941fa26e1722a0ed101241d4fbe1848e4e96e7175428b86850aea17ec3f787330e862dca9e4c0ad080a0f7a37cc51d08121a0c37c90fea6e3104c86d524fa14a129a8cdd24f13d545769b888aea29b1bbc2cf83c10b9144c60c387d2a0af062404f4d5f807e453262cc27923351606030858104552a0e08b93ee94e70c144664a27871615f43504a23812a48f24e9c30102fa09648ae49a7895e415a450c06f00ce414a25ac6990bc23b046af43b7876e12d23e1c001001203423c8c0ad07c11c5629e853b18b11c4e2ad93e307020492388c4ad024904b628d8892816f00ac02980b7026e47dc1e3816124f615842ab817102de05b40b5854b00364f240db81b302591666335869c84af166412b412d826e05c40b7816d02c200ac9448427085a114c1d5813702160324450818313a604b438a87110e261ea43c887c32386289c4d38a230fa629ca4d3d1a7069e44c44d34a2795061f4c51349d386060c4435189fb1342282c56889d2914322ac457889b11424c94453541b91420abe36e8d37059e186415753c980860d642299288a6eb014c9ba526b8b8a492636186b50cb93a1628587e90ac514fe29f92488b6316c4742525d8a9a4972815d067215e40ac93552fd8d06163295bd0730641474635e85ca971b05bc5c6473b85021cea143c3fd050d3a8e18b91d096ff073c5bf4c538db2314a256c66b09591e760c5879c84a300a41284cbf8a463a8a2f7c5ef197d203602a880c9cf300a49e44b178bd22c5a5f4d2fd17d1313e0498c4e9b0f16846c34c218a2a30825d2c187256d06b626881ac85db0154176428d851a2e92602c28d18092b0e1468ac298a30a346284c4d851a3132625c28d1895309e1468c26901b20349634bc38bc22f0a2f7c1e91cf115062a085ee9a6f1b7469b54198eaa37446fb81dd1931505e6d18e008adb14642c34111822215b2a0ac08b0e59504e1e0918ea82311844f75221882a183a8e9c6e923a5415e08c818d24410aae2ed90570555503e22e84c2a81b074c66b540ba63a0c72a04c0810141501e168854f1829501602280a0a8070b2416d54018cb607f23fbcaef18bd16c62d887f68b6f186c2db42538776094a9bbc23326ed4d869b08e2a81431b7405053ffa29e021c8d4531f8db64c7a9fecd5d27f703a407591a8a7f310fc5e842f985fa0be49fbc57f15cd49ee045927a8c83190432686cca7eb053c9f9c05723394fc620584051ef54fbe18c81528a2714842898e06a7db075463853eb9e423ca46bb90fd1c014fa61df88388a93187c2a453e78776216a9f2c59f109f196c42753e38ce219d475653e1a012176c7a7484f8dd61712412c84f10494f7e24484830cd613129eec935111a34e449d4c158dc230527c3d3dd19fe0db47c353dd86ce0d946854f5f86da3d7a9edc6eb22a54f668ca816d0ff94c962cc932484171b8c10553d785e60a72176c24705d94f56678836519f13dc61b383731ee13a1630d8e84a7a711841e94f139e260d9c78352c58ac2081a59cc6eb0ac219723aacb7f16711c7e3aa871e9d6f0dcc75b47938cda0c5c89446638cc6062c3c945b79d0a16c42db4e8587ae3a12691cd171a460d946a250b3a552171274ac4b90869205636c88148dab3a546fb823b1dd90cee36a833b21664b129e8c2d11a714f3e37783c70b914d961e483d301160ea265bc1cf196d2e360b886cc850f00a4290828717194b9e29093648e9714742ea828b0e961fd497353cd899a132c1f153b18c62093a82ec52120b927869d889e0a797008428d92cf03394f26290819c806f14d401b53c78cba4f1635d869ca7870ae40e453c18db6136a9dfc27d13353b1e80b84051b8937b67638ded1cad3b1e11c82451d8d4c3e371925521664c3a9dec59f07414eee1b68fb4a05f0254817532189fe141c2aa804c8587) (q (ReplayFast.packedGroup 6 0x2cdc726423797ee0be49bb82311c5608dc6f2858115ce01541138c9d16a6488c9da850506ce0dc470f8e23285f0d642e084450d152d4e5fb9377046238ac11b8de515ce327402a822705f22d4c9dad1631c392d4e282836706e2387c7118b378b824ed434542f9a6ee2fdc17c8231166e08d41218df116a650ba59bcbf726ee0be41188b371c5608dc6f2942fa58e2b9c28285010afe1b242b14b2d8a762cb2a16c02d26114dde5fb823126ee08d41218df115ce14048b29302a6ef2fdc1188e2b046e3794573850126be4ddaa13c1cb155e505e08b9238a7c708d41218df0a767007c59348f5888e0d6a13ac27511e94e96711837519392fde17c8231047e08cc12093a527663aac5fb8581258e2b9c02a85050a0215fc11386c90ac6488c68693e322c617047c4868b06ce3e3c2228358a7c708fc1208d0d1f320dc49e4d1631f114ece9d28241046608fc17c82311d562fdc9638ae700aa1414280857f044e1b242b48563039a3434280850527663e648b185c11f121a2c1b38f8f276b11141af800f26114ece1b88f8920b200b41a48d9b20e230b41fd8413024e3eb47d0851f1d954e961208233047e08c47558fab15ce14049bcd16526df3e2499fc3731a194cc61ba8d0ca4eb0b549504f5d902248e217cc2311eba4cc42c082f924ea32749b7933f03fa458c70e937924463ac41b38e1ea6f349d47ae936f266208c4573857f0a0214149638b370b954cfe9b7933104622b9c2bf92c724ea3d7459b933ea6df4cc41188ae70a0249d47ae936f26ef459470e536fa4ea3d749afcc9d06e638a293ac2f904624cc42c08f5d048249bc9638ae71a1a1414280857f24ea4d7c0fe91631f12172c9118eb106ce3e3a9afc23115ce15fc963926f267f2cf49be5275a66208c457385011eba09046868fab06e645947c442f984624cc47ae9275040e07f499f8055044e2b9c64e883705f2388c8b185c11c3a1a2c1b3935f1c3d0be61b8836b1c3a0be470f533f848234341188055044e2b9c41b933f1f32458c2e08f890d160d9c7c7935f888a2f4299fc37106d63e247c782f9805a010457380550a0a0be411353339cf62aba998cf5d26c23d749bb52e38d9a072a966cabf00e94a26408807885f3006c0e5811b051e0be2941c00f005648cc0e552758462208a7aec32f1eba08fc1218e18a4d3478c0be488784d6221a7aece0f04823d7291ac6830d123c02915c6e5218a1a6a90dd33312c1484e16789ee92f725ec41c520b870212028ecc6b30d8617227f8c12b0d1222ca4bdcff1076225ea78cc6c1090d28ae5158f189ceb3814750823b1e6923867098e75039e3b8246dc51f25c5235e47488db11c2239499288d6a3af146c28f8dce87bb1a0c51d437f8f021e641bf800b07b946ce6f59416a2d3179c14d4a1186222842389c017002a1554389511d88fa2e320fcc1f90679444e1c08486a1c70bdc11750df86524f8c2b250cf8aca1a6c1948320823f047c08d801aa15b167c9a650ab953648e2847d1630b8d41be6318a88a0db0f1483b505f8b2e09cc4d54fb78776082a7d8c9e106423b72742c165236539ee19580ed02f9353696682fa959714ec9a4493381de24c60c68acb021120c60c9808902f920be41883b9075e20bc9c78930906324f441883ad271e24ca337c3830ce619bc1d44bff97fe07940f38d4c9b4315945e6907a89ab127c26a4cc38a42330a6afc03d007205f2664c16d219e410c2d183a698fb174c9e44c499bc64ecc5ae4c2b953a303609b817c886310c493f49a9935230346e184091b4130361fe83ff1b4d26a64d48dc8980f01740be4bff9c163cec0f68ce6870f0e241c3857d09092f6e052880e93a73c341b98ce485ff048c17f82fd20ce4a0c25345df8c12274c2ee85df0b7e2f5e2e0856493a7482c304419b8a36066a006c00d13a52f360068d5e8a7f003429f4bbb801a3a12320c00d0c812e86006936e973b003482f4479801a11e25abc00d27492d0e00693b481c700340714b3d801a41b2582c00d16ad2c0e0068bba8b5300342d449b9801a26e257ec00d26bd2bd6006908e95bf00349094acb801a48aa562c00d26612afe00693788bcb00342f24ab9801a4cfa559c00d24d12abe0068cc8954f003490d4a9d801a4a2254dc00d1f612a560069274949f00345e645e7801a179a408c00d2469203e00690ac817f003405f47e9801a47623c4c00d10211c0e006880e8da300343f446cd801a444a352c00d0d491b2600690de8d6f0034871463f801a18fa345c00d2155172e006906e816b003405a4565801a1b320bec00d02f9135e1658fb722d239ea26ac6d10d15134e006806900c6413c036818d065a02240be93b523c606cc74144d1801a357c1ae441b8b02461a0d5c40f23ad05ee2f18b0482e30efc49841698a0e140c2b3400d89ae0034165911c801b05c452784d109a61e240068a9b1572148401484d7152a05a40bd842508222b7c56580ad03561c94391870d0fc2159406941ab801a05c452784d7152a05ec2088acb015a109456f85d30f122ae40b48a9b005214844858c7d02e2293c54d84d109a619ec260815103562aca0bdc171149e1e2455c84d7152a05a454d84d109a612f40938151156605ec392890b035708fc553417b8e1a033a0b4c171149e103c2028adf08362b2a006c17b02e2293c3c4816909aa) (ReplayFast.packedGroup 6 0x4de65778ae7005a14041a3536f8d9a2aba9a9c31d06160a6c98e4ebb9d7609049a94f818846130a755c6911f01262605280a302f90c8e4c483231c660c8c75553618c5615929afc6bb05d20b129a7c32d04c6099401c9166a61b00e40e45303979a0d6a70fc0691cb52da626284c10822129a191c98922a61b9c359832d01aa08c41918b6901da20c49b3818d1cf60c7c12c930c96d308c406a898922a61b9c19180550dde171c1d585a11c3e0c0c9a78b692606099c6f78e85275e4eda981c23101aa01544c491530dce0c8c9a78e1f26054d3e2e390311aae00b472c5303a85a412c72c49899c3e262297ac13d00d2355a924c231064e03528dcc6e5154d18762d0832d0dd618742b251678d9a072271cc2b90ac9387e71c91531c3e1bbc2e39177221a0f2a866c40b13513fb64d4840f22593ed6338850a9837306c314850a9f2f1274452427984f2215a7c6c50904593e2e1b9836d1f663eec1ff8fb49c3f38e48ed823101aa080412c8207065a387c18f4f898bca10d27c3d39b249139062828e409f0702fc1fa4f818d2e1592191c2eb027a0c8a7b5cf81081610347b54f819eca103c7bf4f5b88123622647c53f06b9320e6418da5191e0d9c6d54c8399060dcc1b28c849907320c1b68d9c8c5718ac313850a9eb315f42b24e399c724d3a75bc45d07a53aae8868eb115dd39664b3824116a53906284862e9c7338e4103823105b221e271cc0d522fa081c044832d0462134c70f831c9c5302fc21a4e2585d60c7270fc2eb1609387632486590ac934067c18e1d1a020d8c67f4e1d86d60dc47c04d57865a413c4184d27a2e21a8268dcced1eb20d9c7ad4d0b82ce05e40534ccd814e05e46314ccb80b2025a654c6b90d9617125fbd053233d2d4e7f692f51a360d9469344559952115475b8cca88ab0d941b38ccc86d3115468583691a09115622a8f8d06d63e5a22ac45506d30da41ba8d00966f187432e4b2d81fa040c0be47e99f0e50bc7c0445586da3e2a13bc5452785090e9ef84bc847f068c0cc817d20a22aba11ac6e50d39035606a87e904863274118823501aa355c596823f04ee1fa4121942d1c3a4d7c90183671c3e4d1c29d835907a23ef422a8bf68fd303546558231046a03546ab8055165a08fca168277260638e490183671c824d1c29d910b07a23ef49a4800f237213b4408807084ef08c45968d57047e50b406a8235065a09647558f8904ee38ac70e80270fd214f464e83671c3e4fe49a491031d623894710838f080a43fc3ba8781256a389c89780768fd303541188d57047e50b413b935f1c3909de1188235065a08fc6ab82591d563e2412d8b2d285a03541218e3916a614f465583671c824fe49a48bd11ca611142028b370b82159403b857f16be045c3f488110a1605242ae852304ed2d4e06a82311aae08fca169302847f035411a823101122d4c891826702fe21e48b28e290486387411f935e9c5308c411a808916a6099c0bf916510f2448c06a823f26052d4e59682350112355c02a80d5065a08c471490311cb2090c64e8b531c3e458c1b38e1c9cb332ac72c8e4122c60d9c71c4e5b8392478c828817c9c532cb405282350112355c02a80d5065a08c48668c9d16a614f48b18e1d06ce396c70f4b53993a0294714935f06da387470f802d16a5433659680a5046a02246ab805501aa0cb411882431956396429e91631c720d9c7208e5b9f5e4d24758804120f2203c88f4e599956029472d930306da00b47208b5380f22f4402090cc969b4df41164b2da6de4d8472c8b5301aa2d3410081fd22ce090c64e837106d6387470f85251659459e06a8cab06e20dac8b38b2d1c814dbe06a8e23048639329b0d36116a7171c06a93790b8e32ac726837116a54d8606a936126de4de61218c9d1c460dc49da536181aa4d829b7c53d195639341b8836b1c72459c720802d0692158c2288bd0a6c34d8412193a51c514d866558e4d06ea396a99fc16d266305940a952018d761ac432e4e599cb208d2897c149027e05f26abc0d527c64d8213bc0d51aae10d442d8277121141c605294329f1f07ec8974f8981aa35841218d549d570154a18920081ab08d41188f8920e2022406a912304ce05fc43c823fa8024d3206ad0711f12090411f82331d5608d49e48089065a1484686924d06ce0dc47c78f9900824fe45ed8fa101aa366a838cf89048208fc1198eab046a08c499893c9240634341b383711f1e3e6429d835d268e4d247de800f23720f4483884ed10214cc619682591a1a49349e4853d00aa14841b38f8f27f24d247d087031b3610140568077024e2a827c4c241047e08d41188fab1f124dbc044826702fe4de27c4c23f04823eac1198eab00aa08d4118825926de4cfc7c4802d266202948b28d0d00f213fc280836d16be3e3c9a48810a6634cc47cc543380562f6c9ba8d5ea6df090411f82331d563eac118942d26dd50c602a8703028600f4407542f9f1a0dcc6805417831a1e7a9bbc2950a153e0e7c58d0506ce3e0a6f8c61d0d6d2fde43c8266966f20f417cc44f07a508de0168074846b0be49bb8bf7046208dc11a82431be216045738055044e2cdc9118b530a0a32ac1b383711c8250bc7264de5a216505c2684b37846e090c5fb9377046208d46f88ae71956015411382f9166e2d4e8b18e38966f14141b383711c82)))) (q (q (ReplayFast.packedGroup 6 0x3ac402a8b2b0b8a361c8b2802d0a0201e45738b5f0366204481d80bd0035361e06a8c5e9a2f3bf466b836d1de5311e2ae9165188e08c408580d51412155c9378d16991f32641b88dfa988f08c464781fb2246042c06a8a090b02488c93c926f0aae02948b18de5188d35361b38ef2991f081c2ab855d03fa323c8b281a30332035468bc19320dd323e103916303fa0f1475880d50216311e5168b8381aa29d41228b79993237f41b38dfa945b3bcc66b83671de1063e06a8b7704722cba085c10b0ac22de2085c193031e08c4085820704020b542e39177014609ee39e827b0d6a1b9ca17831f102240fc6a6427b83460664971873526dd042e13d914f1a16064c09a8abf23c247dc08585570aba49ec0c78231101e1ad462382d5064e0c7c0a8806904d650dc6a6427b8216155c0c9818f22ee08c4051928326020c9c09e8b0482171b9c40786e70aae15740c9927b031e45dc18180d504620eac1e380a30b7e458c94182cb05aa28b4085816f027a0c2c18e827b26c6293c4c190d10b06142c55c912b091627bc98b86dd170622ba516c231145a05340588b04945b0c749a983290bce4c72407c231026a47dc68590ab211e478406a906d191e2a22371c0d514591b5606a86d48c8f009c6a9418f8462063c89185a10c8e07ec269942e8c8f081c0c7912305da06cc0da81a30112361c2d0930b065a152c2ae819309a6453c93d880f22ca170483389c1223e159432384110dc533a64f788a51ffe27aa0c7c2310b02488c06a819324de4b1c57392790a0a140428482eb09a2063c16a8aaf040233a48478a8899d3064c05185c10f3e50ca0c7d27905ca2b9c282926f0326063c3ca82052342509a64ac6d1063d0afe28d8c94831f49e417282eb24de155c2ae81fd057e1acc37385c1064e04d40c782c520c90afe94e92c724f20bac2e4868b014a262415f93b4958b18ac162485d90ba462c6cf4a059d2e0dc474b836b1f7636742038fb291ff3a1408491e704cd23e60b9906b04cd221e02e932a90f3103468b47a985ca0a642848b5e84f3447c919906481ab035413c464788a618bc1d6cab91f110c9622e90da864704140fe427b8aba155c35d9171064909d6827898884d7142c8cb925881cb07940ec8dda81ab064c0728231064609ec06a826b20b6196c19688790a663b248be8b5f0a7a41ac17682eb05ca0032135c19301ca09ec19180d5046209d4196808922ee1684562805504d60bac5a6427584f608c4072832301aa1ea437584610c8e41b47ec8275075a23e486f9279110e0c7247cc323046216fc9638dea8f530394165823104f603541818879279e3f643d486e720da083413a47a984f608c443c93cf1fb2064c07280d52492018c09e8069209e1ea4443c27b00c601a482780d5027a05340c9832322c602c44c4907928711ea69378ae724f20b944c4850505b617248af939684d70cb48be82ed0d9105fe89c925681cb0394044832d04f608c419180d504d6063c031813d00d21ea4133912302fd1ea629e8d5f1cb509ae0728089065a09ec118832301aa09ac2b5817f04ce4e948be417f82fe4d32135c32d22ee448c2d082ed00aa14f491c81c9046617042b28aa7057e4df499589888467500484e40e581aa0394031814d00d23af2072c27b0646416c11880d5060648e48c89435075616fc2e083c71fb2039422f8fb50c8a3f7c1198ebb21be07bc443849b140a2462072c27b064608c491c9191286a416c1e283c71fb209d405183ab032623fc9be86db15ce08cc75d81ef0316138c3e287a901ca357401593751cf642a2072c0e501de33a413588f8a86b09ec82d8231286a1bac23085c920da3f64963943984ea0eb46f5543584f6416c118832310f24df42e48ae70d6608cc40590a8958f14742908ac71cbd4d0e291868f15bd182e2918ab90c15273602b83a884f70c8c13d81fb04620b6443c9297139a4d0aa0dd16301614d5e0298b2c84f7035413d81fd034606640a6802b032608c4999c0fd15dd09ee4e6832301aa3a148a7933303fa068c13d846126ae0f2213dc19324660c8c2a580d5060627bc157827b13a14cce6ae8175032648cc88f832322f307f4832c53d155d273611883230ac221e40c9927b0aba155c2a580d5279e4194196808922ee134c8918d87229e0bb40d181fb036617045ed9067223e1e7ca1a85e50dc7122418186e313de0abc4e746e38dc64ccc8bc89ef055e2732999d41b13dd4a0e0fe81a3250606644769332a86f0b9485283870b05311e6238e84a86b142c31786d1064b1a2c19254338a1618bc368868b063d50c601593749f6b49bc7da53a585da01545958b3ca6af0cb488685ab05da2cf27dac2ed258e2cf27b4c2e115cd3aa657391b28d170ca42b2868b1f6929ee2c18a7a9c331aec70c4cfb9ed233ec1b38f729c33160c31549838cee4d5a120c6e70b8908ce1208ea904663862120c24113053b0e9af8aa695df2afc03c432395de0c8c7615379827a2afc5ce800f00e939662f283f495df0c8c9d28aef031e018c03480d5027a171c654898924f608c472c8bf726f139665fb8e5895df08c406a93a5285e171c19192c7247241ec577542f8b8a50063738326a3a31ac48e853e3955e13fc8b253c9979a0d7a9e1cab90c1e13fc31753b79abe070a9dac2ed05d64dba9d7c989157e04929d2c3232685) (ReplayFast.packedGroup 6 0x437c22b91630a9601b4165830311362a2445689b7925622e60c187d31172185c48b48ad830609b44db87d3115a22e244dc89b15112cae84f811c94bf318c2df927b06a611145eb8c62942322fc0c18a5f14350bbe2e085bf05de2e3244eca11117d226e445826d1139047608e89ea8e271a8c2cc84bc89b32fa424842ff8e26262208ec2cb1fb213640e2811d0dce41b4036806505b2226c2ab855d03f6448c595824922e244a43508425097a4a0428482ff045d2cae08e81c5020a0b2c0c982d911360bf40fd912322c6155c1818fc910962a8e087906e9137171c1d586e722a61714087820a8a432d6c256847118b912460cc804b0fba2e7c290819d11261c845528aa30e820934141411d838a3fb408e80a30756064c93d80ff020a0b647ec806d0596092410482fd160a12448a8811b024646a412b81a30402227c2ab855d0b8216fc5958352892307147f6811d07560b2c7ec806d09210bf6a0d8ca8823b064c93d8fd900d601b416585c723ee478491b93410aae0924833811d233208749bb82fc8f8306ec100449193c24c5a12bc49113de4f043e090cb2716226c12b88a6a3332784727512d8bca482a7f6c1c51fb2091c035806500da0c0c165819324f60c847e485c7229e47dc8f092370aae09ac180859b286e122c7274e298242006c2608e289f930eac98b4e6b82b61944894411d8916124408e849a99d327bc4f3861719d1302602e822e81cb03946708e6b03a63812353d12d1fda3f244d4449b89b2126a0e2c2db0cb6171c1e286eb03263f6499085c51952454c0e280ff0ca6117c604889f0146019403591bb0b721a9a829d053087e010a462c0bf16ad126e5478499093623128cbc1e51ca9462e8b88564a2fb3ac429d90e506b1437e8cc910a9837306c2b250ab8dd64c827ecc10b12a9398e7ec8962966b2cd44af4dd382562a8264dc7551bee326c0ec8dd28467068c0cc819323ee08ca65dce3d039e079465d4cb19bf25034731496da39a25b25bfd43116591d563aa8b7f03ca078c6585093913e4892739c2d112e9384670881cf1ce541c66af81c6a0b7424c4c44cbd80c64dea072c0e5197a073c653503f85d22bd2237c46f09750cf60c1833ca0632ae49404fdf85a227ba44cc8990622263a7ecc31111293f4e0ad864f22513f163369128930f082c4c34d398d7a1a8219bc6dd066d29ee35d8a7a966b258c69c8894952f502c19341dd83322cd40e8c1dd03a22a5a717c36b1c5d2cd60cc8aab03a62cd27dacff303413ece5e08108928f233c4a34f89a4b644944c14f5d83460714366c1990d99251e4a391369de7467c7794f198a7e4f22779cb5d24ae0d62770c12109053b260b78f189d77389c68481ed1f4922ce18788b291470bd4060829e860b0c1418688a2890f19dc2434e1f8656414400d817d01820b2252cce1f1e6522ee4668a46892b22ec52c8a47092a22fa757c49b1241247649f891d111e043636e810c89af135c9214e979572182270fcce106da3c52243c487091210441fa4cf99dbe3b8c7748ecd1dce0a1c6fb46a78d4e006c05f91ea999f0ca40be427b900e3362085c27b0216171a663d39b0d39302622c85ac901f203c6554a9d80562a7237fc0210dfd0dbe604836f06ea0dc47b3480f901e333a1b7ccef06de33e264bccc7192e08f464e4cc7847609146634deb885218326d1c4ff0a0e1822407c2391a19042e08586eb04f6203a515c0d51b4508ce418915e8217042c13d8233145537967578e3104763f12515c0d523662fdc1b58371145606a4371c0d50dc508ce085937d046209ec573912322721494988823301aa37946f583711de237ec1228f0c9bd7035464c8ce5048a335a6f2c0d51c023bdc6eec2451e4d37662bf8228992b2fd44f547358afe159213dc27b0dd60f1406a8231014a325465491530b8a16749638bf714b6282439a836d1455325611880a504f60f1406a91630aaa32545048b771bb2336a6edcedd1bee09147764c95846209ec2df8c948e6b1cd483d4dd9a2161cd639a84d0992b1914375926f21be2cf42bf8b5e93bf149c1a3492393be470a489c913124e247c479932512452e0e466892691eb2f3447a817c91db23344f5447d81da0cac316877315fa1594061847c91a73ac41ac919f24ad11f60b58453089a11f41fb435d9dfa335c1b98ef085d73bf466b81e11cc509ee1758bf722ee03545048dd901460294085823104f639ec07688ed027a003c18e942f1d724c14469427b81aa282411882db04f61b546ee8fd285d7376465487950146029408580d504620d746ed8e7b01da0bac68b8c95022e2bbc0168b82992b0154085823124f22d7c94581bf037a1b4470f830d24f90bae1758c9516bd376e16d8ddb09ae3f4a6edccd51dc20db47754dd9878a042c6ec8dda84eb018c034813d04e9376e06a8a0922c6028c05282311bb639ec476800f2216336a6edc2db21521b526ecc10b26fa16fc2e080a3014a08c49378ae716be448c8388dd9037a39ec919827705ee2e326ecc53d268a16447ae46e38dc63c325fbc0d51bb10d7602a80a3014a0f148188bf70456003c282835c99b703545158a750dc60d9c66d4b7781aa2ddc5d7823b165d367629c862e9b0f012c5528c4786e62eb25fbc05524f22fdc9444b2b888a1a2a085cc470402042c06a82310b8e4e8450480a3014a)) (q (ReplayFast.packedGroup 6 0x503a05ac0b5041a45047ec810d0dce042c05a832b01da37c44c4820d04ae1e5439e91530b8a0b2436891290d424bfc212824918ba12d460442579fb20434373810b016a03b46f883ab00d601b410685910a9605fc29186a30b3212f448a845318c504367ec8df1078a042c1248209016a03b4106810d0f2a0b2475881a323420b2c1958989075601b412b82ef024633a4165847d87562caa177c249257214048b289e10fd1095e7ec8df1016a0834086879523420eac036915113c232a2086c10b016a0cac0768df11312028c1e281931fb20194035806d041a16442df916302fe13fc2918249021a041412b8d5714be18b415c847c84af0924609937d05ee19e467b922702410436076820926fa43048b1832b01460eac0c98d5d22fa468489a8bdb20aa30ac21386bb034606f4240829304ae16b2085c0b5065603b46f8898903263f64036820d0b22042c2d7824722ee0bbc3738317021a1e542e291a105923ae497f8017275e19ec290810524c6143c5a9845512ce320c2ba80251f69043605a8591041a37c4076817f0a463f641778317048e45dc18183ab00d601b448a82cb1c1e0b24895848b262e04344864e0f816a0cac076898903263f64036859123220ae400b8d570cd64eba48ac0a3032603b41958d5d234230ac213912a85df0c0c05a8df107560834177879519524682177c0b50b2208346f880ed02fe148c8b18fd9048e45dc195898901460f140c9806500d601b41778e89122a3bcc23ec463008638a2177cdf10b8216fc7ec80b5065603b44c483c500d601b42c88eb108fa118c70782b905de0c82707c0ed22c60c0c6ae9055084e0c8492d82931f9216b68ae85ac9be302d4076820d0b22171c8ec82c90a7a08ca6abc5bf0b822e3267bd37d1812092267ad051058933a612b889c99530b2c5954c63859633a20bfc17f0ad10a4e7ef8904841b02d41958fd9041a0a4c03580650146029482882d71aba117c61542939fb202d410686eb0b92171c2ad913705264ffa5ebd2f30b11083610680b501da0cac7ec8c6317ae08341e283ab016a03b42c8832b1fb201b40358065131203040928dd7053a141c28485032182482c65482cb0562448c6f7822f1c220922654d2d31ab92f5e10680b51fb216fc2e080ed06562f5c631c98905ce0bc41244bd781da0cac82d49b3880243347e6420d8b22171c7ec93ff002602d400b832b01da064c060907900320a3c6ab910b00da47648c882c705960314149937d18ba4ae412483030642212c89b88cf091626cc1064a3199ea079470a49b39c9e04364d9826d021924e60f38f78917f17b47608dd6821b22fc518810d14c116460c9927b016a0b5407681091fb201b42c8845f0e231ebc8a0459180ca0b540c980ed021216440db91a9244a118c05c90808b230b540c980ed02120814872891489b3484c4e4411da5d6066205bd163040d02d626c80b5023a3f642c8855700da0194035819324f64ff482780b71aae1c440518989047e1b1c82a891508a61134816801722152456231835321251c467ec811d016a16449fe81930aae13649ff8d0b18c602ec06c91d918b916b67b28f6f06ce33da2c8c0b5023a081a26cc0b5023a4b1205ac0b517ae42a2248c915127107462e280e38b3616747c340b583a204747ec810b0b5e02642d6806d00ca01ac5eb859120c6458c9be8193209e3af465485bf0146038c2b485390e2a293c05a92b909b1038e0518fd922c601ac032806d0dce042c2d780990a46326c3c992b9252a12440718989016a1c42654c1931fb21b9c83691d927fe437c82a80d918b916467ec806d0dce0cb48bb91ed22a2448c12380a5268a14f42c89139002e148c2cc93ae97af16b40e885550ab632a419685a117ae37c2654cfd903a201ac2d685550ab6019403686e720da0474831864f0c8a11641ac904f1d7a32a444f903920aa47aa654cfd91096458c2ad85550dce042c2d78099213e3f4c12384d896574c5c4f545ad83a21b9c08e85c722a617146548fdd014602947ec806b00ca1b9c836904f1d7a02d461591a908a616b444f41d183a242a47f68fd922ee091c8a881d100da047459583ab13c2383c9d34b2b9fda448c595853d0b2208ca707ce0f1dba07946764fed9fda074485442ff818205f20e8cfd900da2cac37585550ab6074419685a122462f5c2e493450b220bfc30e41d196563f642ad85550dd601b408e908f0b7e074432290cb0d16278422f909f124e131424d8bf0a1972cac32281d1211e16fc3758fd922c6156c2aa811d021616bc04c82470922427e2b280a3014a3f64035806500da427a0e8d08f0146029459585bf1fda1bac7ec855b0aaa01ac032806d023a07443228b3d213f1a2c1c0904f1d7a02d49d7508f8dd62cac7ec855b023a1724327914f1d0a4ffc05c91e89fdb2cac8318fd900da047464d93a29c230c0c1354bd79fb208648bb41d183a20662470cc3917ae0d8c470420d924e083448f4bd79c223b7a5cfc11b13112cae08e88ad89ae241214ac6eb0cb909ae98b890c838b0c84124411d9fb201ac08e83c7032e4c2c37788ad038a48dc84f855723ee029c9e7859b04d62034a10829524b122b608e8197078e22b4847909f0cb6155c6858c63279e4aa454448ad823a4c2c7ec80651656196c9be822f04923f6408e8197165649ec32d930b078e) (q (ReplayFast.packedGroup 6 0x1d4c18188230b82087c18b8add0216075c60989a9226a202c919829d245244aa4d4d2531d0a304c1d590a9135209ac22b819509ca3e0c7bcc6a712412b767bc8ad6935311741354753904602d44d4810b26fa208c2df8e8520ea087c56e8539149e1d4a56ed37d15ae1e4c3a9421f9d0a41d405a8add21ca202c29c81d7043e0a4c8984adda1522b747429075016a075c898d39915092b76929810b0b7e1704305853b269204240ca81d72262114c21f8add27b944c605a89a316d93c5655f919c93534a648ce49019e1233841b38f149047042c2e0854b016a416c0c689a901ae03748a881d703fa304c4118901065644d4872880b163a1aec08b8f1905262a12480d0a91dda37dc4f788d91202209c12291309353416c0c680b5223e3a149299233282e41bc0fe90a913522a1201bce65006e3c0a93dcae70d9949860ca9232a4bb009c0118c80a493431434e5231979a05f4268808f003542565e6817d00b2006a7b3c6e71a4d042e0fe9095215207f47b39231016a042c081919d2382071409b90332139490e315880aa46307f405a8e8520ea07147b35095a3b2202a085c10301fa042a717c06f00ce301e82791108b1b0164603419b8b1a42540cd4b1196221c8270dc0131c3532866508e2f193d32861b183711941488e05c8af49ee3260c2c084a68cff0d641ad85050cfd3d7e7af8f7127a947ae20486831ed516de43e887110da219443985b710e947a64e489d513ce27a42db89f0a3cf45c484b4479888211e2642c363190945662129158a38702d4419c8330b89038e0718a4ea3470e5c0be46418d1e19028ccd18911b1432e17990caa2ef4e4c25d4c97841623a2407cc97101d19be4888903121a19bc4444f5b9dbe3bbc77384031eb5392e7808eff0d063bea4eece4b217503de07b89dc9a530d8c69443ad88a20eb490849cd80a227327b5d17721fd3d9e76f8f6719a92b860308ae093bb024c4ee4f5b9dbe33547768e171dc536167b58d851eb6362a39ad26f0e6a2d7a7b3c3711dc920fe105883e9ebf3d9c7af8cee82bf15d40af5189861e24428bec66d06390e169188bdd070924ee1f491f08677238c49d8935105a0cec4975177a10a15b2757c6010c0e142a446c88d126a3abc5ba515f957e01ca8aec51b259e06828adc5e507e1456655c8c328b071684539421f816a268c1af41ef80e6015c10f858283c7078c0f78ca4a2a316849075123801e0d7a86fd18906a53fce7f9819ca19b15444c550cb8afe19e284fc52120e111262248f82a127053c03b505f9d62417a847c0bd0535420e05a83ca8e0700ac02a926f209e1c0a837c53b279119be8d1866e99370e9c04991908eab380466f81e91dc9075ea0c8c9b0eaa075a836ca950a15417e8728359233e150c16342698b5609a282dc0b500ed09a604a82689fc314f47f045fd8aca14fc31745f7802a04946af44f58bfa13d42fb502d9abe464255ad191002e2ad27f6c0bd0539376e06a8dda9fb310942624f6f8c463dba629c7fb18a53dbe8808f6e9f9b3f341af4f6f9ede1ada7e9c8a5062227c2173c2b305ce05f27e6d0f10a7d3f265c383a49f7f052c0a0817c9f0f0e8c9c785a316d5122609084889ef31a3c54a4361a52e480c1b04e19828e04f40be49b38d86386217fc4ff22b102f605e82fe9353210483a88228d4f1a9c4d4840d1365197636386b90cb93dbe0df85489eb3082c4864d799ae60ff46bc48c5a23a2312667c0c1017a333c14c4bf997f224a42a6892a9d0f392c1c549b584fe26d2692c6e50cb9297e99e8d2514bd39d69918ab89c9715e47ac43bf904e243c1df890c9c5324a41dc8926926f24d449b83bf1059383e2bc857d1c39173632990f683e307c40f18e4a8b5316a42e687889be3180c35b493992723852631cc630b01349699e8d250816408a67bc32b26c12b866d78ae090bb21747df83ff1f8d33a617892e1053d296e10c8a5a99774434883902e99531414280856698c748bc83348f7937623da417c3ab105d2f6e08b8c08965735dc2068f2892e725cc9f4897096530f241d48ae1970e4e4c611482b9e0235c42078ef082ef141c0bb43b79dbe35bc2028ee682e320ac9ce882b076e05c2551d10104cd29ce91391fe94bf3f542068fce94b706fc2854a139e1617647034a0981aa4aba37dc7cb0df64a3a4dbc0d51ce926b607693728b0b035452d43058b0a25520d3c305034d1ea612387a8922b018c97a48e1877a417a451c0d514e5226e28d8ae090931b6492e48318a02456a2cac3af0b29203606a8a128d9b0354504428381aa0a0a337c185210516ee2d1866e8b5b0cb4418425181aa09422c8c5eb114514860d186cc896b1b642dd43c7880e2ca21e2c415250d0bbe0558df484db03544aa42579d0e249a106c27d041507164249398812f025c0be410d948e28dc1da887082174dfc55f86b90b9102d605a83c70216171c42585370d964984730930b032e04344d68aa2821b02d41e3810b0b8e1bbc8368197014e021c8858135109614dc365854b24c212a48ec91e11cc212cc25b930b15ae457c894830308c2115c60983f1021a0414163889b215223844db410da2be41bc4828cbb140a09b44d8410b816a0f1c8fb91e102164f3c985880d06023f6403681c4821702d49308fd9279e01b40cb83c7014e166c9ca91e123ee021c8d480c50912) (ReplayFast.packedGroup 6 0x4c5c45c4a8181fe064c03c49bfa5f24ca4632494981aa25244df4a71a62e0cde49f893d066e28a62a68c00937f29c44df8a2915a22a0245cc9ef1e62283a2a9c0b52186252a156c88f04163ee203cd2c9005a02d48b280a309fe01e41e4923926fe0ab22a8c5530aa22a1a447d317127e223c49e854d11713cc62a68a109c7f2fe42c288d89b571b0434e4b7382fa02f45b94c659fde3f9c6d590fd1c7d2d2683c808b1f0e40741d44b1383322d245e28b1327da3192638cebb1c4e3d046cb8c711f4934662cb89f8847b3bec79b8f351daa08f47504cb5843a092264fd1751219201e85382b52725025e82880970591123e47388e9091e23ba13dc27b100e327c0e78cb4972f4cac68c45138a2637ec28a8f0a831f063c5cb4bf58362480a4e7cb75140122ce18688b29197273c8d28a06852f0a5c8b448c980ee00ac94448c791b2243406a8fe317e922de20483fd1e6120ee5fa895e9043451c9868262876b231c46883b51041020e03f808310751ece45b88c9119646fc3d9458b8b163c3a7b1d31712bd29be98b897e946337bc446458b9ae63b3c2c58dfa90bf217c42b493988023d8a244ccf50d7612223aac4c9099a133c53741e38eaa078c51841f1a73a07c449c539d9e4a38040f58ee4a32f465c6a2449d893a21f2941c521039547a69c989e094bb297443b503f81ae1a924d0c26f134138f679584031e6d350e8f489e499970964665488b990236640f68d548557222c6a1423984720aaa650cca11c7933a63279282870b419c1c24b7380ba33a249dc6b1207d08f611e8b72895f12bc49d425d8af60972829c00f20a54e6635993c2a72f02949d7538f8652509a006c329001908ce8bf823294f71b0c53d53438d2a4d0a13cd25304f130ae0158c2a8bbf148c2ef4a2780ae289a81fc6bd207d331e3728cc6890f048c2435113a226140c728538b882e4bd29bdc963112a12744af5375966a4dd4459537782a6044c08c83f8a6eb0c3459a5373a6424e4c65d4fc98de601dc332829e84d33f24134425d84ba3faa9b1c2d524651a960d181990d4928961968a24950f082c54350f393e20c244ea449f893e2a3a68acd1521e5329e10b8ca6a25b27b4140885694c705945314ec98a0e3b248964d658e5a0e8c2d3835e94fb29f47904c3f83c23592595d04b205e30fa440cb2b1e4521fe44083af10fd444e5f2811922254bfe0d991fe9f9f337c788836d1e4938de97f82da8b6b13ac37845119f9e16d471d85111c6d4d8615a82e90ac94d4e98193319aee3c842028f04a6073c1482e8e00852f0ca414b5241842e4d4a59fcb3f00953c6e78d924119cd493e83c9302a47b2da44f04b9f86522e7a696c6e90e5d09c613889989a3f0f0c99a4d1190124a82429cd1f1a5a0d94688485190a62142404d10d1011461691e8091012a0d6a6f3d1851e6520264048eb109fe379a737ce0b1cde074c6735211889e484291dd24f053139760ec81cf19493326051923a995b0e9c664933097ff2e1c1d44b8597fe39745c28cac81e713f40798296a6a7450c1304ca78366006a0f9c1f303ce329a9a6c80916b94d2e0de82daa67b1394353532b83e6079c64f53259e0e3c3c1ff8f08a64344345c3902ea393460420091c8a63b0a0450753119bf63c2c0f68cd8a617019c037801aa60b39d43075275a4ea0802980c20105aa4b8a97fc62b02b1444e7288be50a0e444a97ac43f2249477e98b8a00812f357c15b809690134434758880923be0982979c1a303314bae68792e19c023c940f68cdea5a7450c13252cf9c0a3ccc0f68ce09de70cac1ac8ef31566467c1ad850700760bd27eec32913c130fe5ae81c31fba00e41d4408f811e30fa8d1c039074d05660ac82daa03b2dac8d14145962e298c78c8471137104ee0a2813b02f90bd60be82f51fd93f5633593b89f9f16d428f85151fa93e162f28e509a1334247c283731f49222e80e8fce893f222c24f892c9f9f3f2c1ff8fd49a87408c7e78403202d34566a18d1507fe3472517ca4d061228ba94ec6b325394b1e08c8482a58b082c49a529d8d761b0c60d4d4b8186352a947c29926462e82667cccf053524c60de89309ce739cc46c493181da24c2945c1a30332052409f8d5f245115f62be90c0a513050c9665229829204fc5ce515d92060c1c4444043a2ba010c85fc6eb08c2470a73bce77217e36fc2018da49e2f4d2c78b8fbb06da3f528aec0430ac2075c48251518ae64572898c35b1ebd3d6e39e9128951b2a344f7404380862f660ef82031209289606b80dd0276450c5964491944a1242531c16d02f23c62411c82909370eec493439189364ea4531421f80a20ea2085d2332151010e02181fd0525010e085821f10462f6422b83c106a61174021831b0c1a0fac1c840438216087c5ec84e52236037406b915101fa115c1e083530b82117441182310b7e02d42d78067026e47040218179206239641c38f5b03fa07125ecc0b50216208c10f8bd901be118c03391c101ee0f2a5ecc21f1c5e208a555c7d31391087e0fe821e9353114c6ce475393de0b3c4e5421f9046304c3a9821f03ae44c418b8b1d226a42a491489a900962f641b38aaaa50710b49405229a45249f69019346a45302d44d493991729016602c8b2ca263087c3a98321065226a278ac39b09a126a608180fd016a3c5210fc10b24a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c2298303027a24544c4924f20f202d451e8a89262e2522023c0b5055a117c2b58361008e117c15680ed065601e40c980b508a611743e380a723ee022c927899c8f8f0cac4c480b5079201ac05a87a517a2317c54386fc8f4b37bc48247878606091c886826b1bde2f443c2c6fd18bd184e35986bb21f247721b0c047055a03b41958193016a0d84309923305ae15aa1b0c04701da0cac0c983610c2703845774361855a011c0c9845d24660b5c165845300f248e41b08bd109b302d49778c5e86c337bc13680b518be31dc1af8361075614145388ae7101a237a156c04701da064c1958abf05aa357491281b703f9011e156806b00ca01e405a845308ba117c0238ebd01b24ffc1e484d90ad642a405a8f5f1efa288c37e44d9855a019426c806b008e3af406c93ff24b210b4213845f08ba114c03c80b50492081c0fe86a3206e2f4465386130c361c044804047a84602d403c82ad020a1174229806500d6413c1fd8193039a011c9ff80a71a1647dc054808b249e28f465c8ca10a3649c46448d9f06f30d9c6d443778d7247ea08dcd7d06e631fa023c45d055a02d41e480a30756073403c810508be114c03284d900d6413c1fd819301320924058817d111e152c7d782e1206e480c95c8d9d0236048c17b91a90e2a00c444f8563069a0e6428685650d9e48fc3c28377008e0de23c2c7850f0e1e943e384db1195223e12481cd0402143c5e8896718be320c93880a9194e2dcc30dc10f1651123e28b858f210a41fa17dd07b18bd0ab617d80e101b249640c980a705f6041422f845d08a613640c980b5055a10b421380fd020a117c22e820703fa0b840d181990d462afc91281b315ce1b3455d8b3485f7117c22e845305f6123c6ae8135055b02d42b583ab09ae42a446f80d50559123ea1182fb80f202c422f845d08a613640c982fb223e123c7428193016a07f4103914f04f240dc1e4908f26e50bee03c845f08ba114c26c819301fe0b2c05880b50c363ebc17d9375111e47dc9278d00911f02d41d588b885f702d430d82e101620bec86191f715ce493c88481a71a010bee05a90370756028c84782fb034e22e217dc66d016a0bec54083c88c3708045e88d2118be0eac06a89ef12b625844af889512a2186c2a68ffe8e0327c47cb89ea89b31c0422f845d111e03649ff84d91625223e38080d901c2496418e832916fd1c063808d5d026a1c0405a830308ba114c22f83ab142215ac26b888e94231c0422e83ab08be0c0c103854b18e22842682cabb1ec531c626c93168e0304143804c659a963322380d42305b2064c229807901620b2c05a845d01fe1c048a791f70116493c690854b060628f498b8a10962702d41d5830311711c0622e82d918c9011e01183410e02011a540c20124063da252ccb6d230a49d2459c8b31cc529168479323052d283e1c1850a936b26d497c49bf815a06aa4dad1bd219926762b583c91a410e36061838c91ab05bc0b680bd2089233e4ab895b12a22b444a14673837a495c339438d80be11ec1c64079919e018c03480df00f23af2447d0a9111d233e467819300f24fec25a48cf832601e425a80b511aa117422f856b026a4b24211816b0826120c05a916509fe4d2466488cf04da22f452c48d580f202da44cd25b256d12d62158108891f41bc5e88202860b2264187830d11a901e603c80df0852064c05a806d060a2f0422f842308a61174209916322ca13fc2808503091e022404580a31f7a3fac51e91b327d6343c4df82d504024e3c14c448f9686123c0a9816f1fd9123e09e8e7b05310c1603c806d01be10a41fd81930846117407f841322c645942808305091e054c4d386a3022e466c5af8c711bda2552247c069027a031c9a0430580f2459428084ff22c603fc22f845d084601b4031806901be0b2c2148193016a0eac05183c916862d7c886848f134e1a8c3668a4513de25844af93c10a9a0c1425a448f88460fec70c813d0d721b049528be916262ddc11f869b0402123a339c359113d01e6082807883e707cc8cb44f396ea283a11cc57504710bce92d9107045a19cc240407980f200b468591f70326430c053841301fe117c05a82f3039a15ac6f793b7236e4962179c0791a16064c22980ff23ee493c01680a70826117c22e842308520fec05a899d0d46496406382f30ad6508c14789e106d10bce07f91f7005a064c053899d24b2031c05a86a30de2022c0438d0b21860b2c16a928f09e609248b182f3260113ce3519375147a13ca4cec193014e022c16580b50606267451e826a933b458c16a81931a1647dc86193e3040113ce6c983dd9a0a3e6c7118f931f2a3e6400f83dc80f313cc0e680b508be15ac1d580ff08ba114c21182cb0852064ca11832b1bde2f445fc8079079241e40169247133a1a8c54089b5150f06f4090932095034b3c6be8ff11df926761818247221a26d4457c20b133a283c68c88ae89e710a4211845308ba117c2098a81075603fc0c980b5005a458c8b280a3079213fc2808503150e0cb48c2910d042a480c2d59321048e3fb427986a314e6329c4f093a6950f028c1d58193016a2a1c37e80b50792028c032819305aa080493a810f047e0ea485d925b18124a54632c30307560b2c05a88b8950f0b2c7ac82cb05aa080493a81a30332423c52c88b906061a8c8f4923e9173) (ReplayFast.packedGroup 6 0x64c24082d9040a3af49798a9c890304d4023914f23760eac0e68099040e080408280ff05aa02c44c484db08ae0f0c27584e517a217dc8d480a9018632e430688cb0cf6072c12582838a1e08c462f8c8312ce422439087410506115412387e913de120459945f7808e064c05a8017037606cc46685530c1a39d4307862f06621594335866d0bed154e35389fd1396266456889f289b704d48a7820701fe011c8dd81050162262410082d5016a0b2c1d5806b0792154c8d48121173e030c25e8495197217c446581cb221a091c099cd09026611a436f84db0f8a1fec887854d0c71184e18191de8aa704d405a914f040e03fc02391bb020a02c44c482d5040207341188193036601042a988d50c1a19ec3098c5f021e332461184558a1e320c5a9896708aa422439087d91135184e05a83170492186c62f4553826a080402081b3002e02d48a783c9008e118c10380ff237604140588989032614a42a985f718be043c6648d4b07064a7462e4553840201040d98017016a019409184bd18be043c664838b0a120fdc65c41df995e077c46b43af93020ebc4bc44d991c623a447288dd11ce062c26e430b926a228c48d41a7946a420209ac193034e0c2c0538d0b026a08cc417434ba2f2081a119c193014e022c8fb90c31a16118402380b50596041416c82d70ca6196c2a993b71bde2034119834a8617136418580472376028c0d38459016a184c3278169117e19f4023819324a635749198f8301d64d140eb826d1336238a45fc0470cfa069c26c80b50c2632a418580472376118422c819324a63574919911f01d60f24837934524062b9c66d461389b20c2c26b88df0616011c8dd81a708b2064c06a8d8718be46143099349279250c408446138a0a2b9c3718bf706e6161226cc1a709b2156432a86450616118422c819303fa068c0cc88af17a2064c05a894b079216ac03c90a719751366103830b808e46ec1d581a708c20b2c16c82d70cb60c2c309904b09b10c2e06a8f591bde412c62f41a7834e064c18580a71a1604d4417ce8500562bba185c1a7061602d42b584d711be035402391bb016a0c2c2b581a7032648e4417845707860d6c62f482f938200ac07e8d8715dd069e0c981a71a1603fc18580b50aa62bbc016856b18ed20364758c968d8b02d42b5434b918e1b12119c193014e022c8618047016a02641a584ff0a020cc41198ccd1fd637bc41791b28c2709b46f78c96890304ac9c441a7820a011c8dd80b5061615ac07f82db034e48e4240845707860d6c26c4481816a26d48dd80b1131215ac23183c912b2237c31684d91bde31241cc8393087e2b1c8c18e770d6216d43498b970902125476341a7820a011c8dd80b1016a0c2c2b580a30326035445f81a708ae0f0c5e1861317f2460a309c0d51339069e02388bf06160b6c07f8105237602c44c480a30326069c30985e3101922fe06a8105008e46ec05a830b01fe22fc22b83c309ca2dca45fc0d505b646ec0588989016a15ac1d582cb034e22fc158899b1461069e23191bb0162262405a856b1d12069c26c8e25189120369a886cc8617011c0c9830b101a029c33e8e84915f00ac999480d98ca02d418581fd0a7a158c29181a3033240dc051804721b6064c54e8d5d138203a407784e507ea32e2185c04718ca436c0c982d5101a029c861808701162ca40c980a723ee430c05a903705c23fac185921b15110c2e185829b152e1b32406c193008e319486d8105016202d405190372502203422b84e51f0632e2406c0b518ca0eac0fd82cb0a960f249018a8112aa035440688ae98cb319410341299df23bec77881291de931966328457194d32e635389e4994f08045bf8bd118e309b462f4c6581fe064c02380b516fe319486185ad079244347128955034f03541ae81a7024612f424a8de698cb0b541008b7f008e118c0d1819901fe49d491c81cb2702141c3148d21008e118c22680b513123b046324b7f808e46ea5b9d1cd1339258e9b68962966b1a9c4ac4b29a21649d2563cac717192c4e349868d17192b1e17b8734950f37947188d13112639fa538cac71fad1b1636292c4948b02fc4664a438082006a511ce351219284644f8e1e912324f489e8890933b28dc5248a430b2a292a4bfcf6527e236224a5c1a3033248cc88f8aae92931a6c8be86a2922b193c2b5447f88fe0e2a467d0e5195e118a466cf8326463962465c4ff285522e623f8e86912b492c320488f919a25fa3e3c8b312be4dec71a461380ba0bc47c68fec844f02f45224079a30a4c82023c04700c601a406f8ebd00f2011c06f80b108be064c22980b501fe089c2b5861323ee0ab2309c04700d203fc03c80df016226248f180b508be089c2b5806d2846184c02081bd1296317a309c2272846011c07f807901be02c44c4811301462d0c89787c7016a117c2b5806d1bde09b41ae91990c264e7c35147c7816a117c113856b01fe01e402380df0162064c229813d13120ab69278d20844f03fc03c804701be02c422f845d00da064c22980b505aa0ab4269822705c22b9c36687c7014e022c51e88ce8f8f02d481b806300d2028c4c4912f02264ddc38a92050869089e02384d300f249d46908047055a134c93a80ff00f201b403180b501462d0c11386cd06c3486c62f42ad808e0b5407f82cb00f2037c058845d00da)) (q (ReplayFast.packedGroup 6 0xf0c82f80b50ad61e140c9923301da0cac0238089185504c605e819301e648cc076832b016a011c1e4808b185503ce0238085017a02d42b5813108ae46ec09a83c300ca01ac0798ebc8263011c09a80bd0326270405a83c90e8a118c07780850ad604c419685ad221a480c2d58247043208548258b2b16921fa46a589e123ba3172098c047017a064c4e08745016a0f2404580850ad62a74090c6fd1b0d03de2b590a3092223dc775405f8752017c23f8b8c81e7204c8549130817b011c0c980ff017a116432d80f31a1647dc8dd82ac81e702f416b865b08c2116407f81050596021409a8047032602d41e4808b237604c4090816f01e61bf48c285ab01ed04860c980b102f903ce1e4865b18be05bc1d586530cb2192432d82cb069a46145e8839900ba231470e899b0b2203cc44687b3047a048409582ea82630eac05a8786824335f461f8c7e81ef196432483a91c3a017c45c40f388ee12f202ec05d171a15fc87140bd81fe021409a8047032602d42b580bd24c603cc0538d0b218647dc045812104924ffc83380f708c628f409884bd092a1bf47914121810a02f40798193014e022c8fb90c31a1602d42b580470a5618344658d2d09a228f437e8fce81e7021405e813500d6019405a926302f24a5409083c3020a02c427284eb01fe26242b580470c1a232c079867b23a6347c1258215272e02a462f80b50ad602643f4828304fe11a2090c04708c6021405e813500d6019405a926302f24a5408280b1014603fc0c982db0c5a06ac090877314221bf405f825b14e504861d58085017a04d40358179008e118c16d862d1196183405a83c900ca498c07f81050162262405185f10ad60b2c0c983550732048470f81c71d462c4c24a81328357021416d82a1008e118c05a856b026a02f4931850f046202645fc8e0719c63c2c449890b1cda317c38e82b1087e1d0c76b828b1e5905e607f8105017a498c042813500d602c44c480a3016a15ac1188047032614ac12382db0c1a232c33d86950d1e05e422b8d1f1786317c37e826104ca06f41ca812112ce320c22a81e703ca214c6a289c51a7d05e616d8247020a02c42b58463079218b4886856507321e12079c16f0c1a4c1435085010cda302205ec047237604d403580ff017a02d4042856b020a064c058817d20f22624079824924b2419c07b80a908c628f409884bd092a3f0480781ab1b6904c61f693de81e703fc05e8193020a011c8dd80b1131202d4042856b01e603de22b82ac81e702f407f8989032641e402391bb0b5a02d4042856b020a28f40798f251b6e404c7e1840f11ed03ce18182cb010a011c05a80f3262e23ea079d0a30aa222444c88336817b05b40c9816f026202f4042813502f2064c8d490c3008e02d41138463079203dc1aa910d056208540794227a35203fc22b918517da227a0bcc16d032605bc09880bd010a04d402391f700ca01ac8d481790786118c07b82b125822a2a0bcc16f02da03fc0c980b50792115c27582271de60ac415a8a10826302d4042856b020a04d4023813116fe14a403591f70786118c0bc9203221a16ac16d81bd14b629cc09083ef097a32e20bcc463016a15ac16d8e8916ba1e12098c135010a05b4098817921c2139422b8047237601ac03280ff020a05bc0b6804703260b6c339801b017e32e20bcc0b5010a05b40988457008e46ec082819323ee13ac27281790d4e27bc4848a0313fa27cc4dd859482f305bc0b68a448263064c05a933a810b021416c848102e6064c084808902f205b4023871106950216240817302f2064c0b680b5008e04d4042808701120aa4084833108ae493c8bd80c9040e0d2c81b82e1250239449ca84db00d640e48d084890c2a1acc35d84ef09861a741818317008e02d45448271114a27a44f3813113a90cc6231834b0f5e4202154c48102e605e40c9816d0552115c92780b509b6011c8dd82d5011602242fb8d21206e0b846ce83f1272a186c2738b170aca0cc456f461b8e5e1ac469745f7855202d409a84db008e0b54082848102e605b42fb903705c24a049ff9395018e48ec14c861b09ce130c314c3171551186e082848102e605b426d80b50bee011c81b928102f2064c1548457249e46ec04486a704e22a22309cca114e2417454345f7890205cc0bc819302da0aa422b924f09b6154e0238387a3763482154c1350902011c231806b070e12f415483ed24b10aa60238387097a131433584810112021c0458b2908c605e40b680b518ba4f7c3598629272a0aa49804387826a1204044808701162ca426d80b5147a011c23191bb046202641c38d21206e07ec94093ff21b20fb491f8ca11a6a224c7464387826a1204044808701162ca426d80b5147a011c23182d5010a05e40b6823101320e1c62e93df0d661aec314849526024b8c2b18d351c923a34286889289b7028c240427184e2280a240c13500d601942408ebd008e064c08e8a9c890304d40358065016a1204827854b008e453c8dd83ab0326041416c82d503f602c481b928109b6115c1e184e51f060d4c353889f0aa646a494b89ef139622a45cf8b5b13c2270a26dc047026a453c8dd8481016a0b6481b9281032601ac032904f020a02c44c482e103f60b2c1d584630792480c07b91a902422e7c05f84bd18121a9c3098248890304d40358065008e) (q (ReplayFast.packedGroup 6 0x1ba425b866d20c1065e08880b50dd212dc351869b0632199c0cb83578de60a720cbc4b7022244ac374869b05c60d5c0cb81590085065e1ab84b70d460c64088832d22561b442d686e90d36136ca09866b0cce3ac405a86f308ae48441fc86a7032d0d5e25b86a306320444196912b0da216b4374869b05c6168413185c506ab149489c421f9ce6255c4f7883509a65022094c343068a13fc8914111a31e154c26d84ed0dd212dc10f81110b2204a4434831b118201bc0a986a123ba289c55c816d022e044c8f1866907520d5c1aa804127363abc86293b90a4626b44f789e913aa27b44e489e513ce0f5c2a685b11f96102c6df412988ba12dc25684790aa6136c8c786e909da054c8ee8ac7221a463c2a983c30de6136c25685c3096e1ba4350866707ee289c10f84db231e13b425b8153022e170c2a983c3106e35d409491c9240d12b68c785530222087c44a9343095a09b41cc8c5e895b044434786e90aca463c2768553027a12b444a9343043e31c2256c4451e3104462a9821f231e0f0c26d86e9096e1a8c5ad912b0d360c0c18d83190b221cd433586670de648445ab86a70221087e8c783c30dd212dc2ef9263237600b418d8b5b22561a6c22784ad00ea4b64360826113ba087a2fbc45d237517ce29291ee8bbf12dc93186a28b5b0c6c5af450f8d36143c33486670fbd164626d80b08aa7463c2a8c03107990446886895910b626644ff8a0302222762210c421222e199c34d453f8f6e0d02298d325116e38f226dd18f09b6019c09b802b08c2041418d84ed0dd212dc46083770d461a848ee842d119640c455c866d163a33d45ec8d5f15d5143e900869a89b7053425b8377006203f446444d3906a011446c44d18a4615948b88e96892b00c49e9436384f601ec1b88363194232dc54441359826458203dc13500f512460d181991be1123e0fd82768793420c1e4448d850228a45d2448989121b7c4a04489927a1b6449f44819dbe41746fb447f8e7e06aa23cc6b51a7111a62df84558c7e40c2226c0b51d65110e29d8e9a8837195c2e0856a87df0ff466143ed881646d2115d04f0455016606e80d70036478c02c422b845a08ac8a18b428767053478043af89ca420c5be436f8c9e177a1b0d2a12346072a1a3ced719a607b46fa43379aa635f40f68c7e855734547c582aa8663412c595847908990bae6af8276855b480c2d58e3885533c3c67383731e750a0e2b282b925c509d67828f1d1e5235dc7938573091d065e66d8958814f27244f189e715a22652045c19701160f0c053427193d60ee44f642618a620d1a12dd3f7046908f6848844f17e5064e20d8982831f119c4f4417989ca473208dc4431f0501a634392351e79019679a86851e6d018e2f390cb0ac9011e08d8d72806301a4018806300ca035c023817903ba01b49378ae304da063c46c403180d202d4018819302d333a43279036806305a40e6806500d2035c03186c106521ae40238099032601b4937927f197a1a7c01890db14e21f7437f8ab1101e4bea0c9c0630332068c1028179820a01a20b4c065029a01a2043c64f024101a60318047237602c2031c065008e064c034817902d2018c05a804700ca436c03681930cb6041407f856b05c2134c573823d0d9a096c053808701162ca49c18a8884b7018c03280b500da011c090903721b6028c4c4912f022604641fb8b34847b018c03280b50cb60b840238121206e03fc08290db032604f40a88e1904ea41e49ca823d08ae186c1f886a7133a01940a88105008e018c86d80b50cb6048411e8457206e09d417080ff1c324e5430d83f10d4e15ac0c9813d20f2134c54d8b2900da2b9c0e68faf013203541d78612847b018c05a865b0ad603fc0c98065027a41e42698a9b165209d40a8830300da0b84573804721b604845388faf020a0b2c04c8a3d23662a1c40e823d081e10246da423d876629ba119c1772501018e03280470326018c0b480dd02f1018e11e806304b601940368193016a08cc05390c3199a1e9c2828def15ce38fa12dc065047a134c93a417981ae05e211ec55300c7028c03280470326096c032806300d23af4130823d014601940318069008e03fc3298b0516863864897860d022645ac13891dd1486500a130c0a300ca011c0c9825b02d208f4032806d008e46ec05180ff0ca62c140898cbd113e0984269934a84c302d462f80d506c108f613080a300ca03fc70c912f00ca028c07f8b4300da041402391bb04da08f2138c065022601a40318a430401098603280a300c601a402381931d7a096e5e08c2a847b4734903835c844f431c8bb41bd92ba12344af41ab8d6a1af434e417997824964615416980ca064c7d941359cba4d72099c66d0dd21a72098c53f06bd048681b9280817b23cc48f8923124d02165cb931080cb04842308065017a02140c980b5014e022c51e81e31209048602391bb010a019405e8193014e022c05a856b011215ac1b740f38be62442044d0a920be3482032c08908c2116405e8085026a011c05a806500d646ec75e80f3079218c4196816f0096026c09081690c9e394409884bd27be0e4c37e8b3e82630664360816f090a12545ef8bc518aa31bc151874a82430cb409040f3816a022423083c9011602f409a819300ca01ac0238a9d1d7902260798085017a064c91987450262) (ReplayFast.packedGroup 6 0x1184093827904da00c430d914520ee44ea30dcd771e523c147008c3911b61c2c63d458f8062010c41b8a88882f298c1d043e38c822f9a1b0c57f26921adc1c0806315890c1e413890d121e2fbc47842ad914a0c1c4ea427397a248bc1b042518062040c07e915e839f07a48aa412d8a464b72065c02d1859027620b8e508017147c01081e9033d001e0f68a3a80033b6c0658e7119d600047a7809d1c1a03540968f5680033b6c0658e711c1a03540e78f570a36000438e825121123d1c3a28d82800300047a582731c1a3d5c28d80cb1ce2073c06a87330e521e645db8f491fb64a4c1c98f471d4e00a42ba8211000e002c86887b108ca19fc27c843707c610fc7a8400184e638347ab851b019639c40e780d5055a09440ce8f470002458c7aa8b61210e43a2156c2731eae032c7388e0d039e035438e87250e421ccc394877d0fb21f2c5db8b611d4e3d247aa80550a76458c7a382ad22160ebc1ac8f5307de3d447de9052855b3d5c70687210fb22d847aa91631e8e03540658e71039e1c7482e851b211a16bc2b9858f0f020e3c1bd8493006230f47a94273819639c41268ea7049609cc7a58ae1048e1602139cf5704e63d5470682ad1c1a035461b8cea84e733ac8b18f4704e60d9c7a442739c1a032c73891631e8e094439087d9049a3a9c7ab851b01aa4a4c7a5908d04e6224a065cceb01963d5430d8f4b1eae38340658f551db6035461b82ad8e421f645b040cb99d6032c5e786731e923ac4324906b03f62d7482587a71bc6099470c82ed048e1b2415694010ad519263398f49008214f41af8eb101963b6c06a8bcf1e7e42049508d110b560bb41239081167a2aea065cedb1e86192467586731e92010432b8d831c1a3b6c06a81e51e8623645ae87a71bc6032c8ca806f22b919ce1b386728197383476d81e501aa236493287250e1a00947a19191268a0cbc79f8faf0b42160c9ec80a90196240a339d1631e8d19260fd86488caf3d0c76d832f020a3cfa324c32f1e7d032e18380ca8c73040c457461b86e60db41ba8f471e923f6c7a746138c4634922efc1471e2a38622a9c31111111386373884086ef1acc0ac42758a46193c21283771865065e13a85270852065a20ed1010e9d04ee351813b208236aa13ac31b0eb646ea04bc31b0aa61d6c04b8525032d025e036809700ba44ec18d85530d46053c20e8613049231d416a82cb0bbe01b42ac848b012e152c118805d0cf609d44f788190dba4c740c484e10f8a1fec98f848d13a1184e18d85530d46053c71745df8636154c351806d012e44122acc6e50ab2157c92445b18a7631722d6c0d725bd154e32780970aa612e40904553812e019c03785230ac640dc18d818d19d24464088815289b732b4860441d812e245420e44738d664f1220ec31b04920c6c351814f216e01b48b18097046201745c3867b07a644ec430827486ef1a4c3468ab920d9065e037834881eb0cac0828f5d0085025e37380b5063608c402e8377083a0f2c8a28097039a158469391710aba508442584b922520d0c2f092a926a5025e07a90db012d03d625c8196812f11cc05a805d083a0f2c8f6831b0a7a418c8c880f5012e4a2c35140978a4615a48628097237111ce18d80431cd6304c940841d063602d402e83cb08ab4784894441d86ee107425c90db0b3e1b9c18d80b108e61154894447386ee107425c90db0162052409f80670b3e0c6c336866908e6136c0be83a9114241ba26dc09515a511a643883bb148d10762cf86e710d20c6c35186a10a464314513853b267e0ea21bbc14f032d0bf629188cb0ad1065e18d86a324c6063418d86e70d421a8c29190c502b6349c89c8043020a03fc033815300de04460b681130e29025e08886e710d202d418d805d0d861b2c2d084790356167c2cd859d09724e6c16d80ed031a04fc03780672452025c5e6866118b9044618d81110d96168423c859d032e052409f90710085065e18d81ab0b3616749cd8479097216841249299045e431c2f19281040d0446373831b0222212c2e28d2722e2053c17e84b908d244a2088c111097209043738869063601740c681970ab6148c7e291290d761b041bb91a101da488c08443778a06010c4e0904b083a31720cbc2410636065c1bb86e70636090408884b9032e492432791f486ef1b9c924939b0ad1065e29e80428223090437380b5063608c402e86a306ee4774350852315721b440ad90c52272183c29d83fb031a037c9218153215205b402f83cb228a38542ec8f6080bb1ba4088805d032e193c25bc6030bfe01320cbc111096e1ba434d805d014f056c39e405da31e0444a0980b509da1ba425b819700ba1a8c34d831b0d82029c07f9378895b08f47588042814f12dc8c784ed09b6044405a805d0d460c6c374869b0cce1bcca0986c10cd62d6c0cb92d9027a2e740b988f50bee48440218b570d4e03b483287531ebd01762d6845d231e13b4088805d24c6065c25694130dd2115c053832b01da2c0c4658ef315ae154a2d6d18f09b613b49b180a78222504c0cb8457231e0eac053405da31e065c26d84ed0dd212dc18d88c102a6477402e8248832f04448c784db09da1ba425b8197063601bc8a981530d46349c2918ad7182614f4089941c832f04442d086e9065a065c55c85c508ba4a022c8c51b1fe5154e3fb8954895b)))) (q (q (ReplayFast.packedGroup 6 0x4cf442e42f58bd60bd232bc53b21bd11260b98448887319ac21c46498b8e48dc2ab850a8c37025c2e5c6e7238516e639e86e70d3618040264229845208b447c858c8b1f00ac0a6915e8afb02d48a245799c0246d478245538aa624422b3cedd1dfa07ac6fc44a780420094644448187761c1482b43a1a15212021caca65059e28721bdc3bd10e107862d383a10a76171c2d39415074a2212019c37b1b7600cc0f08da686ff0e4c1d7437b9ac6324c0198da706fe2c941b98dcd06ce36b429d837b1b620e4c1ca857d0e56172a1bdcdcf192600cc6d384a71b020dcc6e6856701aa0d9c6d6853b269239e439087d920ba0fec0518023164a4b5c33d837b09ca44bc262437b9b9e00cc6d3837b1b91159e1bf81e903da074c6c58dcd1f5e359a253c5791b6200cc6d38c930046373c1bf837306ce37346d6853b187a3724253837b039a07a42b585670b72362a1bdc5730a32067482e871d0e421e043ec92d70d4e124c21f837b071e0d622bccc930066369c1bf836725ca36b225fc4e505f300c41e94033806614941bf834300620be46dd845d22750be601880330a4a0d0c1bf8eb6806700cc649426188a60982019cdcd00620dfc1ba836d006636ec6d68bd105f246ea1bfcd6306fe369c2bc8db122c612fc6494579992636040f280d523ae00840ce87210fb2373c2d7908c897f37342e3836d1fb636b21bfcc931b02079406a91d70042067439087d91b9e02d42d78b2506e242346dd8db106e60d9c6e68dad0a76110c949934900764b644d18e19049107861b88c92835f00c40e240339ac6359c0f080330a5e008428a8b450756129c60c87b10e3a1ca43c081af15fe0dcc6d3802d1fb60d146d883fb1b9e4bb42098dc91b864ad42338ad106fd129e06a8d8089331bbc85943e386120f8a20bc9a110c50f8e4c9826f10a900f60d18199134600e401e912e865305b48218d64858b114c1fc424f9e1246d470241dd8c9e182a0b7c173058a4c3208ec0df00ed01a647780659c9601a403240f5829e1a8a04dc04b233a01449ab406d884e2bcc93f404b80da1d14025811d0332068c196832906461184552856b188d01b61f18745009605bc3ee802900da2dec04d80f50332041401893f503ba2ddc73c87250e461c843be87570fb22ecc5c98baf172a2e8c1278e8121fd0f8e08e819903460cb4194c031064620920b7c06d084e00c40368329029e03d436086b902de4fd434e84be8653053c0159054849b00c403b406d8e8a026c02580f50fba00a40368bb317262eac2ea86f9175d01b6036814d01ea1b0436586b90d8e433a036c0f506521d1408e8bf101362f1463786b90d821a7c196824d110a01b41f1424da4de2e24635868504990f8e5f886b90d821a7c7ee4329865a04743a2804b17d21f7435c80f50d821a7c01880d5109a214424c905c849b0664194832d049a0b7c4d7411d8d961ae42e2819903464164082804281eb04741f180310d821ae4196843301ea20946c343e3823a1b0435c832d20b2193c07a856a823b041408e43cba30e47548c641b98a1606e492143c796ca038c87643a7804e034c87a8340873f1cfc29185e1226d0c06180834f140e228c4ed430190b227dc98789d684f3255c41a895112c246bc4ad4273a2ea27aa113c067043b01bc82740e38062038c19480fd1192118401880e301ae045c1948b2d01ba023c8a283cb2286041422c86a5195e30e40fe891281c71184018821d07a60f249f2845f043a118401883d30dd6038c021926321b649aa071d11101d6118410e803107a6063422f923301c6252c97b81c881c71bac2aa861f2292038c5f3421d88be1164230818d0062089c13c830104e6087486384bb1ee20e168c2922e843b09e41e3821d0d6a196474283a6843b117c2308273031a089c13c83c7070a12ec01884590602129c2dd821d022e0ca41cf83e305ae48ca1cfc5030bc6179c59b839f16090f8e22f8227078e087414d8013068a09b44cb4385822e0c64258866526320e121e3c27308be11642308117065206341e384bb0dca19b478c43c784f2116408b818d06524f242838bd1195e00c4230845f044e0c0433b8a53199d09ce018818d08c2116422f822704f20c0408b832902a646ec379925b06060c641e382e504e62f449e48caf242909ce018818d08be1164230922f07c642ec2828e0f0af248cc139858e87c74ef4136913b2366485c44743c7a4b60f1c1f18b8707090f8e96891730d7a42ec1d043c786524f242d383e319710c0608b8329224a431c18086f307e60fd433b8983231a141c9e48c6286034494194846f097611b418083a5070a4f245e685051fd635921c2c3a104ba0e8a13cc031044e087422f845923764b641ad8d20844f117c22c8461022e063418a806702a6089c0379125209e2d0c13c8385094e12ec33682350ca63a1213cc18d062a019c037904f1686116422f811702a611841139125065209e41e384bb0cee387471743c7822e1b94258866d2632105a13cc6b50d7a0e7c58c924b0d39087622f845908c2045c0c686550c8a09e418a809700ce054c113806f097644948278bdd094e429c5a1821d073e430213cc45f21b6045c0c6832908b241bc327846105ba00c43188279245e45141368d771e523c1428e840f004e1c241e38ed1224a3c8213cc65508be436c0c6864f0cb6) (ReplayFast.packedGroup 6 0x340d386310f6e42a40df8829124e24b49d188b112320eec98341bf8dce1ac405a87b7275606fc0c5827d10fa219443993d109be206c9d688b1248a1e1c52e93ee837f1b9c35880b50f6e062c13e887d10ca4f4440d88b10f0e0c2419c87d30ed6076c99b400da29a1edc0d38631120a003437785a10b8a0c949be9369268e42a42d780d5037e33ec99781e519de33cc0149150837f069c31882db001b1edc05a8a09037e085c2d081a70c621bbc2e2937d26d2003416e89050b5e458c123827f0526123c24982ad07ad124e3db86ef0b4217142d7809721e60f5e1eb8c9c891f4674082809721e633b21ebc0d519fe4934681925d22a109fe3db86ef0b4217149a3909d03ca11740259163206209fc1f583af0d4509fe72183671c7506fe3db85a1034e18c437785c526fa4da400682dd120a02d4504824b01aa451c13191390a4609240df846504fe0c8425592c700de450c1f483eb07ae1bec69881e51c8d0f5e66881e51be506fe3db85a1244e012c05a87b7228e05940b98a090dde16842e281a70c62098c89c82490b1e1494291816d26fa304c84e800d05ba241447f87b7091e16a422b845d0cf23f542db400d8096241405a87b714121bbc2d08787042a465413183d702da05940b98493037e003435d91e10ce21a2c2e285230a4a09242c7831515e6115c22e83f90b6f4cf49d644938f6e168405a8a090f0e085413186ef1fc2454a006c1bf035a0af400643d784c619dc4c190a7057a4d3a13fc6ef087219ac2918cf6843318c414941a78f6e09fc362803110c2069c40c846107924c520d3c80f034e00c4414827f0d8a21842aa855b0f6e168450488210412086410a861d12320e04184892523261d743e4846124aa249a0d3c80f04fe1b1401888610aaa156c3db85a11412203413e81a7104221941048219042a0b3430e886d07020c2443a91930eb21d9c81493ab08ba11642db41a784fe1b1432d803104fa2184362827f0f6e16842ad85550dd62a9c1c0880f244e206488581a708be012c4378873069e21d437587b70b4221c48ad849307ae3f941d79314834f11440d348198096156c2aa86eb0b422a9c1c08623221a4c8432d8360901f00c4406887d04fa24b2406c0310d8a09fc3db8a0910c216842ad855502b618748dc821910411b16495827f0d8a20323fbc8c31466473c533427f8fee24ac13f880d84fa21ea13fc7f7125602d413f8a648fef00c443093db0f6d1f7603c83c88f8b00c443047638f2a1d8602586e72316171239ac013051e33d2399c66d0e691bb68d0875288431a6c33584208cff0e4c33f4313851e038c16d421380964b32001c2df0a361a242ba83130ec21d8c39987230426000c0d046d784921b344bd46c78b3e48bc64d423b8476366436391631b1908ee3e28d930dda365c6aa8c810042152c4458d9b0a361b1c6c6823b18321c843ec926300661a0c83486d71b2108ee6aa86c71b1a00c411d8d9a8f8b0dd464046ed8d8e4ce46c6423b846208eca168d6a8daf3f6c1b68d8e8d8f32046aa86c706e63662365cfc516991b1e6b8826d046235c4124837103ca364c36383671b1d1b1e0258e790e421f640188d9b252641746c883fb0d824b5c2d7867b187a0dbc6cb86b9881200ca32ec3b1077a29aa32bc59f0cae4ef22fcc2810dad12d622e8a48889b1bb42774133862e04ca196c04b005a457a195c6510e7d0a9e28d85151e7107560e68b8f1bdd06662d08e2c82eb11341e9416798421c8c3f08633081a1a0c27a40b19482140c939404b8162012c0b390da809700c402586cb0d720cb43e28199034608020b3c199034605d410081670656508a0bad1630161059e058817502ce12d4018804b0d961ae419681d5104a171415380b083ab02c415382068097012c5d992630161012e597804b15da009405881990a3e1f745d681d521421c8c3f087f7174e4a145c985d50cba17e42069339175519763fb8ba7250a06643ee865d172a068c3638631040205623fbc199165e1f745d681d500962bb401290a10e4a1c3438e87990162174c2038a3b0f2241f433d8465092e049c7c08baa8fbb2cbc0258aed0a3e2fa43ee8b93250a2e9c05687f68fbb2cbc0258aed17d2147c05587dd174e1fde20392708fbb4dc4058465d8cba2eb48d890590161197605891b10866152c1658bb30cba4b0a3e2c5c510491ede018885e8163012c05847b3887e0d4a121c4e5084a0ebc1cc824308c6193c32685c50929090e21284e506fe10fc1d78399088a1ecc121839b24c600c41e994172546010c08280b08f672c4c58f463d887e4b2a19ec6e106790e8e04783a2883f107c31e47b18ca637aa305c5c10b7e182a3d7c08b00e51e1e13e886c8d0f1a1c6e343798f0e0dc41bc4787990a32223c2c51717ae17ea3a5c4a71ab6007c652472b89ca054439543898fc2200a11cc51b0471016e02d808f0711001600281a08e83049c067472f83d249c237fc073253201da004d27100121bfa330c4b909621982395c6991fb119ce36186728e2b012c6154639809618e2360c51921190bae36382ea8893012c46442f58d820bd20b1c16308911c0e018870288731ba421c45ad81d216b2388c03919951c2e360893a8e1300ac0388143009630320f7c1ef00ed1c1655a90628dfb0cac7b746df8d2a2b7233ec64f22b119ce36393988bd7)) (q (ReplayFast.packedGroup 6 0x2a52197c04b178502fe02580be864b012c368430980961b22180c04b0d6d0bd6025863e85d3012c2b2417d809605f2169c04b0dce19ac54a42cf8096425c3688eae852b4604127421d88161ae20f8d05d1aa5077e0b9881e8387012c2c6822e837700c40dd8d2505960b642308841038644ec7ac41c38062210489d83d325c106ee329804b0c061b9422c81bb0386159435b86410cda15248c28dd91bde07fc10c41c388c2492c30185ff220206ec22c81c30a0a07fc018903507a23aa40ef41c380621184925903507a2180c2ff9101037611649cd857b038646cc0ef41c383fe06ee22c84610c0a00c45e881bb24960f449468d208377012c01881d10dca11645e884610c0a12442b286410cd619b40dd81b5108232ec1e890351e2207c418084d8837737640dd8207038506ee0dd84d704331b3446c41d185ae0a5410381d1043200c4657821d05ae188c14a8d250c0645042f1845917a21bf4230845f0dca0b3c9cd8491038e168c00783d1069231da167c0310a4219b45a8916b002600646038e1a83a3087416b82950dca074214ac04b043a0b3c65786230a7a0a540ad86d1198d0a56657821d08be0b3c8a0821905a60a54903864f0096375c3728559035617cc911899a85a71b943368aa70c9e06aa14ac2cf043200c4230913b2431087614a864f052a45041748b510bc60b3c3578dd705ae117c5f38c31235609b410e429585d21abc14a82e9059e1abc16b8623054218c417a81cd1672086476e8f011bf2335c169871f00150bd665782e908b22f4416786af05ea08642f98a2c85eb012c0189141195e0ba432a82cf0d5e118416b86230ab60bd458e8ead226e3a143828b3d0afe099217ac04b0bce09b4893859f0b7e1b5c77b4295995e0b3c16b862305290ba617a82cf01c622cc65782d70c460c2414ac29504320ba2184c2cf01c622cc8a08291195e0c243ef8ead0be6086422c8ef119ae2f446a6430980960b3c07184610cea2cf4136857b0d9a1f1a17ad1410522184429182cf01c622cc657826d05d311645e88d16859f0b3c0768caf22820b94824912721320c7c0c682f523710b3e16791410bc600c41ab864d24c6193c23080ed05ae00c49af8aa704da05d463b42cf859e0b5c309832701c60c7a167ccaf08b22f4422f846101da450416b80310caa436c16782e900963b0c91142e984da05d454442cf88be436c32a914108b244942308031059e09b40ba899b140225649f391b2859f012c8a08031154e0ba43798af4843b3be411d8ef10ace45546fc421980622104974883683b7035470382451e7106c60258b3c830f15f451e41358ca204d2046c03126b5003606a8955030e00343db82190b42023404b8762811b06c404687b704320c24719821524060b2c05a90f303b61b3c37789eb031640a43b787c9228a138a0edc04b0f6e08642d083091c66076c83a821d042a43cc0b98daf1062480c165800d0b9211f4167845d0932155c9a3850b15fa13947648d4286131edc10c800d03f6454c00681fb06120b2c10c86ef13d621ac98b4309801a07ec3db8219030e43cc39e88b083b700440ed41878062061c89642dd85fe4812167c55d0931061e3db81870dde0b7410a910d079202340c382cf0b8d0b760c386e7011a0c847e986ef059611f43db800d011a061c3738fd3059e0b748c2923708ea2d9a16ec6ef0fd20da41e4938d205d0b3e3738fd3001a1edc2ae81fb0b8238cc93e8215064245946804187801a02340d882cf0f6e0b742a581fb1c66085415689ef030e215a16ed1530f6d0b3e00692f70f6d0abe0258e1c843b023416c800c8363003416a808d801a1edc10c81fd03660b740469147042e06c410e83348363086400682070f6e07f40d982dd011a0c248c291470412157492f85a1232a0abc0d8856100620ab4192911f08c60cbc12380b71a3634041d582ce865f168442590b90fb90c9610c800d040e1edc0fe81b305ba02341849147042e0abc2b0922508c50236018808d1d0a47048ce4309855e0b7400687b703fa06cc10c82070aba15842d0919524be24cc3128453055a1d8426283210c1a0fac3808fa8855f086400682070ac20abc909800d0f6e07f40d88219040e15842a58a1f06660cbc55542af8f6e086400682070dde42741d58457230a45340fe81b10ac2152c2d782af143e285c50c86dd0c2e0d3c31d8f7319e2384c3ff94250f5a1e5c2b88b70855f012c10c800d040e1edc22b91850dde42748a681fd034615842a5830914aa0abc18180b7075e117467d8f6706de251452b4309a4a21d443a687ad0ff2469c69b8a3e85bb00343db81fd0362068c10c82070ac2152c01880d5107225944ba8abb0c320df44b88457229a25bc808896a859f0b741678a15116a286c3af8a2085bb21ec3fb8a6084ff012c0c69268830f061c555427d88c20f2210cc0312259076e00c9240837f40fc8ce41a7a5fe483a006c7c5034e00343db81bf079242720dfc0b5120a1edc504910d042a00349d581a7213a0eac10c81bf0c360ab498b41bfa1e64c5a0d3c1db016a282400681a704fa06fa10cc219034d09f605a93ab0dce1ac43db82d104fa21f49e8881b11621e1c33193ef275a2974257806f0b05076e3db80b5141200340d38631052602d441486e7125a1ac49d188b112320c2424d826a837f1b9c35880b51412) (q (ReplayFast.packedGroup 6 0x1dc57d8231093512d60b58c1d004e30445a38c030d0600c426584c9096a128c09393f300ee2bec29f82310a0e1fd225ac16b183a009c6088b471806139c01887bd0f761c9c3f9853f27e6053425a453f82d61e644e38c0b0dea081460e802718222d1c60184e715f614fc0fa8bfc8a7f133c266803506a213e440244e789ce2ada283c7270935139e013816b09ce102456744e7804e2b3c54c816b005212ac56c44b5a16a2cea255c51d095512b66218329185d12ae29f8af8809f015c02a804e804f009c134449b8f7e2cea013c02707af00ac1eb4027840a12b41bf802715260d9c5804027840a009c272816b081e126c255836715b2434c56444ab840a0dfc0b58c3b21a612aa256c027040a13940b584ad096a2b045838367081e309427390d31881139e26684c9082210fc53b44b5804e1334264849121a629442078a93161e0d9c57b44ad840a0ebc5908ad906ce0dcc61d8c73073614ec9a48679006205ac26589a300ee42c41188c6114721e8c39387bf16a912ae10284e502d62c046148c3b081e126c2488c24804f008c0138a928937132c264841108da29e2248c6bf18f112161fd91ba87af053c128438d820a2f521adc0d517350d3e0068ba88687133c266871a867331047ed836d18510ca621f839306b61d541c684ed0935013e5c0804f180509a60068b9a844f305c1b68ab6840b003414641f5887e19fa0f5c1eb153207d45a741eb83d607a456a41e18812103c58a416b801a2ed20a2c11900b606343ed8c5d06be0e7419a40f780621bca02cc01500b102261f58f1a80b7117402e84610c1a02248dd805b001a05e44f2408988ba03dc86d8089037103de044845d070d022622b805d031a022425584e509ce05ac19485a30b4e172422e818d08ae0ca42d184ff0686118402e8da30112139425584e702d603dc1ce81e1028a016c4cd82050596046a102c18d08ae0ca42d1808909ca017425584e702d603dc1ce81e108ba13fc1a184611b46169c2a1814517a2016c405899b0b921d4c08d40f788ba063422b83290b4613fc1a1808909ce0174255849b0c7611846d1861d09ca2f440b58269028a016c0188b4308fa39ec1138043106e266c10280f6865304fc044416b8dba0d641a7811721e1022622b818d011205ac0b6839b0db905ae22b808909d6016c230845d00ba06340b591bb02fa17942d180e90732368c148c625197105ae04484eb08ae017408b811902d60d64878834e82d70224275845700ba045c08c863b0732016c0c6845d001e0d141eb846102d6179c65c416b81120e641e0805b02d60634275845700ba045c08c863b02120b2c22e800f068a0f5c1d584610062140c87785fd05aa183498986a721461c12044c45d011246ec165818d09de1ad48fc845700b6118422e805d0652126c01d811907ae0ce4396904325aa0a4219cc45d065200ec22b818d093604641eb82cb23f2016c230805d06b2368c148432988ae0d6c1af85050652118422e805d08ae0d7c6d1850706b603fc165818d09de1ac48fc805b02fa0e7443383f105231a9c08dc46108ba00c437e837b096902260c684ef0d62016c22b845d02123a1488f80eb2692467c28285071aca046c24290ba80b704dc06e80d708ae06342b8808f0dba1bec02d84e50371016e0c680dd01ae15c48a18031011e1bec08280fd00b60f3402184d90921016e0c6845700b614142d184610df647e41708d2080b700c422e845701ae03742b8805b011e017423086fb011247e4306800d07d614c432e8f288373003454440898062035c06e85710112450c04786fb020a06341e68043095a1364148858f232215740dc42918df602760068c5e811300c4230810501ae037437d8571031a115c28385a30112140c8a1808f01fa02741e684eb00860ce45628291077616fc9548c5e813b1bec23091f9206e3482044c507011e304c8a58043079a02244de405b813a444c284805a8e9b00945e546dfa286085c36f471f8dde1712382c60d14be1bf65258a49091a21c237dc0df22f51b7e827817c8dbb126c1ad46d7a55217222b2c4d90ac908ce11986e70d6d197632e887e8da3241c487873b104d08a62f886a28097012c114460b8096182a1b0c04b06c1077602581dc84a3012c12845df8096177a2c6c04b0b1909d6025827489a3012c268436f80960dba098c04b02610b9e02582e68663012c198428380960a0a02cc04b00b1046e025811a80c7012c031434b80960d2a367c04b26c11b2602590708d8b012c8af41458096051235cc04b1f0919060258640875b012c1d646b7809640c2345c04b0dbd19f6025867c8cf3012c897467580964252331c04b2461058e02581628c9b012c84f463f809640b231dc04b1f9917f602585fc8c4b012c72c462380963fb230ec04b20dd18660258e868c27012c7df4611809638622f9c04b1835179e0258e968bcb012c47a45b780963aaa2d4c04b2685168e02593c88b1f012c832457d809626222b8c04b1659159e025936e8acb012c8b3454980964eda26fc04b282d13660258d5e89af012c6d044af8096396a24dc04b179912660258bba8927012c5d0449180962e72247c04b16ad11f60258b0488eb012c58143d7809626e21ddc04b15e90df60258abe86d3012c2f2435780962ae21a7c04b15650ce60258aae866b012c3cf43338096) (ReplayFast.packedGroup 6 0x42c0ed80d50b8a1a6c174848b029605040fa854509b207220fac3031bde44ec64f41ef814e06c20edc0eb12a9075646c8e73059a07444a8413b8b1a08b2085c13b0d4612c424581ab0eb603ac018805d029249b43798075005a042c0ed8e7303aa1a74270883a83ab1ac40ea41db83561b940eac48f12b220d49df88d8821701d401686f308e606ac366810b0dca1ccc11a410b8d9a1a8c245810b0d963d6a085c0d513de44ec0ea810b09e6273c2a7899b1056076c0bb83f683ab3d64085c2cb021504ee351848b08e603ac018805d25b22554366805515ce096c192853303aa0c1a075c31b012e3d6c01881eb03de07d441280dd01ae450c18d81ab027603ac8ff41f5812e065c63b41ef80620c6c35180971eb644120f5c31b1c5e068635182cb09160174080c00d192903ee7008d7714fa3ca207ad1c91af24602078c14d01e9032e1cd817c81871bac25b40b9939a0f22029c05100a611f2059c6791345013e29183570a1500d609e85de804f009c0278035019609a201ac035016603ec05c40b38166013c01a80270a4614ec327856315ae0a3462686d70dce43da059c0b3009e00d429d802715ae0734291864f0ac6122c05c828d01aa1b5c82e86e707f60ff410240b9809e00d401385230a76193c2b180b5018617042df83570a1602e49058381088647c400781ee8173013c01a80270a4614ec327856315ae16fc2e0838d088a114c26840b3801a2cc201ac035168200d40278c2722c62ff4013864f0a4602cc617842507ae0dbc17e8b01034207348aa8c28816700d402780270c9e148c0598c290bc24882059c035009e458c5fe80270c9e148c1f787750f3212ac0598b01177e10b4876404f806a009c02780b924c62ff205cc035009e0d4461a404f8686013c628810106e63012027c0b9009e07d41a18027099e03ec078832918ce2f8c62d81eb039e0ff458d842d050e31141c99103040624ba143c34317c6073c58d802b07fa008c013828709222f2419c83c716a10ca61a8804e81e3013c07883428173013c1a180b901e30dcc5a740b983ea02e49fc85ee8173013c0fa834301720dcc5f140b9804e02e4062c4150c7902e60278343018a4b9c39183730eae2f249fc80c327622dba027c1f50686009c266810101f6305c59d8bd5182207b40278c0b082a10fc31e93f9224a080c5b180f1177a0a8c48b404f8202305c1a18b3b03da14541138afb009e02e45de80b3254e2c32027c02702022bec216802b182e0d0c59d81ed03ea1324586871d0f021e6402780b314862ef41018b6500b62432113c0ad080249c20fac343004e0d6c3298101180a305c59d80fb020a304457d80c3181607d43d18727044d030e07d80270bc2105421f863d06520fc400b80c322da368c1af435b86860d6c1b98c5086b7009c26784cd01f604141a88c671636102c1ad8c5b082a10fc31e8a6901860d961cd847c86b7102c1a1802309561e0c3bd90ff18e50d461b98343806a009c26584c906860d4455e8ac3153203ec0828acf1526102c66187750ef61e643dc84ab09422b2433d841515c90d465568343006a009c55e8ac3153207ac07d8acf25ce1c943be8cc307de0fec2058ac9152617848ab434f8e8201ca1a1c02724c62ada113c35b186d07a601f8017005604dc0a186628343009c20a85e109ca0ebc34686930342118a01ac03503d2089c1b2836715a9089e080822683d3009c20a8ada806b00d41a741a18d52128a01ac101095a009c01a8afb085a07a201ac035095a02b48f987a30f361c3c37b834316c6133c26681a1182e14b43e183508343009c291864f264e2adc60e8bd51676146c3974035895a0fec0f484b50802304405684cf099a2cec27384f1004a068438e86f50f324f3427c8ab7006a0d42278c51b1839139e0138c050e562fac1228c1c83d312b41ea834d07ae139c05987a30f361c9c37b84cf099a041455b8bd5167600d40f4802106a213c40cf44e78056009c26584cd09922ef48238b5116ca1dcc92d805b14fd12d6013928d15f512b625683fd080a0d9c54983d7159d12b601384cb099a12b48f983db0b9e0d941b38a9319d22b52256c7a30f361c9c37b834306ce2a7c256836515a912b601385230c9e44e456c8a99039a00a457844ab880a47ca251c44105d1126e0188174890b016c409438d899e132c26684c914fe0f045364339804e148c639837315b108169438c4a83eb10048f941e18a46170417a816b866615a2059c5db01664f32080d263004d03ee1218027804e1214102802722c605ac99c91bb082603ec0808c5b18c2315c5a38338820305ac4e387a30e4e0784080857718cd07865aa8b0d18e504063c5816a81f7009c8dd9339004e05ac9598ad90f162b3a05dc07301f604041be4027840a05ac013803109ce126c0f08c1d182210341ff8afb18162cec05d871d00160e3205dc6f50f0202ec63c8c02817702ec01590d727e607d43528bfd06862d8a0f0c49b09ce009c102816b0812100c0f08c6d18ae2d2c251871d0f020d9c63c84ac8947002c0828be08937009c24d84e7004605ac25a83670f32128c4e3816b0a0e12ac0068bb08a0f08146368c57092207d462144b58936139c011816b0a3a1dd41a044a382d630bc2558c3a893700c4013816b0996132460e8c110d062d1c60184b50e3a1ed4251812727e6))))) (q (q (q (ReplayFast.packedGroup 6 0x14609b80dd01ae0634028914302964702078c105017903ae0828206817b02448ee8479011a019c0c6805d02a64cfc08c81170226446c16c80eb1d8a47d45af826505b2317405e927481d7024488d82d9011a4774033803100ba10a4075832505c244ec1e9935b19f903ae0c68091267e446422993632236054c0468117022a046423c8067006201745af8eaf0d9a03ac0078a5901e20e2c37383a904f103c68ee84790d42017c1e491e104f103ae08a91e302221f0206dc18d0b1a08aa05ecf670241024601880672126063405e9233011a1a4c34680910666148c09f86f301b6178c7e4829f0a16088c1a540db811a1a6425c8067218e09b406d91f516be1b344a98abb181d036e327808c817f0bd435b40bd8062019c379808d0d3212e4245805d05960b5416c91f5208a431c1368b5f0d9a20ea048c4b9011a00c403386f3027e1a34349818d00ba081c16a82d923ea41148638b5f0402159c8ed910d079e34441c34067801a0c6c124806f017e02340488067097247d2033c31b196a142405f808d23ea063418d80bd02a6044c033904f267e09fc8ee8097017e065c118808d07f645ac06d804118bd036e6f789ad040205641d040918636063405e806700de413c04680910972181c30080db1d5e4cfc0a9801b168630240e0941c81230c6c0c680bd00ce01bc8278091039a03ac5ed81c302a6431c33080bd032e08c4018805d0c360f4c89d935281d7019c827809701d604ec13f40eb83660802048c08d017e232c04b81970a2600c418d80bd00ce01bc827805d01d6476c07880910cf211e491382db1c5d03c6827818d024e09fc00d8203012a02a46f78257079e35dc5998e0081d7023405f88cb012e065c289831b031a02f4033904f17b6070c0a986c9218e37bc33080eb003647940548313215237dc6b783b724e103ae0c6831b017a054c04b808d017e232c3648def091600c4033904f02fa01740498e2f04ae0b2c6ef40bd831a025c18d808d0062017406b80dd0862019c352813708f2413c6f7920f04920804120817d2276082404780bc817f02342ff80970dca00c4301804d063642f4071860500ba44ec4f289e913d627540c584dd08b2279a046c0eb017e023409c40bf81e2053c0788149060600c405f80fb106e122c02e913b04e50526075808d017e03c44aa86cd02922b9c282894b03f905564af8943106a23f44b040fb81d606840a880f1811a1a8c895831903b603c46eb91a081e344ac07580f1006202fc5ad86a302aa20dc02e867b024e44ec1e980fa83b702fc0758b5b0d4644ac0aa8319011a07ac0ed92bd053240dc0ff41db81e200c405f80eb16b61a8c895815500ba20dc0e6812722760f4c0ed41f59cf60d2a0a5d1330695042e8f38b5b048102fe0a5810b017d052e04680eb0273025c10340bf840a052c04680eb0062017435181eb060602fc88683d1206a46cc68240bf81d602340a581f503d606348838eb516be1414280850902720884229856307f207fc82480be844303dc1fb4139806203ac046814b03ea1a8c0f5910702722d7c11282050f52088474a86a7045908860168c06827304e406b80dd228615c20fac18d0296045c3328319044207d40a99033238108b641e875319f108160a580eb22562f1a0fac66d177107ae372850e829707d48f681f5040a0e940f5814b0062017481a935b1dee38046ee8954840b12c463a910d205507ae51281ea83eb052c0758031220a06861719128829700c402e81a1033216dc3488697096201741e4910d24064c8403c844b0295068634b831906360c0c245803100ba42749049035001a09ca0aac5b723ce0902046c15500a2068418d8031046e02320edce011da235dc44082bf22290236082808d0342054408580eb039a00c402e913b07a605c67008f231aee0fb4782408d83420c6c085808c82ab068407f861082770964100410b8dce03ac08591e722e24a42085c6e71eb64d542e240f98f121932075c0f101f203ac37386e50ad503ae075810b03b603e409d81550d3605c43348319006201745af913b07a646ca0b8c6690632458c5af80431892336a0aac151021504ee07c865b02160c6407c8155031a03ac0ed805d05b64df407681710a4a07d409d86110f4e336a0fac03101d6042c18c80f9031a0b6c60980ed03ea05640a8912a83eb0a74009821282e303b49be817f0ad218ac6eb85b082ab12e407580f903b6042c18c912b22c63a546eb865b08a605649be8bd116be336a0a0c1f50da903e60ed81410dca03e42c286e717f103e6085813d028e03ac18c81db02821acc37286970dce0354018805d0cf6049c883927916be3ad481985050a1203e46eb862304b202546f7817102a903e607c82cb03eb468485440f980aa051c18181f504b207241018611002600b415b80f907f233e20facdef03e9080e12c84ae83eb0efc135415587a203ea0a5c2590c261a6a0a0c14103b6042c18c814702a204f40a5815509b23ae412f8e7a82ab076c085815101d6171434d912b05da16140dd8bf8829737bc5ad869b0b8a197c17682631206243c0aa88f0828307d435e81db02160c0c018805d16b6122c0a581410aca37bc10183ab227641dc12b42039bde035464f41f58b8a07d433487a501d6042c18c81db006201740a3813d16be15248869035079e46ca0fac05d0062) (ReplayFast.packedGroup 6 0x109405980fb0366139405a81b5046203543408f0d1e1e336406690e71de106d607d8025016613940e69163022a0fec2088425036629c40ce800d019b1c94386871d0f32009478780cd1e0d06ce07d8115084a0fec8b181cd14e24b6a066c5d30f2228ec83e8465019903ee0599163022a109421383fb016a16bc00680f11bf6382470581b31bfe15cc5e980fb04621a143408df883670dfc5bc416b9f8e3eec1b58d1c816700348b180b31511050625991448167155c08a9349016a0504229865716da0e74059414595420e9c6fd41418aae04542298358822b045427291630dde158436b914d0aae4cd45444115816a04541e48140822b06cc2b084630aba155c2cf81450b8205ac17485f3088a04542dd8051097506ce2ae8557070245c425d41458b3e118c8ec91e120ee313c37384c50976051421f846d277906862ae856109a21b9c9434197804a065a0ccc2970d9e0eea0cbc8db0e4a1c3438e8799147628e424b907c828345140a0418b9036127443b4171801a23b20b5c46308820da424c846f05d1058e0f88d728283458c0068e011e4e073405a814104620914515807726123bdc015815102e105060068cdf1e4e38042b081cd0b5e4c0c9e58a8907f615cc2ba8f1d1d3a419c8a68463087e4d4c081c103064504e62df842d0ac2170435b4103820603f405a837d037e03f4081837d0c721c2401c91c0822b0f242dd84bc803716b400d40f98ac2183207bcc8f1c01036e3278cbf05c240dc13a40bf8a3a3db2048c1e503b23542046c019051e08ba03ed0bb2829019e0018067062e01da033c5e30006267a02ac521038d000e0288067011a00c402e818d000612e406f8055150601f4347866916be1b340ea88351f6e257a03ec18d000612e406f8a8300fa000c046842908a612e430385b900aa019c018805d0122461465d83d1132d02460339279000601f425c808d0c0e16e4018805d07a6000c25c808d0c0e01f42dc80550c0a0144033803100ba024489d91b2812326d44b98f2480fb01f404680030c0a0144373856a80fb023400186050c0e01440b5405580ce09b2001c06704da019c04680310006015433286f322d5015606d818d00ce0234018805500fa47d45af866d022e0c640a986930de6411473d923304ba0ad4174407d811a178c03386e50c060744071841d0925000e033808d218e000c03e8b5f0a0a14042bd830123e901f6028806700ba01f437380910d9a42f40ea81388123000c03e83250dce036c0c68051011a049c347813d027616842ce864d27360564405814121523bb47668df71ade146c055874c80fb000c0c6805100ce0234018805d00fa1a54347813d01220b2c0ea81410c9e06ea048c9550daa065c07f80f880fb1b340ea81148007000c86380db00a2019c046803100ba1acc35d86c3017e171403e91dd217a122c21786f322763b1404880f70d9a07545ba895e81ef49e417c920880fb023403e928d02a202342ee800301b6063407a8163021101f609e8151011a177400180db031a0144033819705d60b6c3078e890a4e03d407b92ca8007431c0c6805100ce0234018805d000617840c5807d032e0b6c94080ed03321a54347813d01f20ae43ca8def11c624dc18540f981f205620ccc6cd12b1065e3218651018606ea0c5c08d0bc2019c8838b5f1d6a1414280857b23ea0fc4310830080fb0144033807d07b21b544ac407d81b60634919400380ce431c90380db031a0144826800300fa48cc1ec407d9dba3b9c0a8895913fe3ba436a8467220e3b8a001c08d0ca616b403390c7240e036c0c68051011a00c402e82db23ea03b45af800300fa05b40c582eb0d661aec36180bf0b8a37bc4718937105a122462c418b82da232c0ac914b0d9200b412f813b04660d72001c1270cf21844001414b9af6381479582a70295036e06b927f01fa05348ee8137029a037406b818d00a2019c046837d0e2a47048a184d90316199407191f501b5062e93c916b0432075c6f7865102b1053e7018ef91e5e3c7c0108149848a4a6a001c6cd0292053c7018ef91e5e3b4c0018e9e829f1b340cb814f1aa637e46f0818b1be9065e6bf8eff1db23a940c5c40105be25a20a7c51b029635b411d80031ad1052e056874c829338147958f351d423bec11c8ed4804f009c3ea413f804e1f4209dc6950d1e0ba209cc83b037a256208ac83512be1e744b04111829a1b3205ecd7f08163cd2048d035079e4cc2028c09102221b0c028808d017a04f43478695031a045410080ff0f11045616a85410401024608880bd011a0cac0468051027a02f416c8111022a14dc361868f012201741678462822b14dc36184df06560e7c2cf81de822302f416c82d500a20234347869506ae0ba408889a9017d04460c68051027a023405e869506ae1a3c174811502fa00c402e824102220804229844509b20a0c04a83cf070d0446046869506ae1a3c17482d505b2044208ac2d905aa03bc6ce81118c5e151410040bd80a204f40a6808d031a02f47428e7b066a1a3c34a82e906ae19046ce820681f738247b58dfa81e303c43238dfa81e300a40128d72817b01440a68e8500ce09b4028813d011a0c640c6803100ba39ec0fa8e830b4206d42d585a50332449c81a939b1dca46cc55d405180ce02440c6847923ba02f409b80f100a21c0c73d82650695)) (q (ReplayFast.packedGroup 6 0x10ac0ed80af1fb645bc0a4861100624e32057c00103b602bc0068e00815f459427f934901f602ba002c005017902be2098001019e4594286842b07f6076c1a6814903c20e3c0578ca31ab24ecc71041498e96356c5938e22819f00347014001a4c6076c1fd84130856108c0e8916509fe4d24067800101f702f401a8004817b4d2401a857d1346114c1af400582c200c41964001a4c6076c1fd84130856108c0e8916509fe4d240678fdb0a1a1a8c05e814f000a03ec0b380331a923ff48118001015a2c342b985db031e1c7205ec42324c6076c1fd8413085607448b284ff2692033c7ed850d029202f480b90191ef6117c96141498d46459428680fb02ce00cc6a490231efe02b494f40fb81f60522002d26303b60fec209842b084607448b284ff2692033c7ed850d029e06140a481970476091426380050fea321c39390e6832f00945938197039a435465941499fb645942868033015a05248008d311f2207b46e94149801a0524780418587f6059c0198d49030a408a0c7c7990f9e0f7c297843717a23a420b3c5d302ce08ec75d877682cf091440187f50e4e439c3df8c8c829f0fec05e90171b7a406469e8ff71f3a07b40128573048a1a142c885b3029d02f605e80331ff63e8c0a4c025048a0a9205ec683017a34ac6458d07004a052205ec683004202f47fc81491f3d02f658687210fb207b40108683033e1c8c3f085fb09ea13ec0b38d950a9a02f20b3c2450a9a4e12067c18f1b6640246999003200a1a0c58681ed02ce1c7439287230e423ddc394870d0fc21f6473e8f4d03ca0f7409580ce83cb34cc0f58e8b15220a843d4889b1d7d063e25391650a0214340f281e90066404c69d80ad03da067c550871d02561e647cd818f27c22c2c3c88ff508ca42ea0c7d1650a064d440f88ff50906063a0f8d1650a0213fc0f841e9a2ca14340f284a70d0607a464480071b6d07c68b790bb0c2222620f5c2b10f5234420f4d2eb032d07968058d351b6a06160f68776815f1a0c2e9857308ce4ad43c687810fc21e0c3dc87d70bea0f841ed84a1094a161c30b80af030a10f20f0c23d0791077e7248fdb1c89076e8dd81d10bee00c4435913a83b31ad439641d18a4a14ec3c781bf001e11445b641c187f6104c21581c106ea408480d9027032e372a0e7d263202a40348dd83fb082610ac80381971b7107066a08c911a9e065c6a341bf8ad201442b141bd805a1bfa034c6a3001a01a20ddce2b032e3e820d9c23b0d0a1a1a0d0c58d25a5066e29d812d825a014456b417b801a35ba027c04f03c214f4336935882d7114c03c413987f604e4353405f82da017a0afc16b06e234a20a1c547008212ba09cd0b1087e005c312865508c504c62078f0a81f301442e340cd9fd611f2002c51f0ba6131c23387ef0fea1e64393800507c1032e0288200818f458429186e7283d02ee7728cdf1aee3c140e78f20807f02d4375803f00a202ea01fc03f217d02ee2308832807f196c13e803f0b7e27348b1855b21561bac0d88645070202ec99083a902da059431f804281371b6c240403f816a1bac01f8745018e026c0a1813709ae1af4427804317a23ac422380ca813700fc05a809a818f187c06681e9134500fe22f80b5237600fc00b8af320f6499c3758017019a0ba400991e32156000c2e293490ab6196c85883810086031c031934c807f00fc8dd86eb20f6033417480f900a215542ad910b0cb62db49a4804306620d849a640f98dd600fc83d85c4807f02d4375803f0076268c33c8461222246ec329845902ea0a42066c6bb0c4204c205ec51b11b61a0c58840bb85d20e0430c40b3805602ea028c103019a00348b1810302f60144059855d0aae16bc0788139020605ec02880b3039a16bc82e83fb017a03e433d819a827338147048d530a32102c1a08bd302be1dfc6ff8de10e1e448406885e305dd03368b180cd23b2068405980d500a2073407a91b5027106860bd8561073e10540d0413980a203540668e0106e23262066c0d502f6014405991630aba15842ab81cd0b5e17042df8139009e03c42b781b3037638246a9840b019a3daa0ddc5af039a1584059805102f604e42ab85bf0b82013c2b7835701aa4b9c8da872107f602f43ec8c330cf615b20d9c56f01aa381479a92e70e421f6414a856d0cf60f120bdc0b322c6073405a817b01aa06cc4db8e051e6a091477d8b09239a093a0d9c17b01aa01440599163039a06cc8da8103239906ce0bd80d5046202cc02891630aba155c2d78c991c12382c01191eb0ade15cc2ba850b1bfe378407b85810b4201842e0836905e642ba0bdc5af00a205ec0d9800d036b32647048e0b00464bf484280be836705ec059800d1c0905ee02881cd20ba458c0598103028b00348e64115843a4172066c67b0c1501460068051019a02cc8b1855d0ac207342d78f091bf63c3428d8115028a0f141138f06828b458c06680c901e23c346fd80510166073405a85af0cf6000c7b3859126ce15d474c41159bf6146c06480f1033a1c8c3f08f0f0d06201427d859080a3033405991630aba15840e680b50462035437180770de637ec7868051048a3bc46fd851b024e032408a83c502f603d47a28144822b3c2478780fb8d0627c2066c00d22c6040c6b940b3a2c6045421381b3016600346b940b3839a458c08a83fb0822) (q (ReplayFast.packedGroup 6 0x489406c81a081531d14298409992c6256201dc00d1df900be006800a8043148c0df400b801600840b3905915110086010800b005e0264208843f17ca11c4858803b0ae1002e054800b004202ac10093f91f9d02a66bb8e01001607347828cfd25ce1c943be80cf0016014406d802f801600bc79480a9040e014432785231ee902a60178f2902c200bc79486530042149c20f402f805e02a47e780aba6e20082054c001005f00bc6bb8f23081a002c0e68578805f00bc04cc0eb001500be0058051005e05a4794402fa0b23c1479184090175002e010800b07f600bc03d90db151101ee29d843f21620d6400b83f50a0617a460990ad036100be005802f1aee3f3c03d8f29081e0004782407b8042031400989df18ed00be792800b07f6008466f814f1e0a02c41b68f10801701ec6bb80a919fa00bc7928e0101323b9400589df1e51002e28a802119be002c31987230fc22d641b68ed127163c42054c07b1aee41640a58099829201ee66f801f0042026432580d101563b4403d8f2519fa0db420992f51e2101ee03d802119be007c04c864b01a202ac76885ed01520324056802108262a22064c53b087e44fc28583f906a60e0c32b407b99be007c04c864b1c0203440558ed10042032421f912508261044782814b1e46435403d83ec8193337c788836d1e4a149454440ad9212429403d82b103c50266391802119be380404c8f29082a17840b08527161a3c943278c2d0ad61824009812d05a63b1204cce010e46008446d92eb00f6078c32d835527f22a22010c09900423ca421483fb015a4bac2bc40ad81320084794842902bd008604c8cdf004238040058ee5015a10ac6bb88db039a4bac03d865b06a902b601085f1015a03ec6bb40ad99be3804005812880431c943be809907f6337c70080210a3e02b41a08f04815b147c66f80210e461f84392870d0e3a1e6479085d301320fec21584231aee2b3479140999e42337c04c8f290ba63804010851f019235dc0568407030a1c7439287230f321c343f0879101a637542328127092e19ec2618f22830b03246bb8e0101323ca466f800b11b63b940e692eb00f6196c1aa80fa819303240b3cf2519be053c0c28f0481933c8404c8f2920b23c1420180bb8af204140f1409982ce3b947908e0103c602ec6bb80c920b2193c2918f0521da3b44973871d0e860a2c15180991ccd03260a784331e0902ee66f8e0102ce032405d90db1e4a06161b680011e21059e0b38f21020a35dc202928d1e09059e0b38d77086633f432781051dca33a42ee85e30dd9059e79080ad19be007c068864b0e46059c7928b0d1c01059e86d815e82c333f40afc19b1511053e19f8c768297078c2bc4149820a35da094c1051dc903ee7908f29137e3c12067d07f1e5102f61fd91cd222e14c205cc00d055a3bda05bc4e5093502be4bf93f11271026629e812c80eb141428081be8067057c40e402584de31a200dc333037d005695d88da800b458c00280b7115900260068c96800b00c4002400785ce188a002d1bb0856104c1fd802d00a601d403991630012080499c80150002459428685010a06001409e8147062a136427e801a800b000c0e68249267e0014324873d02ea0f248f88bfe800b049c1e9913b000e466c0024015805a016c0298072801346ec22e91bb08264ce401691630002002400a938d15e601cc01288330b8e1ad405c402586060f4c89d83a325d61b4200ad1650a0213fc165801507a644ec9758e10802b051c09e830305961cf42e391f107560f2485d902f0d9237bc1354009a376104c99c8745005a277c8b181bd2232049c35189a7031a084c118919b001a052a003d1f1258e1af426d40059c9236d476590028003001400a80bd0002001c004924703ce3a4a004c001017a005400280070b8e4ce413881ce800f171c1388e4c800b498c00080bd0e8a02bc016916509fe4d2499c91bb07f6143400480151fb602640028007204a00cc7d6812b019d001e0128007025203ec6b0812b1cad04a6648812b1a8d03ee351802101f628ec3bb81b281f733040f6804120423b8445e4099824e00d40678007004b38ac7d58d0d03da0262003c0251b96358464881b30042001a012c0251cae4ecc6554025815a00945508b27204207b46a340cf9a9e397c813803303da3b2a00ad16509fe4d2428091bb089e08f41af8093002a0f0c27689a325b2204401a8249230a4ae204ccfa7037608ea00ac23d22ca13fc8dd844f06be024c00a93490a024ce401687450f5e18440c885c309de42ec0ec4009a3764ce405e80af0002498c7298009089e2f4466080990382401a04cc0af000246ec004844f17a23a3c05e901b1a82394c931901f0e8a370466088db0e3a1ca454882a1047a459427f835f0126116c9a4850326723f6c1cc84eb078613b42fe89a3006a1d6c963881121dd002600080af01f6033c04c87451b82394c05e901b22ca14348dd83fb1a8207b400440fb800202bc72980bd203646ec05a8d410e8a370458687250e1a0fec016834f002a0982067d13b07a6401a05ec1d121b502be21f8413025100068dd9263000202bc0068e0a815f076c2118001015e077c2b981d11caa104c06785d307f6381406a85b3017a389c3428784817b108c00081db1c92459427f934901f502be2098001019e459427f93490a1a) (ReplayFast.packedGroup 6 0x19d41ce843f08a601bc5b48cb881ab01440678059016a03540b4914481ab014405a916306c6208a067c105019e0f240778009019e092410a91632532196c03a85c1018e168400d82cb00a202d4901809515e6268c23e8277024a355c02f911d08ee0352077c009019e168447c865b00a201bc1e49203012a4d2c13f40e1816a0376014919c819f031c32d85a1003600241658051213a472c0678385240605a404a910d0352085c21f8105020e114c06e806f0285037605a84c501ab04e421a89e114024f9c8ef40cf830e00ba063c0e10037002473580511826012c1e480750dce000c00d87930e261664124816b257102b65e98dfe8097031c22a40098096002400d845480130024028800d015a02d445984d319ad02b6004805b0cb6003416580b513de20d4129895e801302d411886cd019e2b9c5af85a111f2002407782f1015a0964574817d031a43ea056c6cd0462033c5af800901de0bc48f08ae723b206b42d08a4f01aa002c05a8051240641d40b28257196202b4187830d01ba0ed2004c231001103be3668231019e2d7c57385a1016a172481d8076819f1b340678074815b1b341188ae7240643042d0927d015a0ebc2e440ad81aa014405a86ef083602b200dc01b0dce1a848ee8651016a19b40288c130a464c9c00182db15e626b200dc6e70a461944346801a81c3014409a40df805206340a940dd8052054a06bd263087103360148e2e817f193c09682ff0a7214dc09d40bb9e7604c46be409f8f5a1c1c21d815d02ae027a04cc88500150196018811c80b306bc005402980520164032408f904a002a041c005008501660a682488053019406b80dd031a00a409b86de8053020c01480df01ba000c04783490a020164117408f8052037c0c680991862023a04cc029001a063404c8509011d02660148c2301ae037c0c6809922260fdc077858d0795026629889e4811f03f40e1408381ae037c93f4029820a00a40328315022e035c06e818d228622c43fe8e7b0ce2333a014c065062a092406f80e30006183403281170052016c0c680310436470426c81d7151a020c41291bb0085020e77788cf2151019601480d701be037402d8031001a03f4082800300ca038c5a1860d011e01a4088871103ae4624495833b01e60eca034c60d001a02640ea8eee80cb0194001831e80cb00a407e818d01ae037409b817d228611d40018105001a1abc76e811103a900a60828028809f038416340298052081a01ac031002900a6028805b0062008e1e98015a27600ba003c007053500260048003049900260048031187a196c0258009002a00c42da80bb00b60f4a00ac5a905b90026025865b00a20024345860a801301440069163016a0eac32d82cb002a008c66c8009229a0582011c5af00a2003400a9163005200d401183ab0596013c6738009020a11744b6404f801a37a402780bf0ef21f6497e81051afd013e00681051af500d60da8e04805300341d582cb020a13940048c9919b2339c6f48c7e802b458c025865b00ea00d402788870052012c05a9163001a00540328035009e2c2434091cd1c0a03948da40658d023c2200ac04b0cb601d48b18035009e221c00680b500524d6417280651bf63b3c7878f0d04f6175458480151ae501960259163006a013c32d8075110e00a493e800d0b5e008c53a8f1b23d613ec37c402984b211f2011c02300523262027c80919b500d6027804b22c6416c66d8acb0a7600d2027c04b0cb601d444380cc8097196c03a82cb0252458c028804b009e49ec538800d0b5e0eac03280091932339466c8ce719ae242c34287210fb21624360857519ba16046624065801a02d41d584e5229a1a8c0328069129e263c42280832809013e025865b02520144609800d22c616fc05a807507560b2c082827515ce1b34027800900b601da027cc9919b233842eb8c7e8097196c0948051182617042df80b500ea012c2918105009e19f4a148aa3267e01da025c00d00961b3488683c909ca0612004c00d016a20fc0228008809704a42df88f90096196c03a83c9012a05520c2c6a30309055605a8b5f168601da025c1290b7e02d432d807509ca13b40258449241a01da094c1290cb601d457380311f5e487a094cfaf0cb604a4136818f08fe098a094c6cd0cb640dc165812904da26341d5820b130a13940328523265904a613686cd1f5e196c1d5854b059604a44c786d302aa25342cb85bd0fda1dc44c38bfb00b60c120aad31b2406210c60f897c82531b347d7865b02aa4c6c901826307a21cfc272812882ab1b3432d85b502aa13940948cbf03b904a6165803100ca04a442241558a9600c40aa418f8d9a0b2c2a5865b0756000c44b818f067a060c6008c150b2e25320c7c003112e196c1d5854b0596262c1058183130a0a142728228830b01944bb416980a21b1a0b3c0190e6904be06a8181025d0586957821e82bf03c42c5414f801a22ea0a5c00d1705024604890c8805700ac1284149829237146d283fd1b7d0526916840b1d8d04a61de848c824f458c10388ac81f70e4454740eb863e000c18e40e1a26a189c58e40dba2e6260c1c540d987a6002a069c2fb18ed02b6056800a81a337ec64c83731c0d033e2bd857f061103260288206818b099c15b817c8177252419340b1801a3352056c3ab22764ef48a240ab81c2)))) (q (q (ReplayFast.packedGroup 6 0xc40598434804700c40208653082a496c01189a315e64d9c8b5910d00ce0c8433586951722181c02a83831c6d019e92d8201064219ac34a8b910c0e18042908a0e80471054020814723e21ac427780310b8e008a026c45d017100ce0068cd6800700842e385cb00064ac41d7400380061a8c23c80410481000e00180c90065000e01986e7016a013434780031346025c06582d5250501360858033816a01340018af3134601dc0198067212e44ac053870b02b1019e05a8003134601dc019804d00ce010406180c6809b02d400189a326ce01dc0198043005a4e34026909722c61cf2026c6e7238a149c30289470c02013406a813a80671b9c019868f018a0152019d0970e7a029c01940c78f2a0562062c04122a5030e01f80c323a24ab2060c0ed022102fe01880b9a2760362057c0051dbd02960c38086814700bc8458186808b361496580448133106486d4059a136016439184fb0711025e0289152811b2f441af85431015022e6918fe906e64eea00ac031092a0052043c3c9005d01f635984410c490166122868500b101e645981170d5d01b60028c5e80d700c406e402b805200aa030c3cd0899016628d8fb4808b02bc0bd4041806202fc022804108ba021a020c64f00810116327804507a601060048040808b00540638041825a14f408e403d8b2e1b642de40338a7a005c0df401b879e038200bc0211f5e005a00cc0311345005e00c8031007a005c02885250a0630f4022912b2341005e00d8247006600fc90e8016806700cc2b5403d8066006c123853d012e268c1e6910d0395006e351801b0032014425f401b8032010404b801b00621a8c23985030a7a00f457981c9053a468200dc6a30492025c28080412572096494c853d00b207240188af300c213a400d83d280c306ac06281250cd610e489483d280b300c401e40418a7a18a418b903d0d4614040d581330f2600648e583d3014a028c035823f16d6047c0209364808b06dc15d82bd008a0c5c0b386a3235230f2022c29d1bae2c74060857d187a011200bc5030dca157c8c890630586005c314829c8033458c01880210372006475883a5101201844418097048e42bc21c913b017100660dc8eb117a201b40fd80212542006422c83172102375c3168021206e01d49a88b1d00b2002c03c8457013101e6045827080b3043c2db86a720e610d403e8846803307ec5e892a12102010402c824900ea4ae4046813323520262009c013003201ce018807280db008403680cf17a101b601087c51511008603c853d026201b4010859b023504c6028800d00f200cc37381352272149409885c8826b014400680790a7a00cc05a855b02b648ac0d885a11d7204c4005800f0692167c0a0413180a2378c5444129858a123a08ed2630085046e0ad82f480f301e432d80330dce17242ce81bf0a4a003408280330dce172405a859b0b3a01b45ad907700162a240a087b3017b266c4f2407980661b9c2e4859b0b3a01b45ad8e61008501b69cd8020806700cc8b1806d000616fc3738051016a01dc579804300f21e4c05e936704c60eec0ac912b038a27bc272809a817b01b400440798066458c028804300da1a2c0044033816a000c0198076808b1a9c21a89e4806714f4096879300a2000c2df86e7016a268c57981c923220eec0199081008a4d9c2cc86a300f20eba022c265221a05bc1d7912a8067000c05a806d00a2268c8c88009048e44341e4803308ba0112036c5bf03dd00ce028845d00620174374845708c2304c05e91ad21b612a41f882fd134601b45b68a05006617ac2078378817b01442308c1308ba1ba42df84e522c61adc21c800d01790446014911081e71b3c85240e394be3c5c641840f081a4eec78b887919050286078851105422e146f7808505620d041a387750e862c8c19b408183e64b3a031c823016a38a202cc6e50ab24f1a022c045001a016403180b50222002c0ba8081149a053c517831101c62292040c1ef0481018e523800d14920ee4031405988c20116490800d149603cc05a88710236002c022811d148e0f0451b808100b2028208ec0b510e21b6c0c484e30f9a1dc45cc411b81e602d4438811b076228da08dc0f3229a044605a846881e703cc524803106f503ce018887101e6016c4528181001a292c52486d92146248402c9407183e165c51b89b12406068c02281f881e72924523803110e201643ce40ef82361bc2070d035005d026689d809881ab29ec4d98d9c819f11642b5406385f2002a02cc92105a2292a025c05116ba05a2004c0d500a20b6c025800904924a6405a86ef229a016c0ca80ed02fe149429180590e220ae473d80630d7a478417b919d15e6049422e84e5223a32e2031c05105b6012c05a800901da05fc292852300b20ae402d86ef05d206b44d18eb880b303b402d86ef253202d474482c90d8647648ce8af308ba1394148404b80a20b6c15a8051182601d4004929904920164377914d00b6018c02585c9235a427422e84570e9e43049c884c280c71bbc05a85bf05d22bcc9eb4059856a006c0678059045e17042df880700c5035602880cf016a071405a80cf13de026e4f58857132a01fc04d405980124a64070801b00a2304c8b080090492033c03a92b901aa14ec0d48b5d00b2092405a914520ee0ddc16d82f105660a3c083847d0b46) (ReplayFast.packedGroup 6 0x115c0ca805b001a22944f2802513da279c4f786d90c2e008c046805f00e2265403f88e10b2e205412a87eb0fc604fc1f581a30e0e014c32f869f009e0c5c4aa407180ce0eac2a8845d08c2115c4f3819501fa008c242808d00be279400684e509d61d142d586b90a61017e4f789ed001a1d142f88121102a3d7c4ca8bf50525008e4f789e713da003424284eb0aa20eac01185f1119647d4339881506be265404a85ab00be05f2011c3ab09d600344f689e713de2724073802313ca139405440238c2e0f5435c843b0b26008c3d5406d8c3239041c54067803e00ba029c717013e101c1ff812e809b10b4219804301920104409860d1196476c0e3404b8b3e061a024c18d00b62702014c029180d00ee003803a802f00340198016806f00242e3403380b6009c24582cb0201009e00380df0066016c16b80090006009c03781130b06003404789ee806700cc32d86eb007e016c051403385b6001c06f81190226000c019805b00a2009c037800501f2126c0d3919b1a12379c03e8076806700a40c68117000e054a013c027060601e406f4027800e00ec006803306e6001477840238fce26aa00fc025077a27b200dc753072a49dc0a4401580324642005cbd102d20292003c00d000e002c0028015027a171c02d8c5f06ca0292005c0170029001e00a8017002a00a40028151008247340a3865b00ea279400d800b238e061c2298657000e42ea00dc3030756016c0b8401780b602fa00ac005049a003400a85130026080404580f1039a08c4026801900da31dc06980d11d6234445e893f9033a0a8415c82b1086e1c743a18799002e04ec1218ae500ce379c22788bc802f011c154815f164631f476940158116093400680f10026073411880190596152c020805103f629c405f8015033a1c7439187290fc2005c78d8a8914ea05e427281631202045440286831cca3c0c01b84fb0ba2164427a8bb70db2165c013401780a202fc5b690b1089e02f200acd531bf62de4705840f16da113c4f24013801a004c03680230026001400a8303091631dc1bf84e5097e000c01f8b69002e2472009c005003e010415f8023002a022c1268231002603c40ce871d0f32012478d8a892626106c27280b70006131426083fb0822119400d8f13051228e40cc8d6c8093008c1268231003e022c078801900820afc0ce87250efa01246b990b11336330a024c041057e0674392877d0e3a1e640248f3d1e1e42c44cd90fe80932db421b80411bd242c4783899b2555007e00a808b049a08c46a9804922c601047058dfb081e326400f8e0916f203dc25f837f0b5e02b2024c00501a1008e00a8023009214ac705404980460124029803101a1012612680230be2022c6a9804d1bc2005411880190092012c8b180708097326404c804b08222792038cdfb0be232640258dd11c12145c2ba8d530462380c2e980710e721c640d285350f9637f46ff844306e2002a038cdfb1932007c95f40498a9638242ba848b0596068c8c88ae9268a07dc1258df505421cc459187650e921d1c3d087370f9608441078dff08d601245c58a3908da380a011c0050032022c00a852b009a008c86e899b07f607b405d807b0096464488683af1511012e048827b081e39ba011c019049a08c400d81ed009613941d784bf221a000c262841100464644509402383a602440118e6e8097002c63b8a8906e24c4c8858809009609ea011d0fd1cd1006e12682310bb2336200bc2cb1c9d0056002808b0036005400b865900260c845ad92ad0cd60eb42478cb8802f005400d808b000a004c181801706420b6c0018023010a020410e87c50141008e16580230dd238a4135402396b61a6c3358667025210d47bc4017802a006c126801306420b6c001912b02ee26b400b8f8e802b006c0458005049a01340098019062e008c00a8093012e051407d82cb27ba03948c8910d00e2021a04bc013009a0014045801b0046025a049c093012f115c7c483f31971024e16580fb01024f745468a5f1a920dcc7e8401588c2196c85f8014806300c427b408f8062026a045c031016501f601883e280ef00c420b407180620432031c0310315018601886c480ab00c440b404d80624d9a01ac03100e100960188856804700c403b80050166006c21a831715e60c0c229845f08ba008c60983f9014a001c0918487072e11f2011c0230e020202011c0630295006e018800500ee268c020865300360c5c30682ff082a114c22e925b117a0d7c045401b8062194c02085f1016600149b38af313460c0c165916b00461834001868f0d2a041c00d910d104a01546f78159125624a430a86c300fa1b6431b80f5100226c441687710049006e018800300c2006a011c03115e645ac01180350641006e018801a806b00c402080050006508c22e845311a60f3c690402380624d9c8868321000620940264007804600d4014843507d20f948758119028e023c0758487070a064c003839d0371023e985809308f900d60188023012e4d9c047803513060b548524035811e03e40118321087200d2047c03100464d9c88680a7000610e489d808e814f00c4011809726ce44344d180a72162464422e802f06c6018a053c0310046025c1f383e526ce2bcc16583fb0b8e14a43549387014e0c8424380db0cee03cc15780ee814f05b423d872c812f)) (q (ReplayFast.packedGroup 5 0x11740024003877a0092000c00309ca118422b805d00020b2c452818300110006010800108ae0654230845d00463a1408480e900160104197800f008a2792005c02100021ba422b845d001a2792000c6e908ae118422e800322f6498c000834501ae002c0118e8516b6004403683a8801b1a6c7ea86a6801300243b5800713de314c4f34009801a4bc44d28008800700bc001801e801f000c00d400b80061542004c00314c9001e00189ec800b003405f80038016001c0028003001600fc0044005800a002c001865b006d0016003800a8007009c00580170b8e00fc16d8005020e03fc08280190b5e004c030801d00061bbc27283c108ae454c7798b5312ce1fa407180591e2d000e0058027002e004c2e3800507560b2c001800f0029009e019800a8033000c85f860d0016005c16587b10b9a117401385c70756003c0098015801a0d72007c553113a083402a400b801600fc230802f0dd6012c2e4400b8b5e00541fd800b0162003c118800d1dda006401480571dc6385c05740198016005c00c800d005a010c5ae8a8480530054005800f019a01ca00cc0150016003c2d0926d007600540058029001a0062014c5a124da00c200cc5a1001e000c0218019232a099412389e11db900660b28173007202ac742400f801a0194229911f005216849369185003200b4542400b802a002c032911f001e00a6024824c801f005c005801500ca3a14229800d0b4249b483a91850032003c0168c5f268a24c41264019805200d2005c00b000a010c00a8003002e011c2df853d22fe044400c919108ba00ac74291951fbe19ba023c005008600542298bd10139002e2e391630b8e0054021845308ba002a00ac017008e00ac88f8049000a010c00a8017008e00140218b5d0139012600b80c1031a152404140478b4249b403580030b42003400b8e85008e46540668fb113c242a47ef92610091011e0068003002e3a1483a8069008e376c8548fdf126249848c48049893e288a023c00300920c9a01dc06f0051005e0818005000603e4028800d0192005c0038c5f06ba0dfc27280332479005e0648033001a03241658007003203e401f8003002e01444e980471bce034c1ae871f02561a24160806304a62342011c1950045005e064803300a2003400b80c9114a013479987450075013602885c70192122c16584e50201005e02880c9002e171c1d582cb001a229410581050076379c27289ea807735f4095803a804703b40848021820a016c22b80230dde1184093808317a2117402689e50042348478b84e507d610841554021801a0084044402388ba121403384e509d603f423085510756) (q (ReplayFast.packedGroup 2 0x27ca005c02513ea22ac188873a8003002401280070502001400089fb0b2a115c5054009800a00044f880070dc200941408003001631a43b5876d0ff61f9c2a689ab0d5a0024318936d0c69002e1888025000e0a0400180050002153402d88b313c247f4506803d0fca1fec22b88ab109211749b5400993ca) (ReplayFast.packedGroup 1 0x29411000a016c0038003000200942a680090502115c0058595114e0c442fc89f90ed21aac3f884d508ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34863 : (runProg 6 (evenMask 217) (s34863,get4 s34863 0) p34863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h70 h76 h82 h88 h90 h96 h100 h102 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u32 := (R (R (R (R (R Z5533 u26 26) u38 38) u90 90) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5542 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34863 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,Z7816,(R u1 Z3 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R Z5568 u26 26) u90 90),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2143,Z6538,Z2143,Z2143⟩,⟨Z2997,(R (R Z7208 u82 82) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z309 15),Z4886,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1202 32),Z5857,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2342,(R Z6737 u68 68),Z2342,Z2342⟩,⟨Z3192,Z7358,Z3192,Z3192⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5222 u26 26) u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1499,Z6135,Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R Z6830 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z7521 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z760 15),Z5400,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1897 u33 33),Z6311,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2745 113),(R Z7094 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,Z7688,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4767,(R Z7849 u118 118),(R u1 Z38 1)⟩,⟨Z1063,(R (R Z5624 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2172,Z6567,Z2172,Z2172⟩,⟨(R u127 Z3050 127),(R Z7240 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z378,(R (R Z5102 u26 26) u90 90),Z378,Z378⟩,⟨Z1341,(R Z5968 u68 68),Z1341,Z1341⟩,⟨(R Z2369 u38 38),(R (R Z6755 u68 68) u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3227 u118 118),(R Z7407 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5278 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6163 u118 118),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),(R Z6849 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,(R Z7546 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R (R Z5430 u26 26) u90 90),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨Z2024,(R Z6368 u88 88),Z2024,Z2024⟩,⟨(R u127 Z2841 127),Z7131,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3704,(R Z7721 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4796,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1089,(R (R Z5795 u38 38) u102 102),Z1089,Z1089⟩,⟨(R u108 Z2218 108),Z6607,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3100 108),(R (R Z7263 u82 82) u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5162 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R Z5999 u68 68),Z1388,Z1388⟩,⟨(R Z2398 u102 102),(R (R Z6777 u68 68) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3256 127),Z7471,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z707,Z5310,Z707,Z707⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6199 u82 82),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2633 113),(R (R Z6872 u68 68) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3547,Z7584,Z3547,Z3547⟩⟩,⟨⟨Z962,Z5504,Z962,Z962⟩,⟨Z2064,Z6416,Z2064,Z2064⟩,⟨Z2902,(R Z7161 u118 118),Z2902,Z2902⟩,⟨Z3758,Z7750,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4823 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R (R Z5812 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6667 u118 118),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u63 Z3127 63),(R Z7308 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z500 76),Z5200,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1465,(R Z6102 u82 82),Z1465,Z1465⟩,⟨Z2478,(R (R Z6802 u68 68) u88 88),Z2478,Z2478⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7503 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5337 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1817 u97 97),Z6254,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2691,(R (R Z7051 u82 82) u118 118),Z2691,Z2691⟩,⟨Z3598,Z7645,Z3598,Z3598⟩⟩,⟨⟨Z980,(R (R Z5531 u26 26) u90 90),Z980,Z980⟩,⟨(R Z2108 u33 33),Z6479,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2946 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3823,(R Z7780 u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,Z7822,(R u1 Z9 1)⟩,⟨Z1023,(R (R Z5574 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2153,Z6546,Z2153,Z2153⟩,⟨Z3012,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5059 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1256 u17 17) u26 26),Z5872,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2347,(R Z6741 u68 68),Z2347,Z2347⟩,⟨Z3197,Z7369,Z3197,Z3197⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R Z5228 u26 26) u90 90),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u32 Z1504 32),Z6140,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2534 113),(R Z6835 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R Z7527 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z767 15),Z5414,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6334,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2775,Z7114,Z2775,Z2775⟩,⟨Z3661,(R Z7695 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4775 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1071 u81 81),Z5647,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u108 Z2176 108),Z6579,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3061 127),(R Z7245 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R (R Z5108 u26 26) u90 90),Z406,Z406⟩,⟨Z1355,(R Z5978 u68 68),Z1355,Z1355⟩,⟨Z2377,(R (R Z6761 u68 68) u82 82),Z2377,Z2377⟩,⟨(R u63 Z3234 63),(R Z7432 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z683,(R (R Z5282 u38 38) u102 102),Z683,Z683⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6855 u68 68),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3498,(R Z7551 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z938 u17 17),Z5441,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2029,(R Z6379 u88 88),Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z7138,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3719,Z7729,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4804 u38 38) u102 102),Z194,Z194⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z5799 u38 38) u102 102),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2231,Z6626,Z2231,Z2231⟩,⟨(R u108 Z3107 108),(R Z7274 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z459,Z5172,Z459,Z459⟩,⟨Z1393,(R Z6007 u68 68),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6783 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7486 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u70 Z712 70),Z5323,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6218 u82 82),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2645,(R Z6880 u68 68),Z2645,Z2645⟩,⟨Z3560,Z7604,Z3560,Z3560⟩⟩,⟨⟨(R Z967 u81 81),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6439,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7169,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3762,Z7755,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z4833,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1181,Z5817,Z1181,Z1181⟩,⟨Z2318,Z6692,Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z7314 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5204,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1480,Z6110,Z1480,Z1480⟩,⟨Z2495,(R Z6808 u68 68),Z2495,Z2495⟩,⟨(R u127 Z3293 127),(R Z7508 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z746 79),Z5356,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1824 36),Z6272,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2697 u100 100),(R Z7068 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3615,(R Z7650 u118 118),Z3615,Z3615⟩⟩,⟨⟨Z984,(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),Z984,Z984⟩,⟨Z2116,Z6494,Z2116,Z2116⟩,⟨(R u113 Z2955 113),(R Z7193 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3830,Z7791,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R Z7830 u118 118),(R u65 Z20 65)⟩,⟨(R Z1046 u17 17),(R (R Z5583 u26 26) u90 90),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u108 Z2163 108),Z6555,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3016 u90 90),(R Z7228 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),Z5070,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,(R Z5958 u68 68),Z1274,Z1274⟩,⟨Z2352,(R (R Z6746 u68 68) u118 118),Z2352,Z2352⟩,⟨Z3213,Z7394,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5234 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1516 32),Z6148,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2543 49),(R Z6840 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R Z7532 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5418 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2002,Z6346,Z2002,Z2002⟩,⟨(R Z2779 u38 38),Z7120,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3680,Z7711,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z88,Z4781,Z88,Z88⟩,⟨Z1076,(R (R Z5676 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2181,Z6588,Z2181,Z2181⟩,⟨Z3071,(R Z7250 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5112 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1369,(R Z5986 u68 68),Z1369,Z1369⟩,⟨Z2384,(R Z6767 u68 68),Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z7450,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z694,Z5288,Z694,Z694⟩,⟨(R u32 Z1620 32),(R (R Z6179 u82 82) u88 88),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u49 Z2607 49),(R Z6862 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3514,(R Z7556 u88 88),Z3514,Z3514⟩⟩,⟨⟨Z948,(R (R Z5474 u38 38) u102 102),Z948,Z948⟩,⟨(R u36 Z2037 36),(R (R Z6395 u88 88) u118 118),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2871,Z7151,Z2871,Z2871⟩,⟨Z3735,Z7734,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4812,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1142,(R (R Z5803 u38 38) u102 102),Z1142,Z1142⟩,⟨(R u108 Z2271 108),Z6643,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3112,(R Z7279 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5189,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u32 Z1412 32),(R Z6016 u68 68),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6792 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7494 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z5327 u26 26) u90 90),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1791 u33 33),(R Z6224 u82 82),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u36 Z2666 36),(R Z7037 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3578,Z7622,Z3578,Z3578⟩⟩,⟨⟨Z972,(R (R Z5518 u26 26) u90 90),Z972,Z972⟩,⟨(R Z2081 u100 100),Z6450,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u49 Z2917 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3769,Z7765,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u70 Z294 70),(R (R Z4869 u38 38) u102 102),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u32 Z1191 32),Z5832,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2328,(R Z6702 u118 118),Z2328,Z2328⟩,⟨(R u127 Z3163 127),Z7331,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5208 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,Z6120,Z1490,Z1490⟩,⟨(R u49 Z2509 49),(R Z6820 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3316 u96 96),(R Z7512 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5386 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1831 36),(R Z6286 u118 118),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2701 49),(R Z7084 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3619,Z7657,Z3619,Z3619⟩⟩,⟨⟨Z988,(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),Z988,Z988⟩,⟨(R Z2130 u97 97),Z6518,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2965,(R (R Z7200 u82 82) u118 118),Z2965,Z2965⟩,⟨Z3847,(R Z7796 u118 118),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4755,Z7839,(R u65 Z28 65)⟩,⟨Z1053,(R (R Z5619 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2167,Z6560,Z2167,Z2167⟩,⟨(R u63 Z3025 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,Z5086,Z353,Z353⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5963 u68 68) u82 82),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2360,(R (R (R Z6750 u68 68) u82 82) u88 88),Z2360,Z2360⟩,⟨Z3222,(R Z7401 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5249 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,Z6158,Z1536,Z1536⟩,⟨(R u49 Z2547 49),(R Z6845 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R (R Z7537 u88 88) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R (R Z5424 u26 26) u90 90),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨Z2009,(R Z6362 u88 88),Z2009,Z2009⟩,⟨(R u63 Z2826 63),Z7125,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3697,(R Z7716 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4790 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1081,(R (R Z5790 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2205,(R Z6594 u118 118),Z2205,Z2205⟩,⟨(R Z3095 u44 44),(R (R Z7255 u82 82) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z5123,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R Z5992 u68 68),Z1376,Z1376⟩,⟨Z2393,(R Z6771 u68 68),Z2393,Z2393⟩,⟨(R u127 Z3252 127),(R Z7459 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z703,Z5296,Z703,Z703⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6194 u82 82),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2622 113),(R (R Z6867 u68 68) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,(R (R Z7564 u88 88) u118 118),Z3524,Z3524⟩⟩,⟨⟨Z952,Z5486,Z952,Z952⟩,⟨(R u36 Z2047 36),Z6406,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2878,(R Z7156 u118 118),Z2878,Z2878⟩,⟨Z3746,(R Z7739 u118 118),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4818 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,(R (R Z5807 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6662,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u108 Z3116 108),(R Z7289 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z5194 u26 26) u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1440 76),(R (R Z6023 u68 68) u118 118),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2454,(R (R Z6796 u68 68) u88 88),Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R (R Z7499 u88 88) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5333 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6238 u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2682,(R Z7045 u82 82),Z2682,Z2682⟩,⟨Z3589,Z7633,Z3589,Z3589⟩⟩,⟨⟨Z976,(R (R Z5525 u26 26) u90 90),Z976,Z976⟩,⟨Z2096,Z6458,Z2096,Z2096⟩,⟨(R u49 Z2930 49),(R Z7181 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3813,Z7773,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R u70 Z298 70) u102 102),(R (R Z4873 u38 38) u102 102),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨(R u32 Z1196 32),Z5843,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2338,Z6707,Z2338,Z2338⟩,⟨Z3175,Z7340,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),Z5216,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,Z6130,Z1494,Z1494⟩,⟨(R u49 Z2515 49),(R Z6826 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z7516 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),Z5390,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6298,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2738 113),(R Z7089 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,Z7670,Z3635,Z3635⟩⟩,⟨⟨Z995,(R (R Z5563 u26 26) u90 90),Z995,Z995⟩,⟨(R Z2135 u97 97),Z6530,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z2989 u26 26),(R (R Z7204 u82 82) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3858,Z7805,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,Z7819,(R u1 Z4 1)⟩,⟨(R (R Z1020 u68 68) u82 82),(R (R Z5569 u26 26) u90 90),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z2144,Z6539,Z2144,Z2144⟩,⟨Z3002,(R (R Z7209 u82 82) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z320 15),Z4898,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1205,Z5858,Z1205,Z1205⟩,⟨Z2343,(R Z6738 u68 68),Z2343,Z2343⟩,⟨Z3194,(R Z7360 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z5223 u26 26) u90 90),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1500,Z6136,Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R Z6831 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z7522 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5402,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1911,Z6314,Z1911,Z1911⟩,⟨(R Z2750 u118 118),Z7106,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3644,Z7690,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4768,Z7850,(R u1 Z39 1)⟩,⟨Z1064,Z5628,Z1064,Z1064⟩,⟨(R u108 Z2173 108),Z6570,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3051 127),(R Z7241 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z5103 u26 26) u90 90),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1343,(R Z5970 u68 68),Z1343,Z1343⟩,⟨Z2371,(R (R Z6756 u68 68) u82 82),Z2371,Z2371⟩,⟨(R Z3228 u118 118),(R Z7408 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5279 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1550 u96 96),(R Z6164 u118 118),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2569 113),(R Z6852 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,(R Z7548 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z917,Z5436,Z917,Z917⟩,⟨Z2025,(R Z6370 u88 88),Z2025,Z2025⟩,⟨(R u127 Z2846 127),Z7133,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3706,Z7722,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4797,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1091,(R (R Z5796 u38 38) u102 102),Z1091,Z1091⟩,⟨(R u108 Z2219 108),Z6615,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3101,(R Z7264 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5163 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,(R Z6003 u68 68),Z1389,Z1389⟩,⟨(R Z2399 u102 102),(R Z6778 u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3257 127),(R Z7472 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z5313 u26 26) u90 90),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z6200 u82 82),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2634 113),(R Z6873 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,Z7587,Z3553,Z3553⟩⟩,⟨⟨(R Z964 u81 81),Z5505,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2065,Z6426,Z2065,Z2065⟩,⟨(R Z2906 u118 118),Z7162,(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3759,Z7751,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z4825 u26 26) u90 90),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1177 u88 88),(R (R Z5813 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6670,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3128 63),(R Z7309 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z510 u90 90),Z5201,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1471 u31 31),(R Z6104 u82 82),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2479 u44 44),(R (R Z6803 u68 68) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7504 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5339 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1819 36),Z6255,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2694 u100 100),(R Z7052 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3602,Z7646,Z3602,Z3602⟩⟩,⟨⟨Z981,(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),Z981,Z981⟩,⟨(R Z2109 u33 33),Z6483,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2947 113),(R Z7190 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3826,Z7781,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,Z7827,(R u1 Z12 1)⟩,⟨Z1025,(R (R Z5576 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2154,Z6547,Z2154,Z2154⟩,⟨(R Z3013 u90 90),(R (R Z7214 u82 82) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5064 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5883,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2348,(R Z6742 u68 68),Z2348,Z2348⟩,⟨Z3200,Z7377,Z3200,Z3200⟩⟩,⟨⟨Z618,(R (R Z5229 u26 26) u90 90),Z618,Z618⟩,⟨Z1510,Z6144,Z1510,Z1510⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6836 u68 68),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3417,(R Z7528 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5415,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6338,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R Z2776 u38 38),Z7117,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3665,Z7698,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4776,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1072 u81 81),Z5648,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 Z2177 108),Z6580,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3062 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5109 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R Z5982 u68 68),Z1356,Z1356⟩,⟨Z2378,(R (R (R Z6762 u68 68) u82 82) u118 118),Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R Z7442 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,(R (R Z5283 u38 38) u102 102),Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R Z6857 u68 68),Z2594,Z2594⟩,⟨Z3500,(R Z7553 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z939 u17 17),Z5442,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2030,(R Z6386 u88 88),Z2030,Z2030⟩,⟨(R u127 Z2852 127),Z7142,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3721,(R Z7730 u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4806,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,(R (R Z5800 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2235,Z6631,Z2235,Z2235⟩,⟨Z3108,(R Z7275 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z5174,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1394,(R Z6008 u68 68),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6784 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z7487,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z713,Z5324,Z713,Z713⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6219 u82 82),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2647,(R (R Z6881 u68 68) u118 118),Z2647,Z2647⟩,⟨Z3561,Z7611,Z3561,Z3561⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z5514 u26 26) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6440,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2910 u88 88),(R Z7170 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3763,Z7756,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z4837,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u32 Z1184 32),Z5820,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2319,(R Z6694 u118 118),Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R Z7316 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5205,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1481,Z6112,Z1481,Z1481⟩,⟨(R u108 Z2497 108),(R Z6817 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3295 127),(R Z7509 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5382 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1825 36),Z6280,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2698 u100 100),Z7071,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3616,Z7651,Z3616,Z3616⟩⟩,⟨⟨Z985,(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),Z985,Z985⟩,⟨Z2121,Z6495,Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z7195 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3831,(R Z7792 u118 118),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,Z7831,(R u65 Z21 65)⟩,⟨(R Z1048 u17 17),(R (R Z5585 u26 26) u90 90),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u108 Z2164 108),Z6556,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3017 u90 90),(R Z7229 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z344 79),Z5073,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1277,(R Z5959 u68 68),Z1277,Z1277⟩,⟨Z2354,(R Z6747 u68 68),Z2354,Z2354⟩,⟨Z3215,(R Z7395 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5238 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1525 u26 26),Z6154,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2544 49),(R Z6841 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R Z7533 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5419 u26 26) u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2004,(R Z6350 u88 88),Z2004,Z2004⟩,⟨Z2806,Z7121,Z2806,Z2806⟩,⟨Z3683,Z7712,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4784,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1077,(R (R Z5678 u38 38) u102 102),Z1077,Z1077⟩,⟨Z2182,Z6590,Z2182,Z2182⟩,⟨Z3086,(R Z7251 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5114 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R Z5988 u68 68),Z1370,Z1370⟩,⟨Z2386,(R Z6768 u68 68),Z2386,Z2386⟩,⟨(R u127 Z3249 127),(R Z7451 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z695 u6 6),Z5289,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1623 32),(R Z6182 u82 82),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u49 Z2609 49),(R Z6863 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,(R Z7561 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z949,(R (R Z5477 u38 38) u102 102),Z949,Z949⟩,⟨Z2038,(R Z6398 u88 88),Z2038,Z2038⟩,⟨Z2872,Z7152,Z2872,Z2872⟩,⟨Z3739,Z7735,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4813 u26 26) u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1153 u31 31),(R (R Z5804 u38 38) u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6644,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u108 Z3113 108),(R (R Z7281 u82 82) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z484 u26 26),Z5190,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z6018 u68 68),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6793 u68 68) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7495 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z720,(R (R Z5328 u26 26) u90 90),Z720,Z720⟩,⟨Z1808,(R (R Z6226 u82 82) u118 118),Z1808,Z1808⟩,⟨(R u36 Z2667 36),(R (R Z7039 u82 82) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3579,Z7629,Z3579,Z3579⟩⟩,⟨⟨Z973,(R (R Z5520 u26 26) u90 90),Z973,Z973⟩,⟨(R (R Z2082 u100 100) u102 102),Z6454,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u49 Z2920 49),(R Z7176 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3773,(R Z7766 u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R u70 Z295 70) u102 102),(R (R Z4870 u38 38) u102 102),(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨Z1192,Z5833,Z1192,Z1192⟩,⟨Z2329,(R Z6703 u118 118),Z2329,Z2329⟩,⟨(R u127 Z3164 127),Z7333,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5213 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,Z6122,Z1491,Z1491⟩,⟨(R u49 Z2510 49),(R Z6821 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R Z7513 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5387 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1834 36),Z6290,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2706 49),(R Z7085 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R Z7658 u118 118),Z3620,Z3620⟩⟩,⟨⟨Z989,(R (R Z5559 u26 26) u90 90),Z989,Z989⟩,⟨(R Z2131 u97 97),Z6522,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2977,(R Z7201 u82 82),Z2977,Z2977⟩,⟨Z3848,Z7800,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4759 u38 38) u102 102),(R Z7840 u118 118),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1057,(R (R Z5621 u38 38) u102 102),Z1057,Z1057⟩,⟨Z2168,(R Z6562 u118 118),Z2168,Z2168⟩,⟨(R u63 Z3037 63),(R Z7237 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z359,(R (R Z5088 u26 26) u90 90),Z359,Z359⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5964 u68 68) u82 82),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2361,(R (R Z6752 u68 68) u82 82),Z2361,Z2361⟩,⟨(R Z3224 u118 118),(R Z7402 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z5251,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1546,Z6159,Z1546,Z1546⟩,⟨(R u49 Z2548 49),(R (R Z6846 u68 68) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,(R Z7538 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R (R Z886 u17 17) u26 26),(R (R Z5425 u26 26) u90 90),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨Z2010,(R Z6363 u88 88),Z2010,Z2010⟩,⟨(R u127 Z2834 127),(R Z7126 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3699,Z7717,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4791,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1083,(R (R Z5792 u38 38) u102 102),Z1083,Z1083⟩,⟨(R Z2212 u44 44),(R Z6595 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),(R Z7256 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5158 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R Z5994 u68 68),Z1381,Z1381⟩,⟨(R Z2395 u102 102),(R Z6772 u68 68),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3253 127),Z7460,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z5297,Z704,Z704⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z6195 u82 82),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2623 113),(R Z6868 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,(R Z7565 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z953,Z5491,Z953,Z953⟩,⟨(R u36 Z2048 36),Z6410,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2880,Z7157,Z2880,Z2880⟩,⟨Z3747,Z7740,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4819 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,(R (R Z5809 u38 38) u102 102),Z1168,Z1168⟩,⟨(R u108 Z2280 108),Z6663,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3117 108),(R (R Z7290 u82 82) u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z492,Z5195,Z492,Z492⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6026 u68 68),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2475 u44 44),(R (R Z6797 u68 68) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3270 63),(R Z7500 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5334 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6242,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2684,(R Z7046 u82 82),Z2684,Z2684⟩,⟨Z3591,Z7634,Z3591,Z3591⟩⟩,⟨⟨Z977,(R (R Z5526 u26 26) u90 90),Z977,Z977⟩,⟨(R Z2104 u33 33),Z6460,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2932 49),(R Z7184 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3814,(R Z7774 u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R (R u70 Z299 70) u102 102),(R (R Z4874 u38 38) u102 102),(R (R u70 Z299 70) u102 102),(R (R u70 Z299 70) u102 102)⟩,⟨(R u32 Z1197 32),Z5844,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2339,Z6708,Z2339,Z2339⟩,⟨Z3177,Z7350,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z594 76),Z5218,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1495,Z6131,Z1495,Z1495⟩,⟨(R u49 Z2518 49),(R (R Z6827 u68 68) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z7518 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z755 79),Z5393,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6302,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2739 113),(R Z7091 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,Z7674,Z3637,Z3637⟩⟩,⟨⟨Z1005,(R (R Z5565 u26 26) u90 90),Z1005,Z1005⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨(R Z2990 u26 26),(R (R Z7205 u82 82) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3860,Z7807,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,Z7820,(R u1 Z5 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z5571 u26 26) u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2145,Z6543,Z2145,Z2145⟩,⟨Z3003,(R (R Z7211 u82 82) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z328 79),Z4902,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,Z5859,Z1235,Z1235⟩,⟨Z2344,(R Z6739 u68 68),Z2344,Z2344⟩,⟨Z3195,Z7361,Z3195,Z3195⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u32 Z1502 32),Z6138,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2530 113),(R Z6832 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R Z7524 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z762 15),Z5412,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6318,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2768,Z7108,Z2768,Z2768⟩,⟨Z3652,Z7693,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4769,(R Z7851 u118 118),(R u1 Z43 1)⟩,⟨Z1065,Z5636,Z1065,Z1065⟩,⟨(R u108 Z2174 108),Z6571,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3056 127),(R Z7242 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u70 Z394 70),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1344,(R (R Z5974 u68 68) u88 88),Z1344,Z1344⟩,⟨(R Z2373 u38 38),(R (R Z6757 u68 68) u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3229 u118 118),(R (R Z7409 u88 88) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z669,(R (R Z5280 u38 38) u102 102),Z669,Z669⟩,⟨(R Z1551 u90 90),Z6166,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2570 113),(R Z6853 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,(R Z7549 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z924,Z5437,Z924,Z924⟩,⟨Z2027,(R Z6375 u88 88),Z2027,Z2027⟩,⟨(R u127 Z2847 127),Z7134,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3716,Z7727,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4798,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1094,(R (R Z5797 u38 38) u102 102),Z1094,Z1094⟩,⟨(R u108 Z2223 108),Z6619,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3105 108),(R Z7268 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5164 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R Z6004 u68 68),Z1390,Z1390⟩,⟨(R Z2400 u102 102),(R (R Z6779 u68 68) u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3258 127),Z7483,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z710,Z5315,Z710,Z710⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z6210 u82 82),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2635 113),(R Z6878 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3555,Z7591,Z3555,Z3555⟩⟩,⟨⟨(R Z965 u81 81),Z5507,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2066,Z6434,Z2066,Z2066⟩,⟨(R (R Z2907 u88 88) u118 118),Z7167,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3760,(R Z7752 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z4829 u38 38) u102 102),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1179 u88 88),(R (R Z5814 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2295,Z6690,Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R Z7310 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z5202,Z512,Z512⟩,⟨Z1478,Z6106,Z1478,Z1478⟩,⟨(R u108 Z2491 108),(R (R (R Z6804 u68 68) u88 88) u118 118),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3291 127),(R Z7505 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5343 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1821 36),Z6256,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2695,(R Z7054 u88 88),Z2695,Z2695⟩,⟨Z3613,Z7648,Z3613,Z3613⟩⟩,⟨⟨Z982,(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),Z982,Z982⟩,⟨Z2110,(R Z6486 u118 118),Z2110,Z2110⟩,⟨(R u113 Z2952 113),(R Z7191 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3828,Z7783,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3881,(R Z7828 u118 118),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1038,(R (R Z5578 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2155,Z6548,Z2155,Z2155⟩,⟨(R Z3014 u90 90),(R Z7226 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),Z5066,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5915,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2349,(R Z6744 u68 68),Z2349,Z2349⟩,⟨Z3209,Z7379,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5231 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1514 32),Z6146,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2541,(R (R Z6837 u68 68) u118 118),Z2541,Z2541⟩,⟨Z3418,(R (R Z7529 u88 88) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5416,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1923 u97 97),Z6340,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2777 u38 38),Z7118,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3666,Z7702,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4777,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1074 u81 81),Z5649,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u108 Z2178 108),Z6586,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3063 127),(R Z7247 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5110 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1364 u31 31),(R Z5983 u68 68),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2380,(R (R Z6763 u68 68) u82 82),Z2380,Z2380⟩,⟨(R u63 Z3241 63),Z7444,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z5284 u38 38) u102 102),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6860 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,(R Z7554 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R Z940 u17 17),(R (R Z5445 u38 38) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u36 Z2035 36),(R Z6390 u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2855,Z7144,Z2855,Z2855⟩,⟨Z3722,(R Z7732 u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4809,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1130,(R (R Z5801 u38 38) u102 102),Z1130,Z1130⟩,⟨Z2241,Z6639,Z2241,Z2241⟩,⟨(R u108 Z3109 108),(R (R Z7276 u82 82) u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z481 u12 12),Z5179,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u32 Z1399 32),(R Z6014 u68 68),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6790 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7489 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u70 Z714 70),Z5325,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1765,(R Z6222 u82 82),Z1765,Z1765⟩,⟨(R u36 Z2664 36),(R Z6882 u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3572,Z7612,Z3572,Z3572⟩⟩,⟨⟨Z970,(R (R Z5516 u26 26) u90 90),Z970,Z970⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6442 u118 118),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2911 u88 88) u118 118),Z7171,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3764,Z7758,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),(R (R Z4840 u38 38) u102 102),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u32 Z1187 32),Z5823,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2326,(R Z6695 u118 118),Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R Z7317 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5206,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1482,(R Z6114 u88 88),Z1482,Z1482⟩,⟨(R u108 Z2498 108),(R Z6818 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3296 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5383 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1828 36),Z6282,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2699 u100 100),(R Z7082 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3617,Z7653,Z3617,Z3617⟩⟩,⟨⟨Z986,(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),Z986,Z986⟩,⟨Z2122,Z6498,Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R Z7198 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3832,(R Z7794 u118 118),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4752,(R Z7832 u118 118),(R u65 Z24 65)⟩,⟨Z1051,(R (R Z5589 u38 38) u102 102),Z1051,Z1051⟩,⟨(R u108 Z2165 108),Z6558,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3018,(R Z7231 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5074 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1280,(R Z5960 u68 68),Z1280,Z1280⟩,⟨Z2355,(R (R Z6748 u68 68) u82 82),Z2355,Z2355⟩,⟨Z3216,(R Z7399 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),Z5240,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1534,Z6155,Z1534,Z1534⟩,⟨(R u49 Z2545 49),(R Z6842 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3454,(R Z7535 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2006,(R Z6354 u88 88),Z2006,Z2006⟩,⟨(R u63 Z2814 63),Z7122,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3684,Z7714,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4785 u26 26) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1078,(R (R Z5679 u38 38) u102 102),Z1078,Z1078⟩,⟨Z2187,Z6591,Z2187,Z2187⟩,⟨(R Z3092 u44 44),(R Z7253 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5118 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R Z5990 u68 68),Z1371,Z1371⟩,⟨Z2387,(R Z6769 u68 68),Z2387,Z2387⟩,⟨(R u127 Z3250 127),Z7453,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z697 u6 6),Z5294,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1624 32),(R Z6186 u82 82),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u49 Z2610 49),(R Z6865 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,(R (R Z7562 u88 88) u118 118),Z3519,Z3519⟩⟩,⟨⟨Z950,(R (R Z5478 u38 38) u102 102),Z950,Z950⟩,⟨Z2039,(R Z6399 u88 88),Z2039,Z2039⟩,⟨Z2874,Z7154,Z2874,Z2874⟩,⟨Z3742,Z7737,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4814 u26 26) u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1154 u31 31),(R (R Z5805 u38 38) u102 102),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2274 108),Z6658,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3114 108),(R Z7287 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5192,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u76 Z1428 76),(R Z6019 u68 68),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6794 u68 68) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7497 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z5331 u26 26) u38 38) u90 90) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,(R (R Z6227 u82 82) u118 118),Z1809,Z1809⟩,⟨Z2678,(R Z7042 u82 82),Z2678,Z2678⟩,⟨Z3582,Z7631,Z3582,Z3582⟩⟩,⟨⟨Z974,(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),Z974,Z974⟩,⟨Z2083,Z6455,Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R Z7177 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3774,Z7767,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R u70 Z296 70) u102 102),(R (R Z4871 u38 38) u102 102),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u32 Z1193 32),Z5834,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2330,(R Z6704 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3165 127),Z7334,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5214,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,Z6124,Z1492,Z1492⟩,⟨(R u49 Z2511 49),(R Z6822 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R Z7514 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5388 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1837 36),Z6292,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2707 49),(R Z7087 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,Z7659,Z3632,Z3632⟩⟩,⟨⟨Z990,(R (R Z5560 u26 26) u90 90),Z990,Z990⟩,⟨(R Z2133 u97 97),Z6524,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2986,(R (R Z7202 u82 82) u88 88),Z2986,Z2986⟩,⟨Z3849,Z7802,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4760,Z7841,Z35⟩,⟨Z1058,(R (R Z5622 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2169,(R Z6563 u118 118),Z2169,Z2169⟩,⟨(R u127 Z3045 127),(R Z7238 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z372,(R (R Z5093 u38 38) u102 102),Z372,Z372⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5966 u68 68),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2364,(R (R Z6753 u68 68) u82 82),Z2364,Z2364⟩,⟨(R Z3225 u118 118),(R Z7404 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z5254,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6160,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),(R Z6847 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,(R Z7539 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R Z887 u17 17),(R (R Z5427 u26 26) u90 90),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z2016,(R Z6364 u88 88),Z2016,Z2016⟩,⟨(R u127 Z2837 127),Z7128,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3701,Z7719,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4792,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1085,(R (R Z5793 u38 38) u102 102),Z1085,Z1085⟩,⟨(R Z2214 u44 44),Z6598,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),(R Z7258 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5160 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R Z5995 u68 68),Z1382,Z1382⟩,⟨(R Z2396 u102 102),(R Z6775 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3254 127),Z7465,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u70 Z705 70),Z5307,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z6196 u82 82),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2624 113),(R Z6870 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3538,(R (R Z7566 u88 88) u118 118),Z3538,Z3538⟩⟩,⟨⟨Z960,Z5497,Z960,Z960⟩,⟨(R u36 Z2049 36),Z6411,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2884,Z7159,Z2884,Z2884⟩,⟨Z3749,Z7745,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4820 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,(R (R Z5810 u38 38) u102 102),Z1171,Z1171⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6664,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3119,(R Z7291 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z496 76),Z5196,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1447,(R Z6027 u68 68),Z1447,Z1447⟩,⟨(R Z2476 u44 44),(R (R Z6798 u68 68) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7501 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5335 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6244,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2686,(R Z7047 u82 82),Z2686,Z2686⟩,⟨Z3595,(R Z7641 u118 118),Z3595,Z3595⟩⟩,⟨⟨Z978,(R (R Z5528 u26 26) u90 90),Z978,Z978⟩,⟨(R Z2105 u33 33),Z6462,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2940 113),(R Z7185 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3816,Z7776,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z300,(R (R Z4875 u38 38) u102 102),Z300,Z300⟩,⟨(R u32 Z1199 32),Z5846,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2340,(R Z6710 u118 118),Z2340,Z2340⟩,⟨Z3182,Z7354,Z3182,Z3182⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5219,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1496,Z6132,Z1496,Z1496⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6828 u68 68),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3327,(R Z7519 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z757 79),Z5395,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6306,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2743 113),(R Z7092 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,Z7677,Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z5566 u26 26) u90 90),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2141,Z6535,Z2141,Z2141⟩,⟨(R Z2991 u26 26),(R (R Z7206 u82 82) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3861,Z7814,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R Z7821 u118 118),(R u1 Z8 1)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R Z5573 u26 26) u90 90),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2146,Z6544,Z2146,Z2146⟩,⟨Z3008,(R (R Z7212 u82 82) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z331 79),Z5058,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1248,Z5869,Z1248,Z1248⟩,⟨Z2345,(R Z6740 u68 68),Z2345,Z2345⟩,⟨Z3196,(R Z7368 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z5227 u26 26) u90 90),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u32 Z1503 32),Z6139,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2531 113),(R Z6833 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z7525 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5413,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6326,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2774 u38 38),Z7112,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3656,Z7694,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4770 u26 26) u90 90),(R Z7852 u118 118),(R u1 Z44 1)⟩,⟨(R Z1070 u81 81),Z5639,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u108 Z2175 108),Z6575,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3057 127),(R Z7244 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z5107 u26 26) u90 90),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1345,(R (R Z5976 u68 68) u88 88),Z1345,Z1345⟩,⟨Z2375,(R (R Z6760 u68 68) u82 82),Z2375,Z2375⟩,⟨(R u63 Z3233 63),Z7422,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,(R (R Z5281 u38 38) u102 102),Z671,Z671⟩,⟨(R (R Z1552 u90 90) u96 96),Z6168,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2575 113),(R (R Z6854 u68 68) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R (R Z7550 u88 88) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z935,Z5439,Z935,Z935⟩,⟨Z2028,(R Z6378 u88 88),Z2028,Z2028⟩,⟨(R u127 Z2849 127),Z7136,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3718,(R Z7728 u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4799 u26 26) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u70 Z1110 70),(R (R Z5798 u38 38) u102 102),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u108 Z2224 108),Z6620,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3106,(R Z7271 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z455,Z5171,Z455,Z455⟩,⟨Z1392,(R Z6006 u68 68),Z1392,Z1392⟩,⟨Z2401,(R Z6782 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3259 127),(R Z7484 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z5318 u38 38) u102 102),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z6211 u82 82),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2636 113),(R (R Z6879 u68 68) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3557,Z7596,Z3557,Z3557⟩⟩,⟨⟨(R Z966 u81 81),(R (R Z5509 u26 26) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2076,Z6438,Z2076,Z2076⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7168 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3761,Z7753,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4832,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R Z1180 u88 88),(R (R Z5816 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2300,Z6691,Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R Z7313 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5203,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,Z6108,Z1479,Z1479⟩,⟨(R u108 Z2492 108),(R (R Z6805 u68 68) u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3292 127),(R Z7506 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5351,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1822 36),Z6270,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2696 u100 100),Z7067,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3614,Z7649,Z3614,Z3614⟩⟩,⟨⟨Z983,(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),Z983,Z983⟩,⟨Z2115,Z6490,Z2115,Z2115⟩,⟨(R u113 Z2953 113),(R Z7192 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3829,Z7784,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,Z7829,(R u65 Z19 65)⟩,⟨(R Z1045 u17 17),(R (R Z5581 u26 26) u90 90),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2156,Z6554,Z2156,Z2156⟩,⟨(R Z3015 u90 90),(R Z7227 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z341 79),Z5069,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,Z5943,Z1273,Z1273⟩,⟨Z2351,(R Z6745 u68 68),Z2351,Z2351⟩,⟨Z3210,(R Z7386 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5232 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1515 32),Z6147,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2542 49),(R Z6839 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R Z7530 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z786 79),Z5417,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,(R Z6342 u118 118),Z1977,Z1977⟩,⟨(R Z2778 u38 38),Z7119,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3668,(R Z7703 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u81 81),(R (R Z5673 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2179,Z6587,Z2179,Z2179⟩,⟨Z3068,(R Z7248 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5111 u26 26) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1366 u31 31),(R Z5984 u68 68),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2381,(R (R Z6765 u68 68) u88 88),Z2381,Z2381⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7446,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R Z693 u6 6),Z5285,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u32 Z1617 32),(R (R Z6178 u82 82) u88 88),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2598 49),(R (R Z6861 u68 68) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3510,(R (R Z7555 u88 88) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R Z941 u17 17),Z5453,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u36 Z2036 36),(R (R Z6394 u88 88) u118 118),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2859,Z7149,Z2859,Z2859⟩,⟨Z3733,Z7733,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4810,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1141,(R (R Z5802 u38 38) u102 102),Z1141,Z1141⟩,⟨(R u108 Z2269 108),Z6640,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3111 108),(R Z7277 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z5183,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u32 Z1401 32),(R Z6015 u68 68),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6791 u68 68) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R Z7491 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u70 Z715 70),Z5326,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u36 Z1770 36),(R Z6223 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2665,(R (R Z6883 u68 68) u118 118),Z2665,Z2665⟩,⟨Z3575,Z7617,Z3575,Z3575⟩⟩,⟨⟨Z971,(R (R Z5517 u26 26) u90 90),Z971,Z971⟩,⟨(R Z2080 u102 102),Z6446,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2912,(R Z7172 u118 118),Z2912,Z2912⟩,⟨Z3765,Z7763,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),(R (R Z4868 u38 38) u102 102),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u32 Z1190 32),Z5824,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2327,Z6698,Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R Z7319 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5207,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1483,Z6118,Z1483,Z1483⟩,⟨Z2504,(R Z6819 u68 68),Z2504,Z2504⟩,⟨(R u127 Z3298 127),(R Z7511 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5384 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1830 36),Z6283,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2700,(R Z7083 u88 88),Z2700,Z2700⟩,⟨Z3618,Z7656,Z3618,Z3618⟩⟩,⟨⟨Z987,(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),Z987,Z987⟩,⟨Z2125,Z6510,Z2125,Z2125⟩,⟨Z2961,(R Z7199 u82 82),Z2961,Z2961⟩,⟨Z3842,Z7795,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4754 u26 26) u90 90),Z7837,(R u65 Z25 65)⟩,⟨Z1052,(R (R Z5617 u38 38) u102 102),Z1052,Z1052⟩,⟨(R u108 Z2166 108),Z6559,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3024 63),(R Z7235 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z349,(R (R Z5079 u38 38) u102 102),Z349,Z349⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5962 u68 68) u82 82),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2358,(R (R Z6749 u68 68) u82 82),Z2358,Z2358⟩,⟨Z3219,(R Z7400 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z647 79),Z5241,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1535,Z6156,Z1535,Z1535⟩,⟨(R u49 Z2546 49),(R Z6844 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R Z7536 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5423 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2007,(R Z6358 u88 88),Z2007,Z2007⟩,⟨(R u63 Z2815 63),Z7124,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3686,Z7715,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4787,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1080,(R (R Z5789 u38 38) u102 102),Z1080,Z1080⟩,⟨Z2189,Z6592,Z2189,Z2189⟩,⟨(R Z3094 u44 44),(R Z7254 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z5120,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,(R Z5991 u68 68),Z1375,Z1375⟩,⟨Z2390,(R Z6770 u68 68),Z2390,Z2390⟩,⟨(R u127 Z3251 127),Z7458,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u70 Z702 70),Z5295,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z6190 u82 82),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2621 113),(R Z6866 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3521,(R Z7563 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z951,(R (R Z5479 u38 38) u102 102),Z951,Z951⟩,⟨Z2040,Z6402,Z2040,Z2040⟩,⟨Z2875,Z7155,Z2875,Z2875⟩,⟨Z3745,Z7738,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1155 u31 31),(R (R Z5806 u38 38) u102 102),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6659,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3115,(R (R Z7288 u82 82) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z486 76),Z5193,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1430 76),(R (R Z6022 u68 68) u118 118),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6795 u68 68) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7498 u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5332 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1810,(R Z6230 u82 82),Z1810,Z1810⟩,⟨Z2680,(R Z7043 u82 82),Z2680,Z2680⟩,⟨Z3585,(R Z7632 u118 118),Z3585,Z3585⟩⟩,⟨⟨Z975,(R (R Z5524 u26 26) u90 90),Z975,Z975⟩,⟨Z2084,Z6456,Z2084,Z2084⟩,⟨(R u49 Z2927 49),(R Z7178 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3810,(R Z7768 u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R u70 Z297 70) u102 102),(R (R Z4872 u38 38) u102 102),(R (R u70 Z297 70) u102 102),(R (R u70 Z297 70) u102 102)⟩,⟨Z1194,Z5839,Z1194,Z1194⟩,⟨Z2331,Z6706,Z2331,Z2331⟩,⟨(R u127 Z3166 127),Z7336,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5215,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1493,Z6126,Z1493,Z1493⟩,⟨(R u49 Z2514 49),(R Z6825 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R Z7515 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5389 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z6294 u88 88),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u49 Z2719 49),(R Z7088 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,Z7667,Z3633,Z3633⟩⟩,⟨⟨Z992,(R (R Z5562 u26 26) u90 90),Z992,Z992⟩,⟨(R Z2134 u97 97),(R Z6526 u118 118),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z2988 u26 26),(R (R Z7203 u82 82) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3854,Z7804,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4762,(R Z7842 u118 118),(R u1 Z37 1)⟩,⟨Z1059,(R (R Z5623 u38 38) u102 102),Z1059,Z1059⟩,⟨Z2170,Z6566,Z2170,Z2170⟩,⟨(R u127 Z3049 127),(R Z7239 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z377 u6 6),Z5100,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R Z1287 u81 81),(R Z5967 u68 68),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2367,(R (R Z6754 u68 68) u82 82),Z2367,Z2367⟩,⟨Z3226,(R Z7405 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5277 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6162 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2550 49),(R Z6848 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,(R Z7540 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R (R Z5428 u26 26) u90 90),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2019,(R Z6366 u88 88),Z2019,Z2019⟩,⟨(R u127 Z2840 127),Z7130,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,Z7720,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4795,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1087,(R (R Z5794 u38 38) u102 102),Z1087,Z1087⟩,⟨(R u108 Z2217 108),Z6600,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3099,(R Z7262 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5161 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,(R Z5996 u68 68),Z1387,Z1387⟩,⟨Z2397,(R Z6776 u68 68),Z2397,Z2397⟩,⟨(R u127 Z3255 127),Z7468,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u70 Z706 70),Z5308,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1712,(R Z6198 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2632 113),(R Z6871 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,Z7577,Z3542,Z3542⟩⟩,⟨⟨Z961,Z5503,Z961,Z961⟩,⟨Z2050,Z6415,Z2050,Z2050⟩,⟨Z2891,Z7160,Z2891,Z2891⟩,⟨Z3756,Z7748,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4822 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1174,(R (R Z5811 u38 38) u102 102),Z1174,Z1174⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6666 u118 118),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3124,(R (R Z7292 u82 82) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z5199 u38 38) u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1452,(R Z6028 u68 68),Z1452,Z1452⟩,⟨(R Z2477 u44 44),(R (R Z6799 u68 68) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3272 63),(R Z7502 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5336 u26 26) u90 90),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6246,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2688,(R Z7049 u82 82),Z2688,Z2688⟩,⟨Z3596,Z7643,Z3596,Z3596⟩⟩,⟨⟨Z979,(R (R Z5529 u26 26) u90 90),Z979,Z979⟩,⟨(R Z2107 u33 33),Z6478,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2943 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3817,Z7779,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4876,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 Z1200 32),Z5853,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2341,(R (R Z6734 u68 68) u88 88),Z2341,Z2341⟩,⟨Z3188,Z7355,Z3188,Z3188⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5220,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1497,Z6134,Z1497,Z1497⟩,⟨(R u113 Z2525 113),(R Z6829 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R (R Z7520 u88 88) u118 118),Z3328,Z3328⟩⟩,⟨⟨Z758,Z5399,Z758,Z758⟩,⟨(R (R Z1896 u33 33) u38 38),Z6310,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,Z7684,Z3641,Z3641⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z5567 u26 26) u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2142,Z6536,Z2142,Z2142⟩,⟨Z2992,(R (R Z7207 u82 82) u88 88),Z2992,Z2992⟩,⟨Z3863,(R Z7815 u118 118),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34863 ok34863)
