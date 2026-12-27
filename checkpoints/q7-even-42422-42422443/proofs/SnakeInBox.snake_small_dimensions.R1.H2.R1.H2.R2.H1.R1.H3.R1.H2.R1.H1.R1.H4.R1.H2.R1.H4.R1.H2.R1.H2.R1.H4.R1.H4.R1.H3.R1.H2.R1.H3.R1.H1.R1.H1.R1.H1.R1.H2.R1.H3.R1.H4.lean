import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s31757 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539297) (lf 8117477227315245695044) (lf 155653)) (node (lf 319523) (lf 8043708236831480463376) (lf 319523) (lf 319523)) (node (lf 120410282221707) (lf 9396019212) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584194667) (lf 882786895388770324) (lf 7584194667) (lf 7584194667))) (node (node (lf 9597722763) (lf 95668450738200) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 1008919572671741976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045651) (lf 1062972120894373958) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443547829) (lf 9003001981259928535060) (lf 16443547829) (lf 16443547829))) (node (node (lf 82814444134824463330082835) (lf 1116988376039227438) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 7527172397661583638574) (lf 1499191) (lf 1499191)) (node (lf 136354476007638) (lf 801715504489578504) (lf 136354476007638) (lf 136354476007638)) (node (lf 1007735) (lf 16375513124) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115943860034904130) (lf 918836584202731578) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876647) (lf 747674510937079820) (lf 876647) (lf 876647)) (node (lf 3457327) (lf 11945869362) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3539313) (lf 9002983993249698086980) (lf 1597587)) (node (lf 1035927981531652258) (lf 963856087935844376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625468941) (lf 122608834625572) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 93468420816916) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167620109) (lf 117658683621400) (lf 5167620109) (lf 5167620109)) (node (lf 16107552912) (lf 7527055294175667142684) (lf 16107552912) (lf 16107552912)) (node (lf 102762974726248130400632852) (lf 630578717038575624) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 972870983906312228) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 1116999922052169780) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 837768492375031860) (lf 1515577) (lf 1515577)) (node (lf 138003407855771) (lf 7748515291257270468616) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162371) (lf 801731997163995174) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 1080987068958376032) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 9150548940839411433544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1597603) (lf 101164465455116) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 990893079265771576) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 8117513259410799607882) (lf 13221666949)) (node (lf 1333122668064702472) (lf 1080962874132037656) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 8707854107422429315212) (lf 1099000915765919782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657395039200723052) (lf 828743702276407316) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140973579) (lf 900827138327379996) (lf 1140973579) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 837755298235498524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 81372987424776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 101162049536036) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838675991) (lf 107214866645050) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 8043708256622689763380) (lf 1531963) (lf 1531963)) (node (lf 53332555702301) (lf 9002956938666584981512) (lf 53332555702301) (lf 53332555702301)) (node (lf 3522833) (lf 118758396592166) (lf 3522833) (lf 3522833))) (node (node (lf 221207) (lf 6715317483540607893520) (lf 221207) (lf 221207)) (node (lf 1646665) (lf 8265105228598277226574) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 8117450174931155845132) (lf 7047274567) (lf 7047274567)) (node (lf 3293515) (lf 909834881834975292) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1677795333) (lf 819744752043212816) (lf 15838576744) (lf 1677795333)) (node (lf 2885984269) (lf 918844280247222296) (lf 2885984269) (lf 2885984269)) (node (lf 63227623530515) (lf 122608834625596) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577880275) (lf 7969903248337021779988) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 819750800632234030) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 963856087936303132) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769429) (lf 1062924286098178056) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250203) (lf 945863679390810148) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107210772) (lf 1008916278633300040) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 9150666023434607001652) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 76969840771084) (lf 1843423) (lf 1843423)) (node (lf 3359007) (lf 93465468174378) (lf 3359007) (lf 3359007))) (node (node (lf 1826959) (lf 8043591143241168617488) (lf 1826959) (lf 1826959)) (node (lf 118760746303684) (lf 1004384089891045384) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584161865) (lf 7969939272735994298380) (lf 7584161865) (lf 7584161865)) (node (lf 3424599) (lf 990907372917112892) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 120959433146436) (lf 1138821)) (node (lf 1400995) (lf 1116971880478834704) (lf 1400995) (lf 1400995)) (node (lf 8634058123378647646346) (lf 122605478903828) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175177963) (lf 945837291111481364) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476787339) (lf 100066497314840) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 123151745450008) (lf 11745452175) (lf 11745452175)) (node (lf 64327135158293) (lf 14966997074) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 91263491948580) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 837768497676632116) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 963865983540953134) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 828737102253850632) (lf 1794139) (lf 1794139)) (node (lf 909375) (lf 118754235842596) (lf 909375) (lf 909375))) (node (node (lf 33537051025421) (lf 123158389325908) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681115943859833552900) (lf 8855446063959214129210) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 765688906493804556) (lf 1925349) (lf 1925349)) (node (lf 3277107) (lf 1062947375842558002) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 1098986069003403332) (lf 1409359877)) (node (lf 3825524773) (lf 810743593928343576) (lf 3825524773) (lf 3825524773)) (node (lf 130305886871749) (lf 122610042732580) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194319) (lf 801722101559345172) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479093899) (lf 123158389325848) (lf 112710479093899) (lf 112710479093899)) (node (lf 63225878470707) (lf 7379508363183486566428) (lf 63225878470707) (lf 63225878470707)) (node (lf 103366625961301253300994070) (lf 630578718649188360) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528306077785) (lf 1098971775351734308) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 83418980840616371454885892) (lf 918841538581725238) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825655833) (lf 900818887158333492) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029675162) (lf 9002893888271801679880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 9002839861568947552294) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682637) (lf 702640708586242064) (lf 121506840682637) (lf 121506840682637)) (node (lf 113812943986823) (lf 963882476215369804) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852597349) (lf 828739304229896204) (lf 7852597349) (lf 7852597349)) (node (lf 3260741) (lf 7748515317645549535288) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 118761349382226) (lf 10134560903)) (node (lf 3959775243) (lf 927841584031383576) (lf 3959775243) (lf 3959775243)) (node (lf 131405532717255) (lf 1004403883919212594) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175186156) (lf 945837291111677972) (lf 16175186156) (lf 16175186156))) (node (node (lf 3154239499) (lf 85767544397852) (lf 3154239499) (lf 3154239499)) (node (lf 31339638579221) (lf 9150485866255372320796) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 666607518621007880) (lf 1777753) (lf 1777753)) (node (lf 1121531563521802424) (lf 108856349261860) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12282159239) (lf 1008908582051905594) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 981883680853753908) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977949) (lf 1062924286098735112) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326229) (lf 9002956955159259398182) (lf 3326229) (lf 3326229))) (node (node (lf 778263) (lf 702640712344371216) (lf 778263) (lf 778263)) (node (lf 57730333745223) (lf 1008923970718318676) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 891789699013197836) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 990899676335603772) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4899151881) (lf 900827137522073616) (lf 8707836095766389784658) (lf 4899151881)) (node (lf 7315218445) (lf 1008916274136809496) (lf 7315218445) (lf 7315218445)) (node (lf 102158438020455122562727954) (lf 134155384815676) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 9932963860) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784712) (lf 900827139535339566) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524299797) (lf 1116978477548601372) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426865689) (lf 747672308961034248) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846332125) (lf 1062957271447273508) (lf 16846332125) (lf 16846332125))) (node (node (lf 1269787) (lf 1117002671837872200) (lf 1269787) (lf 1269787)) (node (lf 1515681) (lf 900819986669961270) (lf 1515681) (lf 1515681)) (node (lf 1843297) (lf 9395535884) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 8707773023381373927466) (lf 3522847) (lf 3522847))) (node (node (lf 2214830097) (lf 819734302656217104) (lf 2214830097) (lf 2214830097)) (node (lf 118760746303624) (lf 1004400582565707784) (lf 118760746303624) (lf 118760746303624)) (node (lf 7315742763) (lf 8117540246923703418892) (lf 7315742763) (lf 7315742763)) (node (lf 3359067) (lf 118754235842620) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 7969939303522319876164) (lf 1138823)) (node (lf 827429) (lf 9150666003643397701648) (lf 827429) (lf 827429)) (node (lf 59928551710789) (lf 1004411578487455764) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823949) (lf 1062930883167944724) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624500363) (lf 107214866432024) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 1080981565829988376) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610181) (lf 1826920) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 91266444738596) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 918841538447507508) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 1116988373153251374) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 9127297032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056415) (lf 1098999263142838308) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 136352529055828) (lf 51131384569869) (lf 51131384569869)) (node (lf 125907840311429) (lf 8265060189303468556360) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 7969759128750899150860) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 118759201898546) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 972886378143219782) (lf 2483200005)) (node (lf 7046897703) (lf 837768490630152216) (lf 7046897703) (lf 7046897703)) (node (lf 130305886871693) (lf 1004410480183771174) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 7969795161945964691476) (lf 16040911055) (lf 16040911055))) (node (node (lf 112710479093893) (lf 783715955829489692) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816619602099) (lf 7896017197248293535772) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415315) (lf 76974940848136) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943320) (lf 11945787428) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 810733704834072708) (lf 981891933365026870) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639541) (lf 9150485879449511854132) (lf 8120639541) (lf 8120639541)) (node (lf 53332555817045) (lf 8707773004689676255240) (lf 53332555817045) (lf 53332555817045)) (node (lf 3482023) (lf 972868784883204134) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084564) (lf 918813493921251344) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118211393151111) (lf 1117004865827668044) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852564549) (lf 945832893065166860) (lf 7852564549) (lf 7852564549)) (node (lf 3211591) (lf 120958627840056) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 134154512400466) (lf 13355835527)) (node (lf 129204361715851) (lf 1080963973643681816) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998050958) (lf 14966734898) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896979) (lf 107762072190996) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745239183) (lf 981891931620196380) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299827) (lf 8043699236229295472668) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106603545) (lf 801715503818375176) (lf 48934106603545) (lf 48934106603545)) (node (lf 8255332411) (lf 118753161871396) (lf 8255332411) (lf 8255332411))) (node (node (lf 13745439023113) (lf 1116994973108994106) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816283967642) (lf 8265105214304626065460) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709890863261) (lf 6789068428839538032652) (lf 123709890863261) (lf 123709890863261)) (node (lf 3473689) (lf 828755793951522858) (lf 3473689) (lf 3473689))) (node (node (lf 1319063) (lf 6641611572038928285712) (lf 1319063) (lf 1319063)) (node (lf 48933166948361) (lf 1080983764853276756) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720617126) (lf 8117477196528920117260) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162451) (lf 990902974870536252) (lf 3162451) (lf 3162451)))) (node (node (node (lf 900799099506311300) (lf 107212048072720) (lf 9003002015344788996178) (lf 900799099506311300)) (node (lf 7315365901) (lf 112155823800344) (lf 7315365901) (lf 7315365901)) (node (lf 1089988771729391762) (lf 1004418178778546244) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724918087124272316500) (lf 8117513229723985657876) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731940489) (lf 95668451049518) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 9150593952646429409308) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526426767385) (lf 747672311913824264) (lf 66526426767385) (lf 66526426767385)) (node (lf 16779215084) (lf 13556596772) (lf 16779215084) (lf 16779215084))) (node (node (lf 6107389979) (lf 981896882039767116) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 963870381587464246) (lf 614467) (lf 614467)) (node (lf 12987084341976450695200) (lf 1062926485121433612) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522857) (lf 129753781469226) (lf 3522857) (lf 3522857))) (node (node (lf 6509830161) (lf 837748701165731856) (lf 6509830161) (lf 6509830161)) (node (lf 58829174317131) (lf 9127583752) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726091) (lf 990868890815528972) (lf 15906726091) (lf 15906726091)) (node (lf 3244381) (lf 1062970465587003452) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204363) (lf 3441009) (lf 9002956971651933814852) (lf 1204363)) (node (lf 6912663591) (lf 900805692213133336) (lf 6912663591) (lf 6912663591)) (node (lf 59928551710733) (lf 122607492284452) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 7748380189865518874644) (lf 1957999) (lf 1957999))) (node (node (lf 1140957189) (lf 112163272884248) (lf 1140957189) (lf 1140957189)) (node (lf 1433745) (lf 1080987063388209176) (lf 1433745) (lf 1433745)) (node (lf 51132995510293) (lf 1004421478253002834) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 882798990016725028) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496403) (lf 981883685752750132) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107986675685277862) (lf 7896026217641687826484) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003542139083) (lf 1098953083654209544) (lf 138003542139083) (lf 138003542139083)) (node (lf 137455464202462) (lf 765703200144965670) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 85837127663781805736280076) (lf 1117010368419266646) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026930679425286276) (lf 1008916274136907848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 6789203536828359393292) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 1098976173398753330) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 120959835799626) (lf 10000343173)) (node (lf 7046733833) (lf 98961684070424) (lf 7046733833) (lf 7046733833)) (node (lf 130306960629901) (lf 1004418176765280294) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974385) (lf 7231952420594004721684) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379338) (lf 819744752848519196) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 6863008549520194945170) (lf 9150395794262824747036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415255) (lf 666607514057605128) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445145505848) (lf 101159096746020) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 810733704834072708) (lf 918836589504331834) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 8265060178308352278580) (lf 136901614297269) (lf 136901614297269)) (node (lf 51133398294557) (lf 129751499767816) (lf 51133398294557) (lf 51133398294557)) (node (lf 3408145) (lf 107763280150566) (lf 3408145) (lf 3408145))) (node (node (lf 270363) (lf 1008885487810838544) (lf 270363) (lf 270363)) (node (lf 7896134315035445444742) (lf 9150593979034708475980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676933) (lf 1098955282677465100) (lf 15906676933) (lf 15906676933)) (node (lf 3457353) (lf 9002956965054864048184) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7305658333200028598407) (lf 810727101253836816) (lf 134154915053656) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 963872580610506776) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033618231379) (lf 1004411580903374904) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 882786897804951572) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 1080971123422527516) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286629) (lf 927827290783072284) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426882121) (lf 891787497707962376) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056411) (lf 134148203708452) (lf 2056411) (lf 2056411))) (node (node (lf 48932092846101) (lf 927851487487967304) (lf 48932092846101) (lf 48932092846101)) (node (lf 1126002723126591642) (lf 8855419039062914973748) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794719) (lf 747674506507878412) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 9002839863767970807850) (lf 3440925) (lf 3440925))) (node (node (lf 1269903) (lf 7527082309176361648144) (lf 1269903) (lf 1269903)) (node (lf 119310502125765) (lf 8855446079352376918102) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274569) (lf 120955675049996) (lf 7047274569) (lf 7047274569)) (node (lf 3342675) (lf 852028) (lf 3342675) (lf 3342675)))) (node (node (node (lf 109960827576452) (lf 1080971122617221136) (lf 1098997064119681112) (lf 109960827576452)) (node (lf 1351139265865875468) (lf 1080976068271767576) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 48933972369477) (lf 14966898758) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712114419) (lf 8117540251321749930004) (lf 16712114419) (lf 16712114419))) (node (node (lf 1204243) (lf 1008901984982138926) (lf 1204243) (lf 1204243)) (node (lf 134152768102578) (lf 8264952088618760306734) (lf 134152768102578) (lf 134152768102578)) (node (lf 136903762043081) (lf 765686707470549000) (lf 136903762043081) (lf 136903762043081)) (node (lf 1056891) (lf 14496235556) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 113262784577614) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 8855446061760190873654) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764448) (lf 747674507984289804) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506477) (lf 8707854088174666743850) (lf 3506477) (lf 3506477))) (node (node (lf 1319057) (lf 7896125277042280857616) (lf 1319057) (lf 1319057)) (node (lf 120410416455883) (lf 1004400582834143244) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 747678904554389524) (lf 16846250187) (lf 16846250187)) (node (lf 3440993) (lf 7969885260326791331908) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155659) (lf 3162467) (lf 8707773037675025088580) (lf 155659)) (node (lf 352291) (lf 8265069165716397735952) (lf 352291) (lf 352291)) (node (lf 8634058124478226456770) (lf 14966423564) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584194661) (lf 891794094777729044) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403029131) (lf 107214061027352) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 1117005965339246616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995624981) (lf 1099000917913403462) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004498612) (lf 1098959680724336660) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10134659219) (lf 1116999921649516590) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 900815588623450158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354006221000) (lf 97865662087176) (lf 136354006221000) (lf 136354006221000)) (node (lf 1007727) (lf 972892974139195428) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 1117005970372755534) (lf 14698373275) (lf 14698373275)) (node (lf 97926090784102505085681668) (lf 1008908577555513402) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 8707610877302113878028) (lf 942183) (lf 942183)) (node (lf 3506479) (lf 972875381952970802) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 990899677141106756) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1008892084880637976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601153036) (lf 778276) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449731119) (lf 765693307493105684) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000833945388945089052676) (lf 117660831105048) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 783712102706954268) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 6124949611188743929864) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577650871) (lf 990885382684229668) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980732527781374738436) (lf 837769597188259894) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655861) (lf 9150422829054728552500) (lf 3825655861) (lf 3825655861)) (node (lf 138003407790235) (lf 7969876220142187741192) (lf 138003407790235) (lf 138003407790235)) (node (lf 3187075) (lf 828753594928267302) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230797) (lf 1117015863829921888) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821732469624815622) (lf 9150593976835685220424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 7748461250260765179916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 101162049568824) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 8117540281008563880010) (lf 4764803079)) (node (lf 1400875) (lf 1116991671687872536) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 1004410480452206634) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657395039200723048) (lf 9002839851673342902292) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973575) (lf 918823944650850332) (lf 1140973575) (lf 1140973575)) (node (lf 1482805) (lf 7527172387765978988572) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 7748299118475156291592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641107641) (lf 1062950674377408548) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5838921751) (lf 963872585778118714) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 8265069185507607035956) (lf 33539064487979) (lf 33539064487979)) (node (lf 51132995575837) (lf 8117540244724680163336) (lf 51132995575837) (lf 51132995575837)) (node (lf 3522835) (lf 11140923430) (lf 3522835) (lf 3522835))) (node (node (lf 221199) (lf 7379400270195359711248) (lf 221199) (lf 221199)) (node (lf 48933166964805) (lf 8855419053356566134862) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 882782499758440460) (lf 7047274535) (lf 7047274535)) (node (lf 3342667) (lf 13153894460) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1677860873) (lf 878301992559493136) (lf 16375513192) (lf 1677860873)) (node (lf 7315218469) (lf 927851479636181016) (lf 7315218469) (lf 7315218469)) (node (lf 63228026216531) (lf 778300) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 115458653700116) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035172900632860393480) (lf 878301994572759086) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 981870486714220572) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287332377) (lf 1098953083654012936) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846250171) (lf 972885277557686308) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252196339615170568) (lf 1008916280780783688) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516155) (lf 837769591886659638) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 882782497342259212) (lf 1827035) (lf 1827035)) (node (lf 3408159) (lf 1062942977796046890) (lf 3408159) (lf 3408159))) (node (node (lf 999887088542466190) (lf 8264952072126085890064) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 972888033719779464) (lf 122604673597448) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121032777) (lf 8117513225325939146764) (lf 8121032777) (lf 8121032777)) (node (lf 3490135) (lf 115455700910140) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 13154189380) (lf 1204357)) (node (lf 1466531) (lf 8265105194513416765456) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 1004393986301149204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057873101) (lf 972858889278357524) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 107214597963800) (lf 13624270987) (lf 13624270987)) (node (lf 16040452267) (lf 131948912214040) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076869) (lf 14967046232) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 891803990382395428) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 900818886352986164) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 981880382318870574) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 101164197019656) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 1062968266563715108) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 131948912214051) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840344261) (lf 9150593969139103825978) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 7231889365801174908940) (lf 1990885) (lf 1990885)) (node (lf 3309875) (lf 1098976173398392882) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483101701) (lf 3342709) (lf 118760544075846) (lf 2483101701)) (node (lf 2617548809) (lf 918829986595848216) (lf 2617548809) (lf 2617548809)) (node (lf 112713566560397) (lf 134155384815652) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 7231925398996240449556) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 131954482479128) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878437907) (lf 7527082315773431414812) (lf 63225878437907) (lf 63225878437907)) (node (lf 103367511432038939215151126) (lf 7231754255613330292744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077753) (lf 828760191729549348) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83418980840616371656237060) (lf 927848737836482614) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120639543) (lf 7896107282434980642868) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029609626) (lf 108860778528776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 882796790993616934) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 810727101253746704) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023060679) (lf 981896874993287244) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 9002839847275296391180) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 9002893914660080746552) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 120960372670546) (lf 11208302727)) (node (lf 7181131819) (lf 100061195714584) (lf 7181131819) (lf 7181131819)) (node (lf 131405532684431) (lf 122607492366386) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 972858889278554132) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 85767544659996) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864371) (lf 7600977378459460927516) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348821) (lf 9002677715489687502856) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708208312) (lf 111055640952868) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14429642887) (lf 1008913531397734458) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 1008905279020630068) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853197) (lf 1098953083654569992) (lf 14832853197) (lf 14832853197)) (node (lf 3375385) (lf 1062940778773151782) (lf 3375385) (lf 3375385))) (node (node (lf 778255) (lf 8264843985735028801552) (lf 778255) (lf 778255)) (node (lf 48933166964745) (lf 1080981565829988436) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 111060070252556) (lf 16577781959) (lf 16577781959)) (node (lf 3408207) (lf 107759119401020) (lf 3408207) (lf 3408207)))) (node (node (node (lf 110510650499207) (lf 918823943845543952) (lf 9002984000946279481426) (lf 110510650499207)) (node (lf 4093943821) (lf 1080973869248479256) (lf 4093943821) (lf 4093943821)) (node (lf 133605092909203) (lf 1004411581708681284) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 129752305074196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971768328) (lf 918829992434565166) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64324987297813) (lf 8265105201110486532124) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769417) (lf 7231871349203642138632) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846266589) (lf 1098986069003108388) (lf 16846266589) (lf 16846266589))) (node (node (lf 3959660571) (lf 927853686511222860) (lf 3959660571) (lf 3959660571)) (node (lf 1507488) (lf 918834385179476022) (lf 1507488) (lf 1507488)) (node (lf 12987084341976450695256) (lf 945832893064970252) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3375401) (lf 118758665027626) (lf 3375401) (lf 3375401))) (node (node (lf 6509830173) (lf 8264961079325340647440) (lf 6509830173) (lf 6509830173)) (node (lf 118760746287240) (lf 122604673794056) (lf 118760746287240) (lf 118760746287240)) (node (lf 7181262891) (lf 972854492306014220) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 1062968266563715132) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 8117513256112264724548) (lf 1204359)) (node (lf 1368103) (lf 783712100156669976) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 14966489108) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 1098959680723779604) (lf 16175177933) (lf 16175177933))) (node (node (lf 7453250302387237781643) (lf 109962102112280) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 1117010363385823256) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 15838576735) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130803) (lf 1062940778772611108) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 927848737702264884) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669463) (lf 7379517383576880857140) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 990866690986704904) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023663) (lf 129749620686884) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 981902379597906006) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1026932878649893058) (lf 8855355999663247949896) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990887) (lf 765688909446594572) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 120958225186866) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 1062958370959196230) (lf 4630683653)) (node (lf 7046750217) (lf 900818886352863256) (lf 7046750217) (lf 7046750217)) (node (lf 130306960629957) (lf 1004411579695415334) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 801722104512135188) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 878297595318222876) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133602945179827) (lf 8043591149838238384156) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748119) (lf 8117197971152999383048) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950943288) (lf 972875381952888868) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85771907383428) (lf 1008913531129298998) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279119897) (lf 918833285667848244) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555817037) (lf 118756383326216) (lf 53332555817037) (lf 53332555817037)) (node (lf 3383707) (lf 91266444918822) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489084556) (lf 79170474541072) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007486173319) (lf 8265105227498765598796) (lf 127007486173319) (lf 127007486173319)) (node (lf 7852564517) (lf 990868890009960460) (lf 7852564517) (lf 7852564517)) (node (lf 3260743) (lf 12348883000) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 120960775323736) (lf 11208417415)) (node (lf 129205167022219) (lf 1116992771199516696) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071978770998018190) (lf 1004418177570586674) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332435) (lf 7748515297854340235284) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892722831) (lf 1008895937198424092) (lf 13892722831) (lf 13892722831)) (node (lf 29140480991253) (lf 8265060165114212745244) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348809) (lf 828737101985251336) (lf 53332287348809) (lf 53332287348809)) (node (lf 8255135803) (lf 120952453562404) (lf 8255135803) (lf 8255135803))) (node (node (lf 48929945346069) (lf 1116999922454822970) (lf 48929945346069) (lf 48929945346069)) (node (lf 137451504287914) (lf 8855401024664405458996) (lf 137451504287914) (lf 137451504287914)) (node (lf 15101304989) (lf 666609714691473420) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 7231952432688632627242) (lf 3490073) (lf 3490073))) (node (node (lf 1319055) (lf 783705505637187600) (lf 1319055) (lf 1319055)) (node (lf 57729259970569) (lf 1080987063388209236) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 8707773006888699510796) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227987) (lf 14093533244) (lf 3227987) (lf 3227987)))) (node (node (node (lf 900799099506311300) (lf 963877532305375248) (lf 1098993765584797778) (lf 900799099506311300)) (node (lf 1351112876378849292) (lf 963882476215304216) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1089990970752647314) (lf 1004421477313478724) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434528969722038816768052) (lf 945837292588253204) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10805715085) (lf 107214061338670) (lf 10805715085) (lf 10805715085)) (node (lf 134702322573461) (lf 9150666010240467468316) (lf 134702322573461) (lf 134702322573461)) (node (lf 103972048106303450790821912) (lf 8707610875103090622472) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16779215068) (lf 990902974870536228) (lf 16779215068) (lf 16779215068))) (node (node (lf 10537361555) (lf 1008918479804039244) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 1008906378532257846) (lf 680003) (lf 680003)) (node (lf 12987084341976450662432) (lf 1098955282677268492) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326251) (lf 134151828045866) (lf 3326251) (lf 3326251))) (node (node (lf 10805813393) (lf 7527172381168909221904) (lf 10805813393) (lf 10805813393)) (node (lf 58829979623499) (lf 14966390792) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726059) (lf 8707854071681992327180) (lf 15906726059) (lf 15906726059)) (node (lf 3318163) (lf 134148204068924) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 8117540277710028996676) (lf 1335435)) (node (lf 127005875364007) (lf 918820090991050776) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625468997) (lf 122607894986788) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211051) (lf 9002758786880050085908) (lf 7584211051) (lf 7584211051))) (node (node (lf 1946296333) (lf 113262784528408) (lf 1946296333) (lf 1946296333)) (node (lf 1974447) (lf 1117015860944044056) (lf 1974447) (lf 1974447)) (node (lf 64327672045589) (lf 1099000918718709842) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 891806189405683748) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004497941) (lf 1008913530995081268) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986675685277846) (lf 8264961099116549947444) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733373595) (lf 7305793433487435923464) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034801) (lf 8117333095634495160358) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663780156267462668) (lf 1008926176385433690) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026932878448541828) (lf 1080973869248577608) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925315) (lf 801717703512834060) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 882806686598266936) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13556842570) (lf 13221568645)) (node (lf 7046897673) (lf 963869282075574296) (lf 7046897673) (lf 7046897673)) (node (lf 1062970472097464516) (lf 1004421475300212774) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577380161132323242088) (lf 101165002326036) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 918820095354028164) (lf 878301993364799516) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8929061901273753084066) (lf 7527091322972686172188) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 118211661586583) (lf 6789068426640514777096) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955257345633878072) (lf 882806686598234148) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 98966516703364) (lf 918841538850160698) (lf 98966516703364) (lf 98966516703364)) (node (lf 16711622839) (lf 9150503893848021368884) (lf 16711622839) (lf 16711622839)) (node (lf 51133398229021) (lf 134149546344456) (lf 51133398229021) (lf 51133398229021)) (node (lf 3440913) (lf 7748515307749944885286) (lf 3440913) (lf 3440913))) (node (node (lf 270359) (lf 1080943082922508304) (lf 270359) (lf 270359)) (node (lf 8486430125394151096454) (lf 9150666036628746534988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 7453367388276404027404) (lf 16443547845) (lf 16443547845)) (node (lf 3162443) (lf 972878681561825336) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 810737552788455440) (lf 14764802140) (lf 1122313)) (node (lf 1053944578863022218) (lf 1008908577555300376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 47834460741651) (lf 14966784056) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846332147) (lf 8707745989688981749780) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 1116982328255512604) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286613) (lf 8265069172313467502620) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106505241) (lf 9127100424) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056379) (lf 891820483057057828) (lf 2056379) (lf 2056379))) (node (node (lf 48932092846089) (lf 109964249694280) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094124085) (lf 9150566944242804670516) (lf 4094124085) (lf 4094124085)) (node (lf 778331) (lf 765688905285795852) (lf 778331) (lf 778331)) (node (lf 3473693) (lf 11408998442) (lf 3473693) (lf 3473693))) (node (node (lf 1826971) (lf 7600869285471334072336) (lf 1826971) (lf 1826971)) (node (lf 110514274869385) (lf 9150593984532266614870) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642341) (lf 9396092940) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424597) (lf 15838576700) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2885787659) (lf 1116999919636250640) (lf 1098999263142936668) (lf 2885787659)) (node (lf 1433647) (lf 1117004865827602456) (lf 1433647) (lf 1433647)) (node (lf 64327403610195) (lf 1004418178912763974) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662517) (lf 8707836061681529323540) (lf 16443662517) (lf 16443662517))) (node (node (lf 3422724115) (lf 1008913530592428078) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319124) (lf 9150395804158429397038) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136904298930377) (lf 93467615510536) (lf 136904298930377) (lf 136904298930377)) (node (lf 1056887) (lf 14764703780) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 963883583041880142) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 9150593966940080570422) (lf 1728707) (lf 1728707)) (node (lf 123709958095008) (lf 7231871351402665394188) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522861) (lf 1098971775352242218) (lf 3522861) (lf 3522861))) (node (node (lf 15100813457) (lf 8265060158517142978576) (lf 15100813457) (lf 15100813457)) (node (lf 129206509478091) (lf 122604942229516) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250155) (lf 765693303332306964) (lf 16846250155) (lf 16846250155)) (node (lf 3473761) (lf 111063828348996) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 115461874925636) (lf 77978150488493595035746308)) (node (lf 417827) (lf 1008885487811330064) (lf 417827) (lf 417827)) (node (lf 8043708269824413548682) (lf 1004421473555382284) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194637) (lf 909808493555646484) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 98966985670680) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 117653516222488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158341) (lf 14966931530) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 765703198936973348) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 819754099167117364) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 918829987132964910) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454570696) (lf 801715507442368520) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 974959) (lf 990907372917112868) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 117660831105108) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681079912863791333380) (lf 1080966172667183162) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 9002758782482003574796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522863) (lf 990889780730888242) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1089541) (lf 3178869) (lf 8707854102468317904964) (lf 1089541)) (node (lf 1035927981061849222) (lf 1080949679992307736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601103884) (lf 1826852) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194347) (lf 8707628896098669903892) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720907) (lf 119859854393368) (lf 86321394720907) (lf 86321394720907)) (node (lf 32439284441139) (lf 8264925057125391384604) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 6272523563778688778248) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 93465468026916) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83418980840616371656237074) (lf 878304194132918326) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339772813337) (lf 7527172400960118521908) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675210) (lf 8117450172732132589576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 101166210285606) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 1117015865977405536) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393167559) (lf 9150666034429723279432) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 7969822179145682452492) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 1098979471933276216) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 8707854105766852788298) (lf 4765048839)) (node (lf 3959808043) (lf 900819985864507416) (lf 3959808043) (lf 3959808043)) (node (lf 12322920488879339945998) (lf 1004411579963850794) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200706664) (lf 882786895388966932) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154255887) (lf 918841536836894748) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286643) (lf 900805693018800156) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061472918) (lf 7969660047360073564168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905708437720) (lf 1098979471933243428) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12282159251) (lf 963877535123947578) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 9150512901047276126260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839352759550854397980) (lf 972852293282758664) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3178773) (lf 129753513033766) (lf 3178773) (lf 3178773))) (node (node (lf 188431) (lf 7526974222785304559632) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 8855446074954330406990) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 8707745985290935238668) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 945863679390810172) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133852274697) (lf 837759150552727568) (lf 134156257230956) (lf 40133852274697)) (node (lf 4093992973) (lf 109956800512024) (lf 4093992973) (lf 4093992973)) (node (lf 63228026183699) (lf 1826876) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315731) (lf 118757188632596) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224988445433233416) (lf 837765199141748782) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538661720085) (lf 1008892084881096732) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865737) (lf 6272640657369000624136) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846119099) (lf 990899676335603748) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252200188107210760) (lf 1080973874818842696) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516151) (lf 8264979114614571089974) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 891789696731217932) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 107763548586026) (lf 3440927) (lf 3440927))) (node (node (lf 1318945) (lf 8855247882485865283600) (lf 1318945) (lf 1318945)) (node (lf 110514207752328) (lf 747672311309844488) (lf 110514207752328) (lf 110514207752328)) (node (lf 108807751488355205487820872) (lf 945832894541742092) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3539287) (lf 1098993765584617532) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 129755526299716) (lf 1335429)) (node (lf 434213) (lf 9150548910053085855760) (lf 434213) (lf 434213)) (node (lf 1679437) (lf 1004403881905946644) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 990873288056274964) (lf 15906726093) (lf 15906726093))) (node (node (lf 11476885643) (lf 102258473984024) (lf 11476885643) (lf 11476885643)) (node (lf 11745419407) (lf 136347495596056) (lf 11745419407) (lf 11745419407)) (node (lf 64327672078421) (lf 14967079004) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147447) (lf 11140382756) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 900827139937992756) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 1008901980485746734) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278171) (lf 7969822176946659196936) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056439) (lf 1098997064119549988) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 131948912214083) (lf 51129237020685) (lf 51129237020685)) (node (lf 112713432342661) (lf 7600977402648716738632) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 93467883945996) (lf 1876163) (lf 1876163)) (node (lf 3326259) (lf 9002893911361545863218) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 120959567364166) (lf 4630585349)) (node (lf 7046750245) (lf 95663149137944) (lf 7046750245) (lf 7046750245)) (node (lf 130306960629963) (lf 1004400584578973734) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943823) (lf 97866467393556) (lf 16040943823) (lf 16040943823))) (node (node (lf 112709673787525) (lf 136350381572120) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 7600869292068403839004) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215052822) (lf 7305541231908302716936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305946681) (lf 97860561813540) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 99516339626131) (lf 107214598209590) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136281) (lf 8265042163909842763828) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 7969885227341442498568) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 11140562982) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 819734300642705424) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 118210990497927) (lf 1008918473160163404) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 882782497342455820) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 108863999754296) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 95668450910254) (lf 14093713490) (lf 13355786375)) (node (lf 90068884532267569981440010) (lf 963870381587218456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978770998051014) (lf 1004410480989077554) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 81370840268820) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 107212853379100) (lf 9731956875) (lf 9731956875)) (node (lf 33538661834789) (lf 918820091528314908) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106603593) (lf 747672307484622856) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905573990584) (lf 491556) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14429905047) (lf 1080966176089964602) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 1080962874132299828) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853149) (lf 9003074032256896827400) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 1098969576328986662) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572614215221262) (lf 8855139796094808195088) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259986953) (lf 1117010363385823316) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 7748542315054057996300) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 1098986069003108412) (lf 3457359) (lf 3457359)))) (node (node (node (lf 110510650499205) (lf 918841536031588368) (lf 990907373722501202) (lf 110510650499205)) (node (lf 7315365925) (lf 1117002666804314136) (lf 7315365925) (lf 7315365925)) (node (lf 1089990970954113218) (lf 1004413780731969604) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 134150351650836) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 918841538044854318) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 8265123215508996046876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287234073) (lf 7305658325498614562824) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443613405) (lf 13288128548) (lf 16443613405) (lf 16443613405))) (node (node (lf 6107144219) (lf 112163272949836) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 7896134305132256542774) (lf 565315) (lf 565315)) (node (lf 12986944728738600517664) (lf 972854491231846412) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424553) (lf 120957688315946) (lf 3424553) (lf 3424553))) (node (node (lf 2214797329) (lf 8855256889685120040976) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 1004410478170505224) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 8707836057283482812428) (lf 16040960235) (lf 16040960235)) (node (lf 3473755) (lf 1098997064119550012) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 945863680867319876) (lf 1335431)) (node (lf 3691372583) (lf 810733698323546136) (lf 3691372583) (lf 3691372583)) (node (lf 59929625469003) (lf 1099000914557960212) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906676941) (lf 7231871355800711905300) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 109964249595928) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 1008926169741606936) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 15839518828) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130791) (lf 1098969576328445988) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 107214463991860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 7527091336166825705524) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 74773770502152) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023647) (lf 134148204068900) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 1008923977362178134) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 918844288368394372) (lf 9150503904843137646664) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892547) (lf 8707628891700623392780) (lf 1892547) (lf 1892547)) (node (lf 3473719) (lf 134152364916786) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 115462277578826) (lf 4630814725)) (node (lf 3825508361) (lf 918833285130780696) (lf 3825508361) (lf 3825508361)) (node (lf 121509793800333) (lf 1004413778718703654) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040714415) (lf 9002812830075578630164) (lf 16040714415) (lf 16040714415))) (node (node (lf 7526974222789667537028) (lf 810737553593761820) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 133603213615283) (lf 8264952078723155656732) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415303) (lf 630578721601978376) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 97863514603556) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 98966516703378) (lf 1080971125167358006) (lf 98966516703378) (lf 98966516703378)) (node (lf 8120639513) (lf 7896125296833490157620) (lf 8120639513) (lf 8120639513)) (node (lf 53332555816989) (lf 120955406614536) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326221) (lf 1062940778772791334) (lf 3326221) (lf 3326221))) (node (node (lf 990878240020267148) (lf 963849490866044944) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044231) (lf 9150548943038434689100) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778560549) (lf 76972793757708) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 129754720993336) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 783715955024183312) (lf 14496366680) (lf 13355901063)) (node (lf 837765199679471754) (lf 918836583665713176) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092016033906830) (lf 1099000916571226162) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 7969876226739257507860) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 1008913529384468508) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412517) (lf 8855355975473992138780) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526963769431) (lf 74770817515528) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056435) (lf 6979813412) (lf 2056435) (lf 2056435))) (node (node (lf 18143619751945) (lf 918844286085726280) (lf 18143619751945) (lf 18143619751945)) (node (lf 137451504287898) (lf 9150548929844295155764) (lf 137451504287898) (lf 137451504287898)) (node (lf 14832738461) (lf 81373255860236) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 101166478721066) (lf 3375389) (lf 3375389))) (node (node (lf 1826977) (lf 6715425569931664982032) (lf 1826977) (lf 1826977)) (node (lf 57730333745161) (lf 1117015860944044116) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161895) (lf 115458116829196) (lf 7584161895) (lf 7584161895)) (node (lf 3277139) (lf 14496235580) (lf 3277139) (lf 3277139)))) (node (node (node (lf 109960357789828) (lf 981891930814890000) (lf 9003002018643323879512) (lf 109960357789828)) (node (lf 1351139265865924644) (lf 981896874993221656) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 8929206034056095482002) (lf 1099000917779185732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724904574675183108148) (lf 8707809040083765051412) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10805715081) (lf 963877534318641198) (lf 10805715081) (lf 10805715081)) (node (lf 134702591025301) (lf 7379508373079091216430) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509769) (lf 9002758780282980319240) (lf 123709622509769) (lf 123709622509769)) (node (lf 16779149532) (lf 1062960569982205988) (lf 16779149532) (lf 16779149532))) (node (node (lf 10537361547) (lf 1080976073842098252) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 1080963973643927606) (lf 1614019) (lf 1614019)) (node (lf 123709890961569) (lf 6272640659568023879692) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375405) (lf 7969939289228668715050) (lf 3375405) (lf 3375405))) (node (node (lf 1319069) (lf 900799095949033488) (lf 1319069) (lf 1319069)) (node (lf 99740291233316286277107722) (lf 122604942032908) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 1062926485121990668) (lf 16040943819) (lf 16040943819)) (node (lf 3375457) (lf 7453376426261984362564) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 972885278631592004) (lf 1597579)) (node (lf 127005338427527) (lf 927827290380009496) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132458639373) (lf 14965768228) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 6789167512429386874900) (lf 7584211047) (lf 7584211047))) (node (node (lf 42333143965709) (lf 10939432984) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174669969) (lf 1117024657037197336) (lf 16174669969) (lf 16174669969)) (node (lf 64327135043605) (lf 1099000919121363032) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 11408850980) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 1080971125033140276) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675685179542) (lf 9150404814656219037748) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003407855819) (lf 7453367386077380771848) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034785) (lf 765703203097755686) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736230924) (lf 1080983770423492698) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 1117002666804412488) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 828739301277106188) (lf 1925283) (lf 1925283)) (node (lf 3473723) (lf 12348522552) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 129755928952906) (lf 10000375941)) (node (lf 1333122668064718884) (lf 981883680853491736) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 990904631520952460) (lf 1004423674323501094) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161132323242088) (lf 7748461254658811691028) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 918820095555379332) (lf 837759151358033948) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8929043885775664726162) (lf 819740899725983772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 666607515668217864) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554777) (lf 12348489764) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237015) (lf 927848738104918074) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 927840484922605620) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767885) (lf 7969939270536971042824) (lf 53332555767885) (lf 53332555767885)) (node (lf 3457297) (lf 9002893904764476096550) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 1116971880478343184) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 963883575726997582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134156258156740) (lf 107761535320076) (lf 134156258156740) (lf 134156258156740)) (node (lf 3244363) (lf 1062950674377801784) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1677795335) (lf 810727102260609040) (lf 129757136912476) (lf 1677795335)) (node (lf 8633913991695749628042) (lf 1080966172666970136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026200147) (lf 1004418177973239864) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662547) (lf 9002893894868871446548) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 1116999920441557020) (lf 13892968591) (lf 13892968591)) (node (lf 64325524332597) (lf 8855364982673246896156) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426882073) (lf 972852292208590856) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315739) (lf 909834881834975268) (lf 16846315739) (lf 16846315739))) (node (node (lf 84626873552489231146975240) (lf 963880284506996808) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064504349) (lf 8855446060660679245876) (lf 33539064504349) (lf 33539064504349)) (node (lf 778327) (lf 801717702841630732) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 972870983906459690) (lf 3490077) (lf 3490077))) (node (node (lf 1237135) (lf 810727103401459728) (lf 1237135) (lf 1237135)) (node (lf 119310502125705) (lf 9150666047623862812768) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642313) (lf 129751768203276) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359063) (lf 16375513148) (lf 3359063) (lf 3359063)))) (node (node (node (lf 5033271307) (lf 89620666875928) (lf 1099008059235991656) (lf 5033271307)) (node (lf 25841409253391) (lf 113255335444504) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972369429) (lf 1004421477447696454) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114405) (lf 9002983966861419020308) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570207763) (lf 1080959579020197934) (lf 5570207763) (lf 5570207763)) (node (lf 134152566751380) (lf 819750795330633774) (lf 134152566751380) (lf 134152566751380)) (node (lf 1117015867454570696) (lf 765686710423339016) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1056879) (lf 852004) (lf 1056879) (lf 1056879))) (node (node (lf 14698111123) (lf 981897981551394894) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 123709958062240) (lf 7748380185467472363532) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359023) (lf 828760191998033970) (lf 3359023) (lf 3359023))) (node (node (lf 1843361) (lf 8855355968876922372112) (lf 1843361) (lf 1843361)) (node (lf 113813212455051) (lf 1004410478438940684) (lf 113813212455051) (lf 113813212455051)) (node (lf 15772246187) (lf 828743699055018004) (lf 15772246187) (lf 15772246187)) (node (lf 3490145) (lf 7748542345840383574084) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 1106053) (lf 3228003) (lf 118760409858116) (lf 1106053)) (node (lf 1368227) (lf 1080943082922999824) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 1099000914021089292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148749317144652) (lf 9932406804) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624254603) (lf 107214463729688) (lf 13624254603) (lf 13624254603)) (node (lf 11745452199) (lf 119852807913496) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 1099000918181838922) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 801731996492808228) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 878301994975412276) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 927837186387722286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354476007624) (lf 9002812823478508863496) (lf 136354476007624) (lf 136354476007624)) (node (lf 909407) (lf 1098993765584617508) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 119859854393428) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 8265105217603160948794) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 6789167508031340363788) (lf 1892581) (lf 1892581)) (node (lf 3162419) (lf 97863514685490) (lf 3162419) (lf 3162419)))) (node (node (node (lf 872488965) (lf 3277173) (lf 9003002007648207601732) (lf 872488965)) (node (lf 8486322024707295297670) (lf 1116978477548142616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 122609640030244) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 6789203541226405904404) (lf 16175194343) (lf 16175194343))) (node (node (lf 112709673787531) (lf 123156241842200) (lf 112709673787531) (lf 112709673787531)) (node (lf 32439284424723) (lf 6715425576528734748700) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106587207) (lf 6789032397843495747592) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 1062942977795899428) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840614172431630340) (lf 900827140072210486) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 7600959377255090946100) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191345281055680184474) (lf 8707745983091911983112) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3219847) (lf 8707691956389057855526) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682645) (lf 1117024662070427760) (lf 121506840682645) (lf 121506840682645)) (node (lf 127007486189767) (lf 927853679062138956) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315726437) (lf 8117396131735627300876) (lf 7315726437) (lf 7315726437)) (node (lf 3227973) (lf 107764488110136) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 1062960569982451786) (lf 9597689991)) (node (lf 7181033515) (lf 918834384642424856) (lf 7181033515) (lf 7181033515)) (node (lf 12322920488879339913230) (lf 11409285162) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 9932603412) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301739535) (lf 927848736091652124) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579237) (lf 8855337961075482624028) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 8117233999950018412552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437688) (lf 107756703416356) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429642899) (lf 981891933633462330) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 963869282075836468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 9003001974662858768392) (lf 15101305051) (lf 15101305051)) (node (lf 3293461) (lf 134151559610406) (lf 3293461) (lf 3293461))) (node (node (lf 516119) (lf 7600761199080276983824) (lf 516119) (lf 516119)) (node (lf 40136939708425) (lf 981902372551442516) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 9002893890470824935436) (lf 16040911047) (lf 16040911047)) (node (lf 3490125) (lf 972885277557686332) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4899086345) (lf 878304191582781456) (lf 8117540285406610391122) (lf 4899086345)) (node (lf 7315365931) (lf 963880277192015896) (lf 7315365931) (lf 7315365931)) (node (lf 102158438002440724053245970) (lf 122610042732604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 120956211920916) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784716) (lf 878304193596047406) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64325524299813) (lf 1080949679992766492) (lf 64325524299813) (lf 64325524299813)) (node (lf 48933972287513) (lf 6567788562548890320904) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846332141) (lf 107759119400996) (lf 16846332141) (lf 16846332141))) (node (node (lf 84628054252200188107194376) (lf 1117002669690388552) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516143) (lf 7527172402059630149686) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 909804095509135372) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 8707746001783609655338) (lf 3490079) (lf 3490079))) (node (node (lf 2214830105) (lf 9150395787665754980368) (lf 2214830105) (lf 2214830105)) (node (lf 972888033719779464) (lf 1004393985495842824) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742795) (lf 9002956940865608237068) (lf 7315742795) (lf 7315742795)) (node (lf 3277145) (lf 990910671452045372) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 134153572876356) (lf 1597573)) (node (lf 303109) (lf 9150593946049359642640) (lf 303109) (lf 303109)) (node (lf 51132458688581) (lf 122605479100436) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177957) (lf 81370840072212) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 102265520603160) (lf 13624369291) (lf 13624369291)) (node (lf 16040452263) (lf 1008923970718318616) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076821) (lf 852063) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896983) (lf 972868784883023908) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013756563) (lf 918833290969448500) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 1080959575597416494) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 828737105206640648) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056431) (lf 1062970465587003428) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 131954482479188) (lf 51131384569877) (lf 51131384569877)) (node (lf 125907571875973) (lf 918844280784126024) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 7748398199865981878284) (lf 1876131) (lf 1876131)) (node (lf 3375413) (lf 115460666966066) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 13288407110) (lf 4630618117)) (node (lf 3825524745) (lf 819754091852234776) (lf 3825524745) (lf 3825524745)) (node (lf 121509793849485) (lf 1004403883113906214) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943791) (lf 7748434233061047418900) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479126669) (lf 136352529055768) (lf 112710479126669) (lf 112710479126669)) (node (lf 92487031319405306755432466) (lf 810733700471226396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748167) (lf 7453115184498247565320) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 882803388063301668) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99516339626117) (lf 963877534855512118) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639449) (lf 8855337974269622157364) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 891787499989942280) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 945847186716327974) (lf 3326211) (lf 3326211))) (node (node (lf 8117288054694580748428) (lf 837748699420622864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 1080976068271833164) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 9395732492) (lf 7315693637) (lf 7315693637)) (node (lf 3162439) (lf 118759604551736) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 107212047581200) (lf 129756465823826) (lf 11208351879)) (node (lf 129205167055019) (lf 1008906378532012056) (lf 129205167055019) (lf 129205167055019)) (node (lf 999912930287337614) (lf 1004411580500721714) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 1098959680723976212) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 963877533110681628) (lf 9731956871) (lf 9731956871)) (node (lf 33538661834773) (lf 7896125283639350624284) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882133) (lf 765686706262540296) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056315) (lf 115454224334884) (lf 2056315) (lf 2056315))) (node (node (lf 963870385950048390) (lf 1080971125435793466) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260044443) (lf 1116991671688134708) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101305037) (lf 666609713080860684) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 801734196187250730) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 9150287701274697891856) (lf 1319067) (lf 1319067)) (node (lf 57730333745221) (lf 1008926169741606996) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 7969903243938975268876) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 13556596796) (lf 3490127) (lf 3490127)))) (node (node (node (lf 79174032212100) (lf 927848735286345744) (lf 8707854110164899299410) (lf 79174032212100)) (node (lf 7315169293) (lf 927853678659469336) (lf 7315169293) (lf 7315169293)) (node (lf 981902380672499858) (lf 14966882372) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305913909) (lf 7969939277134040809492) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956873) (lf 927848737299611694) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740181) (lf 8855446047466539712540) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769369) (lf 91268592222216) (lf 66526963769369) (lf 66526963769369)) (node (lf 137455329968348) (lf 108858631045156) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 3959644179) (lf 963882483530252364) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 8265069186607118663734) (lf 581699) (lf 581699)) (node (lf 106390194929471084095537184) (lf 76972793561100) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3457321) (lf 11409358890) (lf 3457321) (lf 3457321))) (node (node (lf 6509830169) (lf 9150404794865009737744) (lf 6509830169) (lf 6509830169)) (node (lf 50033081294923) (lf 1004411577682149384) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 9002983962463372509196) (lf 16846266603) (lf 16846266603)) (node (lf 3490139) (lf 120953259130940) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 8707809066472044118084) (lf 1597575)) (node (lf 3691307015) (lf 819740897712504856) (lf 3691307015) (lf 3691307015)) (node (lf 51132458688525) (lf 122606686879780) (lf 51132458688525) (lf 51132458688525)) (node (lf 1080994218402152652) (lf 91269397528596) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 42333143932939) (lf 112161125400600) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071952929991475342) (lf 1080983764853276696) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327672045637) (lf 16376389748) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 93462515236900) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 963869287243235380) (lf 1220629) (lf 1220629)) (node (lf 828762948696850582) (lf 819754093865517108) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733439131) (lf 1062924286098374664) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958111) (lf 1099008059235991588) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 1080981571400237142) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412634141899923931268) (lf 963880277192114248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 9002776796880513089548) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 9002956961756329164850) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 118760812511306) (lf 9463472261)) (node (lf 7046897701) (lf 927840484519739416) (lf 7046897701) (lf 7046897701)) (node (lf 130305886822541) (lf 14966636582) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855513644349823500462) (lf 828743699323617300) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918813498284261508) (lf 878300893853155356) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133603213631667) (lf 8855247889082935050268) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 8707493781512778776584) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643491687329514818043960) (lf 1098976173398310948) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 98966046916740) (lf 900827140340645946) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416639157) (lf 8043699249423435006004) (lf 12416639157) (lf 12416639157)) (node (lf 51133398294605) (lf 9127657480) (lf 51133398294605) (lf 51133398294605)) (node (lf 3375377) (lf 1098969576328626214) (lf 3375377) (lf 3375377))) (node (node (lf 990879889489035404) (lf 981863889643962384) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486466157489772093634) (lf 8265123241897275113548) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443613413) (lf 1062926485121630220) (lf 16443613413) (lf 16443613413)) (node (lf 3424585) (lf 134152767569976) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13356032135) (lf 878297594512916496) (lf 129756868477016) (lf 13356032135)) (node (lf 1053944579064422562) (lf 102260219002904) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1728595) (lf 122607895019576) (lf 1728595) (lf 1728595)) (node (lf 111830139851395719213236274) (lf 8117450179329202356244) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892706443) (lf 1080953531236483100) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 9150503880653881835548) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348761) (lf 882780298319003656) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056427) (lf 129749620326436) (lf 2056427) (lf 2056427))) (node (node (lf 48929945329673) (lf 918844288233209928) (lf 48929945329673) (lf 48929945329673)) (node (lf 137451504222362) (lf 8265123228703135580212) (lf 137451504222362) (lf 137451504222362)) (node (lf 1008927827197264028) (lf 666609717644263436) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3391773) (lf 7969822195638356869162) (lf 3391773) (lf 3391773))) (node (node (lf 1269911) (lf 7379508356586416799760) (lf 1269911) (lf 1269911)) (node (lf 12101532535098123534344) (lf 1117024657037197396) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8121032807) (lf 118756651761676) (lf 8121032807) (lf 8121032807)) (node (lf 3293523) (lf 14764703804) (lf 3293523) (lf 3293523)))) (node (node (node (lf 109960827576454) (lf 1008913528579162128) (lf 1062968266563846232) (lf 109960827576454)) (node (lf 1351139264657915916) (lf 1008918473160097816) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 51133264076883) (lf 1004413780866187334) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724918087123332661300) (lf 9002956945263654748180) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 720655664502898824) (lf 981891932828155950) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101167217918100) (lf 810743596075876398) (lf 101167217918100) (lf 101167217918100)) (node (lf 136904298930391) (lf 6789167505832317108232) (lf 136904298930391) (lf 136904298930391)) (node (lf 16376496348) (lf 14093533220) (lf 16376496348) (lf 16376496348))) (node (node (lf 12550643867) (lf 1117004870861127756) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 1116992771199762486) (lf 1630403) (lf 1630403)) (node (lf 123709958095064) (lf 6789149493632830849036) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391789) (lf 8707836073776157229098) (lf 3391789) (lf 3391789))) (node (node (lf 15100813469) (lf 918813494458548240) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 1004393985764278284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 1098955282677825548) (lf 16040943787) (lf 16040943787)) (node (lf 3408225) (lf 108864805060676) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 8707836088069808390212) (lf 1335443)) (node (lf 819750800901554310) (lf 85767544340504) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551661581) (lf 122608700391460) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 765693304540315668) (lf 7584211023) (lf 7584211023))) (node (node (lf 5167521805) (lf 13086916632) (lf 5167521805) (lf 5167521805)) (node (lf 1974417) (lf 6641611578635998052380) (lf 1974417) (lf 1974417)) (node (lf 102762974726248130400632900) (lf 5460866824533992112136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781975) (lf 945849385739436068) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801155093) (lf 1116991674574110772) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 7527109350565335220276) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410684874907) (lf 107761266884616) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657969249) (lf 8707628905994274553894) (lf 8657969249) (lf 8657969249))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 8265105225299742343240) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 7231952416195958210572) (lf 1990851) (lf 1990851)) (node (lf 3506491) (lf 972878680487854136) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 134153975529546) (lf 13221601413)) (node (lf 1333122668064718856) (lf 1008905279020367896) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1062962225558880396) (lf 1062972118746890278) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662171752) (lf 8117396136133673811988) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1171471) (lf 878304192388087836) (lf 1171471) (lf 1171471)) (node (lf 8929061900174174208146) (lf 7527109337371195686940) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061571270) (lf 7231790284410349322248) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554745) (lf 972878680487821348) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691192343) (lf 102265520816186) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475188) (lf 7896134304032744914996) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332555767837) (lf 8117513223126915891208) (lf 53332555767837) (lf 53332555767837)) (node (lf 3490065) (lf 891803992664358950) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 6641530507245635469328) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 1080977167783460942) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 7969876222341210996748) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 1098979471933636664) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1140924421) (lf 878300893047848976) (lf 134155183489116) (lf 1140924421)) (node (lf 4093992997) (lf 1116994970222805016) (lf 4093992997) (lf 4093992997)) (node (lf 50033483997203) (lf 1004421476508172344) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662515) (lf 111060607123476) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 810743601377476654) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 9150512887853136592924) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332425) (lf 74773770305544) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846315707) (lf 13153894436) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054144109948558278664) (lf 981894683016511560) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4094124061) (lf 9150593965840568942644) (lf 4094124061) (lf 4094124061)) (node (lf 778319) (lf 828739301008506892) (lf 778319) (lf 778319)) (node (lf 3522845) (lf 990885382684377130) (lf 3522845) (lf 3522845))) (node (node (lf 1826967) (lf 7896017190651223769104) (lf 1826967) (lf 1826967)) (node (lf 119310502109321) (lf 1004379691844468744) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121098345) (lf 134149814779916) (lf 8121098345) (lf 8121098345)) (node (lf 3408215) (lf 972892974139195452) (lf 3408215) (lf 3408215)))) (node (node (node (lf 5033517067) (lf 107212852920344) (lf 5033517067) (lf 5033517067)) (node (lf 11142112669538808283150) (lf 981897974504865816) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132995625029) (lf 1004423676470984774) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114357) (lf 990873288862040084) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570453523) (lf 1080971124630487086) (lf 5570453523) (lf 5570453523)) (node (lf 134152768102548) (lf 837765193840148526) (lf 134152768102548) (lf 134152768102548)) (node (lf 123159866687688) (lf 8707628889501600137224) (lf 123159866687688) (lf 123159866687688)) (node (lf 1056863) (lf 15838576676) (lf 1056863) (lf 1056863))) (node (node (lf 12550627467) (lf 1008919579315667022) (lf 12550627467) (lf 12550627467)) (node (lf 46734412161093) (lf 7527172404258653405242) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 7969741114352389636108) (lf 843877) (lf 843877)) (node (lf 3440943) (lf 9002839868166017318962) (lf 3440943) (lf 3440943))) (node (node (lf 303139) (lf 9150503874056812068880) (lf 303139) (lf 303139)) (node (lf 129207314784459) (lf 1004411577950584844) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941613) (lf 81367887282196) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 7969903274725300846660) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p31757 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20cc3b6519d80c6334a3f1c7ff0fc51e4e4198792a33705dc0d651998ce6465e1c391958f5620a270dc0fb1e79386670c8e1aa3270a240448258a323443c3b5518f8e8e20a28c6c5cd0d8d1ec62dc87b0a317182430785a2a313060409d51878096015c1f342958e320a540f1518580ae173c1df518384161b6c36a82c0a303036406a8022870f0db41c3517f8b2a005c881517d88e214048bc517ba2d619228bcd17908f612542488e52a2f345e424484851ca945e6737849d20213cee36c854d0de511c61bd84709c3345e470c849d1e7545e624484851c2945de2449012a2eb127424490148fbf1c742ae917308b21fa43f58841107a1fd43ef9129037612aa3afc71d09c214fc65981eb1002065c3d1875ea2e705c436984590a2145c636d8352a2df093c1a94e0d9c1a3b8470084831dc915ce2ac8572873300ec1cc516d89d213842678a8ea2d7189c31285a29a2707ac29f85590e3a44a43588cbd8ff220c64198830996715640f5853f0add327e65e8cb3031e064464f4cb3998e062c6594cbd997a32a40c68d12a2d3012c8b3c03900dd4596143825694bf289c1af8a5ea2c73974810847d20313f967409027090e41c27a4c70d0ddd3cf61b68033024e44c41c344718cd211c270dce1b1e92121c79e4c9b982a326c2438c749f9b393c7f284871f9911c6089847094132a340318a08a2c322bc031887aa2bf36c46a984871b5945761bc85fd0b4501e601e8078a2b72a6c0318a0ea2b3165400b8224873700fc1cd47738f421dca8abc10908e54556007801700dd454e8a3914aa2a300e4099914f802601ba8a6c5650ac214028a5c04b044945262b1856508d9451e2e685c90e310ab610282aca28b11f42438d22a2870dec0848470a2831b6c1aa4fdf9f8a0f7c7ef513fa27e34fc23e8d42a27f123c2418d3c9c1b44fc704847f1c1944fe24c84871e0944f61bd8470a14b00e403a477da14a1df289dc0c5050944e60f98555226944de36d8356a26b05dc0d950318bfa024412d501d8c6618bc2d144f3894e13ca1c1c36d07053fe64f9809b1585387670e901d079a3fe270ec3d3078e40c26f9c4f1173d374626e84d709b62e8a6e2cdd11b8a37042088df29b8b374470e840f1b893d5e1e985ab070d387620a8dd19ba6374420d8dba99ef33dc70e81571ead44ce38686caa04b105c20990248f571fcc3d547478fe61d1a898c7ad0e931e843a44d479a7e351c2428d248e67173c399512f8242065a896c70f0e1a086c18f81dd052d44ae387821d052d44a6270856ea24f07f41b551258c420d9c0628282a247156438f8570a243441438c511f86ee159c2b283be8f0f20ec3c3457d8ac207f42be511d81a603da88dc11308e90c161b28304a233132c26b8a70a22f0ddc02880dd077d088e1038057051e088a88ac0870809444e0bc8175080944462b28149004605cc0f1510f90821df2886c5590ae20654885c7f70eaf20f43ab50eb8d1a43aa884c71f0ab2187c2238643220f42943e451058dae1b542d140bd8bea18da05cc0b9001202f2881c2070445440604384068e67081c39950ffa1fa403487b8ffaa1fb43f420984111bb943f681e841f1b9543ee0e180e6a1f31b642a686f4a1ef10642088dbca1eb188432150f38c42085414244518ace037422850f1810e1022877d0ef201a10746ee50ef883610846de50ed9bb2417420f90088ffb1ffc3fe50eb86ca08543108285038a0c1a874c6d302e20d12873c66902260af20dbc6590b461a5434141b5836a073c0db50e585ae127407d81288b8b171402283a2a1c703c403750e183f642e286fc6db0e3143763ee88410e95436e01b80f1016d4366059819f034a078a408c82d1021435e31c82a08e531ca44138674a1ab1a8c0a6831aa1a700440048072a1a3167c2c5839b886a0e6a867c6670dca0afa866c48901fa04a2865c6a3029a130a864c1eb039a15bc3b088410fe9431e0a0868b218b0594861c6b921831d4c3ff8836a17f17cc2d1801d04b542f61b2813f0d1a0c1c35c90bb8f222104417413b8db214a209ac13b001604d203cc085016501de03c800700ed42e62b0857ca16b0de485a50b7a15e04c285ac5fd0122101a859c085050e0962858c131003242bc07980b2a15f041408181e2a15b12f435244518c6a1142851d0a31d3942ae2b3863508a93a8e1338ea2872b0dd41ca508b84160bcc84550a98ace11423dac7f30f69429e3858643107e429642088148f7720ec3dd47af86ea0e6a391c7230f5d428e1338ecc8f830dd43e047d58e521f52850c5c107411ec6219839a8f131ca43c447278e4e1ec284fc37507311f062dd839a8e5b1cb43e0509d83de15640318571213703ac84cc7fb0e7b207439e4149828e052c01141458292051401150978db205e42945095818a03a2849c09f08451cce02b82248e63188438f855b018a07c42b887f50ff61ccc39887e90e7a206c28980e708321902848c08905120972847c09b01c5423627184e109962a4a845c1070cbe0af2842c1d103ae06ca841c17502f2102275bc1d303b206ca696c3c507a60f3c6964eab9d56420c8428ed9058e3e2a755ceab05ba0b1416c8eb6a11311644b7508782ee0d52842c2cb05c23ab2841d0831d57421416882e71d55421676282cd1efd420e75c8f7d05aa3e92840c03d027141fe23c848b1ce1) (ReplayFast.packedGroup 6 0x1bf414187ff0486091410a8b23163a1b6c89b8353039e076c1b5830d0e3148f606280e6a4771c4c14b52398ff6206c39e87f5221e031431090f50ffe08cc07452378a5e14d437a86d916b548d629786f4a46717cc12b52318b76427a3dcc7b90ff548be1228346a45b019407451d7a3ae2cea915cb5b0a622d3a914d1bf0c81489e2b991a502c9489604d9218a44700fc1ca52218a9e471290fc74f0e75487603284ed01d6486e84c8572a433031412280e7224a485e8878736a42b1b4c1f78512a4271d0407352118dca14b2907c11d02c147560f5809b225647543fd81c30e7a039a8e7c61f239d483601e80b4a417060c29552098eae1d8a903c26f1b1948160b886d3068d36466c8826f1eed1d6e0cc875b01cd480e0b88512a40302fc06982830c462d128ffc04b220543ee87d8198a3fb16e41c951fb828205928fcc1790a5547de30f8444a3eb173c1de51f383b203da8f8c3f90a5547560f591d4a3df187c5a251ed8a9e47ae0fe857aa3d31f3c5a251e787f211423e7c1f1018e187c320881f0ffa1cfc3e7857301d2111c264805b073a0f8a8f2d10f050515460fb85510af5478e0c186e50a5547861d2844ea3bf0e9422986458e26131231fc6450dfa18fa8eec57103de290a8edc063148547661228282a3af14f45a751bd8aa646f28ead12b23a7442c0cc51d18ffa1e0a8e7c0c70889473639e80e8a39705ac0cc51c98a7e2d3a8e3c087017547160fd857aa38702843028278a3831d5c3a651bfa36e15ca8dec1f70af546ee30f8642a37315c48dbc7fd103d46d63118284a36703a48d8c7410c851d6e39e875aa35f104c76f51ada25646ae84c80e8a2e707dc85c51658f561d928b1c8070fe9454e0bc8b5aa2771cbc3fa512980c6026c075510d81120244854509b83e2027c84d8570a1df011c02481e2a1db1cac3b250eba13644aa872c0e70c821d063a08820a1b318a422950c9806e02cc863c01100dd42fe2d89198a17b18a432450b3874a1312858c0c701d142860898669057d423e01e90b0a04b00f486c4f578ab24322398c5330e611f7e34587de9a27081c8a9484b83d64432424c32b21d5211e26e90c6908b13846894843a2f2458a420c71d225120fe19690bc907b082485f483ba1de43b2419c1e9211d20b62ad9172904f1064812402d805a3d5a40ec20722c91ffe1b3913a8fe70dbc85047ef806643923d1c20921650a0e1b38282849b080c12643f786e20fda2b8c5590ae10e8e1b783a2860f0d94183428586ce0a1213fc36704fd0c0e1b2830285030d9c14042af840a0aba1c2c36d07090e061b6838087130db41c4446786e6119a1d0c36f0741144e2ad8512888b157c222450f8ab6143a3b0c7a30ec104063d181008f331e8c3cc47858f461e123bdc7a30ef51dc63d187708e831e8c3a041cd8ffe07323aec7ff0eb91f1e3ff87c68f9f1ffc3e747a18ffe1fba39fc7ff0e7d1d4e3ff8752800b1e8400247358f421cd23c6c7a10f191cae3f9872a8faf1fcc3eb481b903a206a3e6c81d0f991ee640e87b88f0320743c0476f903a1dba32bc8330cad1f6e41987da8fc320cc3f047b790661eda3f5c83d0fd51f1641e87c48eef20f43bb48079082201a397c8410e5d1fa642087e88fbb21043ee47c990821f223cdc8410f351e4642087909027204c41347e790261f9a3f8c82d0fe11ef641687bc8ed320ec3b4472190761c823e8c83b0fa11c2e423870a9047212c385480d90861c2a405c8490e152026422870a900f20fc38546579046195a2c2c8090b0920164038584900720142c24769900616123b3c80d0b091d964058584839b1d9c0e647618ed207323a1c76503991cbe3b081cc82031d0c08040058e5e0012395c72b00091c9639280048e431c84002519380821eba1a2c36306890d1e1b183468a23156c28844ab8aba12aa254c55d095112b62ae84ac888f157c22343f586e20fd2234c37308d115be2ac856e8ad715642b5456d8ab215b283fc49320fd462610491928f630dd43d851858ac646221ccc375073104ee2b1813aa297081c8a5439b86ea0e6a8aec20922b944e60579138a2af0dec8ab512b83e2448a06cc0d92255444e1bc9112a22b0de488a511b8cd2446a878c37921e1433e10590cea1d30d8c874510186f244022e2c36f0b89434601f90d0a12f153484b44558ace115212ac20904a90966104825884af082412b439786ea0e5a292c5630a490e4e1ba839288170de4205440586f21012201c3790805113e2b3844e889b159c22644538ace114a236c37b08d9089610382248443081c1104227840e089a12dc20904b5424610490908573082c15c42bd84160af223ac37b08e911be1bd846e843f081c10f43bd86ee0ef2263c565098d13162b284c48987159426142c184160b0215dc20b05750afe10582be84bb082412e43bf86ee0efa1ddc37707750ede1bb83b687730ddc1dc440786f2101a204c379081111ce1bd8472897f159425f44c18aca1302296c5630a5914a62b185288a4f158c293452b8ac614aa841c379210515e62b085788aef15842bb457b8ac215ea8acc377230945261bd9148a063082481845a18b424562865c5652195439e10590e6a35301043e051a782c246963fc874f90661d3a8d1c1e90136423c0e181928447173c11147638ec607328d0c033070d467e89883868edb)) (q (ReplayFast.packedGroup 6 0x1cbc3fd81530ae54a4601b80b2a277156426b8141227615ca937d26f02fa0ae2947c06502c949be873926f05754a3608d81e7032d4a2e3a98796a4df199c294525f807201c292dc4450f9a1fea91bc2a521d148ae0a684c4a43f0dec1bc8526a43305dc0d8520b880206042955201a3b605928e0d1c1032547c604d90e4a3df487c0ae479f8eba1e7a8eec2130ffd476e3a78742a39300f405951ab80c646aa8a9c16d0a2105be0b7834496c306d475b81b301ee00e4035927096bf00fc3d84b5ba15e04da5aac03921de008a5a7c039168b43bc0374b3b80760e52598c5fd21512c8e36c91f0963b0ea42274afb83d6138c08e925b196524863ab8198923f1ccc1f44731807204da254c731095207cc490891f053e0a645b08afb0c422c7405780a5015603b459d8605237a0dac5af928d0e3e190440f88150ffa1f1c8878b23166214cc5ad856302f2078a598c5711fae3bec0de825f05052c8e25491bd16be1cc40578b3b012a07cc29781ab034615ac2128b4f03c6124c6094b1d8e620a7c5b0829915f6188425481f3237a2d7c38f8b1d1676454c3028641103e1ff48ee4b1d95f61cc425481f30aaa44e40d98b2302ea4a2a55cc25f1ad1290e0bc8549036512a655c8b1d167647245af873123b603cc2bd854716b62d3c29790b90ac203b407880a1053e2d8430284a90c7e290c847811d198208e470344a98992206440f87e10f8e1094211837f07da0fbc5988b4509ea113c5218b55073a050422c84a8a3931cc414f91c916c1476e58e8b3b157202845a78a43026a04746aa51c98e6207ac9374b1d95721cc49108b5f03d62c741af8b23053e0a6436d8b6115f61c7c31091c9014e476c320881f0ffa15c42978535246e2d6c218920aa3b717fc133826d0de23a7412c91d78b12166434151c98e622ae458e829f16c20a6457d862124422d7c38f81eb23ae190440f87fd239215c28ebc27104da35a264ac25904aa17f49054b1d8e622c74398829f16c20a6457d862124422d7c38f81f918ca2ae40f58daf192a190440f88150ffa443c766857104c206349008e4701ee00e485b4c9584de3b3258ec0f113cf34447ec82391d991f3e3f087f88e631cc492f8095163a46f45af89e724320a6c5b091db23ae279c58e91bd16be497c04a873124320a6c5b091db2456247c4908b1d03ea0dac90c925f016202a494691bd16be0a6c5b0871f0e6202544f381f103624a3c94891ef0e82078c5988567192a2d1421b87cea523099c1368c251d3a0a24812528f923e248458e81f506d6486492f80b101524a348de8b5f05362d8438f809513ce07c46328ecd204a0a248f782631eb54a360a2833ea50f1b5c12d51db8e3e3f5c8ed926384da3bea90ccb1d24be02548de8b5f13ce2bec93191d724be2bec90c8b610e622c7405486130dea1b5c36d8259164609147ad92479d3a09b47b8521993ce2c748de8b5f03e2497c04a80c501ce1cdc8879219224a2c8c12192608e63497c04a89e7163a46f45af81f10a5e15540d1854d24c62cec5ad8afb05362d843988b23248e1b6c943528ba51e091412a8d8ca4bf4a2c58e81f5251a46f492f8b5ea51f2c8c57d8255048a3a741358f5aa51b37647eb826b1df54a2e4f38b1d237a2d7c0f8852f0aaa153459d8b5b013e498c57d829b16c218143988ddd1646491c3758177250f090c1ab51e99a6e336c1168ceea3b707c42b890eb1df64a1c3fd4b1da3d202e494691db16c247a405c861313ce2ae40f4809b05362bec06280e70e7a1fec39b87c9163a48dc30c870f0c5215b437a8b45099210d42238b4f073a137c1f08b30a3d3279c55c81e90136476c5b0829b15f6031407387390eae1cdc8878daf23d22c745af81fd0af614bc2a38b4f16b605b49454b1da3b62d844f38ab901362c742a092370c262cea8f4c6190c8e0a0c1338ddca3b7476c05c91e9251b47b45af527f8a9e15ea8f4d1db21ae02e44f38ab9013607a438f927f251a48dc2ff8431086e1d0422891e916614a3604d81e923aa44ac8758efb0ff609b4943c239103618fa8edc9e71572026c0f4928716be07f42bd91db0a5e151c0758b4f16b61ce40b687572517290c944c11d03294a1e55c89e701364a1c8e48dd8a50f279c55c809b03d214bc8ed90eaa50b426491e4731a2561fd43f486d302e248543988513168a49e457d52838fd61fda940c1ed00c603a293fc09513ce14bc217912b08a21fec5a2873d24fb031c073527b8c3e031c872527987da114293bc7dd0fea15ca331c6630d4949d63fe8570a22302ac88852738c4243cc3bec77d0c8149c60b981750045454e297853322a549be38f85410ae21fec40d829915f61884936c6050c8149ae09f8164a4d305e40d952679e7606c4932c65d22851d062f080670c7e1d04075431583c60c5414b47cb8fd61f2a931c1f1018a039c39b873d221e1fec2b886fd0506090c1228b2324c305dc89b525f8a5e06cc915c179245549762b9925ba34a059a92cc5bb0d05495e0b886d30e61495638686f4a3df02fc06e91ef21c9494e34d8718a4a30fbc927c6230889493636f83552497198c38c52498c460a0a923c605225643ac3fb87fb0eee206c13b82390c7d49160fa9134a4871ff42b95153a2a606ca920c6d90a8e1bd291fc0c50c42439258ec1e905362bec06280e70e6e1cf488787fb0ae2) (ReplayFast.packedGroup 6 0x20264188808a6fb4e042b0856526fa2f329c0c5610aca4b029bfc65508cd4336326918f21994c3e01f85b9261d4df626b8bd4a6f707bc38e856f26f332f435c52c189de4b02423c335108d4dde026911ea6eb1c4437853718aca159c9b85373886e46a29b8c04d07b60ee29b7c43326db16e48c9438988260e229b5c59908e94da604885fd08154d9e32f82bea6cb0044059536389a628fa9b0c5650ac64d229afc01108154d760838136a31f463c33a5249819649229adc1eb26ae15c2091d13102454d6638f912b26af46dc321535587c201d29a9c4dd16a14d462b2856326994d3e32e9148a69b0424237534b8c9e0e1c394c7290f514d261bd911a97ff0c041564bf797fe45645fb53478be2100a8fac6e503060d5a8f9c05723e928360e791f29417282c50653338ca619541a2507d8b32096a83bc6c5208f1c4c324503389f642e278bc6d90a4937262858baa9abb17cc30b4d4d850e4a82656c5f1080d0f2e53884ef17590e4612c859122050e3e2fe8408804b00fc01d80410b7616e41c8838f004a0f2c65684891bbd32b61e584891e020f2c244826f20c91f5e0bc852c80fb141c34b84fe804b01f401283cb9aaa39ac1378e06812f0b5471640258b1216942c380250012001c1e580970fae32846e48cd48faf193407e837303fe0bac3398cb70fae119c23484a50a120ef42048cad195e17042f387290b091f5e17587d1104a19d2339c26f1a71025e2d285870ce6357411c864d01fa16942c383731d62081416b8f170e8e1f5c8668d4d079a010c5c780970e553c5e41493309abb08e4119823b0b4a37246ae8587044a3a226e4c2e92666062c41487472199357674483091d71353623384a5077a3bb2339c673047208ec1198d5f1ab21e3618482248ecf1b6c37846738ce60b5c1758d5c8ce7193407e8373046608e46ac8d5d1ae20894881820506020a1c1568d5b0f0e1e342f488250ece175c33943cb9bbe0f2c78b82391a990f2e1378f0080fb162c2c380250016001c73483cb00fa41f478a826f1bed01f603e90771e1209bc6f5407d81fa16242d28587004a4d1c7898d491bea0bac03e87d90e92049c86680a1269101f632680fd004a0024003846708d2129428483bd081240cc823804300fa37229a3d3471bb54d260348b8e9b930bac0ff864d01fa0dcc3908005104a1f646e4534784de3bf26e4c4670ce6129435385028797132422b83cb077a12948659349268e35246e4907ca69337dc65a8dc982ae37229a3d34702ae09bc66f53479b9209bc78a4dc981fa193423387d90e92049c16182d705d60af475a43cb87963724777826f20650f2e9a483cb268d4d265328157268f352466f826f19694d1620f8384a687023c0488356a58b1a8c962529b876e0efc02683ea84330bcc94d4217803202ea100c201042e0864876534181fe19542345319a632202a157c2af0f1a1d9a99fc10902654cf63908744a677002c00c80b6a67300dc0389337802202da989c03726254cd6005801901694cce24493318c9a19d2997c4ad073a114a98bc431262d4cb632e913ca657166412e53298f6a1d92993c7290f654c962c385910c2d4c8e8608160a64317c48804e1b893a386a98fc007002604da98ec00b0f5d490e9218796a637001c3d747d58faa1eca505c4dd09de282a506ca0d137a135c50753198abe032c0e647258e4e1c9298bc5f121e14c562dc87aea62701c400880b487eb01341de407f80fe17ac1fa53118b760e6a987c4370f5d4c36089866905814c2e01d8396a61300fc3d74823886e0e5a3c2c62105021e1441153078cbe0aea982c1ab21014c0e35484a8a603021412a52ff8b7210cc1c952fd879a170402183a2a5f712bc8a152f98caa03fc23352f7821204da97ac5bb07330f7c1cc52f38cba455a978c04b043d4bbe3108640a5b3137496c446b88d6131a925c66724954bb671d8fb705d63af2927c0cb249d496e0f880c724b615ca975c0af03e606ca974c1830dca14a2973c0cd019e008a972c6a1063d4b8e29992e187de40e296fc1f70af149f60f8927ca5bb07c42b952db8d22050c18352d982821a2c25552d78cda0bf296ac7f90ff620c440d86b90e0a18ea969c61f0c814b4626484eb09de135425f8a66a59f07ac0b6853523a7474c2b7479f83d61e7a95dc32d25754b36196813f0d1a0c1a960c4dd09d22f226f9c5df107d37466e88a9b14d213645474dd19ba237cc5ed52b1a5622a3426f8a6ca57f4afc96052cb8d164af441b87fd0fc615cc964c1bb09554b1e81882090a5a02340be825b0b36008a8ddc5df23754afe27692bea58b0534263522783de489a961c1ef02c94b069608ba109de299a960c4d509ae29b295fc4eb09a62a4a95ec68b0d694aee09f92aea00337144139001083e411295cc111021a078a95bc5e107ad4ad60d9913502ea096a959c4ed09c62e72958c4eb09c22992957c71d03de13bc91352ad82ee078a955c17706ad49ae032926a966309643168b30a55318d406e8452a54f465433852a5808204da7a7c24506b60a947a752a3810a4a862f98258a53f1e6c1a3529d82ee450294dc65f0d054a669058183192a0d5a94bc1d923120d5a3cfc16b0da614d41a3879f033143ee0f4873f0eba43ea94ad09901cd49ee38f81f124f54a4e0a18691039a1e5c182415383e2156407487370e7a))) (q (q (ReplayFast.packedGroup 6 0x25c16982eb1f29025e04b8e6c978f0f4c1e3902e914734dc1e28d2a91430bbc0d84811a4960afa3f8c56701a6078a3e9c20706ee173c88247ab8a6a15ba3d3c8a11146168a2e1c4d50b851516207850b268215143f887d28f471e8c20d84111fa11e8e7e484151f811e2e8468a9b211a13445ed47898c5a168a3c3c0c5252a44aa3b4c0c70c3e111a28dc08f0a3610223a3c08504b51d160fa836a8e43187c9ac460782da17622f5c4cb105a4a0c2b645d983d606622e1c71d257916fe237858b263903fe38e81ef24ee4b6207ccc0301f24d3c2f58581262203fa2c2c5bb261103fe9c68c8d01fe32242858c8481ff32242b28563094e11dc5e340f981f216142c0839d07c2304c61b93870b8503e62df85850b0231cc1ce86070bb20f8407c936101fe16ac01983870f521f9c2c0839d0e4213cc6444721a6c2158438a876881f316042c286070b7e03fc63985ab01f23cf43a382d318a103e607c87210e891d1e2c085850bb216fc07f8c730b5600cc1c387a50fa2306407d934f0e8d1da69688a688e8f0b4c61384a726fd1d1607e80fb18a51c862b285630cba11d2303c6070bb3176461b858516823014614826b18cd181e07f85850b0231cc1ce83e10ac2159430345d981fe16142c08c73073a15842b283e70bb217ac303cb9709ae2e622f5c585191517662c28581073a0f9c07f8c7314c916fe9c18bfd183e30dc5a0823917d916162c28c6f0b7e4bd45f945858b0a300a2ebc7dd105d16162c0837d186e0e7463b8b4107c90fc638e92ce87330e6460c82e518950e6616982cf18390ab6042828704a903fe07f934f0bae0ab4249848719324e4411b8c5c855b0e6463740ff8bae16b40ff83990b020dbc07f85650ac6159c1f88c3118ea0bac2448c7106f6446c2379149189a03e400c80130b26192c2cc840b18da08e45f6914b0602440c15687890b0a0a1c2f58c4287e3175c01885ad03fe0e6408b858106de03fc2b285630ace12741e28c9b18820dec88d846f2292315407c80190026164c325859905a6102c64383f1055a0c0411243f18f161e243d58585070a0bf41f845d78732175c60f849d1855175e2eb934f184d175e1cc8487183d17561f284fe87330e642c591490b7632242448c968733170c1cc8c8b092a11f4644934f192d170e5f985bf847230922c1c5610aca1da22c0c5670aca30dc8ac8c788aff00dc078807281ff16fc2e185c101fe175c5f393770e4215fc2c185808aff16fc2e185c10bae2f9c9bb857f26ee17522c1c2cd18c116062b28567185915fe61780ff0b821c8416c8c6081ff17042e185bf01fe30ec2bf8c6b0b0230cc2c18be70baf08e4390458387be00ec9c245818aca159c1ec83b68aff17042e185d90afe12742438581190515fe62285c10b8603fc61d857f19061b0c8a68c3a8aff1764019857f0b06175a2ecc5c10b8603fc61d8c450afe160c609872126a24e4401a8bef190612142ebc5d90bae466207fc6070b82170c07f8c830d52132438a86c518722a32303c715099203fc3628c3926f91756619804b0f1903fe2e085c301fe16069a78bee81ff30e42b085650baa03fc093cb4b09ae2d1a07fc5d50b0230e407f87210b86170411c8be681ff31142e085c30b0616fc9b88c332296012c3c68301189e1c8407f82ad0f161d1c093938318262fdc8d49169015e04d2093c031024d17562c08c39188a17042e185830b7e0bd41788721181600c407e85d5024e1d143c3823917ce4dc46198c4f17fe452a2eac15717ce4dc401d8c3318c2012c135806f01e22fda2c0cc6b079e30e462285c10b8615fc2c18581223e30f49c187a317ee1c846108035186a106c2ea87a71022181a88fc561223e03f40198f3d070e4df43d287d108ce135c33f8b4aa23f4e0c6098bf718f70bd462cc1ab026930e62e085c31872320c9a78c5917de11e46354c398b82170c23d849518722fba62cc5c10b864d3c5f78477270630f49888bf698734d446094c2d989e45646164bef8aca159c61c915918f52f9e2b2856717de45645f34c458b86170461782370e4130d62bf85630ace0e142068411222a30d2617c5650ace31648ac8c2e8f474e0c64885bf0b8617043908bf70f4630cc88f804d27311e8e64885650ace45643d185c1188a097c6304bf78aca159c5fb535d85de4d729ccc22d04722f9a9cbc107272b00f409b47218aca159c3905393810a09623d1c5f30f454e46361914c858f4e4416382d918954e4662b82cd1891372623f840f1b914d4e8719353147d438e26a84ef14752d060258823806e438a1f9c5b9007e208a1f8c5630ace0fcc1f88b40a71f00fc84f538d8ac6159c215911498e70f241e28c7298074e0c601538b8e461712875c1f121d54e2600c8009026530862b285670b8617046104c81858604d261fc039229e04da610cc8122b230fa60bc68d100d30462f9825a8ed30f0427f47218b86170460b91591841119639084650ed1302e2b285670b8617046059159182131de2b0856509fd30d62b285670b86170461a915918ed486e8ed815e98fb031c0f8921b01d131ae2b285670b861704618915918d530ee2b285671876456463e538780724e160258074990715942b38c4122b2320a63fc107057d30f62b285670b86170461e915918fd4e0e612826b18c94d062859340a703197c08382f3057d) (ReplayFast.packedGroup 6 0x136626c84db09e2139c5e644d989b22a342668a92a84334cc80383d320a9507e6108dd0a83b171c1db541b8b0e506a7bfc2cf1efd4afe7d28e3705ae3df272fce5f1cd610447284dd1a57e37429e1d3cf2785372681b9007209237248295419820e5062a0dc5890c6d5066973859f05794f9e2ca93e6a82f020c04081e2a82b001c00480dea82717dc12c5411811a078aa07c19f0175503626a8a84a817288c0908a3e9873001c00880ba974730e45ea84e7174550260a693cd063d501e01e80bb003204ca9f6d3ed0e95501605c8ddca807138c29f93a69d67156475987aaa80314d40b68f56a7ff17dc12b53238d16050499186b8a7fb1814599811d15554ebe27493aea41f079c90753fb87be10ea9fcc70f0de210e4379475fa34e070408e875ea7ef302c3cb87910ffa1d4c417884102c2126c35a53f584160c7a94dd29b07c14fc69f892daa7e7085496d53f1a5164b0a85dd0bb1a554fbe8fa8556a7db05b439753eb8b26166431b53db8abe30d436993da98d70d4c6358354a7d305fc12c5319827e1a3498c53e78b3618da9f2c16b06ba44ba9f1c4fb21c14f860bb82b106a94f7e2fb9392a7bb1c3c37853db8fd620329ecc717034204bc97381e2a34b17b430b47898c621e2273ad1a502bd396e73a84791cb54f5e007801d01754f5638b90af02654ebe08f866f275d4f4e01e8132a7a3130c25f814b07754f3e1bd8377097d4f36105837b0cd2168a9e5c1a301750ace159831aa7930ba478651a789c607bc08e91a719654f1e1df8055063d3bbe36981710a210f1e77783c71dcd059e08f8166a78b047c2ef871b09d2059e3378166a787052426246bb8cba1a0a35bc6bb0df61ada9e0c2151c3117662ec856ca6e313149b884bea77f022412c53bda27a14b29ddc1ef0a7a12749d353b9a0aa401c1e2902a8f9730d43e58c36a76f14b40eb84c6a1bb43749614a9f823e047454f53b583de04fc9d3419b8142066a7d6cfb31f5a0f147d353b38aaa1bd29d8c54d23f14ebe99186b4a75b1c742b953ab8032004c06f53a983fa13d485c53a7a34e15b29d2cf6f07a63d929d1c14d063d4e8604e8dd8a73f050c255539da73e4e7455b539f823604745a6539d823e2b9a9cdc06325754e6619d86c6812f025c7808e0705ae3ac22ecd10b0bb14e366ed86ab1bbd4e1608d8160a6ff1c7c9ac4ba5a6fe2e942738bd6a6ff13c42748b9a97b72f6c77e537da1ba05929bbc3ef2069321e0f78c86a18304fc19690c11a5518ee38d863aa6e3051c239536586fe150c6e041af803205d40d74bdb97b63b7a9acc13f244d4d061589140a67b02842a092d0a63b04fc60552d183d6472e1af91ca8a4b14ac292817d22794b2e38e8e1ca383046c8e044ad8d1612b270ec1ef1c394ace38f8572a56304fc0b052438e3e15aa8e0c1e7238205820dcc1b90e95387696684ef248534b670e8d2c9db70f4c1e68edaa533336c76f83d31df9066e08d819aa527135c5e55277a15e053a935c68d065a1ae2643c71f190e15ca8edd1db02c1497608781e2a18b1a3409f90c4a18343040b25251830605ec239522b89de1c740b290c10d6948760a6831ca42b004c03851c789da4b728ccc1d1098945be0e890b883731e44183419da57211ca0cdc19b037206720b3c6bb106e1d4c0b1c1670376058a89dc0530449136626c84e515093bd6850831e9dd33ba46b884131de938c638e8e309043116407f477b8ef620825eed13b153a2f5c2718bdca2db060c1ac4d1b9a363bd4774840f1e1d45a602b9102a12f014c84b50c38d1a430c62051638cde047c2748e7ca27744ec54c84e1151544ee27784e917a534b66a28d2d1a4544a661c92b09ba7181405083ef1ba50fc627783f0978f39645e38e82a23f096488dc009002201d2879c04b00920c7a866c71d03de13bc2b950a5800e4d9284bc30f0449423626e91fa9fa31e4c96d47b98f7215ca7e0d1a70ae53bce1cf84ac832705840e081929dbb041c15e4eb38da6458a73fc019016511d695c84749c6313ac6b3d3790ae534ae34686b89a37346c77284151db9346e208841b1de5326e17781ac993332f42b9480990121ae231dc63b0d7220c440c4c878ff6321640d863a9907320c76e84191ac5320e20f84111acd31e604280b698ef4cf40944c7582160af2639c1f3035931c602683ba98db004412c4c6b811a09623c6c58b0b0e0c243c680130581319e24490cc98c315749494c5d83de4972627c4d5259531360f7913a988b07b490e4c4383d244a22a2c47f0a8917ae29885ea988307b49354c3d8dca4a623efc4d50fbd1eae0f587aa8f1745b43c5478783e21e1a303c5350c0d30ee078929081ff135407f4389805e0e2261cc4ef256530de0659250986b05c490a48418ab22102619c36721e50e162da838488d71a6c2354a4383ee290a591c54b16451b8e371916e805b0db40164c3181a64362617c563212d0e1601a8384985b00fc21591c696c307cc5b04c27809a0f748524c218d4648aa60fc65f05e21a0a605c68d060930160bc85288cd71c4c387866b22d52ffe02a83b897fb17d42054bf78b8e0eea5f7c05103c52fb65f68e31059a382a5f6c2e5059e3aca0d7c137035d2f9e0f980cf03c52f1e24b849d1cfd228e5f388a3178e0f3480548a39146347a5f3cbe71146346a5f3cbc71fed2f6e1e28eec812f)) (q (ReplayFast.packedGroup 6 0x1ea61308f5a871336c42428db887071c3c379947500da4f9c1ee806b0bda0e0c227842d0c2e162c1c493d505f90e2638794352686259a1c1c70f0de651d4036806b1f564f9c1ee83df07820b0c30c871328364fac8d293d5081a4884216854b05fa14040ce943512ce1294263817f027a0d5c1218e4907022ba46b187a90706353c7018e0f1c2638146fc85a91afa0e221c1c03303160e0c6b28d591afb4e2c3d247a98b6a0e1413587a91b0a204c9988d7d045a37926b1cd6303163852574cabd154652fc57443819f963cac2d883811e5e1ea4a4a8ece9c933864a488e491d0608b48cb4fe39ab209947424d9384d6097c754822d1b253a66a648e989e5f00d41c387a910264cc47f1822d1e5d3a0e83984871d05532e12f826b1b19532612f826b1b153926242849d1c9208b473954919c32524470a822d22ea40a2a45ce49232f522c7094e49890a127470440a39f9638640518485093a3922051c0a329213f2e7f98f37045a3b62795cf2b1d8e028e1168fca800706340948003014538567008e15045a39626c2cd851ae608b46fb4d7b9dbe3ce4116900a9ac735ec6b1822d1b8519de2d88033093a465c33b4ded81e251d26c8cd911bd9531e0fd911ca98b17241105293a5262a2ca61c4cb15214a4e2719292a3731c7c8dc8640a9830ac48b8546fa58a1402a01d403240f098c9035403a8de35a27bbc26b1b292a4e3878a929c7b07ac08e9402952717dc9ff8a9327d136466c88ea104d235b26f6cf771bda09847854cf399e63d2c789822b1a9133ce71e8ce1045a33ca71ec2391c795136387944ca97f1a3410a9454a74f07bc9d354bd8e1e1c4c9e1920b26e152eea0d91a4a973178c2f08bd69d333a641328d62a79b47e49e68e189d5309ac12f8d74994b097c6524e9f9d523a642428e9ea30b4614656549b8e1e1bcc17e949b0aad350624b847f1a8151d6a3a91e8a96f35bc1158d80a96b07e41b554b38e1e1bcaa54d4a929633284a57c265199d52b621994ab8b724692a52cf1d294a0994a5354a999460984a4b4ca3994608b465a54a79ade08cc6ac54a59e3a08ac11c82611b01528e1bb837507c951d62e481f928e952868bc8f0d108645e423c8f06a93f16c478a4e3d9d2608cc7894e399c72390c2428e3c9e7b03f42438f3ca93b0bfca2b82f8a93747d44b354998b5e16ac7894fb984be3c727d5c5c922053ea67d4849d090e3ee27d4cfab09123ea2665d499197e330c2428ccaa933526424e84871a81526669484891a41522e2438f06842f002c10b53bda9164ef42ab549799fa08b4672549590264cc2a49d4931a2a33541168ce8a927524c76a82331d11524e11582391e6552467708e0109123baa2ecc54103d61762a47c01f0416523609982fca9171bb42ab852d0212044c17e548989ca3eba5cfcb9f09a229a2a43c67f0a0d521638f91a6a90734cc11c8ef8a90334cc77c822b1e8151fea3f8cefa90233bc66d5481845e08d4746547f9f663c941198d0aa8fb087c8f44cef845233baa3dcfa71a160f4c7d95479803e082c8b881849be708546f954778cfe1b12a3ac28f044251ce19b836a9777178c2f08bbaa3d351c48f44f1d9e3a08cc11c8e849e3b3a941158f1ca8e351c411982391d1951c677e822b1e854e96a3893a519f551c6a38825f253151c66888fd907a63f0aa37c2691d3936461318d90817b112405e4feb9eee097c7f55435841650d2894cbf72252004c23954338066127485f4a9385e21bc2392c6692865011602287250b89136626c8a92a8db1c3c37a546b8e3e4d5a64dc1eb193551a688792489ec714d45d54bb99ec62ee2a11c71f28451e763ce878124913d8e53b84e9175936de6db8f6304c23b5aa33cacd09c6286aa32cddd1fb609947b854638e2e518695c846ea8bf003400d80baa847181491453d1848a49225d0d2b30bba4d5a5cec5dd0c852a4e5499423173a13445d051298e26171c9e8941c833b1c5c0ce4e719ce2121472b44e5a2522e8c5348a8909ca2a6aa2ec4c51ba1497692e8500a8b7490ca2cd1b70c7d497692e8556a8af041c09942b5a7d20ad41058788856b0ad49f45455860e511414054538e3e48a2a28c0af0aaa2834975544f83ce4a22a26c6f305ea06d2a21c67f0d8d2f365e684d71519503633f86c8815b503454440a7814e02b40a253e9a2e24fa48a0500383a2077407b50018e2e259c85782fc9b8b0ddc1ba83e292cf259c1604c998992510a413c71d09aa32642e144219b8a40044138421083a400aa25c4f1188151261f78dcaa88f0e9426351f98cf60bf22a4c54923f151163c08794a8874f0c6e854418a6e4f6aa1fc4591cdd50f61728e6ca8773ecc3548fb6a8733ebca1bd0590d564152a1ac9670045359e38e868b09aa359aa19c11308e546668cc90b8a86307c471843b1876201620c9c1e70236064a5d1d129174613c42748b98a76f401c82b8411206d49763878713276d326e0b585d8934705dc64d835492cf1c5c085925c8f73141c7d743d78f720f5a4b0c4ef09e22582456c967134613b445645978b2e167431b53e786ee4f9a7cacf95059a3c02a17cecd1f020b547ee542d8b720f92a15c4af07c950a62e383bea84f0e9428054258cbe0af29f3c37927ce40ae069844e819f033c02c43cd9a6640ac1e69054a84713a426e8b969527299453384cf14d9) (q (ReplayFast.packedGroup 6 0x18a4854546b8db21bcaa32c0d308a551363898449098d50d61e08506a837003400f8132a8130a1c23553e780760fa29ecc5f10b454f563238718a79b1a5c362526b809a49aa9dec01302654ec61ef8076a7170024037535b810e00f405b534388624c7604380b6a62700f499a8132a58301341f0529384f60a82947c0f126251f9e026857e8f671f9c3d952738102021c854526b87b601d291dc43701714436314910d254148762a391eaa3e30854695823d0ee220e28eec6790cfa1e228dac6990e31430e27890c2908f07b40318846a32f13c4935438f81220e3a66cc05719b13b6e34b86c69d5f18a42bd81d308a538ae006801b016d335e75782eb05aa38aa1e3ccd71db60f1a8beca3300c6275a66cc5cf0775335e66f8cd7078a33628b4c06900ce26aa8afc69f09893abe70082d71d5d41e692582ba8cc319943308718a0e71a6c38c8665098d410e2408ee09e0b1214782502f83ce07a44d8500194c2018c4f9465b8cb6196438c43598db60d627fbc1e923e13f86096812f23013f7e06591b498bf317c0f14fcb8c4608543ff4fc98d2a1a4c2d14f85873a4aa27b5c5f30e8d3d0619e87449e63462c34986790d8d3cbe34584dd0d713cb634b83a52166077422944ad828213742564f2ba37e43d2794c1ed251d3c9636c86d50e1a13e4362867d26e20eac8824ef5867a510a764c71f25b93a7e1d292a88d631c6c96e87f90ff620c440d86b10e0a190a74dc321224d3a6633c86c49d071a5c2624e7589f615da722c12f016206d270fc5f1081538562e587189c2711fc24b9072978f37a48ba8bc69c0b48ec18f4e03a21e47725cec71b173936e66dc844c9bdb19742364de99d0640a26f2c073008e01342294dcb9e263a941338ed49b730ef402890a89b6f01041ca4d9b8e1e19225d0c71b174104ae0a68c21219611ac77a40f981f23242092c12b000204926cbc71f26b5363e263814903ae07740494d858bc218fa6becfa7079e3eca3efc5310fbd35ee2da949885671a741594d73865a4c726b6c6d9276135ae351921c88d7173c8b44465828e11aa157c37308c9081610282ae8f0b0d9c3c24d6586ce49ca6b1d46b25652f367d98f25045a3af25b1c71d0add2ba680d8de90826410a549c1ef1ce9000e00194b492cf3ca41168ec48f5310746d0478b8016004c03a47178f1602b45e68bd4815b4b0405640038e2e000c3158a9307f251d239ad4031b6d1c5e32380028b2f265c4ce8459131d000ea3a800305322a4c1fcc0f1070b500ca324381a812432a051c0a31fee0f2480540a3879e0f0c8174045a00e10746eb4003a8ea011405192210e26000ca3b911b05324a8407884e51aa5028e02280030bda51d43878713234a162c2c6858f0d020a640fc83372836446c07880ef2542028c79d89a3081206744b38b6309860bf40978148814743840519474856b3be47a0822d20a9028e39a949a808b000c2f6947505860f04870806b00da0a640fc833d066e4f9c23380f101de165c31883f90dda52b41f083a50e2e103430a854b0aaa0ad4a47873528c64ffc3c480450f160e141c0404581461ea46c98e0b1ada011474747a985fa4f34a50917d045a41e238bd47500064384035806d053207e419e833727ce03c4077859707f252b41f08449074a1bb438791a50b16163c38b89a312ce400417e814f27b11c5e8d2858b0dda17b4387871727d250d40bf93bc8e2f259c800948c87f318c42f6870f0e2e1c4c379944d0d0219ec30b82b50b4620f400d801f0f52053c0f1947907f214923d4c3a521664dc40eb8b228b2f119c2f6870f283618dc9f585970c2e171c1f094ad0de65134a5e82f105ea4fa49ff8d530f161ea45748f2d045a3b326a9cef91bae09847b54bcf8ede1d425b4c3a5184120a64219179092611e473b47b5a5262f4a3a4ced503f736d41308f6081473fa4798822d1da1000e00180a30dda4714a4340a38bda51d4001911b1052488438786f30a8e154c0fd87b50532119c6f682c3067a0cdc950861701de16942c58735033a1d2405194b90f533f647a18ddb1cd201160c5804481471ea405147498e921ea45b48b031b2608547f14b638c620fd48154ae99b263a741328d688cab3cb432a8ecc9053000c19e85068f6b00ec3d847ad9eb609846d7474981462ba239ac03927a919561168fd888cf012c7d54389881e372a1c1c53b0a822f3a001cded28ea13242f682c301c20f041ef806b07ba0a640fc833d066e3eac07783830d0219ec37682f105ea4694a26857b27d2103421e850127fe12943da838900060e166c98fe3008a0d7c5b1821515fd011655e82151545000e795836d00063a5c7678dff1d923a246b0820300f603f40198044800700d41c287a50f5a1f443a487350caa119c7f080031b61195670f82611aa5119e07e84670caa3e140018d9a8f6b1c5c259819d0a3e078a1c4ce0d1b26457c1c482611ebe126470f43899c8a3f242418fde870751d4077806b05323eac19e833703f20f741ef83c11bda17b419082c30e1e1bcc1c18553134615542a6850127fe185c25285a50b1606741c48ae91af6364c7f187b5005e09941c38d7d1d351ed66b58d851aca4cc42e287b510512ba67e58f2b1e5e3b321c4c3890f533a643d48e9f04ca35ac2428d728f5309ac12f8d8f090a365a1c4cfc307121ea476784851db1) (ReplayFast.packedGroup 6 0xf746ed879514fa18a422690bd07da17fc21147959fbe08b46b4478f9366299403b806719611dee8f68573839226cc0dd8a1f013607a454485730ff61cf491e8775853628b22b9c71d0ae6537c2b8422f845e08cc35c4303847252da13ac6db0de9072614c81c9145a091452b8775053e2a2c3108275151a1c6c0e4824303f2530436d917106d6292c15182f10642085434686f10bbe0c0c2ff8c850f291dd614f8a8b04ea2a340dd8a1f14720d8410682ed8bbe3b5213ac1f90dc20a6451c820d0376287c1b081c9048607e4516824514ae44dc8b8836b02f60cec15e8a4b0b2608541108e8883930a640e481f904ea0cec1b54275951a09d42ef82ec84eb09d40018a39041a06ec50f83611da90ed61d2902a84eb2a3451681bb143e0a7c54586210bbe09d42b18561150e2a2429a8d9684eb2a340e4829f1516177c38d8a2d0c4207e40dd8a1f06d60cdc51c8361041a09d42ff83b50db61c64378869d061a1a0c2c493e8876b072451686210e36177c0dd8a1f03f20dac19b8a3906c2083413a860514e2488454485ff14ae05ac3218d97102a14bc3cd86f50d9e0d1a13ac2750ef618f20e4c1c905db0a7c54541c9949607e40dd8a1f03921b8451c83610646083440b83b50d0a1c143488a8505da1dd410a8281232208f2176c565113a227c2f08a6509f23c9438c86c51d324774336867d14fa0bb480e878f28d228b240bc1f90dc228e415182a514ae1b6c8a0917106d6076c046829928264a8438c86bf0de10ed60e48a4b03f21b8451c8323076a1dd614c8a2c876b188410a944505010726546871b14961a3414c8a2d0c4208542ef832b28aa0a040e4877f221e1e1441888150d9e1acc31e866d0bfe1bc213fc221043e16446364279a4f6479c53e4273a8b244aa0ddc1f506d606ec51c827313660a6414f8a2d1516359c310827914e2181413f8a57272e14bc2a98a890e3e46e432081bd23ca205213fc621041a0d6c13a87750eee443c3cd881705060a040e18215068e292c37c833b0c7a177c5464279841a28b42aa80af25d644e484281db28225382139c1bb147207d41b58279053628b4106827314e2184c2aa93970dea1b5c12b94e084e7031404f83b51ace08343bc878304e60a0c13f924906b6186410a8a7d14ae292c2b3929d061a437a1dac0c50e7e039c0f883b484f32a2c0dd8a3903ea09e45388555272e295c1ad9275841a3b3213cc1bb147208340fa80e1240e2a1c1b5809f0c0a09e452b9261272e090c297855304ee2a243bc81f1246f1c7c93a4279841a0d6c13c87750eee1e6c40b92370c7e292c2ef833b1519481e0bc8d6d0a9a43e40d881b31b1f10c49ad4d67848609149308a56837707d41b58321066e3d045258a8d06ca1a340dd8299053626cc54585df076a07c4a188d6714ca2a146c78e9f14f9363e2ac871b0c3e1c84321852f1032205441888070d661b3c6b2c66d0de50ed68de8a888377359451681f506d6538c52b8245066e292c10a8f41151a1a3419081bb13660a7c545871b0bbe1884a2a8281027a050c3bf910f150a1db440a8565047a18f4a089206837728b4a718a57048a0854346832101c20314150827f0efe1e0c3c988310ffa1cfc96d8303060e2a14151813d03761594a0883b50a5e154c544871d0ae10ed675b83b49acb28b40fa836b29c6295c1228337149608547a08a8d0d1a0c8404a8d651b1e26ca6cac5550ded359610a8f41151a1a3414f80af151629c438d86210c0a51540e28d649b1f031413f877f0f061e4c39f83070376039a1dac321136615940f18175076a025481280e305fa019c33691bd14ca2a2438e927d0d6a29f426491de876b05e40ba8173113a227ca018d9505fa04bc0d080230dee1bcc2f786130c1e1c3436a9105081211cc1da8d8e9b2b0bd40da85550dda29c404f8d94a82309540449410a9c71b6c930929d13460bc495186f0a9c3498452b835b048a3a5aa22d4450605537e27794dd8a5e150429a8a71150e184ca5c47ff842a031431087ff242e03a2a6dc3371ad5536619e867f0d99535e19d86990d9547be197806303da046c8f78c42a9ab13b42b954d38c421c7c9ab8ec8a9a31c7c912d2391d913ea60f492249c733ea471c549fa93e377aa67c32f066a12a259dc725258924461ef8b3a921f243c4888e7a9133226444b8022a99b177c11f54c988b24b623d1c7a31fb546be8d78ef0a93f403c20f9064a71717c42045277a4ee078a70fc43d1c3e110a7c6ccd71f1a0b4c72e501f8b56527a6f3c4790922379a5dad01f27162ed42688a7aa717133c2748a72a03f29c45d484dd1761405e610846b1ad53e5e34c831a9cf749c40d64e5b9cb639ec80f848720d1396e72d849308fa405a71ac011271536ce3768db29c5f3e5c71a84851c5d3e5e24e84871f2d4e5e94e8177226a4e5c0d851538a72454aa5fc697097d4fb69f681608c6718cc38c51d383d6474a0c0c547027505f60c0817ca97b1b749ec852aa9731b6437a54ad82362d2aa50c33b0e89526619b91268307060c90884712931526e0c194998dca0d529f3d3e707c152561f28506a92307440d6548f8b760e4aa46c1a102654f661bc85b727b14f9e9f387ae82fb05f4011548783e64472861c32d218551e6226844f0e260774263452d8db214b2908c18324211b8619e836a8dbb1b7437085a2a8eb))))) (q (q (q (ReplayFast.packedGroup 6 0x2f1c2bb84f710e64554427839f00d217846974bc790e221a443b8bc7205b14fc2988853243e21d25e3c37506ee402481683c520b510865e38420878f0dd41bb891d078e2592a60d4c1134a1c7c4d354c18e361c744d043c7841a0f1a5e3c745178e0cec2d094c0978f061c87d859f0042005c2c683750b2a003c1bd94c1044a0cdc8aa81370d06332c7068239178d53068aa91e8a96f104481c4421803a003c05984209227241c4898887018e0722a34c8bb258a233a210c37906ea10f42105459867a449a652cca9194a3282a22c71b0bbe211a78bc37906f63c5a9e7c61f28a51086210858d0b360a6c30b442186ea0de42208421118a008400b801d001e455444c80630266327a692c8cd1a4a23029d6c01d001e02da9d1c4f9272f1a5c9e7537d84e249f29adc551003a0dd40078379016610f25d0c4eb1741200e27d8802a53f1a5c27b93cea0cf18d41bb837901ba11527f8c1d703a206c27afc37706f218a422a4f0fa0ce406c24290749d4734fc7f88f5f04c63b4a69fcd3f1d463c3a7bcc37506f6419c80d84871cf134fe12f826d1ef1349643f83c1002e0dd4007885300e2019469f92791a4a121c6635279890611fc65f4d3f86ea0dec6618d3f0932348290fc179243d43ee4668915922a46f44c44915a4f224540bc898721f621c41ba8379087a25b4299809f1bb143ee93c837506f20a7c21e858d0b360dd41bc90fb12d949e68f58989012a24540bb894106ee0de493c8871253e0a6c479824525fa25e4990c62908994bf693e921724914a7e48a81d924f221c477491eb131207c404a8179130e0dd41bb8379131e1c7c227897925c6187c4b6843b0bfe439293cd1eb131224540bc89870b1a166c14f80af131e25b430b86050a664172774c37706f20314063929e922b24548f58988914307d44504915a4f2245444f92db03de4b7c7a08ee91322045c19a871d1f814b6e27784d725b6264434b8984a5bf0ddc1bd813f02824ada96dc4c909ae4f3c4c250ab81ba42aa450c8a10e894ade49692c513094a7e4bc90ab11e549fe36d86f2a4f30b0c010800f026e3ba2929c173025a06c28f3c66508d9479627c93cc9dd307d40d84c8399063ba28e1cfb71e020b647ee519f8b6e185a8c8c6d908e5448e38c851d0f1d44263758718a1f7185c21050dd82d615041af80a123a50f5e38f85dd09d60f5a86bce6d090e4142571c5330a8214f45715033811e102a66bc5cb0d2e0fd222dccd708b53ea62f685ef0e313e36277813f065a4b0a1c0c3ab0d460e02795d39d144a04845204f0383564b7a089c5a70226432a771cee31e06121c7054bd989c62f6252bc14714ad3c3632e84729bcf1c4c3654de18cf219f42d14d679e121aac7864c858d2e1a8c19f4c3d9cba123472b4a8d9bce37842428dee950f096412a85fb06a929f617a813494af1a5c2614a4b88624c8244ece0f059e3ad240bcec10d523b12401c54f0aed1fb626e814126fa12b23e8c4d5066a050486e84ac8f9b18a4a144025872a00941c947b783d614d42b8472b8aaa110a393d2b30ff21edc95b45fd8bc21c7c2768f2a8bd307c49d64125a33e04922d3c6a32745116e7c68eea80f70e94a324027808617041b980270b4e080c03d85e910061d94393872b08b64bf228cc5f90a321022048c0910bfa09623c7c66108e51dee3e884688ef30b5417382eb1c511dd62b292528e434a7c3aa4567a4960b02222c54327c906ee1f786d302e230d40dd87ed037a1f342224513851a440a13cc1f3036103ae06991df074a400c1f1842b2055039607281bd01d507261b2813f0ec106ee2b892830a2502b613c8a8b0eea02b43908a8904f22a2c0dd94dd143d02b60e489b30376287c04d8721151202b454681e90ace29f493e87370e7a443c3fd8fcb0ada292c26494d68acf07244d981bb143e026c13c8a8b015a2a3444e889f0ace18a485e86130c1e182405c8fc90e321bac6ec4721839226cc0568a8d03fa40cc0dd8a1f013647b405c878e8ae713ec2be43ff8e020d1213cc1c921ae06ec50f80ad151a09e454481fd0dc228e41b0820d07fe49fc53843ff83fa07244d981bb143e026c0568a8d03d218143a08a65238613ec3bc85790a5e43ea13cc1c9136606ec50f809b03d209e453886050a82448c93d87f714fa1f1493c842284f302b454681bb143e227444f82790a5e14d454385630db215cc377867d0cf2407438c86971f920ffc29245738376287c13c8535150e1b642b181c91366026c0568a8d113a227c2ff860d0c2a49ec7e48a7d0c6a1c6213cc1c9136606ec50f809b015a2a340f491d522460d841af87fb1472295c39e867f0db649f437986f114fa10b422840ad839226cc0dd8a1f013615cc545877b151230f42ef827923aa1c84875827306be29f403385ff14ae299436d86f11d3e19b405686b084f315cc5458c3d102e29c40e489b30376287c3bd8a89013614bc29a8a8704f21b642ff86f498db031c8844c3d902e29c40e489b30ae62a2c0dd8a1f0ef62a2404d8a2d1f521e1c52b852f0a6a30f45434817839226cc2b98a8b0376287c3bd8a890c0a15043cac5df04e51dee2b98a8b039226cc0dd8a1f013647b405c85df1bb515ce0e489b30376287c0f4809b0ae60a6c516923d0e721f1439b910f0ef602e42be91eb0a5e1e546588ddb047235a23cac78f14e2) (ReplayFast.packedGroup 6 0xf8444a54ff89924e5ca7f84ed09e22692a7fc4c9272e22a427588ae930b53fc4ca89850992167c2c6859b0b2a1e9c27484e7133225749abd3e326ad53fe4c2859f0b1a166c2ca94feaa0f23542aa89728fff018c3ff550589ba133c44f5503a0ce23caa80c99109a222ba96dd50113124b6c44f55018996134445454ff89c61e9aa7ed15507c553ee264837706f645be8b784c09eb30c841b54ec59d8a3d641308daa987730ec6c84f7983b61c626e2c37506f637147bc848309324042730c2f5026d37161ba837906f639547308e6f1cf2142c23f8dc4a6ab34b400b8375001e0ddc9aa43198d320c62a7cc30111e53ffe00287c307ed39f61e08d2d002e003c03a4dc59e2e261a45bc00f081a22da6dfc2e705ca39f2574cae91b8a3ffc20b8dbe9b9f0dd41bb83e09b8b103c20e8dce9a5b0dd41bb8d2d1b893a3e38f809b109537166e285a1290137167478dc51a8a08dc66e4dc59b8a0cdc6864e8f9b8a0cdc7d7823504763c226e2cdc529f20c048bf8e8f04663c22a7cccdd1b8b3714106890ca9ef188430f94f591da419c4b554f38c42187c4c19067120553c61ba837b22f24084a77ce7d090e41aaa76c70d0de153ae00e859b29d3096493054e78a661f2aa72d295003a0dd42aa80af1c3d4a562a58f16a3570ddc1bc902a9b2f184c6cb516186f20dec2964829899220a2897c1f101cd15c60f892950ae1365e1ba83790875320e9eb90fe921f0ddc1bc932086030a6418047d78a8e3c5a220c361225d10861ba8379015e155422043018b3e00842108d97121e0c048b082bd05361f5c2c6801d0b36003c94e855504b6185c05b8384916f007405b47d7853645843eb852f003a003c45b88d901660834641854f11aa44ac3fd873d29ca21fa641c58d0b360dd41bc88c50c2e320a8b0c29b22c221fc3eb81ed0a5e419c8b088c711b246ac370806311ba46ce38d91b2a9cb419c46393c5818e4a028b0c58d003a166c1ba800f06ee0de42aa80b70c2e455487f83e51146255a487cd9708421f5c297858d003a166c1ba800f06f2243c8b093c520ce0cdc14d836b235707b40fa81fd118e23548d588d8a367031c30f85df236545862108d9722c1538e1888224a9c307c48dc490f921e458643f8021002e163400e859b06ea003c1bc829b0aaa02dc30b90ff113132ee43f94a11115243e3eb858d003a166c1ba800f06f2243c8aa916119760cec9e2c8bb0536155405b892922c7185c87f4cbb801e00843a288b70262018c1978cbb19a60b9468451618fae14bc46e91610aa60a6c2aa89a52982426c4bb490f8fae0ddc1bd86a729c24b1448788b70666018c14d88d9278a2332487d1550d4e167c01080170b1a00742cd8375001e0ddc1bc81f50aa60a6c2aa80b70c2e04dc341850121fe0f84451890f22c62e3aa70c8bb29bf0cfc3a254dd8282135c91354a7914a4844448493786f20dec49b921112bd365e21087d70a5e365c14d94dd030e007400780b303d2419c1bc837b0136537c4c089a124fa1ce439e87570ff64b442b8894f2982484419e899d123a0d8430343038606529aa6fc09b20ce4554a6f8063113622a493e90992255537e04d8ca1194a0a1c65154dd830e0a6c00e800f0166365c3eb852f20ce166c1b581cf22aa5374454809b28e6018c8f78ca7194a246c194825b268224caa6ec09b29ba0d841af94df225643ac3fd873d24fa018c44d54df915624744a780632682329c1948934a9bb026c8ea8ca900c622aa8d5c0c7235644aa904c1e912fe252c45489890abe031c1b1816b28e64824944547386ee0dec09f814126f324cc9628994a09b25bc0e48dd3a58a24a26cbc1870fae419c00e800f0536153c05a854f0b1a166c30b854f06ea0de46cb90ff12e9365e04d85470a9e07a42978021002e00740078ddd0c0a25b44b8896b02da031c07387390eae4a2444c486786ea0de487f47d7a0ce163400e859b001e0de443787d710ee0a6c43c855310a602cc2a7854710da185c6e988748faf1f5c14d88788faf1f5c42981eb20ce21bc297861f0e3e15c43fb87fb0eae206c6cb887b26f2219c826836110be1b6c33f86f1274f17fc320504d86f60de4908887502da07ac297904ca6f307ac297816b06be41360cb8871023a213a73ac863258a21ca6cbc52f0fae214c833886f0c3e2f1e2ef8d969347073c1b547d7a0ce21bc2af852f0b3e008400e800f03ea2f1c43183651cea21ec38e868d053621e430f902d0fea201c36787d710ce05dc1aa82bd0aaa1d1405b89a2a05b433442747d786f20dec36786d30fae21d273ac29b0a5e2f1c7a0859f00420af4833886f06f221e430f871f0aaa4a746b6886d10ce06ec43a4bc7978e528443d4bc783ea2f1ca39885e978f0ddc1bd92c510e61a2c26a871d06620a6c43c85df26f215aa210c4210536419c437801d06ea003c1bc88790c3e2f1c8268e7510ee40b4431833b274e132442781ef28a617fca11886d08821d1405953a7a05a218ca6b904ca05b21e45e3904d1cea21dc38f902d26af45546e2502d9cea21dc2648871109e40b409f8329274e4d5c08f8f4110bd4d5e4278853234e21c2826c87b10f2177c43c906710de41348f58876a09b21c443d871b0c3e13848168d2fa6ae15aa5e3cbc710f621c443c88690bba0dd41bd904d201611fc82d4bc790d221e4833886f06ee)) (q (ReplayFast.packedGroup 6 0x356c1158d748ec314c4299896c8e1706ec0138973131214dc18088fb121e1f2c4bf41bb804e0de41ba86130876155421f801d001e0a7c059402786fe0ddc1bc837b2982009c0dd898f134226743ef89970e160c0447f862328f22602385c37706f61f7c4cb92c5126a1a3436985590a620d8c4c283791d66201c46c87f5108207c4a3c94e510f106ee01394c1130a06ec4c3899b0e1625f483391ab11ee534443a470b8e16443c30f830111ee032c8ec470b8c3e26143fa881519663b244688875274e10820ddd4c106c60dfc1bb837b0ab61b4c0dd937913124d5c403880b0e1620543d087810ec221bc49992c5132a116443d486f8ab653049ab837f26f2201c40a874b1312261443788a9065a04fc907487ba2a621be206950712fe0dd41bc843b0bfe4b4a3f5c459273d1d8683391ab11f621dc1229124837753040dd876123561fac30f887a8fd753041bf837706f61fac43788af8d161a3495b486f86c6261475988cd0aaa24523f5d4c106fe14c42ef89851a5d1d86369855b06c60dfc43887df1cea1a343b088070fea40b23b0c61f0c4221bc8338856837705c4369855b06c60dfc4c281f11d921fd40dd868b0bd61d820ddc1bb06fd1d86403861f0c42540c4bc41bb930a3b243fa855b03761d8434688070c3e18844bd906711e91d864c294d1060254320ddc9851d9220043fa81f106ee0dec0dd880d100e1a14263813d0ec2031406387ea901b187c31087eb9256419ca8641bb930a3b243fa868d100e187c310830106ee0de41bd947911dd009ea60836306fe0ddc1bd8953004e25b44b9897529ee25c443687df0ab214c4369912b120625ba013c37f06ee0de41bd81bb115e009c4c789a1133a1f7ca3c8996804f06ec457906729820d8c1bf80270ab61b4c4989379131223ec9ab88770e16203429b80c50e7a206c3f586412406106407381ed115124c6369855b20ce53041b1837f130a0ddc1bc85330ad61ff449894fd101524c6345868d2a1a495c73a402786c60dfc4c2837506ee0de41bd8987133623dc49888750a7a15642b580c529a618840f887870fea1fec8dc910f100e1cf420c841f05061b440748ff5004e3ff20ddd4c1130a0dd418089770c3e06ec4c3899b11ee21d429e81f124b61e1c8dc809521ed25de4d0899d29ce23fa4a9d1ab115e254c18089770c3e188c47f4977a98226140dd89871336267429e92430ff6206c936493186ee0dec345868d1261254e2af94c106c60dfc4c2837706f625b44b9897529ee25c43ef85310da625bc9218903a58a1fd460b89288377240c29981ba92070d8c1bf937928822622457d4c106c60dfc4c2897912fe26044be85590fbe14c4369892b0ad61a343fe880b10f7188418088ee86ff0dfc43d895286ff0dec1bc9211133e26141bf89a51b2e25dc91e89a7132214f492187f50f9253cc45788dd13060fbc8fb81bd2845237683394ea90f726141bf89a51b2e25dc91e89a7132214f492187f50fd222bc43d83791ada267c61a9520915f21ec6cb897706fe26941bb8379259e155c4cf88af18624b8c4c148af91ba4b3c4cf816d12060dfc4d289911b2e25dc29e94c1115e212a967c8dd06fe26946cb8977130a0de41bd921112a648f4a6090dca47b0a7c43d490391ba365c050897690f721ec1bf89a51b2e25dc4c8853d130a07c42b687fb0e7a027c91e890320ce49f44c14d9786fe26944c8837506f2365c4d394c1252a267c29895230ff6206c1808903259e21ec3c3951f25dd4b3e18089032a461fec40d87f5221e4a544cf8d97134e53cc1bf94c1134a26148d589830c8249242ff826704d24b3c21088dcaa470dfc4d28991252a267c2988d97298226142b55521a356260a6cbd2951b2d547e2ff951e9b2f365c4cf855511ba0dfc4d281eb132214c44c2856d02da0dfc4d281eb132214c43fb8757115e184c1ba8379032a547e04a843eaa3b0dd41bd9005093a4142a8dc54f26b747149ad55199ca2121473648af823a22ba9d0c37b1cc50dfe4c8801d06ea003c1bc837b274254644bb91bd11ba0dfc43d80b5013a43fc6ea8dbd13331bb44b4c4851bbd0dfe3eb899f2a3225dc4c8837506ee0de41bd902b21c2260c1f78ffb206a0dfc22c896909ea2662a8cc54f27430dd41bc93a1087a007400791bd244202ca9d0c991003a003c4bb87d7237a47144cf88dd016a21ec29b93a0a863178c1959430aa2f07bc7e054fb86ee0de4a7d47ab8e3a1eaa993c0711a59239e1b1836711cd22ce06380c5118e419c45947f38b524c9c3f955158c42187c44190671135066e1b0819aaa27079c0f68852a9a307c4a68551180ea228aa87c59f0b1a166c2ca837706f61a2c34687a7258a222a9bcc37706f61a2c3469378a5b7031c06292daa94f0de41bd94a692570ddc1bd892b258a25ea73ac37706f639d2a86c37706f6238c96288f498770ddc1bd868b0d1a51a24c9c9851a5a007461d493193264b14498550b8602220aa84c29f10ed541619193f2aa0311f480954ff88ee394a91bd237103d53f630c844ca9f7034c22a54f586ce0c0447d53578c3e188496dc97f20ce23ea4c2c98525b64d5c4c25397818e0314a7a5357a6ae4e5c44a84cd113d4e5e26884db12b54d5ea82950109924d5a6e7c37506ee4384a7e4985930a13249cb94fb29fe54246e7896309de25a2a84c37506ee) (ReplayFast.packedGroup 6 0x15ac3fb87c50eae0dec1bc9211117e103400b8375001e4b1c9eb80a11b16109413381988e17165c013890f0e16226c1f794a68e170dfc2cb890f0f32158c3b0870b07de2084495470b86fe1c2c2cb479993360fbc4bf476186fe1a344c2871d0ad64aec70e87f9106208ba2cbc563004e0dfc1bc837b0ec2253c908899d10ea53044d087990b2e14dc4c2837506ee0de41bd947913020fbc7fd856b197a21c23ccc76106f60de4013894f242226741bb8799132e51e49bb898090e30ddc1bd92c5126a1a344c288ab027e0cb49dd86b48f330dfc2b18761004e253c1bd83792422267429b887110ea26843cc81770b1a21ec8a087e5983e1d123ccc68b06f60de4908899d130a19bc48e86db253a4f84151893502861fac3f287dd0f321fd41828841064207941b5487b86f6414243ad1bd10e3103400e800f01761d8446c80a10ec20dec1bc8027129e48444ce887b13020fbc43a89a111b2158c1ba88711b9a36ec4cc90fe90f71d841bd8379004e253c90891ab11b2103400e800f06f602d443c809d10f6165c6ea487b86ee0de41bd947890e3267429b898506ea0de4574887126ca165c27a896490eb1d841bd8379004e253c908899d11b205b42b18537081a0dfc4c2801d06ea003c2b4871d1966155c3fa87c910ea23fc61b8981235602d443c8871013a3704243884a90eb0dec1bc9211133a419c97189808ec31d84206858d0b360dd41bc916290bf0dd41bd88748ec3103400e800f017626143b088b701e234b41bb83750aa652523b0c40d0b1a166c30b82751e2e158c01389470a6e1d8442f837506f20dec8209013082241ba42fc563004e3c5c4a3853708b22514302837910be41123b0c40d0ec121c61ba837906f6410480984131bc5217e1bb837906f60fbca3c893c8fbf0ddc1bd8945258a24923cec70d0de51a1629e85371335158e1bf8563131e1c6c01389410d0a53e40c390fb0aa626244c2852f0ad61fd43e4837b06f248444c38c3711ba25e2342c563004e250436d840d0b1a166c34286170de91a162b1802712821b6c206858d0b361a1430b86f08d0b10341ba83790dda320a2b1c02712820dec1bc9211130e103414f8871275a0d04466809d121e51244bc4341860253aa189c979235621c2013c37f004e1f5c94a8f170a5e0c4c1a0829f23560dec61793d70b1a166c1ba83790c2e0a6487f897312d623b44ba8623178d0d060138f170a5e45841bd8c2f0fae0d8c1bf88d5119a1c744c2856b0ff22004418871d187605a44c2887f03de072419a81c50d6a3f0433684892a390c4e0138f170a5e45840b4837b185e1f5c1b1837f130a0c4c46a88530e3a07c42b78801116621fc0e4c55906ee0dec62681c928d10c4e00e8027252a003c8b081690fae0d8c1bf89850042005c189834112e621b438e81eb19664e5c400889908ab15641bb837b189a41321a0c0271e2e14bc8b081d90fae0d041bf84550e3a53047af879c88ab1f7c010837b004e30bc007813306263c5c297916103b2073c36c92950fae158c1a0837f130a167c1bb837906d60c8419b82c122aa34b492e84550e321e743428cb30ff220c496b86b48fbf00841bd8027185e003c09983131e2e14bc8b081d902d24a543eb834106fe26142cf858d06ee0de434194f124ba140422a92c50f3a156438e81eb19661fdc4008757088a244c42f479d90ee02749044313804e3c5c297916103b205a43eb836306fe26144c488711dd21c747ab92df113d06ee38d85dd2185009e01391eb004e46f4a8d81bb02e21b4c3ef831312ea2314487896b060223b41af82450f3a0d1a189c301003a0d040108027237a0614a8d91bd0b1a166c1ba83790afa4f5c87f8617224e07f42b0859f002e00742ca890f053e191c06f910903c60c4c25c86a48fbf14bc013951b237a06ec1bf837706f21c6c3ef88af10f6186430f844d12f122be1bf837706f622ba43dc96d0da6156c1b1801d06ea003c1bb83791016201c9ed87a1102a25e49019067205623cc05a90f725dd1f7e1bf871b0a5e009ca8d91bd03761b4c2ad836306ee0de41bd87df118a30ec43d880b27b61e84463882d28f2233a43dc37706f2186430f844d118d1f7e31c80272a3646f40dd837f0b1a166c1ba837906024f5c8b187de90eb36f44b48dd48fbf1c6c297951b02e21b4c2ad83630042005c00e800f06ee0de41bd94f711da1f7c3d0882d12de4b14a3c8899125225ac0f393188fbf1c6c1bb837b29ee202c345868d1ba625ba0ddc027003a0dd40078379237a546c4b881bb017643fa0ddc1bb004e546c3b0c58d0b36185a0ddc987004e0dd41bc91bd11a20d7c0dd897127ae150c05090ff1b66377c1ba837b1b5a12146d841bb86ea0de4309854f0875009e1bf802703761d844cd47818e26131a3b0c71d130a0dd41bc870b12e2184c487897d0ec221d421f842108760254468852f02d60d7c8e94761930a4b743fa910f06024f4447b470b930a0a7c43a87cb060223da0ddc027053e1c2c1bf802703761c743b083010f021f7c00e800f016e45fc00e83410b3609741bb837b11de23b44b78245258a21ec49448efa2fe00741a0859b04ba23bca8688572736220a477c985048a1f2c73a887b842a3c64437cea91fc51f2e0f885e9013e4a123c0c01d0682166c12e800f12da23cc122829f10e202dc8bf909b013e))) (q (q (ReplayFast.packedGroup 6 0x33c41e28cea878f170400b800f00ea1a14013833d078d17062cf8879062624d414e81f7004e26141bf93e3132e22ac4d0869102864b0c3a587910b820c1a2cfc0e122aa167a2e0c215060223fa2cfd4a301c2005c189800f00e6167c2ae89268b3f003c00b80e100e60a741898595044a1704a3f8985001e005c07080731a5a165411280270b3e0084361830111d20cf410a82bd121a33d466682d519cd1706007801701c201cc2ae429d80b6528c14e459b80b6528a1d1d1d10ad90a762cd80170626165411283770fbe259444a8927053a0174474821507463cfc11c8e8a87470c4c4938965053a23a410a8377186225642e08f430b560e8a2e0c3751e710e8e10a81f7004e1a9c2e085e5101e3f7c391877f1fa20e8a3efc05b0ab9166e3ef859b11291fae22c93a08627009c19d83128fbf01a403188688f4f228c44a4685915607dc00b800f12ca01d40348d0a8b37019c4274597930a4d522c6c6910fd507de0fb83c10ac7005c1ba800f06ee54420fbc76103ee22541ba837722aa0f920fbc321296a07da2aec37506ee228a252cedb09fe1b320fbd15503ed0dfe9d1802683ef2614696832103ee0c4e013830106250de60e8836a83ef0c84180874503ee239c1bc802709f22614a898329124a24bc431892d11c622ec2ae814100c603140b5811d24350de6180917f002e003c0388cee8683084c142431386d607448bf82198d320c720fbc321060200742cd86db06d6073c12c8356804f1a141bd8379004e48441898219068207bc1bf871d03ee26140108375001e0ddc2528133119a30ec3d388410ff21d3c3c988310d721ad48bc8501258a22ec96682331f1912961898563094a25b42aa90fa894b009c94e82a304320d041bf8985094a165c0fb89850b3e00842c6800f06ee0dec3418137057a51bca784597804e05dc94e86db0ac64f844948555114112960f7871d0d1a04fc9fb4027862608641a081ef06fe1c740fb8563004e26141bb837b128224ec45f8597252a15544a3853110821fe43a788310f32058408b8dc50a0212947f887df098e1a343868d650d691e66190874486270dfc1a0871d0432158c01389850626250449d8cb3252a1fe44a387e10b2e469c19694c90fbd165e10c8027027e05043ef431386f60de4908837f06821c7410c898506021a143cc8597130e4b7c4799401018a032c189479986fe0d0438e821903ee26141ba837715f6016ca4a8d2c8d0b086419a837e868308640fb8563004e0dfc4c2898912e6252ca7a9473252a266c1a0887703da4b6c3cc868506420cb4199836b1266246c0e793408f330c0401381f7129600742cd94e911a91a162ad8798868307dc2b18973252a266c013894b227223540b68219131204740f391ab12fe156ca3994f5130a0c0447d81f901960dac19091da843307dc45482190d0a0d041bf837506ee0de441083e50bbe22ac30980f1087d208644f837f0e3a26141a086852356539443f8cb30ff220c4a8786b90ec30c84a5a4341804e22441a08685252a07dc3b087a7130e233429a89888f4f1e9c298853f11a11e9e46a853913351d86342929503ee0dfc3b087a71152261438e8841196607c442947a783ee0dfc4c28987119a1eac4c44761913e1e9c3b0802708b2529a3d3c8210ff220c41bf81f711521c744c2859f0042163400e859b0b2a003c1bb837b0f4d208601388908ec3009c44887f9106207dc1bf89850b3e00842c6801d0b361654007837706f61d84454871d0f4f1e9ca878133258a208435a83011eb2073c12c91369043227c336888b002e0dd42ca837b060208949e088828ec312940fb8501130a0dec82442198ac6008400b801d001e22643b0821910be230443389650c262082433d1ab12b2187c1bf81f712c6009c49b895b0a722f1a42fc85f130a39f242fc1f70a0d20860fb801d0b361924315850704b2264a3b0c2190d0a46aca7246858ac6008400b801d001e226210cc1f7130a005c0078507264d07de2b18021002e007400781f72a3622620fbc37706f61d840fb821909ea45ba0fbc37706f61d849628563004e0dfc4c2858d244224ec4b6868512521b6c0fb855b06ca1a3409f832d118a079c08e816d02c2476c3a58791060a0a8c1aa81d7098e1c4ca7d896b01960c04476421986ee0dec3b092c50ac60dfc4c282190a9e154c4b68685125221b4a8988c50ab60d9409f832d272e1e6608e93ec8433158c10c951b12ad086600b800f00e21e642b18027004216341ba935b127625b443681f700ca04cc10c9279023a331a3ccd51b0f310866010800f026634920fbc6db0aa64a740fb81770de608640d84799a37a1e623b0d51b237a1d843ccc563118a25b40108017003a003c44c8133023a4e823b0c56312da4224342470b84623d1a342c563004e0de41bd893b242225c22cbc36729f1158e2cb856306ea0de41bd8ffb206a1a1423f903f20721bb47788fcf04da40f2342c37506f20dec7fd84852069165e34287d70d0a158c8f585530ec2219c2cb86ed07de1c2c46847618aa610349eb45978b2e243c2a988c70ac6219c376870b8142217a342c5630e1614bc78b86848e17158c013837f130a0de41bd870b2422252c38e856b0fee1d5c6179161117e05a40f5876108264a24448476186f60de49088027185e22fc0f5916102d21b641bf871d130a) (ReplayFast.packedGroup 6 0x83c74b477f840e082439a8f351dae03c41158d168b4303c42d0477983ea49a218cc33b06311c8e1038209199a097c6724691840e08247dc4685917a026c4324607855216822cfc20b0412167a2f2c09b0baf09246b0459b9e82166a2e0c5df0c85168610394928b37082c19e941b05ed165e43e84ef11b516562ca835b06c222f22cac90906be22d22b1c71f0c3e46c493e447b841209941358e9c87ff03c48f4401f803e0a9a192cf271f7a08b4761401f8532007a154c015001a01ba153c015040e003403791e884970c0c6518ca08493081c1248d79045a36d2124c2070412098478c820f845a3d82100c11b0273018c0b1401f91021654470801f08f6239442683290b2e04e400f833d064a237a09cc881003e0054006813907fe0a7c2b188548273007c00a8207041200341008f19045633e409c806e8403083c108884d08f6239400f859511c2092c124859b045a168415482a7040116861058f868b37220400f8015040e003409c885500de018c67445978416081c1048eb91efa3d442cb8f228b2b166c19b88df041a166c19d801f027216522cdc20b040e0de418b45978496092415482a70422083c100401f88f6239400f835b11bd007e23d88e5003e0d7c458401f8b2e0cdc470833d12021a344408321003e11ec47282070412166c14f88fd0e36177c359882f0f2235cc1a18f1d1d4a33f40788d928b37165c19b88e1110204fc19e89010d1a0c8400f847b11ca21542cd81ed00c6045c91588f90aa647b471581b48b3f33f41a18d048b2f082c2cb88df05ee1d14a0d459788f623941ae87451161007e105866d003e3aac17c88de803f0c8400f866d08f6239410582070412165c46f82fd067a0cdc08b89011102238447884e90b360a7c47e871b0bbe34ac41b882f0ea61e440b18d7306863c722cdc881027e0054104800d10aa01bc031815d0e961e446b992cd0686333c1168cfc82bb07b4031815c8b2f007c23d835b11c90c96106847b11ca082c19d859a803f0c9446f801f116211ec472820b0b2e04e4a50820d0b3723841528eac8b2f0c9446f820b002a081c006859505aa3c84115806f1a01165642a8015001a22042b1c06f00c63352192c01f11620054103800d1e8204e40379492827324041038209053e23f42ca83fe803f19b41058207041204e44808881003e237c17c82fd06420cdc08b88e1027e0c942b1829f11fa16562ef94931ec209840788db48ac722040f3885500c60574222c74d0ea21d5c39e91a2864b0ffc14f832487ff240417688fc864b061c00d800d10aa02cc0cbc09b1ac1007e4408187003e0034161811b026237fc1058778827319b42b188df0272046c440413991e200340c3801f0cda158c09c88df08f623940b5820b0b1e220419281e7032e111429f849711d623e422d8803213d0c963aa879b0eb21e4c46f847b11ca05ac0c3801f001a2204098832506420cec470813f054a0ffc182456384160cf417c43258416081c18c82fb11c2237c19282a50236389a2aecf371db208ac68c447b841608248b844778c5e0a5a22ac3370e89108638689a306a90e7e1cf87c90fba111c3828ef2878f047408f8aaa878b460c17e437f801e2834055927086a30d541a8837b8bf64e4a1bbc00f22f50dd679785d709590c0635e8718853b06ac043920c84331c4c36241f78d2a1742091c03301fa048c1c341c9a2f2210c41494ee80e700ec039419384663862013c49108f6404a010c48d091611dc80c401d9b5e3f5c0c68e46802f28340d6400f8392166c00b800f060245fc00e802100ea51fa010c30122fe064c010837f043100760c98021053a1c7c00e81f7004e261419e833b26b2241a010c597003a009c0e484fb12360cf42cb8027039213ec00e891b0cfe165c01381c909f6262400e891b03ee00841ba800f06f638e47a081328393158c00e890d001e005c03a8027039251fc2d086992885072600e890d067a009a0c9c597004e005c1ba800f06ee064c45484fb00ea1e9a0c9c01d110e009c0c9884f037b0cf4a5a4193853a2614a68950a80e316c41c3401d853a2614038819311521c7c00e81eb10fe06f42b5852f243e2294298889e837b01c40c988a9003a07ac0de8027053a0c0444187f5221e30cc65d401d83260a7403888a9130a0c0444194d1109e1c7ca8a8021002e007400792b32452508c3fa87f70bfe226488787572356108494a889b10fe2294924836104d2181a0c9c29d03ee261418083c503de4acc3fc87f50fee20043a7910f0eae1c7c1e381c50382071c09f8141101a5434a6882832452508c73a826704d217fc22a8193084207221e3c98503ee489c8bf9470878b01c41e282c30042003c09b83c684330a740fb8027130a1c7c9ac9227027a0504497833b04310f164c2820d1df101c6013898500e213ec9f191551a5901c60078071002e15741e24071930a005c0078d2d21c201c21e2c2c3004e0084007929f09f6257444a895b026e0f1408f87eb12bd0f1e4c4811f03ee009c1ba837b1cc638ec3619518878b1f5c27f431383e248fa14ec59f053a0c4c0fb8985078e0f141bf83010b2a0a7c431887310ae213c0a1821527e11656a84802709f6373a1e2c3c70b3e0a7418983c48abb01d42ae43c5878a0a7c43443c58602005c2ca822506ea003c1bb829f10c601cc42b821519da)) (q (ReplayFast.packedGroup 6 0x3e41628321113d0b16190871503be084c18e82c50d8e4534190871503be084c18e82c5114a1b2416344f38f6613ca163c5610aca1c5a162c32121160b1c60c82c51839229664e82e11851228616b8e1a913f227c4508c0d05b2303a450c2df05ca315a44fcc1b18120b6c60e47d5894e17143ea92f8826300e4098489ba6d6102a44cc2ef06120cfa092c0330249171625385c48e231c4464880f9112b08b461247118e2214bc37948918c961934327914918a5223e0048019026d222e88c8a7309c62ea2444c1412a2d221e443853f1ec5221e5688531159922162cc858b0c2d220e0039336910311cc32e86d50de521fe2a391c490df21bc78c8d7904c23a22210c33708420de418d487d86f23e5a43dc4df09ce29da43cc60d0c2a1f7a43bc037168921d62358c2090af215c0a384c090e70a0c381922e90e339e483f8e5690db01545f7486ba62e10242fc86f490d346f4280486783ea05e4617854d24cd219606d802290c702ac63948618cba49448a0485f88d6114466c485b83e246b242bc4bf18421a6c15e43a1a6520e8242ac6d90de1214e041940e90a31c4c363484f80824bda426c5c71c29210e267868b0a6211649648840801f003c6f04829801e52f236ec00f0db905f6007817c9043003c73d480f801e4442406c00f24e1200e0078f248fd7003c79847df801e3f223ebc00f1fc11f2e00791dc814f003c0534789801e1e22335c00f0cd51e9e0078b608eff003c973477d801e40723afc00f16a91c8e007918a8d23003c8b54685801e44820dbc00f036d181e0079104828b003c0a24149801e0522011c00f0045168e00785a28bfb08342f2d3530951175e1169060840b03ec32782048b433c74a4b8cce8b3f1a5c27c86ca891b35dc1168da882cf13a40b34027891a009a2cec0391cc1166e34694308b2f07bca6a459583de17f223dc4f91e590e0e2da901e86331a4c74c4313801e09ec00f918082cf0ccc0b342ed84165062154c71d0ebd0a9e30f8c8684930d94630420f8e3a313a0c4c5430705006e196944a801b007c00d8245041200347ad401b854e083c00d8189015e003410486130e69083e00d8189015e003412482ec8313082c1049171053e253449c800d0b1e167430b86050efd00361078639003e163c2ce8209055209140068617248d0036006818900350aa6006801b0552062605781888553083c31c820b041245c42c7859d0c2e24e430282091dfe097c7b8420f801a006c105820922e20624057829f003e163c2ce8209129a185c12292468313082423d8ab91b19038e06990a8801b038c00d801f002a081c104800d031209141ad885b08aa01bc43082151d0a1a44391418980360c640fa92070e8a038c00f8207041206241078215048a21bc7428e2b04da184c78f420f86b6007c1228015040e0824006806f041e1154444806319ca333c116859e841f007c062832106ce082c103833f123212a444285a70ab605c40f68063122e13740a092008313006c0718015001a166ca50806f03120d6c4824189803e09141ad85971109038e00d820b041245c400f8015040e003443280e312a2166ca50888f00de2424491820d00c6085466640e3841608248b8888f0036082c104917101c61c748de894881c7083c105820922e2219407181891245083e3cc801a8313082c1049171040e169c4a1868b0282006c0c48455121106260f6820b041245c49d7893e81c7082c104917110ca007c00a800d00de018c10a872281671c7c189401b803602cc10792210412163c2ce829f28be185ca01877e8167181c00dc20b041245c42ca820b041245c400d88bd041e007c2c7859d0166488414f945f0c2e500c12287de8167006c428820b041245c445e820f003e081ca4c82a91172168443e401b841e006c910945f041608248b8801f040e02cc49c80a10bae165443782152932248a059c01f048a1df200dc0e3041608248b8801f0036003443280b30311038e07180e10036003405985e4831309143d340e3841608248b88595041e449c19081e9003e0314070820b041245c41b38015040e0034a4c859b00de0d7c4918951111e1a3410a8063027e0c1c5f287970e7e07340c480e28b43085403185970686339a2cbc01f040e082410a806319c90c66949801e841f083c105820922e2007c00d800d048a25242cb831904c216840598dae8b43168412443198b2e3b32176c20b041245c44a682071d12007c10a892306320bb44a84597841608248b8801f048a22f40f5801b001a165412f826504ce166c44789510e3a13bc2cb80b310ca35c491f87cb129a184c49c4597841608248b8859b12a2007ca5a829f06420cdc4a685df23e2248a107c20b041245c42cb8949041608248b8801b040e003410780b30d0a36246c98d5a841f082c1049171003e0a7c0fc894d06d61c7c10785950b360cdc4478951124613bc6f945978b2e1df61af820e8b2f165c105820922e2007c14f88d70c42083c2ca859b296a0cdc43e88db064222e410a813f0d1a51522cbc20b041245c400f801b001a02cca0187a711a621443be88d70fae16542cd88db0b2e1f2c3ef861311851f7e1048f771d4d1f5e10487351b12184c04f88c28efb188438f877d22491e9e00f827b04120d7c39a8d8901360284435861305410c6610582070631083e10382091e32) (q (ReplayFast.packedGroup 6 0x375a5cfcebd1b4209bc7da4b9784aa255c45e4b45829a1a8c5a281e296c3169c66c8c2096b737444c48cd90b4d2d56784823b19b90c0ea498cf304da09c41818ca0969f05144524b45869e3de2494c65b11520bf216fc92905be0b847364afb83da272a18dc96906352ba62778b4a957325a418f4a9f811a096a549c71b0d71299e54f8a13024228a252fc1c9015928364b58e8090a700f44294a0b8fbe1b124cdc99b08e9089e8c686c70d32089a407c0a5101d270e372916c934f38d495049a589720f824d1c8b70175268630a860d12d1267e18582bc92af00444ab499d81f20efa4cdc84d077a1a6c39149998cc244f21fec3fd2151265e9ce8f2b15152656029821e81ff03fc4f1499392d211d24c8c88b1759263e34c833928852626264941e930f1a14112498588ea1a144b4822493070c4423a4857a1ce215a4c0c49911bd25fe46f849d1fc925f63ba869f0b4525ee2838edb09fd25e61d585d092ef18ac13d801f0c1e24924bac00f10a125ce42691168d57371c3558dc292e319844b7c895227925b624e849b203525ae2498495091e409a1ddc84d077525a6350869d0b451b2650586c892cb1b74295c17d0a55258e12d85990581257e2fc847492bb2a4c2cb495b8d7e11d24acc5f30b45255e00c814e92a747ac280424982da09224a8c6c108e925064a089511fe61ab47f449518d561abc7f6494fa0fe3f9c24c8e4a8253463c094494d8daa168a4a1c3f30862038c4a1494b8fbe1b1a4a4c0a1013e270a4a3d38d1b412516854894399b2228a4a0cfa51f461aa47cf493f8de61c342e88606927b0f9425b83ea927742d487f493992661c34a214351810a0d4412a49378b9a538a0adc15b14bd24d604193ca926719fc378493183b224be0e981b0925b1c34363492b8352068c0f1492985be381a493c73307c9241e4838fdc924b1f7c2c14923807e10dc05b491da12e440c4528c38923722dc05b49198d961b342db87de922f041c011491581e603b40f14913922624544d581211351245608e811f137d244e4d989dd0236272208ac1d903ba0452129c2530045243e0a484c68a5305f4294490d8216053a16fc2df05c63c02484c14909810b5677c905905aa3e42483c2eb1c8d24161758fec920722a415e49018a4623fe2fc840a8a4314847bc48fd869e096a47dc6dd0a5523e61a7825c88031b640c2417f82fa1004049417b82fe05ec01148f7811e1022051c0a3277123d63bf80f691e747d4392472783de01a439348f1a8ca3792210c2b1084115e62a3857891df153c2bc48ed86260a5a029c053009e078a475c1d92226420c316845291d3012403580470d1d239e1a481e291cb16c48d047ef893a1fbc898807091c716040cf81e291c3130c0a3813691bf237c4708e77092e394a470c47f0902397246fce711d01237606e90d891b702340f148d98d324e6246bc5df066a1ada46ac1f5233521b620384050bf214a20acc15902b6055c6fe415999a6056465c40f981f221b2469c0f9168921de07c8876909b03e442648d181f24f52180c0f90601233e07c9078919b03e47d448c781f2448a3c7c0f90f1d231607c9108918303e493b48bf81f22d6a45ec0f92821159e07c85668c6703e431948bb81f2518245cc0f920e5204607c8810916f03e4a0b466181f2198232dc0f90cb522d607c91b4916703e45f348b181f2437a454c0f92495229607c92ac912b03e495c475f81f21d7a448c0f9169d0c5607c83148e3303e4926471581f243ba14ac0f905291a3e07c90248d0b03e48a3459d81f2344a2c1c0f90d09160607c90b68acb03e4857456181f2423a23ac0f90e31078e07c81e288c703e433084748787114459842c781f221b41dd41d581f2081c373860d228e168a07cc1d50b0603e20eac2c7191503e61638c8b0b3a07548a686a701f232249a7935126c2325c4488c1281f332441e18c97272203e41188c5a87874534353859d03aa121432690bf006a30921ccc4630d1e12aa163c561058e129c6448561058e16741e181d5269e4d449b08c9718a2304c327839909ba50ca2b0cc91112a1602163c5610aca1c5c264871528ee07542b08565058e2294388c4e316a116762ce8711191a31bc01d87b111524dd2457c03701e222ae86380b6915331bc3888c8d2622300a448c89128651676612859d17e522960ea85610aca2d2c5a384d7058d22865cf889f8996138c53347d597322e5c26b8a648b3b08e464843998b622282163c1d50ac2159451c82c5947e132c51d41e180c627720efc5930d0507560ea82c705861c4464681df03c2309463282e518264e0c2ce8107026a06ac5fc41e1858e0b0c3888c8d03c22fac5f18be905ca2f84083930527062f7a0f0cc9103be08cc07c41df83be30ac63482e5058e315460a810705861c4464693052706301a0efc1df058e312c60e82eb181e041c1618711191a4e0c9828bfa83bf0b1c1618711191a0b9c1748c191812041c9c1930517e9076e00c825a83ab0e6438a86c7058a15940f081df0ac207540ed87170a02317a1ccc2c5058e31240ef871501f2084c18e908b113d0b1e16182c7059e0b343888c8d18264e0c62c8bf4858f0a8c1cc82c68f6711f41e487d48d9326e44da84d513790b1e1618c0f0e2232349c18c5917f50b1616282c718560b7460e42c7858a0b8416c8c68858b) (ReplayFast.packedGroup 6 0x247c70a8331299e0c8c5298a9b0e8a38641988a2706c226f48ea853f1ab5386614c8be29c2b083475e456181da15826fec0851beb0a2ca094df3a46e18fa6f5cf551f6a098c75e4de59d42099c7684b198f12038a48fca4529ae247a589c25f1919247e48f947e948b291458984e51a892c4e5229488949b432c39984bf0982173489d4a45948a32245268b13041a2c62589ca451d7929365228faf148a342c1ea8fb2948b351452694d7148a2c4a526ca4529ae1b2c34b8a4c948b535c3658697148935165aa8235046e351258ccb2d1466138c5944a4d949a4d8c51d4a4d89b60ca458c4a45865e0c8c5228a4d09a6293a589cb13065228ca6f1c2351a89378608582be9bbf52d43a280b89b13533c1988d889baf3be46eb826b1fa937762728bc68f531ea47d348718f121132247d07f10e2123ca7f4871a0fe5404438494f929e3f1a245c48b12d5241e1358df485a73e041698e468baf175c7a248ad85ce50f220bc9071d990e264568389082d37667b7825f1df92dc609f8b709bab00e40d381a111a506260c48ae4906b3bf46ed826f20c11dbea6685df0ede20d45494dd395d613445114c0981e2301e6038c089b9f522c76f4bb39c2e39a41168e069323048408f8a1a911726444458bb309a229da6e6ccef1da9371e37389929b8b18d4a144dc3871e114220ecef904de415a1c4c41d071137066ec8efb04c23db26dec1d7292118b622794650c5a146a6ddc71b108d22ae01b88aa9b6728bc2544db1967614026d7c10b004525fe0a484c307ba131a46fc9790c0d229e4bf88df0936229a5ecc6990d8928be19a8a2e8f6b2f643da4dad8bea100a6d2c0ad16962c5c9bf8b4c8a43148444a4d97a3c642826c6d4250217043c08581e29a0b12a42f185df165d2eee5dd8d049b1717d42044d898646294a4afd3eb0cb517d62fa895e8bf317d42fc8950882f36f420b8ffa9aff0b441738eb08827402c209903a852b18cc84b82949aef1ba468c4d75916a261a6b8c00d0b051c4626887109acb17ec2fb895a9ab70cbc0564a2f865628ba45cc6991199191632288b89a633f5c6ec818b1ccd104e2098dda9a5f25f42804d2d80062312692c33506522dda674c34926560b025bdca9b06522dea43dc87b19d213b45d64ce58bf6339412d4bd997b2530c54c4bd989a22f6268cc70d0d89345e23f906a943f2b9457084d7143d344e2f085e315e534363c484529a131c3c2294d05972a177c5c94d0195aa177c56b4cff8b6e233430b4cfb9762177c5d74cf98016453a678d0e3095133be67782e5059a38ca677cf8705a63932474c01111d1075630a81d49113135c4444123890e048a676c6d523212086006882092db172c8564495892a25b24bbc60912ed1c9e27687268fdf00cc3f7487d867621f214ec42f0539313e3338c4e9933183c304800d0b4530f61b88ffe89d713ac64c4a0d8e364b524c0c71b23750e061c08c2082571a8c09547a7801a1e9a49dc0df03c51246206893a8917122c248496b930225ac61e4981a036408424d8e548923124450642df85be4bb24b0cfa71c7612747db489f82d64a3218dc4df113d0c5e18d8207062d22b681c8dd908264022453c48313024062449c5910022440a334c66924a24282275c8ad12c2229c275889299d71324a2e4ce990f629c25f6cbed1c963b441698f82808b01148294ce78dee21542ab4ce586960bf2657c149098510466728caf082232da672c41f082634c266ec08d04b925fe7f2897f22ee237a44ac8950f1d1dd634b86ca8e47183c39186070ee925f64be847499a7081c38689690b39333e3ef8a0b199b1b9c23a4cbb80a6440a407c14b101d328e23583e4993b1b6423a47eb8fd624e264bc12d025e008a648c1f3015e03da646cc8d19223b5411a8d14992308dc11d8cd4991b3e8c75c82391a1131a66348eb91d1208c476a4c6998d208dc1148f32991712742448fc499133afc7dd82391a191fae3f586952885270e97484711385321e342822098e741dc1bbc67d06ed2ffe5ff8c729907169c23592c498e711ac97283b698df192485e8bfc90eb21d42d340a781e62454053899498d33c8c1168fa298cb00340d981b500722032630c17d0a4d317e6548c5b84c233e262ccf9f1d7e09ac6d24c5784d637ac1168d7e98ab21bc0fd8ecc86ff00341bf81b098a7524c628d4a52951313e1a6810f058131366ce8eb904c23d42625c60f0c121f7c4a586e711a1312638b8d529877051401181e3021e0c7a61ac95703c530ce1ee81f683f708b40fd4c31803232b2615c56502652ede10a8fde95c7221c5db8bad0a722b4a443cae3110d30a6053900297cf2f9c58048b99172457c2d14c25807649aa4bcc69f12f130761148f4c983746bc6b447a98f523ec2246c48d1abd30667a98d9f04c23aea60bc7cd24e52fbe5f78e929807300c6704bf397e6098c1368f1897f72fec77f4c15a146098c1368f5a87970f2c5d84c1381220e12601cc0319fd303e7b782631df930362b293d29813377477f826b1fb5301e6048c071ad1302613782711d99301e1368dae9807097c68b4bfb9ee2097c7ed4bf9897214025fac4ef26f52fce74282671d112fbe78f825f1e692fae7b28edf04c640325f4ccfb04c6336a5f3c21516cd2f962fd825697c7405c38b4be198421c5a5efc5fb08e92f1e77c905704de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a860e9857a9c5b1a2c31d492f9d420cfa028c05101bd23ae0c781911aa90b4e22988eb125d0b3616982e5059a38b26d8c06323651f4603187d081ff03fc4ef4d97a58a365c6d840ff81fe26aa782c1f510412ba657484a891bf237c4be46b58e3a1ad2177c2ef29353b0e09b810503653ad672e8d2c910f223c04b45379d5a317a0c4c8870a6e0622743c44f089a036c7d548fba2864d342c988fa9277014c187893a85a30b3c1688e6c9a3f07640e981ac87ab223c09b8145020e0c7a1e7d4211d0e0f3c1ea8d1e9d0f402c1e88d369ce70c2c186834d869a3de40f14d4b9a9608ac7a64cf5847208b467a4d079d86341c1688e731d0e08cc75a4ef3859e381a5d5c3af1841202e310880a90cb2eac23a40d781ae2192778d063201e0f4c69d4ee9882e31fc6bf494f8216159a247c48f129d3b962bd8500986346149a3452588da44f461885249da707b43ff4ec3a926341c73a4ebb80e216c49534d7f9afe50ba668ceb51d0e08cc6684eb3851a0c3c756c1a70342078a754c33b0a0d3a9e2d38e7721953a8628085a71cee4b125d5c6850c6d09265668b0513ee2eac5b58ba9205e03141244e99a12e23b2111c7330446264a73ed05320b2125c8034e5594ca3a22333c66725550d360f1834d1bc137c60a2831e8a772abc599853b1691350636c91e68b67062c6f845ad870616cc2d6902891bf1c3c46f447f88fe3502683c2cd05ce341c11c8f9888ff11fc73e4e138cc2450a013ce131ca9008601080269cfb410c7754e55a02a12048144d419e223c147724d29a0f6408c242906c9a2f350469084811a512b8e5a48533166500860108ae3092e3952571c0211a2e4082532ce7d166e14c459c4189910e062457149f594ca018c4fa4e95a1961c5a745c7330c89009e7878027204e11e48384aed8bbe18fa2a1c5df21e914de57185370a862bb2744d04b20be12148044e8583de4f3a740c1790a4d28362ef8a0c919f1b6c4674e7f89024012290c46b04422654a6285cd03ae076429084c69cfb14f429b8b569cef39dc3924e7b836a44d463f4e77a3ea42826d2c221132a313c34241e19b4a07840564e7599c63c541198e9488ff125c23f8f069ce7338c1688cd09ce302740724e619c1e0ba478a4dbb976233ec5d789f71b762ea26bfcd7f1f293976386871312f923de2f888f69cb34aa439982b09caf0ac439990aa9cab120480848f391e64c32727c84d0b4537fe7698dff031a358220bce4f082d394e10c8903012d393e4568f0105d2381a726c73307c129360a686a3149a4b12714c1a51235100611086850db6088410f89950d0a004400984008f9f1f3c2c64de99bd245d473984851cb123f6572809b14090b8e04688fc83b717ec1a581db0acd0b2e4fd809b15a50b2616482e3059638a2164ce4f05923e2a163c0f903c60b1c06b802291b7022446d4e2184c63882601c00b1cfd2fa60838810929325247fc4975896a31b2312c8b1001a1894313897486ef003433c837687632fa4601414b8296036c1d84bdf97be1d1a720c08b081132b6a138cac9c67022c0f14d8784be361a715c6eb1a5d389e32d86e7109a326270ed4cf146a0cc453d4e1b80c6386638e8c7c921b24344734de585a20ba47134de383d226e26c4c1f103d626a25dccd891b650f2e1e58bb909c6138453d40b5916e02d2450c00707791f5645087d489d312a427084e9147d35166a280a1013e27226a2cacd013627da678c685197532260d580b894db042c15e4a53887202e20acd12702b10946128829692e745644b98476949b14840f14a2fa542354a47fcd5d234a0a5a18ad4b5017105660ac8314856318d4158489385364a8218acd4519110bce1798feb04da098c7ae42f39bca3c2a158c0dd052d05f6143827f0842095c449825482b7021c47f415985621c5c0ad815928fe293417990d50d4630840be872485e709fc67b930d05ed056e0ad947f02b20bcc1588a2f0e2e01045268745267d0ac60ac867f02b705640ad82fe82fb088c64e415ba8fe33c400686cd0bfa056464682f90562294c38b8c21149a405c02b940904461c94146817d007a04bc0ad8a6c82fb515c0be81f5062929b653694b094a71ab43578a5299e333c4a3f44c389861c5a678c15919e20bfa67bc36b039e44da678c7330d9a33c41f384e499e305640208745293909fe143827e98db11d442686a498bf001c9de4a6d846a32941358c5e94d729ac2ef8a6c97c74f4c9c48105020624548e44b6983e603da5aac10b05812c4e04280ba94a73c5411a8d4a948b018c0f691b2945f139438b83e721aa1cca48fc32b149d13362668a88909f4b4c883876882b32d54522815907d20c8ca40415996aa247c2fe815905360cc451790170bc90c8e14d846a82b3247c0ac85fd09520c8c5298b5505362f8a2fecfb31a1608e475e4159923e533c7d7891f299e2d5414f891f148a0fac1f485fd28fe2934a04884f19ee2c4c0ac46c985ce3e722fec6c90bfa46725aac91f16aa12a470c8a410bbe28fc5228e1b1b662da46788de31e112da680b8b6918420a6451b839d18da26aa70dc91f16aa12a470c8a410bbe28fc7dd84e11471386648f8b550952533c70c8b5d09de3eba70cc91f16aa12a42ef94cf148a3eeca3f8d0f0bca29340ab8e41109e0faa5aac91f16aa3854a67833115392d5670a820d16aa) (ReplayFast.packedGroup 6 0x24f6556833f06d22ba4097800d1a6217cc8c4893d016202a45a78f6a9a632ab419f8369025e0d341508ae91e4600340d881731a61354692281b302ea3042698c6151b2e1bcc8968606955b0d340ac8aad05fe31663a29150955b0d345568f2109512ba61a6812f085a0a84228843908660034306861507c23c2c1458264955b056461f82de92c313a46eb43fd87520ff249ec1b5248a223c60848fb91f6162c8a148e98d5e1ab46fb826b1e290eb616f8edd1d550d3609791ed06990ea61d48f16869b0d34097800d075a16e421984370a0209940be8ae8875b04bc1d6800d05420b8430a88e90de61b64303893d219247a42e783e4927b3c4413248e98c2a10e413285f3051638aa09cc33502711e064738191031e35421ead4b311d90eb60fa8501069a04bc006893d087210dc05880a924a6052401183ad07aa0f9419b83ad03ea494c474887705fa48640bc85670e4a1e021eac2ff07aa0a8249ec1f5025e003449e8433071a49146c98011195924f61a6850103ea04bc006893d1c8a1de475b9085087a494c6c981b3110217c41d68d312065251ea578cd487ab00343eb868e869b04bc8f68501069a251c6019081219204bc21b843907ca0e9425788a7082e315c254434d825e251c218834d067e003405880a903ea051428086a312c2067c1ea868f1a6a0a3449d49618a0202c421b8439036205dc4068f6b075a24bc0258c58928f36cc4a385ff026a1404264896105423a7c5564db3869a0cfc28086a3118a099414582a092c304d420b4947869a0cfc09781f50a020534351893d036a3adc3bc888f0aca4a9444094471c3d24f62aa812e869b04bc8938947087210dc21887451806420416f84a90a0224f462b88a712c212bc1a68db29b2f52cc93f8810928f449c28082a105ba12a46cb8265128e0a1c1358d6b17723af26cbc2a104ca0a1c32a4d93901a06ca698d44d08a52ade6019080869b14041a690d4955b007455a8ab7155a1eb49e74ce5874a0f9262cc1b5016206c440683ad07c92ba630694b311bd007600e8d30927b47840e9836a91cf38dc7d0818d1b390d366cb8500825f239c79288e7069a22149b6812f237a13d48f5949918be454437582a107ca3714636412f91ce4db41a68501025e02e49c4915107ca3164132927f182104be442800d03ea04bc79d82a122ae1f5c49e94b30f3a2ba484281b3098e0eb44064ae983ea4c9463c8ae8927b375449e8eac98b3221497d80b90aae4e2462c9211195b30441324c59a71232b24d3c5f327d248ca0fdcd9303f5239e4738c59069a221417e8dc31aba16e41f583e1066e38d44d3836905160a246728c111b7631b41a484bd03c5239e1a682fd18b24c944428dc3066e0a841b4828b051236ec4a786a50972239a6e1c885069a0bf462c833704ca4cec05c9261058136ee0ed84749b63370c1584c5985fe0d322a9c8f712ae4e2a1a6c34d0aa604d21a6c885069a31fc2a98417095202e462c85b91aba099262cc57d054202e427a846d04ca0a1c144838f051642a47248c57955e277451c8b4d167a07a46d8434d882e13a42a980b9069a0cfc5dc81e118b225841ef85fc869b0a84442841709d212a42a980b918ae0da41a68e4b0a02354c6ae82890b7225bc52f81c91b762abc5a58d450a823812725ce330b4d315e15084e90952154c05c8e4b128231646a98d67050e315a725c5011ad638ce1438264869b0c2c186826505160a241a64d898be648cc9df8a6d27d11eb60f78d88821f0af415d810f226d099613294cb0f5931fe2a3946a95c7027c4df429385264efa47bc8f71c664e2a532ca6515c62d2a574d33b0e8a246c74c82a08aa72ba42a9876f807a4cec09b455395d24cec44282a10e8a4c3c190833f1e7611cc63f80970952392c2a991731fe21e7445384c909ea0c7c109876e9c9712a404a8e4b114e2d2c5998b490a663812725c4a90e8a0cfc0fa80950a5e068c3758e05039214042d386a3052938160568b4b13ba1c7484e4c7f8e8a0afc1858e4b0db649fc94b892a95d346f4574476f815a27745a68b470d16018c3b74ae983ea481c574888518fe1e7473d81b3119a23dc30b85b922ae35fc1c48e55166531fe3a2833f054222149b786eb1d6631fc2d385011e4531fe63f8e4b06164a5c7564ae99c0a537a274c4e915d228e2244c4891fa509966b48e9d04ca3b32702cdbd1a3e06d4442874503ea23540d68de1054205d46088e0506223c9e14788c48d93121499842e19d3e140216ec6c923860b741708ecc9e4b4db4791c3e107d601348b34f21a872351ca1d46c9a3861b2475e4d478d5a1abc8314d179a2e351a164c2c9257d3c7e08582b89b7f018c913449b893636fc9e48e0a9df7177c31d4d079a0e524a773c3ab097d3a86750844e9da30e9c318844c812705d40494e4b861a2332482d2ab27dd126e72589051da11206773849b0902398a743c73323d101ce02580729a6b11442358e8691d7416c69a82391df50076475801c9e3b381c77b84891e013c66773904b0912399a773ce6d20a2120c82f48fba69a05e447d42918522087a2d6c00b24290e0e2d683831dd616a47734c6583ea319278bc0d708a53c469b4843c87fb008c06b83fc8cc7172c33141f783ee35c2787c1d321713c2e375897d109a4a6a5ffc5a717fd3b0e76181b49e13394473483d31981)) (q (ReplayFast.packedGroup 6 0x31b6093925e80ab12dc02a4c658aaa06d262dc01b251635ca36ec4bf0dba1e3a62bc3110441251e652894704d6316a04ec1e9013a06524b6c733132a075c74145678ace25b46dd4bff88d62ffa628c25904aa17ec8434c3b8bf609624ccc7051c61233e9ee88cf0de11b7e30b85f116310d5e78f8a6d02ee1b7c4cc8356986310dc21a86f69823021459845c79c0e39a411c8cc0890302bc00bc1f3002d02f62e380bc829f120478c405580aa053a601cdbd117a36f4452489d861622740f14b878a0250ac2834b4f896625ba59dd15727d61e3a20cc30325423142208c41108312c760c488ea959332f45494523811e148c7bc48f9811a3de42fd88f8958f344c56485df158d2ab62ee86b694bf2cec86a4999a7260d442cc8a6c93071b9c6364973810a37d414c837b1ef125a669c8eff047241824b1cf7304c63c024aecc2d128525667da8d390476418249fc27119a924be04784068a47148c20441df8b0e077a48bc08d02160d244b148ff851e260a44ec08d069241f46f0489b9cba131a43ad3f5187521b612f826d1ecd215e6778829913a37323f7d1f3052e0ac4a0e47298b621ca228fc111011e147c44d47cd84e235ba181c38504fe0c0a34ec93711fd198e2dc8d5c8acf078c0858828859b0b347588ef31d99154e0f38de28a4b172c1df446f99e6168413394928833349c68e8419195509266108856844702e40d4891a8413149461841f79cce3e4c80487ef20bd078605c803d1c5107264368526824f082400681270b6e1b0c35f86e706320f844668e4e824f08248f28209049215cc19d8223187e33e419081f707c2346410c8e53063221344cc8c990392297c09381e083ef082412485730676088c61f8cf9064213241ee86c103ee0a842a985671a8244f423786f30a9622122b3ce491e4e229a2a9c41703c107de307829b0c8e4bc40fb424987ca082419d8e8684470cf4104c2490542154c2db86e7001a1f3419f86330ace0f8410485990cb61a7432f865d044618d448b42098c6616dc3be93d90b46082423a84510d4625ca2b3c5671c6a09242a986ed23d60a842db800d07ba24bc33147cd8aa616dc37385670cf61f341f0804d109a01bc104803704c91f362a9800d0b6e0924150856705ea38d437691eb12b2198e6ae8b1c8acf154c37386ed04920fac2db800d07ca0a848f58567067e307c34185010b32088c2d345678dce21342db867b066e168c3be895c8aa7044c124c647049216dc00686090c261bb43738e2712fa254c9f342498c8e154c124860f0c1200342b3866307ba3c8c309860f0c12003471a8cf9067e0a6c2be90db254225a443a88c51b2d198e19f893f0dd6264a2b3c5530492184c307804b126e234445888c50db21f4c5a08e3519f20cfc632836905364e2c0c2844d1275154e00685530c8e18243078e5d11a20f943e988de8aa7191c006824907d6183c304833f06d225a44628ee48493092419b8e4d0c1e182400685530c8e237a2a9c2491e460fac17e833707c201343e68663116233e42b342498c26183c3048321001a191c55683371c6a33e41b4829b21b64a8497888df0a0231fc8de85530f1e454417e82a3169e39241244b4f983607ee0fd886e90eb025c43a85e51aa52d160b981b0963b436c1324ae9a1920992556c3e50536296e23591e8930f300c9e941939996064c6f4497587ca0cdc7434961817209924aec5ef12ea2332350c3611bfd18ce3508632925f24bc17a8958925f16dc19f860d1b8e0a2c147892e92b316dc17886e70c1a47e42d185010d3e18ca432c8cd10c9251600787df0c65250e1ec844e927b11e47044917a1964f1a480cb8709a2296a044c25d19ba022461a46dd88ea174436e4027804e34a2479c2311df9238e11b8dfe8bfb17f445d8d37046e336a45dc23b046a3bf208ac297022a23b21d6c3ad11523aaa440c08b1a1921ae6a3943689171324245483d820a5232414c08d19d10a4614f861681b7036c58e4251809e0a4206ac0d504a10a4e2fb82928fd7023c480475b8416245a104c20912b1130e1e0894487cf0f044a143a183d21d6a1b7c36f07410dfe0f9837e814f081c05343d589da25721e2c03d11c50e06043886a840b0b5c102434d8b6e20a20edc00d0fd5044e1a6812f15d215f45568369022616e421b94b303b617cc8c48d510f3a49fc64e86f30daa304441e88952712023477381e30e2e255c24d833712c1076e0978113086e0992089caad06d22ba41a6838102263dac79183eb24324322089cae907022ab41b4834d1aa2044c8a883ea82272ba4556838105420a2c089833705fa076c3794381869a0e0469883c507020f548a88c5287ab2ab40898337025e0d342be8ae9001a0bf44798d530e2e18543ce86f31dce181a1e2caad02260cdc1a68733230e0f9c4c38cf922ce0f121c0caad02260da4097834d0afa0a84574800d1c8a494c1c080a90046461c1ea4381a4a642143bc8d931102461c47687130986354a089caad06d20d342be82a1067e2d3c2f99189050e0a2c08987170701044e0898b451022169a1c0c2a1169e0a2c14385f3231224f409a8aad067e0da4574834d025e003424d84a90c2a1e7493f8c9d0702304445d8009003200841fe8c56969f24f409a8aad069a15f45a78d31a1920faa5a7c33f169e3a9c6244b4f867e0c2404b84e91aa5) (ReplayFast.packedGroup 6 0x2cc98b8b8d08a22c022f6c5ed00ee1abe80089468bdb4c94a5a82990e922eec2f6833b044221ba31bc5b908522c622f6cbe706762eea13fc5ed0c6d02368c48d4d04fe023418786ae8063258c832402b805600c466046318c62038c76880768f17192438cc8c50af51b7e01b80f126851b7607880768da33dec6fb82611e29159e0a4889a897f1c3c6028bfc846b08ec11a8dca889f43240ac444da24e1402225c1ab0ded0fe638687131b110e2e9878126852700340d081a71baa003c3c5911b0ebd05be36882ab02dd095e3a38a9f035907ee49e8ee28313112c1f0417f8aaa4cea0bdc44d0526113a07ac5b907d503be14f86de80d70a646dd400f801e37140358c0880db1a2c77d406b81e203d40778337053234a4132400f81e201b403580ef01ea0a6425f8c0902fe3714006817b067e321427c88cd07c21b141d5800e82f703c40bd81fb04c905ee6e2833d01e201b407780f5121a34fc604817f001a0a64035829f264a2214001817b05fa269c2db86ed097a47ac6e08965031105ee006810b0582460c0bd913708ea078c2b389a483f730240788299012205fc2f9800d087a185475a417f82fe1034036931507f205fc206829f0cc630220bfcdc507be15f4612800d01e20a64077806b00da07ec12b8ef90716087c19f87191d061a5ca5f82492786075c0a386c50cba16ec3d786dd22824ffc0bf47199b8a0f7c612857d00da01ac0fd8ef907160a6407a80ef01e212fe38c826487170cec5f0425783f60f7c77c81fb0716095c766438b83f603c46b442579b8a0f7c2be833d0e2e0e2c0fd80f104e2099477f8dc5053201ac19b821f001a17cc00188de84a722a453641fb9b8a0f7c612829901ea03bc035806d12be095c0fd84bf113a30841298003067d08b6116826f9b0609bc1368d78913b15f4078829901ea03bc38b8719066e22744d38bc684a7257c036806b01de03d46e2829907be095c0fd84bf071630940068c21067e087c505897905fa168c0858253129d0e2e1ef857d01e216e41c583cb178d282e036806b01de03d46e2829903f61c64486c49118551c660068b971b7a05ec4868a86897f003419e833b043234643628a6d190a2e5c0bd835483f7257c6e283df0afa03c4612829900d607ec49b92f10d8a3084624425781e2166414c806d00d60a7c612895f07be00342c58a0b182640ac9f5871904ae15f433084bf18911c66006817b0e31304e0788299053e10a4609495f92be30226c1cf3504d6360a4afcdc5184a0a6407a80ef053e10a4815895f1bfe38040fdc0f103f538064d382f11a5937fe8ff86e70d093796760826b1f4510a62f884289bc708942c98b549b9b1c5c7d74dc581ea0daa0bfc95702fe13e49b84dc381e20992619c70f186644ca6dec95711b536ee386868518ad36ce186890287df0fbc8e791071301365e3d38bb49b2719fc67343cf879e028a25fce5d097d25362f7894c91cb127447244298b7210a430b4ab7809615fa2b0c2c3012e158455b43d18d321b1a092c15709260f44092478f9b1600643c74d8988ea0c048eb81b685930b246f28f7f1c85354e00b8d3f83e601b403588209a373ab437b42d385a64402436c93b13291ee627287b88f4721b43d148a187260e542c388a08fdf1fbc8554ba7815a2ebc5d38bb1148a27da436cd1b10da34fc12f826d081e3da26a8cb4f03c5203e006880f2109351e38994b319fe51b240bc6c3183d1abe1b481e28d5b205c35786ad1e2934c689e80209a5b3624694c89d134d160601c85809a4f07c484a4a6d9ce629b249ecd27092624f2693cee108fa3802629d0e725d249ba3d3c7a718a531c60788876981b06ac60643cf98e20f3a68ec5df0d61344e3fd81c5239904a632780fb0251071e62e81c50382071c0a94cef8282136c7944ce989ee15f2635c33b202d314e27a83a51e1e114a1cfc0c721620e7c39b4bff8e3e46fc4c047a7874a1c4c27a9198897b17c48cf44b9807207e45ff88be8923003401c8c5318d603c4674833d09220684406817502f247ac3d3804d0a0e4f0c48487130f1d12466358ce901e200e40068c530efe07e40f181b3092212e46968c06892331ac629800d03f21d7c88d80f1036600e43bf81e3053233a419e857d19de309425e83a51a5a2f1c1c28091092210fc1e54cef80720f843d88c0699d3314c01c813698d700e40068c5303f231ac05288f498d700e40068c530efe0a640fc814903c6067c09b83370a4223ba629c29903f200642b28105020e2a1c076826497ff3adc09a4b5ba5ee432c19f8a57026d2cee0d58be28a074bdc19f935d0a062ffc9624a43807228be0fc88be869f22f41a788f90bee31aa20cc1f9001a23d201cc0390532296c01c803d03f2447420c4899945e2f1a20ccce9007200f414c8009000e290c59d8419113223be125949318a609c49508cf2913300f414c8009000e07e414f88990722440c6a9838516b623bc9924b3b807200f414c8009000e33ba521c0390532001c521833b28f9290e5218ce90a05290e674803d0532002c14f8d131a3a0cdc962813514862cea68ec0390532001ca3e4d13807200f414c8009000e141c677c33b0833087c20c949299d300e402083e499bb0cbc961490f8d2e243a20ad00d1ff61054804441b883652da655d09901c9329603b815898ff113422981dd11ed))) (q (q (ReplayFast.packedGroup 6 0xa8c109861f160e531c59d82fd0dda33ca463c299162122ae27a90e0914f1a5c31a90b3074a42ac0a388c7297d09be1378d588ba349542e8840690ef264c481448d89ce12323f5c0b504532f343f58229046e3d0a3f5c8f31d1908c61188229046e3d2a273c4e7045208dc6c042319e2608c474944e79ade08c46ac40b58cd202d419b84e700ee0f7c0938e3506d200dc5a08877016e43240ec817902ee068c9fd8c6f20620a8472c8bfd052d139e33484e6816b02d4334c00f01e2029c88d829901a62cc4132451f90760e2425e946b271502d603b83dd07be049c05a92a9097f42f415040b586d2139c01b887700de075c0ec88a709ce02d48f5836910ee076403b83dd097e0cec5268500897f0da443b807707be049c19f89510fd64fec45540b586d2139c43b81d903ae00dc037807707be049c71a8cf9001a1c4c5ca91eb0cd243cc19f84f9097e518c28f8179016912fe01b806f00ee38d445593fb097e4292334c71303ae00dc1ef81270cd225fc280833b0572314c0bb8bfd016b4fec05a4b9586d2139c43b81d903ae00dc03788a792564292273c07707be049c6034467851e119a26dc9c515ae2b2c70c8ad2899b1f5426684e709b62f22266c4cd151d009e01388a724be3bc468b83d31cfe3a225c9c19f192e069407c4b9187d24e3a5c6c3d90875125e24c849696ff0d747234b7186c204847234b6986d61b0c37b4b6783da48b25a7d31f01be22fa592c28b134d2c060f392b0955307bc0f38ad293332e842ee899894db07bc0f681e713f646f44e24a0b826a27ce1b089a58236391a4cdc989026a391a4c8c67b0d02168a4c4c187131229c44c88a349313046c08e8b3288371abc05c440f883640f4207905c82f74aa4048817a885710ac98e4497892e39b24bcc00f07b6049a4aeca1901422982075c00f223a034c1d280eb12ba0f92405c36710151ab63568d671d7d25ce34686b4923316dc48c8691060124fe0259387001e459a469c8d304da097c71248d39c22099c6fd437386d2234a07ec37301fa31da48ed00100ce01a44d848eb893a16c49a548bd83ba088a459c4d516c52196019849d00e116ce9ee8648831b16cc0c7818d1b6916ce2d98fee8eff05045b8472999163f3233ac1f5035912564b584950916126483a4419801e01ba038c72900e1088e49a891504450ffe1b4911d04410f9e1b4911d014d00b633a919500590dee1108c08814f088414c83ff1b760f9c1108299180e0ffc1bd80a712e62fea1ffc3ff180d0f9e11083e7180e0dee078829903f2279c8f4826d04ce36ec74e897306f633c21f3c221053207e41f380090032446c20c80830efd0f9e1f38221053207e4603877f81e224546798719861e26521f3c221180e1c64110829901e230e41f3839119e51c660ec81d704420a640fc88a5117a2fea200cd1f18050f9e1108bfa854f07043fb8757289d0a4660a8bfa805739ac7108e06805300ac703802919b50886357826501da03c42ff91e9149603c414c81f9053e11ac6dd8865119a1c3c37389e707ce2214992891d0522088438c889b0b720cdc19d84c307ca28cc6828b2d164e2cbc4c482a687cf0a7c14c8dbb10ca1b9c387846b01e207e421c80af086e0f9c1f2877f066e10023bfc1f90efe160447585c7031e2aa2424c299053e11ac6dd8d3528ca233421890f1097a3eac79d8c388eff35fc3bf84168fe3003c8f4477f801a041c01c877f148508be86687f9106213bc38e92cb0d1a08bc95d474989c202b2281d10f0f22212225ccca1127e338216ac4b929690516161833f001a0a640fc80390922259425c81a1111e0514459875b05aa077c3a442d583420034161833f028a1fc4683846b197625e428184d905a925e62c383e507d2464c2a7850092cb02940cf8963828a2452419c13f042a031403188330e761cdc3c9910f060e1c1414245c18e361702203c5a30c0e233437a40d78116035c203495f8a9a1c924aac1a9169e24aa3f7c0dd0fdd0ea600a83a8928b003c1f540eb801e03aa49ecc3b192924363898db28a27013c289455383d6154a473c00f1921035631780d491bf0b0c729489d840e3a2a44dc2c31dd10ea600383a884030cbc100462d83b218b2440c5b71b8d096646d825890df344c957478388122204201447f9b9e303423f47819be20cfa357c6af0be6003c14c911e8d5f17cc8c486af03f203da357c299254517b685d8d7284971e044738da7031638fa068c0d116d1033637389448167033403b91e90496033405982a1050e1aba125c0cd0bda449c14d80770f06092c6dd88cd011a1aba125c783019a01dc4378949049521be8de85ec8f0717b406691bd017117b606689f3172217b45c6829b1602188c3c18095267249f48f48e030e6d1e0e066829b160217b45c689f3172207c443792490f061cfc800909490df090c1324749a20647a22f6c29b221a03344aa82650c5202e44419273016e07d4903803d262e31fca3a899b0dd624c2066c1f9053e221499294b505321d2459285ed2542033469645ed8bda0d841ad8ac324c22dfa3a4c29f17260a645808621296a0c8453081bd066e2e545dd8b6717ce0884346813f1d223ccc12f94548bdb4c942f680b303f252d414c80f1292632ec62b822110a633fc19b8309012e2c92059c0950bfe2e4c05c89f3237a07d45c8920724f6) (ReplayFast.packedGroup 6 0x18943be8df527be0a8444781f30801022603782750aaa498436d8089010a436c6fa895b02b10226037929d0cfe498436d80892116223c6fa88b481132354037c7450d861afc00686790cfa01bc044812b0efa2f7c179412b811201bc361930105e5022603786c3178d01be33e812b075e1ba404486d703ea528414c806f256a0e12037d1bd001a181c36b90f90e8e03641bb80b1101a01bc0d888c1051a11ba1bbc88b07024c243d14089875e1b5c37490f902561afc33e91bd03ea5284044838506ee0a8405580a5015e1ebc6c587a311150ebe00686790cfa256c3e5877d0d22528464382a127fe029c007846e82571b0c35f90f9001a19e433e867f26e204ac39983af0f961df434891290fe20a821d7c6c30cf243e435f93710cfe19f4006812b0e6611d42c18803075e029c383c07723d104ae9b8814d0256432c3be872508ea1f4c18f4295852a33c20dfc1bf10151bfe0df88088df706fc85346e5837e1e1236fc1bf0e851a560df8762839b06fc0e64693837e1cba2d7c1bf100d157e33d86810f11156e01d87c0892f0f7c6db4107820e243224ac1130a0d122e245896b092a125c73c455989921b34272437786ee07de00681f70ab219e430486e7123115660fb86bf119a1b0c2db800d0cf21a4466745499a46350c24c8cc483ef4c3c3098559067a156c3868559115e0a7c05c81870a92191c1b4829b0ede4a8c04b88c50f16327453293a503ed156e46886930d2a32622acc29f1106191c2ac45498c8e0a7c30988830a9215664968d75115e51fa2a4c29f0c264cec323833d0676240a28ac253012d12c62db860d1c9d06fe0df8c93184609b4631441b8f4e2ea20e5c6611c26455c258851508e906fe0df8c01184609ac63141bf984606fc623825f18c506fe951829b0bfe0254357841b037e02142f9918907861b7c5f88c230472323a0dfc7070abe06fc0e586ff0ab2280c8728bc488374a8c35780950bfe1c1c2af855b037e072c37f85af083610c42288549140243945e145af85364a8a20dd1bd083515267b586e50d5e478c2a48a52805f00bc2d793448ddf222c2cf83ca84c3376c7b782611df9134e27684d3150919a66568c068b7f16fc2364295926e0a5218ccd9b0ddd071e41d88f7071101f603e8a2d038e356c1948af7131e2bf2182c2a310f902763fd873d188501f604e8b0d01d6274c51683191606019427680771a660c6407581c71606027458689d3145a0194276863b1d922c3c03b85970df607b403e866915fa04fc620874b0ea21e4439e830521622c1c31488b115fe3bd41528af68cd30cec685463b80ca07b43fc87fb0e9e1cf40b281c516cd0c6604e8b0d038e03ac4e98a2d03da0c6426484f9161218ec2b687f90e9e018c8fd463b899218ec5518669160a14cc4338b0a8cd3132431d8aa303ea14bc0e380eb0542184c5b4463b8a5e28b45848141038e03ac4e985410a6a2c1458586d9241624f404d89c315fe0d7c0b591c115ee19fc379431986322a8c51681c729b2282c57b4319813a2c3431d8b050632071c51680eb13a63d040fa8af72942018ca6e8b090a4247948f48cf90e6250941664319838e007c38f8b0f0c260c6231dc09d161a071c51680eb13a618ec5518f4103ea2bdc3a2833b240e2bf45858063027e14cc04f909b01ca1bec39d8793060a0a8c152929d15fd18ee0e3863b29b22bda31dc0eb13a602745868a2d0c76018c738463b945a150439c85798eae066a04ec63b145a03ac4e981c70ae62c0c032809d09ee2c2467787510e7a19a204ec0eb13a6071c2b98b03145a01942bb852f03fa28b40e380eb13a61b848de857915ee2a8c585811b1ce205b439c8757013919a604f80e486330c6463941c781d6274c0e381ed1459071e5168899162203ac4e981c7161219a45868063211a1d4439e91bd109119a60e38b0902822c4444c80eb13a6018c95741c781d6274c33487f90e9e018c0e34669962219a49d490cd1619071e33493a9161a226458880eb13a61c7427781c72585226651683351621218e2ef85c10e0a2a4a424cc43154519a65818b1101d6274c03b80670bc634da2f6ca89295a2b921abc1f3192e218c6d782fc85db2624566414588ea1b646d640eb81d60a6457b820d05da2c4414f8b0f0bbe02b41998ec106ae03ac14c8af7041a0bb4588829f161e177c76a82ed01d60cfc14c8af706c20d6c5518aff028a05dc94e8017061624521abc0eb05322bdc10682ed16220a7c58785df015a0ccc007911b01e22c0c76084f1016a2262176c0eb05322bdc14f8b0f05da003c58185e1041a3bf2176c2ed022e0a642f680eb15ee07e4a5a94a1002e120407680a501560d5c04b8c510d861f049d283eb16050bb62f694b5294203ac14c8af7041a007c3348e07263e223c5218039101a03b41768a87070919a6075822107fe034c4248a43176517b6075829915ee02b45058aa286eb04d41aec3611c8d03de1ae889e81d703ac0de88c681d702b414c80eb09e213742778b03161222ac58640eb85320cd414f8b0f0bbe07e42f68b0d03de2ffc4cc8b071606034c00780f71822303c1ba86191c5a508c5848b0511ce03aa1bac0d3053e2c3c38d845300f60e741ba8b088bdb0a6414f8b0f0bda181431dd1ed160917b6a5a91eb05320cd414f8b0f0bbe1c6c19b866915fa1a342f6883f0c76)) (q (ReplayFast.packedGroup 6 0x1cf410c8ac316ce03141cfc29b1541086614f89c515ae286c031833b157604fc190802725861d4439e81f1216203a456580bf018a42f42298aa1074e25da0b1c4e31599009e56b8ad302c6286c14f89c50ae62b0c03281ed1186086426484f7159a2b3c0a0839f159618a485e86090c1e47f449287df118a23447578d410dce0ecc01342198ae62b0c46184d10c52189c10c948f079d134632486090c1e333a197c7df1189058e56b8ad302c62b520fec3c71599058e0b18ce9159d058e50d81fd0dc22aac1978acd078e13442b393e3158608342f0806904822f3c0b1456783fa2b3450d86e1078e04d44e280630ae601dc66045638e0a18e46808ad7066a2a4c26484ef0afa2b4a2a2c54509e2177438d9197155a2aec566866f29322aaa2a2cad315522662273c335143513664b38fbe88f333e403b84f92659113e893897a885b10b48a28d21092634f2216ccbf198a11e4661418d8d0a425a0b3c5e9085a059c2ef84d9089e056402d818c889f18e4070857d0d4e17fc38d83210a8a044c063861f1fee02bc511418d89b2059c21685e90c7203842be86a70bbe056408986ed0e8a0dac2278a2303ca026c0c691b30ace139c49f8d5689b317fc2f4874909b10fb60f885df0ac646cc02d83ec8bd310b40b385df0d4e18e4522833502a61516070857d0542044c2a285678afa0a84006856702b236a471a8cf9006e248c96080228acf044c093842908a21bb40578adb2476063453e8d568a8b038404d8de5024e10a422880af15b510b62ef80e100ee18e415089e71dfa47a412f82871edd0fb677e826b13cd059e2a281670bfe132426c85df0ace019c534806701c217fc2ef871b0c720a848f5863f103e1f1c1f6845114c6031c30f8ff7237a28621f6c52f0bfe03841f6842d212624722b3c0e10abf01dc69b454581c2059c03b85df00c634da0b3c0e10c721c6c2ef854500c6211c52281ed09920cd486282a102ce17fc26c855f1a1e0f749548bc116de1a8c52f8d6b051e32722afc0b51a6d059e27a855f177a2db40b39127066e2cfa2a2c6a70c720384150856705c217fc26484d901c218e435385df0a8a159c38d8a81018e187c7fb8a231a6e02d43a245458c721a9c2a280e10acf07f42bd86ed0225157e2288429024e449a2a2c63901c20a8435382e10bfe132426c863901c20a8438d8a81018e187c969884f1fee20641ce8a23106207d402d85df0e3622ec8f48d2b1c5a0a341478a4f149a2a3a26ccaed236e3b22231ca350c0a290220accab0bd10f160d283c4881f18ec2b64401996e32841368ca882e7103c20a40898112204400c817302150ebe042929086a71b6c1a982d3851611d212cc67d0cf21df445a420b8e4a21820a9c1f10e3a018c27783351ac64abc62e8709038a07040a9410f85e2197c1b48299021e0cec92c836905e2197c12c820b014e003c40b83ea84b30b4c1b48299021e0c24185858904b20e14078846e8417082c3c480d304a50b4e1b48299021e0c3432f820b0b6e1b9c110878908e9043e178865f18ea043c19f8d6504b108265f98bee833b1a1488141738512095208ac1150d0206740b9417f89923a520b9c65f057e05cc9c081f50cea05fc0d8419d8e8a06748459261022a16241b4830b231222920cec6db24c20454340858900de1d1419f86f511aa0c2c8c4892a82574264764411580de1f92057c6ed015e06d408a924527010456373809308ea2c9413280af8dce024c23a88d10b6e469405784370256067408a81270e89067632f81af054104ae373809308ea23442db91a5086235b4376865d25e624c40fa819c822b1b9c049847511a216dc8d280b1015210dc218800d0dda01bc8de8187025619ec2af81af022904ae373809308ea23442db91a5016202a4057800d00de0a840fa836b051e1e0208ac475119a09fc426856709d6141416940938b6e04ac0498d5d022a0992049d1bd00de04542db800d0c1a397428080931bad04560958659001a1bb40378115034a067c01e820901da24540578965101e4c943524209822a4dcc10492f3262e024c00685b70dda01bc8de8187075e18344d08e5d2116140416943af822a4dcc10492f3262e024c09585b70dda01bc8de81871aba0784930938117f20b4e8249053206e401c2a28f90822b082498b8713022a07cc071822106d5045609581150b6e1bb4498888303ea0dac34e82a0822b1bb4498820902561964389800d0b6e18344d081d5015e02c472e82d303ea48645aa8747022a0a82169c1f508c5082632c8713001a1bb46b68c2f27b217c42e5869f24ca06d421882d2812701bc00680930b6e183472e91bd0e2d024e0958659001a16dc3768d5d24c208242e593d9075e3adc0498668875f1324376806f237a0ebc27288af07d5082637683af099201bc8de83e109c904ae32c8713001a16dc3048e271cba00343048613053e16dc37386ed00de0ebc43493e7041213640954209801a35b4903820903a63432095c7831bda3722037c67d00de1b9c006812b0c121f7c468412b80de1b9c095895b0e890ebe987936d036904ae037800d0dda19e433e867f035e1f2c15081f3234a02bc63292eb1d8604ac0bc80411c3d0dde0068690858b1c4416241af84f6007c3be412b801206ba044c28b27fd01be33c867d0cfe003403786db24c2022436186bd1b12) (q (ReplayFast.packedGroup 6 0x1bb422741338dda04a4099811707a2132408180cf0a5e52d44a48d4509f6053c00d809f139627049da89a8829f026c05089f913fa26c44fd8141290904ce37682fe82633e9433b8f9a8253040c06786ed10d20446a5a812f1291042e571801a82071bac08186090c1e00344688e5d18961132081c57d1f5e1824307800d0dd6234472e8c4b0e2d033e89383c1019e4bfc6be8fae819f033ca1a40f39b62037e1438e58819f0f0437686c725fe3eb466b947a8177091459040598b5a04c2018cb47169628e45a689dd0e3e135c6df402580b2037c01293b1005200c47f891930b0e02ea018c03f004a01640fa891a804b03c401480df007e1f0402c80a501e603b40068025261200c492980230206245406788a510a61e3417e4103a612161c07880bb01bf00fc3e080df122200c206fc2ff092e17f2040c2b90cce0af202cc0b901e2016401491ea80b300a40408b1c806300a4040803f004a4c24987858921e200c402c81a50106037c6bf935d05b9037e0d28ea314ca4c7c750888f117e03b406f828d23d1020e8c488be80b300c404093090b1600a401f805908e60064009837f016d016604093090b1243c49118029006224c44a18417029e2ccc5a48b3d25c246f45324031826a00a498780810062105c0a7853b078e4172018d3090b1616fc23984b3266a044448a4029810200fc01287c107362d7c86880290aae020c2ba80b9007e0a7c01889a3042e0e4c2e3896908c64ff49ce403181da00fc00194ed0de20bfc17e86db0206253c3c688b700b221d2015c2c30a2a0b7a014c03f117a00fc3e08b5f21a20e6c2c3858f021631e40d584170052068c0d481870b4a24ac4aa9137020637845fd802b006204a478e826d0911042e0d180a5122a05248de850129da1b1c05dd09723d10206040854d0175040e17f82fd02160c2c16040bb817200fc0408935010200fc1cd821701e603b42c790d11aa202ec0298023010e14b205dc081007e2c4c5af846e810704cc41e931302062452040c08302f200fc01293090b16163c05d8333016e220c630808103ea354205dc17901da03cc0528d51180a34240e44083807e517c05c80bb187230b407680f3010614ac63086651aa10f1e9318fd68253319c0948f8e8727025c4cf82de804b0f648fe83c70726413c1ec8024878f0f6425788a087270f6401283930b0e0e5400383bd095e3f4c1ec80250726161c1ca8007077a12bc1368ef687674c2c2c383f4873f1b9c32d84b086f31bb40974359801e0ffa199c03f08550c766aa8e51083e39aa16bc2c3026a025a141c64f05ae50ca120c2650d5e301a11fc57b09fd086653a858d14e5024e92a80930f3906ee0d180ab014a258a0c0c6e908e903761d280dd0c6a29320b1c6d91e7643e40498474827b05ac12288728277079c1999384804f248434a401b9436009c00d8acf09ba058c14f89c500c604f40f691fb0e961f7496c84570e9e1fe43f6839d02821a9c0c08ad309b62d8c86c88dd0a5e02fc0ec8aa106ce1b7c286813b15a10606013813d02c60a7c4e28a1b03da006c56784dd00c647ec3a7874b0fba4b6422b814105362a841b380c5159a1b7c22c816903022b420b1c01b159e009c0b1802715aa006c56781bb138a511450d41bb95aa04f4013801b159e1a2c3538d01152620dc3f1871b14364b640dd8ad315522fd49918483159906ee00d8acf159a116443f8ad082c7133c566413d89ce009a00dc01b157604f4561802702c6271414f8ad509ce286c2ee854510721dc40348241047e084ca6d820d1555058e01384e701c204f45618a1b00ca04f456180271436006c55d80770bc62b346878337026a0f1c664401b827a286c0138ac300362b540dd89c504322b0c013832d00362b54278868d0bba2a4c281882e8037009c09f8365053e271400d81ed18b61d2c151910f02c61bf414d8aa1018a0a0c3498243048a05a41ac8abe82c7009c14f89c50bc6430a09ec16327522b4c09e89c5004e1a9c50d84ef00c6136c31483a51d3e4c8455081b915761a8c962847503fb14743c741b9866a1a347c6813f042a06e20b1ca1b15aa4ea4569813d138a009c3538d0102a504f6013829f15aa286c353813d11562b4c86687f91062158c2e0413d9436009c40f87fd219a22ac5694027804e519c50d813d15aa009c0b18ad706762aec09f8321067a1c7c0fe951684330a645504163a96a286c01389c502c6009c09e8ad51436086455d813f0e3e0ca46df421995ae1a6410c8379063908660138219027a2b542b48a1b15524acc3fa910f15ae230c109839f138a0a64550846b1fbe2b2c46c87cb28c90e7e0138219027a2b542b48a1b15524acc3fd873d0ff21d3c56b869900c64a040e28cdd1dea2aaa142c00f02b10866a338026827b2b5c10c813d1596230c62590bc827b04f414f89c500c6286a09eca1b15ae086414f89c5004e07c48588737221e0e7c55d86990e761d3c063829b1542188c1429249042609146b5831d157e2b3c09e842109ae3374555439f853e0e7c4e24219804e0a7c4e28ad70676286c55d806304320a7c4e281f10c5618a45508acb1f96485c8584219853e271456b8a1b00c60cec55d802703e2086426b84ed159e2b0c23d8acb21620a7c4e28737221e0e7e7e5839e84332b5c19d8abb143604fc14f89c500c60c8401392c30ea2) (ReplayFast.packedGroup 6 0x3a5c0fa9301043609520cbc01b0172065a10cc217012228d4106829f112e035413c81271d72312c70e42178536024451a889706b60d8452a801b0db64aac0a186470c1e18241104143a53a0a7c08a8766812329c40488a7b067a076a048c14314ee09f414f89b101220cdc523859b14c2074c10b87f5221e0a6c85e8a2b1f9629ba10bc71d03e215bc297821683a703540934091828629dc38e827d053e26c43a2836b0036074c14d853f013632cc3fb87fb0eae1cf4968927d14aa29bca3a809119ed050e13e829b14560a042b993a914f629cc538868b224e52641908a470286085418387970fc6487410c4281a8b20a7c5308a7b0bc609fe48e855e84fb132413e8a6104fe15f453b427f8ad221ea13ec4c90afa29dc2b4827d14de09fc19e83ca84ff0a7c4d8874500360a6c04d8a2b25fa090c1228cf714a909f614f90bd01aa049c37742798536298414f8077114611ac14f870684bf173c2358733129a23fa123c02504c9035606a85b90f5e4c24004889304c900760da801c84570de48fe40d581aa0034442863701a101ae0358cfe81ab16e421486170cc60a84228807301aa248c1324225880219cc25c4221a4664a844d386db003221da10ecc0518be14a210dc0090022223c410413da21e1e6c09e4211801e4472103c51b1b16390461a42059336006a0e6c9891c8d007600e801a839718ac31493aa82af064400d40a789da18ec8e3403980720a64053809101a630441e1911b07cd00e66e18299014e034c01c91e902a311aca6284528073029c0698299053e0cdc19d8dc303960f9c1f993a5007205446828155158e0d844d28a6a82ab003414f8481014a06ec13c81792716351c0714039866e00340fc803912ca16020a8c5ff02a2215c1849493040e383c174810f1e29054614f832109522bd4519890b165e188438d863d1032207c40a876d1062443c7978b2b029a24540b481510422086c68a94931c8e3d840ab8309048e091477d88d71f0e1a24102415186ce337c7528e0f047a05440aa827d0399086e12f8cfd04560a02103c25f05ca388a0e5c3850532029c10391eb08de11ac0e58d35085e18b2103c29908de0cec187831108d633ac10342179b361bd2103cea905e5072e1b4830f116e245425f886c839334142548b2f1466275c0a98b2c8353236c1a78a86831725e41f0414f98f20bca099ce3527861c5a098cd770de104be097804b0ca904be01d80748253012c03a411187f621c2081c103120e3c4a081c26d0f9901d620c8074819f0dac0e9800d002a0a8431a80cf022616dc373865b020622044be89832551040e2f985f11a6a11da067c2a1002a033c2f985f11172395a067c2a1001a033c066c5b70199033e00a82a111b21b3406f82a125520f74a3f401580e608a2003c007002a004c61c88f480e7034403981030b1218344668111126e4c6c0674111854201cc081860d022101ce03982a08207040c30b85b9019e0a84088c745017238ca067c127019d040e150828f050e081c30a81110b46181c45489850022004c09483690de645c4081805282530a841478111002e1bca088c65b03a9034611094b480e717242e688c50d0a32746668299264a034408890d3156e01cc70f4111822624b436293b1024d034614385cd0b92333499282990b9e17f41b4811101a20f92088d325043a0a34143821b0b92173446291eb0d0a1b6c6668cd9001a17fc6f18d7f01a2228c088812f02522cba097c2fd0aca099401e80230152261a094c4a9164e2cb41f689d682231b1477a84c9164e2cb45198e85165d03466188264819f0a8466c8287019e16242f785f10c1a233447f89372296001c441839701a1033e147828706d2425c28981e3001a033c30a86070b4611d44c2865b11521e74008801322e2040e2a585550309033e1438369212e144c0f18cd90c2e24bc2db85b9019e0c4449b914b1106034645180b31836104c11c8946819f2214147828719b2231493f889b019e452c11288a30022220c28f80b2819f0cec19b80771a0a37644f3403392a21402016c7172901005ea5a86ed002e113c65240178c26185430694b5001a1bb44a581128003040c00686ed0002183430a894b002e044c00b86ed00021834006861512961554219854f02061bac007894507ca14041d583a51d6a25f413f813504f604c407540178dda0004306800d0c2a252c2a787b88003033c00b802d000225245298da0800300b437680011f5e43842ac402d8dda00043668103050a04ba00bc6ed00021b347d78103005a04bc00783eb261e4dbc00b402da37a1392000c74501a20c546ce8103000216e46ae8d871abd000637680d1062a36ac6d485a9029e040c0678d9f0066368c088864d090a38ec016812f0d4e13ec3388ebb0aae209400085090ef500b62d4800f026a329c161802c80670c540688d9f029e040c06786ed006652d409740339b56214476d81cb08e238ec6cc82c9006623aa088cdab1b3a367c6d182e90c9a2192068c103019e1bb40948edb01a20442098cb871c7103be00780ef074a50b2068c6ed02523b6c04a8103237a04c40f9897b001e03446a9936f223a0f94a5d84b5118903464bd800f01a104c68de81030dda1252094c7450dda04a41e888510206033c09983ad026a38ec35380950262062ca5a810a826304c43318c4c829f))))) (q (q (q (ReplayFast.packedGroup 6 0x67c48a803d054e06940f1810906264d741a882bd87160a42153c03d033e24540d288b703c60a1400682a7121e131c283838b057a1f5c82382a0857b0a9c64284c6854f067c48a81a501f2459c0f191e9052b0a342354285835647aa140c7b1024d09fe26a92bd197a22ca13ec8fb1d0109e64ad91d684c70d6401c4029886a00a20a9c5df02a5098638d854283af075c38c408d8be602320e6c1d1039909562fa8522849703c4864423d87b60eca118c0af022907662dd86ba838307640e0401380260ea20e5c29f0395089e17a8135015e1b0c8de8501190a124408a833f029a0c7c87c92f3258a50240ef8513078a0e12111cbd911bd088614f8636842f08c419241cd83ba203a0e0c1cf122d0676636804700920044347418f831e07041ef8190831f063c0cbc0770d5e1b74132418f831e0f7c0078e3519f2065c0ce82ff042e0884387892d0e8a240c0898bb921920a6c95092f1039908860c7819d042e0bfc0078cf91c6a08843a2885106d6432448181cf06aa19a2110c18f07be065c0ce821705fe003c67c8e3502262ee414d86470e8a167495089032192073210bc00f1c6a2364089829b0e8a4a845744205851a0a820e6c2fb1c760b244898c19093a2abc04d848c833b003c62c4197801e3164007818f07ba065c0ce82a1255201ca0cec18f032e012c0078e351a9a2d0467c83df07ba0f0414d8227043e47fc0ce85870b220b7c1b581d1062e0bfc8678a5f26923b14a6783831cda1b4476282371e0e3cf4775419789b21c2c0cb41c18322003c0934191807201da0c7c7eb0dda07045a0800f1c6a353449f92f5024e06d40e682050036092c13088e31b8209840c78191046e353a102cb4108ce4bd42db843d0be2334c66641cd9682119c0078e3525ea16dc20683890be210246698c9c83831b9c025819d053201da0cccb5505f9065e60e8f14832b026c4ec41758142042a0b3c09f0142273a0a1c7f90fee1d3c3ab816103820652083c53f1c7a0a9c2b64103a2d245f2048c0d3001e0e948f091df07c630b480140898e2a01d201fc09114f200fc2ef85e114f60224530403f82860da40818a7b0dc200fa081c03f012229e438d814306420cdc523868d02060a6451586210a0608543b58815105e08f431e86b304c617fc33686e50d9e1bc2081c143066e291c34686a706d20c840488a791362040c8de920714ee29d453883cb03e214c456488408207024453c89b102ce050c19b8a47003605d453b924114ea29c40b685390206041c13f4103803640bc0488a791362059c346871b02860c8433686b3106e1d7405c809b020606620bac9b102860cdc523868d0b362984083866d108a29c20a1c1430cda449c53b809114f252d44d8803f0cfe29ec1e58d1c8287449c3a2809114f252d467389b102ce033c2528a7a820f0c840488a79011229ec4d881670dee14bc37886cf10aa29d43b38a5506c6177c083801b0e3629c4673814302ea365c537861f0df5050e817814282eb0d8c0488a790e361bfc549861f106e29bc3d087a7105a29ca0a1c09114f21c1434685c1148e207ca4c875d27ca28d2083c9b1011229ec0488a79237a1e6453b83cb01ab3b243fc87fb1062206c4314089820e02240de803e811303542b9808881ab006c33f8a35026a050a044c091011229540ba8ce701aa049c06741758db61e6403792ab0de21bcc35780d5024e0002044c089020f3d0401f4089803629dc538853f012229e41af91d5136206f4102403f946a08340cb803f0442022400d83611ac2026c16a89b0811307d489a81b302ea19a201fc197039a28d4297821706d200fc1b0835b0036295436d929d2336041c23a403f946a14bc10b8369032e00fc0e6820d0446095436d86eb070a0864044888684ab088c0488a790de23b542f08a6106b2049a111c09114f21bb4374895b14f6177c0818ed4842f024453c91270e8a52d453b801b13620d848ea4197839a28d4106809114f2377c0cb821718f61ba423a895b14f60cfc2ef830d1051085e0cb81cd146a083410b94ed0ece29545ef835b1d2e09145158299267632244088096842f065c6ef88af06d200fc0e68a35041a231494c8c8514c2049c0768a7112e211fa0cbca350122065c37b927f110a226a0cbc03f039a28d40cb925504ea085c52a8bdf007a0d6c5f58ea31c8e12645384197946a02bc0cb42179bbe0da40e68a35041a495413a8c9d14aa2f7c53a838106b63a5c7518ecb048a142c5158ecf05324bdc05c8ff1123500fe0e68a3501aa085c6ef803f06d2088c3e086f6844700fc3e0822303ba094c01581ab0ac1085e06a81cd146a225c1c282170ece1bc410c8a550dae0024008835b103a01d4a49421781aa08348d48217044306d4350801a84331d9c94386f0842f196c37485bb0ab61a0c6c494d7060507360488d47039a03549ee93110f820e140048df4839b28d41068217043235840e6801b013609044d841cd842e08640488d470e1e28d410681f50e8a073410d931f034237d414a8c5484331c3c51a836106b6006c52a81f52556086c6fa42178e1e28d410b836106b6006c52a8dfd2555085e93a8a34839b1c4c0fa8a71146a024410d88d51bea29541ad8e471d8e1cd424e8cff1db1065e09a801b02870d840e640918432085c0488a35041a0a6c515829f1362065c0a18a55048a) (ReplayFast.packedGroup 6 0x1d1401680d105420cec07080df00e503860c891e881a301bc06894ed0ece1b1437886f70daa069c44d86e100de365437b8db70a5e1bc49ee84c90f32112c08b8767237a223c5f4851910fa43fc01f8b39276a2c52068c06f0de21b5c3a283690ece095c14840b380de1bda016c00d005a01bc07086470b6500b6006802d01a2312c03b81f7036a36dc8428eb70c8e058c1b491e911ee071c26180b281c319243078609065d02ce03785b30c2602ca068c613005901ae08883e880d301ac5c780690642034414f829b224e27dc03e8bad00ce031469387370e7a443c3fd803f00ee165ca3f86fd0681034606880691ab605d459940d19d3601a601f806b171e01a44fb829f00722ebc2f08fb280d301ac5c7806901c201dc0688d1104d6336a068c06b01c201dc5c7806901ca1cfc40f8cb1244634440688d85175e47a414d846b014503461368cda80d7055406882c302a2060c0e98195187e22bc71a8675070a23540358a9f1bea09e410c419582aa060c0e980d102a2083401f89f700c6335425c83b106b602145c0821904624a720c1c0d11ab638520aac0d102a21d140688151041a00cc766835b17021d9c087929c82a30b0c00d82ed06e90346599803f02a20a7c14d89f700fa060c5d680d116d60cdc210845503b6377c5c0801b1a8a2ec41af83351b39034603181b901a205520c1d1bd2932006c0688b6a82a300fc5d7817528b252645d88cfb02a22dac38d89f701d622ac10a8bb5107d05d65d7803f175a07bc0ba89f701d606f431083cb19f6358a0bacbad175e00fc070815317623d0406b8d9282ab2ec47a0801a82a303845d7803f17622e9ca22841a829f27d403480671365013e10f804f02a1049e6fa864881df4c5403640e3a92609b467940db86d2094a03cc02500f1035e19e867f019e25eca6c40d1865220ca05ec06306c2080408d844481470f040518077114502ee9b48384815724fc11440a397b6228c1e0803901463eb407882371069028e451818f014502962cc82b704b901b6019812680d717ec1714033a96a003c14f806b014a07e40559325110a003406880ef01a6088414c83ff000e440ca03896f1c9201ac068800f07fe02ec05580a503f20a7c442800d01de034c110800707d64c9414c9103280e1bac1f2803301c6000c05e85570ae6186426483210bfe035c5a68b4700da12a205ec96f0306378416b8e4929262c841af8aae80670a7c98b80bd10fe00ca05dc0d1001e0ffc055806b053e351c3ce80e3193a4c5a055c263086201ac06893f901c5029614f800f00d6052444286af24c207cc79d826301a20034012930f015602940aa931701da03bc69a80db08da20345aa8357012e39242d080bb01d50526007945080d71bb4007829f00d60fac21481491a8e038c0684149886e098a035c00d0dda471408786e70b6e1b0c0a7806b0c1a07540a4865d067e140414c8c8280d70a7c035414f801a1bb48e285b7001e0a7c0a78885097a2c64068414f8d86003408786e70b6e18340a4833f18522ae20a4c0031a5d03de0f7856f221603da0a3c32d1601000637880010de504de11d8233060d042e0858175032904b620680b9071103e66a58e7481af1bb420b409394ce01f2041c1f502f21de401281b080a733e471a803b0096008a018c06f0aaa1b1443c8f48805b01bc18c402580a601bc0d2803d00a63d0445f80ed004a4bdc09b8a5726ba21f40168f03035600c4987844a80630c8401080ad0efe35fc0184053807a0094781800d0356067c0d2808325ee0bd402980a50152021c45b88fb097631c41f484e5072a0f346998e7d13e9014e01e808325ee04240128f03001a067c0d28c9717261d7c02983e909ca5202041c03d004a3c0c00681ab033e06940418c710126035c1778527043a021c818870d17260fa42758d8f05e5035e04181a5033e31c40128f03001a06ac01e80d709ca03e464b8053290103e60548087072a372206bc083012606940cf8c71004a00341c583e9172602141484093834a067c6388025001a029401c8b9307d1020e0d2803d117e03b419f81a5007a22fc447802d26ba00340d58093040a37c2016c025007a00b45ad8083053e00f49ae819f034a0a6c19b8351132a22442374083825a00b414f803d26ba0094781800d033e069498781f707160674272808305362654a404083984205345b08bab058d00b614f802d0ede06940cf803d26ba00b444788bf03ba020c09b81cb0c91020e14f800d03ee182c3088431067e2ae469a829b127500b614f819f034a009400682f5025a00b4041838b01ae2e4c07c8c170771035e78181f70e2e4c3c00681ab007a051c2f88a4b01ae43620a3c8fb04fa3722041cf03010641dc38b4083853e00f40a7402d853e067c0d28891004a3c0c00680a9192e014c7a0802c804b00940a381ab12a5009604180ed0106003405280f10356067c9758025028e069401e8a2f172615ec2ea4111804a0f92041c1490d8200f49ae8147001a06ac0d281cd0152020c2c485990bf20a1427f8b8d02220cf45a7862f0dc62f7c1484083829200f40d28f4101060a420e6c03d0ede02dc0f0833912ad05260a381ab034a21a40a4838b047d052601e80ed067a28ba0a3c03d03560a9c0e6800d029202140a39395050a0af416442a7850a00f415392f705820b267a085068583)) (q (ReplayFast.packedGroup 6 0xd744ee407b80c227244f8807b13e201844e4867f067a0d7c06f8077029e344203dc13512262dfc4ee406180c2000c7a08745294201b44f489dd00de1d9c6ca88cf00f627c2030c0ad000601843a2832100da024429780b28123018c38f912b10b643ac3fc81c5012a1d3c913815d0992045c0da806f026101ee034835b054a18147c44061800e3d045a58003041a01bc3a2806d0ece36545c1806906b618140368ed680bb053c0744007a24e01b48f68069237a000c6a286052809000e0038ae700f60174545806116ea04fc1b2800317ae0cd45038063000e2b9c0f4822f17a647b4893806900da39c4920873b0e6e2f443a7816d02ca42343498ba51796031c3d38bbe80c30cdc077405d8006281c0038ae703d251645e9833d0cfe037c54580ef01ae2e6c5ba86f709da0ca4297840e809f19fc06f4007800e2e6c0018a07237a00b45e98bd70e3a1d1419080a71515001e545805d000e2efc2b48003140e07b403190b10e7a1fec8668bd7009e132407a87b4809f000c50381ed00c642c439e87fb219a2f5c7a08b4d0e761d3c66e813f0e8a0cec5ba4007800e000c3a2806d009d01765e98551000d013e6ca806f17ae0a848de8bd30006281c74f92a917960e743e8402783e2165c68983d4800f01a43a2806d0006281c8de8bd303e2027c87c8bd10a662a2c031909d01ca1c7439e8bd70ff601bc378856d0dee13246bb4003800e46f45e98a8b004e2f5c5ee8003045e2dd2001ca8b03de001c07b8033001e000c03480eb04f6003487c8bd10a662d8c3fa87c9186e2efc0699487037630447514027800e52845ba80071e822d3407b803301d609ec0378767119e1bc45c28be51e9d001e3b08ae7000601a40038bd30a82024426480f7006603ac0138b85009e090c8fa85571d45013e075800300d22b9c04884c9000e2f4c0138b850a822a2c0f380f700ba066c5a6842116ea013c5df83a32491013e0fc827b01a608440278c11042a47d42ab8f1a80bb03ac001806917a6009c5c281f901ee00cc13d8755221e49245df80d304221b6c13a8c111209009e12290dd267a05ac1af86f90e41001e04884c903f22a2c57381e701ee003c001806901d60d9c4c5898d23d613d42b9852f17962f5c0a0868b021e2d3400380a1022647ec0b0806100ba04640768b85048a05ac1af91cb004e1d643aa80c90fc21e6c00292d9240a1f64999846881db03dc01980eb04f610845ba821f042a09bc10480ed04863044a2a8623177d044e3a5874d0f221d5c8e58b8508424fcc5ba410f81ee15cc5eb91eb0a5e000c0348a8b027615e43a64091a1c207e4075827b01222f743da8c6b296a25b45ba833d042a265c09a8e1681232b9c001806917a6150454581e701ee03ac7d7810f179602445df8623019615b43fa87c9088e0e746108b75276a265c19e822f17ad043e5458ae703ce03ac0a0810f17ae0cf419d8b4d132e2dd40b0928b2a09043e5458ae7000601a45e9854103ce03dc019871d04fe19b46734003800603de01c94b480071d840a48ae7000606f403dcb4d026a265c1ae400382262f449108bd303f20524573853507822a2c0758bd717ba1eac3fa910f027a2f2c0878bbf00f608441da8003085e03da087c03301d64f449248fdf176e2e14121821316ea45c43b3810f1ad504f63d587f910621f843a7871d02da14d40f78367028209fc8fd8399095a3cbc7ab813b00ba032c3f941138a9600cca5c40f7a3d62f4c5738a8b00662d3409a89971cf213e45eb871d01ee09d45c240f580de4f32077c0f5151609ec0758a070e8a5264210836b15ce2f4c5c281cf03a203bc04d835f0566044c3cd813d17a20fc4874830517ad04f613d80eb140e003436c8633027a2efc06383a10a5e1bd41a686f2827b1b645e98635164622d40348bdd0bb1044e13d80eb140e1cdc62140f580fa1d14a4c842106d652d45738bd3170a073c5038245018a0d7c04d813d25fa1e7c3aa8bbf17a24cf4591806881df05a40b59341170903860368158811b2ad45578531156501ce05780b880db0384036870700e646f404680ef01c22582077c0730afa063c8f480ef08720542077d1eb00e501b607080730afa0e2c0c7806d23d60a6c14080090c8e23146dd88ee80db0384039857d00da13ec8f58433045501ce07780f500e6044c036407381c201dc0aa80f501de0384150828d06d202340b193a500e60cdc1878309067622dc34782cd039101ce07780f5011a03841508e5900e5058e0a880f482ab03bc07a8113885234d403940f581de03848f4818f0542044c03680f50cc652ac01d8cf911d9044e070870681eb03bc070800d00da0e342dc8437054203d413285f30516333c1cf811281eb0384077806d0b720fa4150800d00ea012413285f3051619146678717056903be30980ef016a47a404680f5048e01b207ac0ef016a47a404680f502aa141207ac29b01de02d48f4850706d20cec29040ef81de47a404680f502c605d414d8dbb06d2075c26281551ba105d6a41905482c703bc8f480f50c8e11ac8f9873310be432c18881fd11fd03d600680f504be0fa2077c0e100ee062c01d80ee82ab07dc1324151811a0992088c02502690386019803881bf52d4067892d0de103362a987ad15f5005615080cd0be623342f886970fde0052066c00d0542033422786cc805b) (q (ReplayFast.packedGroup 6 0x17f48f48ca300710286007837d12e900de01b80a080770a1c6dd803a81db16d4106812480fb133403e84d30fa9038601b87e711e1033e06790d681a70bd4088408581a600041488085024d035e1e083d3032234e2069c001180d01c60388ddb1b4208dc6b4407180da301a034c1d711f2078a000c0350002037c1f0829f01a600d60c780ec8043029c2438fd2800300040c7832300da51fa000c00d00da15f407a8001189601b43cc8dcc8003035c309829f0172191c07a83c1001a01b43078c4b1c4e00841d38c990c0e192c33088a90002038411e82f91d5612a408589410d5a1aac546803500e223a46f740218c8e389c07a8613053e01b40ac804d047a0efc2c985cb118a0514010806881eb035c00683ab0c8e1c8a034c12d00d103be036874481db01b42fe40df86fa003a06bc29f01a701b465240cf893a121473140c981920b44717845a81931ca472340839de2127478440798616363203ac1351c7601ec2f6405380d200fc08e801a80a318146f94047808e309c14c8a5a808f01543a291bd00da089c029804700da0a6c03a8f41111e42f4028407580da00342808507095e0f6485e85bd0c9250549ae866a80a7014c02ac0250e89014e0fa856500a63d043a2833b111e0154452866880a71d148de806d044e346c25b8500808f0a841448384806700cc03680ce805300a4603403180da0a4403c8c06803f3be41369056801f007c053803100820034029893f184a02d415a83690afa032419e80750092011c0088191001e454429b81330e2e020c3898895121103260298031015706440078c3e80a700c48f4806d0522301c0be8110807702140774031815617f200fc0a701da00ec09480a7019203b406f80531dfa30947768e0704523a3405a8ef901ae3ac43d98ef701ea3be40368eff184a4aa41bd8efd007609ec00f837319f20a6c07b846301a60a446038031075d03de03680f681eb3094954837b00da00ec03a837319f20a6c02480f501ef0bf47868517297103d62be8ef91dfa034c74180fa81af014c05a8ef9184a4aa41bd806d01be3bb401d80f506e60a6c2be80f70492035c07dc711000d03de036833703820a4207ac05300da3094954837b01be00ec07a833705e20dcc62786f081eb3bf46128eed016a3be41e4806d1c0e092406b86a70676439c77b85c508fa13ca06bcefd01ae034c25485bb0cbe3bdc2ef81af094e19245a940df816608a4161803b082e0b342dd865f035e01d41b4804704a5014e06f806d00a603d42eb4053984a4aa41bd827b003e014a07ac26d025d037e01d80de81db17f406491e9050e03a2064c0c901da47a42fe8dbb06d203ac0eb81a881df37f461d847481db032407485fc81d70c241b48da48193029c01d80c901be03a6036829081bf04a411440c98192029a06bcf01082e4c0a069c4a903b21aa478040c9801a032414f8053053e08a40368e35024d032605982290322003c15040b3807604a2053cfc31dbe029c136900c814f402c76f806d046e3e9a050c04d00e9027604e80a11cda0b9c65c40a185ca0ba4671409d9c8e15741758cd4813300440048074812b061463840918f96160a03ec31b099901eea05811d023e2ad2030d13f198d017605c8bc680b72a0c08e8ade809f188438d8642804334c401081090915009e19b8198800f02b4003806100f6009c02d805d11fa013c5cc806501ca1cec3a7807d170610845b98329188101f6056807b000e016c013804f1732019403088fd01ca1ce43ab8ae5067a03348e5852f0cfe005437b405d800e016c2648027067a503434b84cd009f009c19e804e80b7009c19e80910d2e0254013833d0122000c030807b00b61c7c76487fb0e7a31f4072809b00ba2b6202dc05b029e13e40ac405d800601ec76487fb0e7a02b40038061004e0cf4048805d00fa039404d8e9f158a3e14393405d8d2e033402e809589921b2a02ec0c51d921fec39e859f00b9024603d8007015a01840668003012a01f4048871f143e489204ac02700f6000c38f82c3000e02b403080cd012223244658ae1143e018c0a08ec929ba31f43fc87f50ff60ca456c874f0fc21e6c39e8abd0c6a057c07480e5084222d40e180c10186026456086cf01fa31dc25580fb0e0a0d141389452812301ec05680030136024403190ea8123009c003852f0cfe035c37b402780f6001c05680610006009c0488095155e2b8450f81411d921fe43a7806319b902560038061015a033403d80270122000c09a809502362d1c26b809d1d910256001871f015a0254190833b11121dfc8f78b46812b02b471d809509ae356c5a34095815a3b243fc87fb0e9e1cf404a809b225d02560e2806302bd024609a80910159009e0308135000e02b4013809195ca27cc5a5402780f6001c0568061019a0034001871f004e2abc0318d5b014e2b1427c809100fa229c56c80c710b614bc2cf806d10061bd2048c0910b2a167c562409186761ffc55e4027854201ec001871f00c204d4056800d00c6009c190806d014e024472383610d2e2ca4469880305a5024608d809b165243ac4019234804f02b403d8061026a018c001871f001a009c08d809b188a43ac594852f1006033c37a4027815a018c001871f1c76009c6ad832916522c5c401825901bd01ee003807b0db6024406b8932812301844e481351226) (ReplayFast.packedGroup 6 0xd442a86f729da1b14378892d0db6072c6a08369010a001c019805909f6011a02cc059026a332c0e98099012901660a181a318e2332a019c0850002001c00780350de2072c6a0803300b2050c09a40599bd208e46e74033801e000401a94ed0d8a13ec0198047887e339a019c00f000200d404280070de2072c6a086d70db624b437b80fd06d2236401a931f034223048488384803b000401a800f11b2233c04280070de2072c6a094ed0d8a1bdc06481350526011c1f2400181be003c00088d9119e00b400e813500ee1a9c00380970206029c6818cc11a76020c141401d801e00042d9400f803a01640ac805d001e19fc00e8059006609d4a6b93070aee03d40ed867d00de1a9c37a811f039601845f681e7022601ea030c2c529021f4c0348b911b21017602c800f006652e433c805d2462002c239867d271e003c02c857701ea00740ed867f00de01f40818061193e023203ec00f0cfe0164019827529ae4c1c07a82cc80bb003c33f8059006609d4a6b930701ea1bd416686d700b2535c007857701ea00740ed867d0cfe040c2a4842d00fa33b4086889d23d1016600e86c30bf9007633e805d0d7a024c6b88ccd06024bd4361800f0cfe01bc02c8c33026a2d04221883b0039016602e809306021b6435e8ccd25ea003c33f806f00b202cc084814502e64a3c00e40b380ba024c18086d90cfa1af46b88ccd25ea003c318911b1b160384221405d8066003ca368033001e19e433e805d184a02cc0fe405d80de19fc02e813512b601dc08fc033001e076c0e58d41091e396c13681fa80bb003c365803324a900866d881b8801f01740ed867f00de04d4723800f06fa124c0108fd504261b0c646405d80ba024e33c867d035e0ddc0dc407b9202132c2718a5880bb1ba40ed867f00de11d44ad83010d2e449c09a805d1f5e38ec162812103cd0176374895b224e11d434b81db0cfe01bc02e82c506c2079a02ec07b0a9601bc37483010dda017203dc6e912b60dac0f2867f00de04d404291270cfa11d40e48697060222d4376852f03b637b40f482c503d6024c5ab807b287e2d42049c093023e05b422c8a3b03322d4c08e8e8e823f28f408f8b59023a07e604d871f0335024e1af813520d239bc1338271039e3cac08e8f750f0e28c4127809283d72a9c5588ab3156a1f3c2b641e985b60b641b08e0b03cf374c26584e3144103d633f80f483b70214003407389c601ca0cbc5b10d9105ae077872a82cf00d449c4017802e1d9a0abc0850371050e077844a825b03bc6ca412b81de1bd2083c0ef276500e60778038815f03bc87c40a383ce050a039c1eb020d006e00d904e80cb04ac8974015832a019451f4001800201b400a4035806a00ca022c71b0c79005e036801724fd00ce019806d032e056200dc03500e601c4022806d0d9a1d1479081670036026c0b5407380da377a022c03300e647f401980af0dda011403880a317462574096820509be076a022c071008a3f540ab9052814700cc0368de700024c9425e8073015e1dd403891fd1b720edc05181e880670004019412d817201b43d4800100e204b40b384bd10d5066e42581c30ae103f606780a681a3065495d819a801b43c488a85910b12475c0fc800c80d7034433f806b01fa14020fed46d0411034606880fda37a02e2068c67f00d61c5c036801f803e3f52035c8af01fa02e433f867b0d02021403681b9066e06bc87c80f321f202142c2911501a20fac03584b5075606040fe40d1a37a03442729055276e2eea08ac1af052d03f605c806d022a03f42d3803b052103f605c806f067d024603791d6807300e407e4031807200c202ec03900b900360068090820700e408140cd80720332039c03900e5001e01c8006802b00e400a402d807200b210ec00d132104b601c812c80b300e402c41678072059a10ac0390665084e01c8478842300e4118411580720452104c00d0ba1081601c8d44840300e453641fd801a101a0fcc00d07f107de01c855283e700341fe40ff807203fa0f6c00d1e2d07a601c894883c300e43d641db80720b2a0ebc0391105075601c90a483a700e467c41d1801a32ba0e7c0391225073601c829c8397003440141c9801a1f7a0e3c0392829070601c8a08837b00e48ad41b7801a06da0ddc00d0c0d02de01c80b6817300e405c41b980720a820d8c03910b906a601c8858834f00e44d941a5807226ea0cfc03913b9067601c89d6833700e44ea41998072277a0cac03913c5062e01c89aa804700340114185807226ba0c1c03913a105f601c8a0e82eb00e44f4416b807227fa0b4c03913b5059601c89e482c700e44f54161807228120aec03913b1056e01c89be82ab00e44dc4151807226d20a7c0391359052601c89bc827b00e44e6413b807226a2099c039139d04c601c89ca825f00e44f7412980722842093c03913d9049601c89c6823f00e44f0411b807226da08cc7470bee2f7a078c22d106901de0788076822704845bf402f86da45940174069850e01a46dd84a906d20cec4ca94c511f101a61438dbb066e0da412894c500d1042e031810a8223092c0ac410f996a09c46a4410b90de4332084c43b02b6110a05fc0bf038a4cba068d1bd01a2141a07ed29d04621bda07dc4b50a4903de32886530b5d03d6037813481e303c41204039801e0df414c824101e2)))) (q (q (ReplayFast.packedGroup 6 0x174c3fc87f50ff61f6c41887e910361ad402b87010e0a1a1c29885110a1e190424f8eef0386179c446802f0ae1014e006804f09c219bc161813b01263b243fc88310086285c02990a121aa023e190807f8bbe1ada029c03504ea1d9c105854b000e014a03ad2c521960176283803307b20172006c04f09c219bc006853100ae024c68e813a80af02bc08d8d1d00f5003602784e10e3a19bc16186a70ad61fe43fd87db0e7a128c250845706fa00d403a91d700ae30bc03f803f001a223c2048173035643f2006ce651cbe003418e405786fa15a401a813b026a3994735850700ae391c9be8a1c80ff1e642aa816b1f62034c73340759cda417c09a81430aaa527c01f40578a0200cc672404f8586061c09a8b7080870c9c4b94015810e0052014c68d0656177c54940158052005407680010952033c0f894cf021500a600a8001095200a402b818b219a1fec40d8043009e060c05a8102809f0004254801500ae062c86687fb10360982021c0010952005402b818b219a1fec40d87f50f92443c3fc87e10ffa13bc03a860502ba06c40d480290c02180c38f819901fe050434584ad073a010c047818306ce188402781bf173a03dc2e986cf100a0dbc08387bd2492032c927815b280201fa047c981255205a202bc029000212a403a8015006a07c405885e51d9253443fc87fb0fc21cf405d8121145202e451d8a370c6a12a43458103011e02fc02b80e6817700540008153095102c6014800109520054058815329a212a451480b9146e3a7c08140b983e22ffa058c00109d100a600084e9000212a400a80b1031607bc86680d10ff6206c01480bb18420e741eb80b9033902ee0588001095200540c590cd0ff21d3c0f78199028242340af8799039d00a600084a9002a062c86687fb103600a428080b982ae02d674f898102d102c600084a900ea005401a841504e210740198d1080eb01d429780350dea09d436b8c070e8e0a4203ac0b1002a1e5400a8001095201d400a80010952177ca2d405f801235b2002c71f03e244aca708273013e426c3fc87f50fee200491c87050e06187c30e861b0ae21e6c3f487770f8a070c0e280c10186017c211842506e20f4c2d580bb017214441fb8c3d0f861cb405a8765055605bc002865681730dc405c83f7187a1eec39687a50eca11841c340bb83fe080c13b40b9855e1e941c3845f08ba43b2002c5ab07a60dc405c80b5047209dc1018343000a02ec1fb87bf0f76204c3d2819711ca040205dc511055e20940cb40b98f8620ac1fb81970a2102d63b9824d047209da03ac4e1033d005600a8001299e28fa00ac0750192065451f801515f20314769928116361cfc19d881f04c212a200aca3f00ea0da400a80c9032a02d45a1800109520cfca2280dd16a102d60ca80c9148a02c600084a8802b01d400a8b2d0192178401a8fd9032235241368cde802b005459640758e8a01d2047c1070aaa04b436a800924b210ea045c2b102ad01e60ee8078810f00d48f691bd0172301a042c335123d01be0378329021901860a48329025d0166034809b011d00ce05a8229031e2d040198384802709ec0ab400981de07d40578059025a53b49ee8dad04aa362c00980090032021c0458f0503da223c1d2845511810166057874503ea03bc008812b28da1b5402c8061042a02c40128109168a07ca030c00102d6319417a925880b303bc92a946d015e07d41c082550365015e0c5809b1429008606392131301004637686e900c210bc008854b0042213402c40218cf61a048ae83848023018400791d703be10bc2a580210dda021405d80f3030200441de84b51bb9004637480610a96003c8eb80850176004421780210dda013402b814b09fa37445e34011881600441dd40f388924d7c5fb40bb82ae01842a5842701e610bc01086ed001e0fac17080ba81e70214030842f0a960084376800f07ba055c5e3838526d23a7c38b408580c210bc2a586ed00b301641c2406180c202bc05c86ed180d018601086ed00c2155c079808505ea1e645cf408581e60084030855704220bdc33a8085222503ce01080610aae08440e6806b05ed018600791d70a36102487880210aae223c33a4021a24e153c2a386e90afa15d401086810cf60184202808582ae0cdc0794003810a000a090c08508c5047e0428bdc822b02140d24113810a2972086c085153903f60428aee81f302145bc40f5810a2a62076c08502c90386042813c819f021452040c9810a2d72059c085152102560428a5081270214512408f810a04a2046c085024d020e0428b8880fb021456e407b810a2a5a037c08516f901a60428af280c302141c7808b011e078c0c681150371008604285470a9e003c2be85750dd2475c28d84031c82078c0c6802080bb029c5c380ce80b305ec9b4404b81da061c05c40479cea33d407c40279252009a01bc03707c100ce025828701320e42014c0010a0d007605c8070800f02e404f8070800300040b3833d00030004007803529da1b1400383df00521bda003c0850002001c00780350de224b41b488d903963504a7686c50dae1bdc42a801d040e04b409a80b5124e064a00ec01d010a0004003800f006a1bc4496836903963504a7686c509f61b6c37b885500660164023812d01fa0a4c208803f166a2ce459b8b1f040217aa023c00f0002) (ReplayFast.packedGroup 6 0x55a000c0010d05007e16183690436007c002931f00821d6c683401f86d20b0c00a8097008222fc14a83e88033000c00c401b8586001c00240198032320400840198002005c00882c3067e5204002801907d500160049493000a0274023823305d237e2009c0092926215c66882cf00250066006808702fd0056075828d051e036a008c0110039004e65c82331bf10046008801500660282008c0110322037c01b8c068023037c1f5801c801300d400b800901c5003e0008c1e801b003c0ec4009806a002400b80f0801700cc03b834b069211d40f181890516071c0444009849622bc00c820d0029001e0048134800b22b47304003800a15a400180010a010016003800b000a00cc00680150bfa0cf400d400d802e00cc1b09492800f002c0028087006a00cc0088063000e0032008c00102f900360318d1106be00045c5400b8d4e021c0018500800b021c0048a23001204c407e800315d651140008af08007002426484f909ea000c002800b01fa04c45788013154a291474f8ada8017132400484f909ea000c002802f019a002c034807d1c360382005c00b15be054c092400ba5661fec39e8bff278a04ca002c0050016288c5138e9f03c22ffc50e400389ea13e400484c903ee000c00680ad0136004454d8005001a055c74f802115010046006809b000a005c013871f0a7e01940cd8361018e0054a6d81571d3e008c02d832b1491000e27a81f709f2002426480110052007c015800302a608bc0ba402b8e3a047429f88410ff21fec3a788311036051c01583350bbe0aa405186b904e21c14022402b8272023200fc01f00de000c02c80728053005ca6d8a0b0029007e38f801f16ee07046929358803f1c7c08e853f19661fe43a781f900c22c04097401189ea13e401984c900560474008835f006a007c0de8b8b000f001c112401f82ae005c1b0801529b60d7c01a8085003e04fc580874b0ea61e4441b8c0b054600a404183530dc61d9c34f821c803f058c5b280f900c6177c003801e805707dc00b800317aa058438d80bd00c6177c00a90c129b62dca008c11d005600b471d8011006a2e7a016c009006a391c0089389044e086439a402b89ea13e400b83211ad602145bd40278a7e009a005ca1301260034a688a2280130024043802d0a0d00260ab874503ea00d40048291180e00c4144828b000e095c005806b0121002601a80090aaa037c21d4027800a47540064023801a001454080d51505007e01a810e803b005c03b91e8802f00d46038017007603a200bc007055a2d0401a8deb046a0ec2005c00b06d200ac0138014802301545f140078002001a005c2df05fe0052003c6db006a1bc400382112539001e04380350db61bd4378801102ae114412581d52622001c28383e501f6060414580350521001e01a83eb09ca007a002c003010e03d4002853f0a62024c057807a800b001401f800d010e03d40f880030002043408f884100161fe43fb801510621d5c00380190125001e006808701ea07c404d91cb0226108400b80950cda00e2002c00d081a001404f808701ea000c29e801d0006003407a81f10f320004086811f0e3a210400584150ae21fe400a81c50f2620c422a80950d1a04dc6954005801a001c0438157000a02bc54a80230c0a003404f8aed07de207c540873f01ca019c0218a6880470014000801b810e2a6a002c00d013e055c011801b007a0034038860524f600d43cc805f1f6a29fc01285331dfe39ac7ed82e5000900f6302800d24f607c43a08a62803718140118187081a013c00d83a5001242aa00dc6350ad200d4006807108a24aa40eb857f24e6085405b8d39014e00f46bd8eff1cd6012c76490570ff612bc40d801b12b218fc06b8122809f103402780712552075c2bf91f323d1013e011804380121142011c00d000f1034003400d834e045404381550e3e003409d802302361edc3fd881b0fea1e6c29a816d000205242708043030a1b4c1af8c9b068e09a45764043810e055408a800d02761c7c011811b0f6e1fdc3ab853502da07dc22080150002052427087f9106200d43b384210cda053c01cc32b12e500be74f81568047021c006813b022a05540fb81a70a7e008c01f80510002177c0a44023806a152ca5c400d8002003400a808702aa052400581a6801b003400cc1f5025a155407781070e8a1a0417a803924aa494c0da8e450376055c08c80a901b2008a006c087022a00fc0aa8605034e14f408a871f00021e640a484e1141a15aa005c66f09c2002c006801908ae1e64021802f01663b243fc883100fd010e107815080330034270871d0032010c0f88ec90ade30bc298807a8087002c0a8802f80320034270871d0cde0cc495e88370fc6210c02b40198ff220c400c800b0cde02cc19885c280330034270866f011e1d12006c00b009e19bc0f08a210662209a005c04f09c215a433786a7005e002c09d80931d921fe43fa88310f92010c50b86a3029a4b14865839d0a0e1da4a238a1c80171a9c1618569001a045c0178053059a084403a82bb05721a6c005801908ca01740e84053806a4a741088766805f014c017803912be4a72017c05308ae02bc05881f1005e01ec08985311dde4a0c42040b189c21c740c2811b02e214c436985110fd21fd42b5402f8f32138438e866f03e21ac476489990bb6)) (q (ReplayFast.packedGroup 3 0x24446a81ad153e0e12003c01100020b0c055800501be074c019849b012e088c0038e77010215f40bf40058002092c1b4801105860004055803301be0e140038005058602ac166400783a602641b482c3012e088c486833f0616002c15f881105160292002c1d300f25094186800b26cd000600080110586001c00c800500360844009400580220b0c0008007002a0b32000c0110032000400283eb004a16ec00782cc800b0064000802500220b0c04b8015000900061f5801900220b0c1b4821b003e024400685bb036e003c94e825b0002164c32d802100464a9402088e1020a0fa4045899c8047003c0094021851e) (q (ReplayFast.packedGroup 1 0x1232000c01d001200441618001006602ac002836903a6037c00391bd0016208c6388049009a05dc0bc81a326ce3c347068bed0982076c38b400b8586) (ReplayFast.packedGroup 0 0x601b40004003803a000c00b8035042e1d140888c6904e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31757 : (runProg 6 (evenMask 217) (s31757,get4 s31757 0) p31757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h40 h76 h82 h84 h86 h88 h94 h96 h104 h106 h116 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31757 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,Z7744,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4878,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1906,(R (R Z6075 u40 40) u104 104),Z1906,Z1906⟩,⟨(R u22 Z2757 22),(R Z7043 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4062 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1151 u24 24),(R Z5032 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2142,Z6596,Z2142,Z2142⟩,⟨(R u126 Z3009 126),Z7169,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z429,Z4362,Z429,Z429⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6807 u94 94),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3237 63),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4640,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1733,(R Z5673 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2514 49),(R Z6929 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3540,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,Z7762,(R u65 Z32 65)⟩,⟨(R Z965 u84 84),(R Z4915 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1944,(R Z6200 u82 82),Z1944,Z1944⟩,⟨(R u63 Z2815 63),(R (R Z7075 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4098 u76 76),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5093,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2159,(R Z6714 u82 82),Z2159,Z2159⟩,⟨(R u127 Z3062 127),(R Z7197 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z478,Z4416,Z478,Z478⟩,⟨Z1394,(R Z5525 u106 106),Z1394,Z1394⟩,⟨Z2340,Z6842,Z2340,Z2340⟩,⟨Z3317,(R Z7321 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z704,Z4712,Z704,Z704⟩,⟨Z1788,Z5777,Z1788,Z1788⟩,⟨(R u113 Z2539 113),(R (R Z6975 u40 40) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3613,(R Z7639 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7804,(R u65 Z70 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4976 u76 76),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1975,Z6292,Z1975,Z1975⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7115 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z4152,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1287,(R Z5131 u106 106),Z1287,Z1287⟩,⟨Z2237,(R (R Z6741 u40 40) u104 104),Z2237,Z2237⟩,⟨Z3107,(R (R Z7235 u82 82) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z519 15),(R Z4488 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,Z5561,Z1447,Z1447⟩,⟨Z2363,Z6873,Z2363,Z2363⟩,⟨Z3399,(R (R Z7378 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z731 15),Z4755,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1818,Z5824,Z1818,Z1818⟩,⟨(R u49 Z2597 49),Z6997,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3668,(R Z7689 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3998,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u20 Z155 20)⟩,⟨(R u22 Z1082 22),(R Z5012 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2093,(R Z6500 u94 94),Z2093,Z2093⟩,⟨(R u113 Z2952 113),Z7147,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,Z4318,Z353,Z353⟩,⟨Z1303,(R Z5172 u106 106),Z1303,Z1303⟩,⟨Z2254,(R Z6762 u82 82),Z2254,Z2254⟩,⟨(R u127 Z3164 127),(R Z7251 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z588,Z4574,Z588,Z588⟩,⟨(R u22 Z1517 22),Z5584,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6906 u82 82) u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3460,(R (R Z7441 u94 94) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z755 79),Z4821,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5960,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u20 Z2666 20),Z7022,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3719,(R Z7719 u94 94),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R (R Z7750 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4887 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1922,(R Z6104 u82 82),Z1922,Z1922⟩,⟨(R u126 Z2781 126),(R Z7047 u82 82),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4070 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R (R Z5038 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2146,(R (R Z6632 u40 40) u104 104),Z2146,Z2146⟩,⟨(R u63 Z3023 63),(R (R Z7177 u82 82) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4374,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z5488 u106 106),Z1369,Z1369⟩,⟨Z2295,(R Z6818 u94 94),Z2295,Z2295⟩,⟨(R u63 Z3245 63),(R (R Z7284 u82 82) u116 116),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z679,(R Z4660 u106 106),Z679,Z679⟩,⟨Z1737,Z5702,Z1737,Z1737⟩,⟨(R u113 Z2526 113),(R Z6935 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3559,(R Z7586 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,(R Z7767 u116 116),(R u1 Z37 1)⟩,⟨(R u20 Z972 20),(R Z4952 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1956,(R Z6216 u82 82),Z1956,Z1956⟩,⟨(R u127 Z2840 127),(R Z7096 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z282,(R Z4108 u76 76),Z282,Z282⟩,⟨Z1248,Z5105,Z1248,Z1248⟩,⟨Z2211,(R Z6720 u94 94),Z2211,Z2211⟩,⟨Z3085,(R Z7201 u82 82),Z3085,Z3085⟩⟩,⟨⟨Z484,Z4436,Z484,Z484⟩,⟨(R u20 Z1402 20),(R Z5544 u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2344,Z6847,Z2344,Z2344⟩,⟨Z3324,Z7342,Z3324,Z3324⟩⟩,⟨⟨Z712,(R Z4733 u76 76),Z712,Z712⟩,⟨Z1798,(R Z5796 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2543 49),(R Z6979 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3637,Z7646,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R (R Z7818 u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R u22 Z1031 22),(R Z4983 u76 76),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2015,Z6404,Z2015,Z2015⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z7122 u94 94),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4161 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1291,Z5155,Z1291,Z1291⟩,⟨Z2242,(R Z6745 u116 116),Z2242,Z2242⟩,⟨(R Z3120 u128 128),(R (R Z7239 u82 82) u94 94),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z4498,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,(R Z5567 u106 106),Z1490,Z1490⟩,⟨Z2378,(R Z6881 u116 116),Z2378,Z2378⟩,⟨Z3420,Z7387,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z737 15),(R Z4761 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1826,(R Z5839 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2633 113),(R Z7006 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3680,(R Z7693 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4012,Z7835,(R u20 Z161 20)⟩,⟨(R u22 Z1086 22),(R Z5017 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2108,(R Z6532 u94 94),Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4332,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1307,(R Z5176 u106 106),Z1307,Z1307⟩,⟨Z2258,(R Z6768 u94 94),Z2258,Z2258⟩,⟨(R u126 Z3209 126),(R Z7255 u82 82),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z618,Z4584,Z618,Z618⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5610 u106 106),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2454,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2454,Z2454⟩,⟨Z3467,Z7466,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z760 15),(R Z4831 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5980,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2707 49),Z7027,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3733,(R (R Z7724 u94 94) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,Z7754,(R u65 Z24 65)⟩,⟨(R u22 (R u20 Z877 20) 22),Z4901,(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨Z1930,Z6136,Z1930,Z1930⟩,⟨Z2791,(R Z7051 u82 82),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z239 65),(R Z4076 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R Z5044 u76 76),Z1167,Z1167⟩,⟨Z2150,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2150,Z2150⟩,⟨(R u63 Z3037 63),(R (R Z7185 u82 82) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4388,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,(R Z5492 u106 106),Z1376,Z1376⟩,⟨Z2318,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2318,Z2318⟩,⟨(R u127 Z3255 127),(R Z7289 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,(R Z4668 u106 106),Z691,Z691⟩,⟨Z1757,Z5757,Z1757,Z1757⟩,⟨(R u113 Z2530 113),Z6941,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3572,(R (R Z7613 u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R Z7788 u116 116),(R u1 Z43 1)⟩,⟨(R u20 Z979 20),(R Z4967 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1960,Z6256,Z1960,Z1960⟩,⟨(R u127 Z2849 127),Z7102,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z291,Z4130,Z291,Z291⟩,⟨Z1262,Z5109,Z1262,Z1262⟩,⟨Z2218,(R (R Z6724 u40 40) u104 104),Z2218,Z2218⟩,⟨Z3092,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R Z506 u76 76),Z4452,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1409 20),Z5549,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2349,Z6861,Z2349,Z2349⟩,⟨Z3335,(R Z7348 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R Z720 u94 94),(R Z4742 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1809,(R Z5800 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2549 49),(R Z6986 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3644,(R (R Z7669 u40 40) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R (R Z7822 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1065,(R Z4988 u76 76),Z1065,Z1065⟩,⟨(R Z2027 u104 104),(R (R Z6424 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2926 49),(R (R Z7130 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4172,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1295,Z5160,Z1295,Z1295⟩,⟨Z2246,(R Z6751 u82 82),Z2246,Z2246⟩,⟨(R u63 Z3137 63),(R (R Z7243 u82 82) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z567,Z4506,Z567,Z567⟩,⟨(R (R Z1494 u94 94) u95 95),Z5573,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2389,Z6889,Z2389,Z2389⟩,⟨Z3436,(R Z7423 u94 94),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z743 79),Z4799,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1833,(R Z5844 u106 106),Z1833,Z1833⟩,⟨(R Z2645 u116 116),Z7012,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3697,(R Z7708 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4024 u106 106),Z7839,(R Z189 u76 76)⟩,⟨(R u22 Z1096 22),(R (R Z5022 u76 76) u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2133 u106 106),Z6548,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2986 u62 62),Z7159,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4342 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1318,Z5188,Z1318,Z1318⟩,⟨Z2262,(R Z6776 u116 116),Z2262,Z2262⟩,⟨(R (R u126 (R Z3225 u94 94) 126) u128 128),(R (R (R Z7265 u40 40) u82 82) u104 104),(R (R u126 (R Z3225 u94 94) 126) u128 128),(R (R u126 (R Z3225 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u15 Z634 15),Z4604,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5632 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2478 u40 40),(R Z6915 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3515,(R (R Z7472 u40 40) u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u15 Z767 15),(R Z4842 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1874,(R (R Z6003 u40 40) u104 104),Z1874,Z1874⟩,⟨(R u113 Z2732 113),(R Z7031 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3745,(R Z7728 u94 94),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3828,Z7758,(R u65 Z28 65)⟩,⟨(R u20 Z926 20),(R Z4911 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1934,(R Z6184 u82 82),Z1934,Z1934⟩,⟨Z2806,Z7062,Z2806,Z2806⟩⟩,⟨⟨(R u22 Z259 22),(R Z4088 u76 76),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5051 u76 76),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2154,Z6656,Z2154,Z2154⟩,⟨(R u127 Z3051 127),(R Z7192 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z460,Z4402,Z460,Z460⟩,⟨(R Z1389 u95 95),Z5515,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2329,(R Z6838 u94 94),Z2329,Z2329⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7296 u94 94),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z695,Z4688,Z695,Z695⟩,⟨(R Z1762 u106 106),(R Z5770 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2534 113),Z6959,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3579,(R Z7631 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R (R Z7799 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u20 Z986 20),(R (R Z4972 u76 76) u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1970,Z6272,Z1970,Z1970⟩,⟨Z2859,Z7108,Z2859,Z2859⟩⟩,⟨⟨(R Z297 u86 86),Z4138,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1282,Z5113,Z1282,Z1282⟩,⟨Z2225,(R Z6731 u82 82),Z2225,Z2225⟩,⟨Z3096,(R (R Z7227 u82 82) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R Z510 u106 106),Z4478,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1424,Z5555,Z1424,Z1424⟩,⟨Z2355,(R (R Z6867 u40 40) u104 104),Z2355,Z2355⟩,⟨Z3393,(R (R Z7355 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z726 15),(R Z4747 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1813,Z5812,Z1813,Z1813⟩,⟨(R u113 Z2573 113),(R Z6991 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3656,Z7677,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z139,Z3993,(R (R Z7826 u40 40) u104 104),Z139⟩,⟨(R Z1072 u86 86),(R Z4996 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2084,Z6460,Z2084,Z2084⟩,⟨(R u113 Z2940 113),(R Z7134 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4180,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1299,(R Z5165 u106 106),Z1299,Z1299⟩,⟨Z2250,(R Z6755 u82 82),Z2250,Z2250⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z7247 u82 82) u94 94),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z581,Z4560,Z581,Z581⟩,⟨(R Z1499 u95 95),Z5578,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6901 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3454,Z7433,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z748 79),Z4817,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1846,Z5857,Z1846,Z1846⟩,⟨(R u20 Z2657 20),(R (R Z7018 u40 40) u104 104),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3706,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4040,(R Z7847 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5026 u76 76),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2138,(R (R Z6576 u40 40) u104 104),Z2138,Z2138⟩,⟨(R u126 Z2992 126),Z7163,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z406,Z4354,Z406,Z406⟩,⟨(R (R Z1336 u82 82) u94 94),Z5427,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2276,(R Z6782 u94 94),Z2276,Z2276⟩,⟨(R u63 Z3232 63),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4624 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5647,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2502 u104 104),(R Z6921 u94 94),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3533,Z7484,Z3533,Z3533⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4870,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1899,Z6052,Z1899,Z1899⟩,⟨(R u113 Z2743 113),(R Z7037 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3760,Z7736,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3765,Z7746,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4879,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,(R (R Z6076 u40 40) u104 104),Z1918,Z1918⟩,⟨(R u22 Z2766 22),(R Z7044 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4064 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R Z5034 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2143,Z6600,Z2143,Z2143⟩,⟨(R Z3015 u106 106),(R Z7171 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4364,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,(R Z5466 u106 106),Z1363,Z1363⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6811 u40 40) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3238 63),(R Z7278 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4644,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1734,(R Z5689 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2515 49),Z6930,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3542,(R Z7583 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R Z7763 u116 116),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z4917 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1948 u40 40),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2826 63),(R Z7079 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z269,(R Z4100 u76 76),Z269,Z269⟩,⟨Z1235,(R Z5095 u106 106),Z1235,Z1235⟩,⟨Z2162,Z6715,Z2162,Z2162⟩,⟨(R u127 Z3063 127),(R Z7198 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z481,Z4422,Z481,Z481⟩,⟨(R u20 Z1396 20),Z5530,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2341,Z6843,Z2341,Z2341⟩,⟨Z3318,(R Z7332 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z706,Z4714,Z706,Z706⟩,⟨Z1789,Z5784,Z1789,Z1789⟩,⟨(R u113 Z2540 113),Z6976,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3620,(R (R Z7640 u94 94) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,Z7808,(R u1 Z92 1)⟩,⟨Z1023,(R Z4977 u76 76),Z1023,Z1023⟩,⟨(R Z1976 u104 104),Z6312,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7117,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z4154,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1288,Z5148,Z1288,Z1288⟩,⟨Z2238,Z6742,Z2238,Z2238⟩,⟨Z3113,(R Z7236 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z531 15),Z4490,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,Z5562,Z1452,Z1452⟩,⟨Z2366,Z6874,Z2366,Z2366⟩,⟨Z3410,(R (R (R Z7380 u40 40) u104 104) u116 116),Z3410,Z3410⟩⟩,⟨⟨(R u15 Z732 15),Z4758,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1820,Z5829,Z1820,Z1820⟩,⟨(R u49 Z2598 49),(R Z6998 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3670,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4000,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u20 Z158 20)⟩,⟨(R u22 Z1083 22),(R Z5013 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2095,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2095,Z2095⟩,⟨(R u113 Z2953 113),(R (R Z7152 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4320,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1304,(R Z5173 u106 106),Z1304,Z1304⟩,⟨Z2255,(R Z6763 u82 82),Z2255,Z2255⟩,⟨(R u127 Z3165 127),(R Z7252 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z589,Z4576,Z589,Z589⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5591 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6907 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3462,(R Z7442 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4822,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1866 u104 104),(R Z5964 u82 82),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u20 Z2667 20),Z7023,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3722,(R (R Z7720 u94 94) u116 116),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4890,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z6108,Z1923,Z1923⟩,⟨Z2782,(R Z7048 u82 82),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z233 65),(R Z4072 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R (R Z5039 u76 76) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2147,(R (R Z6636 u40 40) u104 104),Z2147,Z2147⟩,⟨(R u63 Z3024 63),(R Z7179 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4383,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R Z5489 u106 106),Z1370,Z1370⟩,⟨Z2300,(R (R Z6822 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R Z7285 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,(R Z4661 u106 106),Z688,Z688⟩,⟨Z1750,Z5703,Z1750,Z1750⟩,⟨(R u113 Z2527 113),Z6936,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3560,(R Z7587 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3849,(R (R Z7777 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),(R Z4957 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1957,(R Z6232 u82 82),Z1957,Z1957⟩,⟨(R u127 Z2841 127),Z7097,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z284,(R Z4112 u76 76),Z284,Z284⟩,⟨Z1254,Z5106,Z1254,Z1254⟩,⟨Z2212,Z6721,Z2212,Z2212⟩,⟨Z3086,(R Z7215 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z485,Z4440,Z485,Z485⟩,⟨(R u20 Z1403 20),Z5545,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2345,(R (R Z6849 u40 40) u104 104),Z2345,Z2345⟩,⟨Z3325,(R Z7343 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z715,(R Z4737 u76 76),Z715,Z715⟩,⟨Z1799,(R Z5797 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2544 49),Z6981,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3639,Z7651,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R (R Z7819 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R u22 Z1032 22),(R (R Z4984 u76 76) u106 106),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2022,(R Z6408 u94 94),Z2022,Z2022⟩,⟨Z2912,(R Z7123 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),(R Z4163 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1292,Z5157,Z1292,Z1292⟩,⟨Z2243,Z6747,Z2243,Z2243⟩,⟨(R (R Z3122 u116 116) u128 128),(R (R Z7240 u82 82) u94 94),(R (R Z3122 u116 116) u128 128),(R (R Z3122 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z4500,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R Z5568 u106 106),Z1491,Z1491⟩,⟨(R u126 Z2382 126),(R Z6882 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3432,(R Z7395 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z739 15),Z4764,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1827,(R Z5840 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2634 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3682,(R (R Z7694 u94 94) u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z174,Z4014,Z7836,Z174⟩,⟨(R u22 Z1093 22),(R Z5018 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2125,Z6536,Z2125,Z2125⟩,⟨Z2961,(R (R Z7156 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4334,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1308,Z5179,Z1308,Z1308⟩,⟨Z2259,Z6769,Z2259,Z2259⟩,⟨(R u126 Z3211 126),(R Z7256 u82 82),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4592,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R Z5618 u106 106),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨(R Z2475 u40 40),(R Z6911 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3508,(R (R Z7469 u40 40) u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u15 Z762 15),Z4834,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5988 u94 94),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2719 49),(R Z7028 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3735,(R Z7725 u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,Z7755,(R u65 Z25 65)⟩,⟨Z917,(R Z4906 u76 76),Z917,Z917⟩,⟨Z1931,(R (R Z6144 u40 40) u104 104),Z1931,Z1931⟩,⟨(R u126 Z2793 126),(R Z7052 u82 82),(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨Z244,(R Z4082 u76 76),Z244,Z244⟩,⟨Z1171,(R Z5045 u76 76),Z1171,Z1171⟩,⟨Z2151,(R (R Z6647 u40 40) u104 104),Z2151,Z2151⟩,⟨(R u127 Z3045 127),(R Z7186 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4392,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1377,Z5511,Z1377,Z1377⟩,⟨Z2319,(R Z6835 u94 94),Z2319,Z2319⟩,⟨(R u127 Z3257 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,Z4676,Z692,Z692⟩,⟨(R Z1759 u106 106),Z5758,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2531 113),(R Z6943 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3575,(R (R Z7614 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R Z7794 u116 116),(R u1 Z44 1)⟩,⟨(R u20 Z980 20),(R Z4969 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1967,Z6260,Z1967,Z1967⟩,⟨(R u127 Z2850 127),(R Z7104 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4132,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1265,Z5110,Z1265,Z1265⟩,⟨Z2219,Z6727,Z2219,Z2219⟩,⟨Z3093,(R Z7222 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4456,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1410,(R Z5552 u106 106),Z1410,Z1410⟩,⟨Z2350,(R (R Z6864 u40 40) u104 104),Z2350,Z2350⟩,⟨Z3341,(R (R Z7350 u94 94) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4744 u76 76) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1810,Z5803,Z1810,Z1810⟩,⟨(R u49 Z2550 49),(R Z6988 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3647,(R (R (R Z7670 u40 40) u104 104) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R (R Z7823 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1069,(R Z4989 u76 76),Z1069,Z1069⟩,⟨(R Z2028 u104 104),Z6428,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2929 49),Z7131,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4174,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1296,Z5161,Z1296,Z1296⟩,⟨Z2247,(R Z6752 u82 82),Z2247,Z2247⟩,⟨(R u63 Z3140 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z569,Z4508,Z569,Z569⟩,⟨(R (R Z1495 u94 94) u95 95),Z5574,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u126 Z2390 126),(R Z6890 u94 94),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3437,Z7424,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z744 79),(R Z4806 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1834,(R Z5847 u106 106),Z1834,Z1834⟩,⟨Z2652,Z7014,Z2652,Z2652⟩,⟨Z3701,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4028,(R Z7841 u116 116),(R Z190 u84 84)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z5023 u76 76),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z2134 u106 106),Z6552,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2989,(R Z7160 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u88 Z393 88),(R Z4344 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1324,Z5190,Z1324,Z1324⟩,⟨Z2266,Z6777,Z2266,Z2266⟩,⟨(R (R u126 (R Z3226 u94 94) 126) u128 128),(R Z7268 u82 82),(R (R u126 (R Z3226 u94 94) 126) u128 128),(R (R u126 (R Z3226 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u79 Z645 79),Z4608,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5634 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2479 u40 40),(R Z6916 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3525,(R (R Z7473 u40 40) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z786 79),Z4859,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1879,(R (R Z6004 u40 40) u104 104),Z1879,Z1879⟩,⟨(R u113 Z2733 113),Z7032,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3756,(R (R Z7731 u94 94) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,Z7759,(R u65 Z29 65)⟩,⟨Z961,(R Z4912 u76 76),Z961,Z961⟩,⟨Z1941,(R Z6188 u82 82),Z1941,Z1941⟩,⟨(R u63 Z2808 63),Z7067,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4092 u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5052 u76 76),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2155,Z6672,Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R Z7193 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z471,Z4408,Z471,Z471⟩,⟨(R Z1390 u95 95),Z5517,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2330,Z6839,Z2330,Z2330⟩,⟨(R u63 Z3269 63),Z7303,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z696,Z4696,Z696,Z696⟩,⟨(R Z1763 u106 106),(R Z5771 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2535 113),(R Z6960 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3589,(R Z7633 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u65 Z65 65)⟩,⟨(R u20 Z990 20),(R Z4973 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1971 u104 104),Z6276,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2880 u40 40),(R (R Z7111 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z298 u86 86),Z4140,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1283,Z5118,Z1283,Z1283⟩,⟨Z2230,Z6736,Z2230,Z2230⟩,⟨Z3097,(R Z7228 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4480,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u96 Z1427 96),Z5557,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2357,(R (R Z6868 u40 40) u104 104),Z2357,Z2357⟩,⟨Z3394,Z7356,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z727 15),(R Z4748 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1814,Z5814,Z1814,Z1814⟩,⟨(R u113 Z2575 113),Z6993,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3661,(R Z7679 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,Z3994,(R (R (R Z7827 u40 40) u104 104) u116 116),Z141⟩,⟨(R Z1074 u86 86),(R Z4998 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2087,(R (R Z6468 u40 40) u104 104),Z2087,Z2087⟩,⟨(R u113 Z2943 113),Z7135,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4182,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1300,Z5168,Z1300,Z1300⟩,⟨Z2251,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2251,Z2251⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7248 u82 82),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z585,(R Z4564 u106 106),Z585,Z585⟩,⟨(R u22 Z1505 22),Z5579,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6902 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3455,(R (R (R Z7437 u40 40) u94 94) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z750 79),Z4818,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1848,Z5858,Z1848,Z1848⟩,⟨Z2658,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2658,Z2658⟩,⟨Z3710,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4044,(R Z7850 u116 116),(R u1 Z200 1)⟩,⟨Z1129,(R Z5027 u76 76),Z1129,Z1129⟩,⟨Z2139,Z6580,Z2139,Z2139⟩,⟨(R u126 Z2998 126),Z7165,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4356,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1338 u82 82),Z5429,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2285,(R (R Z6786 u40 40) u104 104),Z2285,Z2285⟩,⟨(R u63 Z3233 63),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4628,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5648,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6922,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3534,(R Z7487 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u79 Z793 79),Z4872,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1900,(R Z6060 u94 94),Z1900,Z1900⟩,⟨(R u113 Z2744 113),(R Z7038 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3761,(R (R Z7741 u40 40) u104 104),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R (R Z7748 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4885 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,Z6084,Z1919,Z1919⟩,⟨(R u22 Z2769 22),(R Z7045 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4066 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R (R Z5036 u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2144,(R (R Z6604 u40 40) u104 104),Z2144,Z2144⟩,⟨Z3018,(R Z7173 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4370,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,(R Z5474 u106 106),Z1364,Z1364⟩,⟨(R Z2293 u76 76),(R Z6815 u116 116),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3241 63),(R Z7279 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,(R Z4652 u106 106),Z669,Z669⟩,⟨Z1735,(R Z5690 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z6931,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3543,(R Z7584 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z35,Z3842,Z7764,Z35⟩,⟨(R Z967 u84 84),(R Z4918 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1950 u40 40),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2834 127),Z7080,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z275,(R Z4104 u76 76),Z275,Z275⟩,⟨Z1236,Z5098,Z1236,Z1236⟩,⟨Z2189,Z6716,Z2189,Z2189⟩,⟨Z3068,(R (R Z7199 u82 82) u116 116),Z3068,Z3068⟩⟩,⟨⟨Z482,Z4424,Z482,Z482⟩,⟨Z1397,Z5542,Z1397,Z1397⟩,⟨Z2342,Z6844,Z2342,Z2342⟩,⟨Z3319,(R (R Z7336 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z708,Z4716,Z708,Z708⟩,⟨Z1796,Z5786,Z1796,Z1796⟩,⟨Z2541,Z6977,Z2541,Z2541⟩,⟨Z3632,(R Z7642 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,Z7813,(R u1 Z104 1)⟩,⟨(R u22 Z1025 22),(R Z4981 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2001 u40 40),Z6316,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7118 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z4156,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1289,(R Z5150 u106 106),Z1289,Z1289⟩,⟨Z2240,Z6743,Z2240,Z2240⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7237 u82 82),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),Z4492,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z5564,Z1470,Z1470⟩,⟨(R Z2373 u62 62),(R Z6875 u116 116),(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨Z3412,(R (R Z7381 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z735 15),Z4759,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,Z5832,Z1821,Z1821⟩,⟨(R u49 Z2610 49),Z6999,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3672,(R Z7691 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z159,Z4002,(R (R Z7832 u40 40) u104 104),Z159⟩,⟨(R u22 Z1084 22),(R (R Z5014 u76 76) u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2102,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2102,Z2102⟩,⟨(R u113 Z2955 113),(R (R Z7153 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4322,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1305,(R Z5174 u106 106),Z1305,Z1305⟩,⟨Z2256,Z6764,Z2256,Z2256⟩,⟨(R u127 Z3166 127),(R Z7253 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z590,Z4580,Z590,Z590⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5594,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6908 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,(R (R Z7446 u40 40) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z758,Z4823,Z758,Z758⟩,⟨(R (R Z1867 u104 104) u116 116),Z5967,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2668,(R Z7024 u116 116),Z2668,Z2668⟩,⟨Z3724,(R Z7722 u94 94),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R (R Z7752 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u22 (R u20 Z875 20) 22),Z4892,(R u22 (R u20 Z875 20) 22),(R u22 (R u20 Z875 20) 22)⟩,⟨Z1924,Z6124,Z1924,Z1924⟩,⟨(R u126 Z2787 126),(R Z7049 u82 82),(R u126 Z2787 126),(R u126 Z2787 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4073 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R (R Z5040 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2148,(R (R Z6640 u40 40) u104 104),Z2148,Z2148⟩,⟨(R u63 Z3025 63),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4384,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,(R Z5490 u106 106),Z1371,Z1371⟩,⟨Z2302,Z6824,Z2302,Z2302⟩,⟨(R u127 Z3253 127),(R Z7286 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,(R Z4663 u106 106),Z689,Z689⟩,⟨Z1751,Z5753,Z1751,Z1751⟩,⟨(R u113 Z2528 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3561,Z7596,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R (R Z7778 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u20 Z974 20),(R (R Z4959 u76 76) u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1958,Z6244,Z1958,Z1958⟩,⟨(R u127 Z2846 127),(R (R Z7100 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z286,(R Z4114 u76 76),Z286,Z286⟩,⟨Z1259,Z5107,Z1259,Z1259⟩,⟨Z2214,Z6722,Z2214,Z2214⟩,⟨Z3087,(R (R Z7216 u82 82) u94 94),Z3087,Z3087⟩⟩,⟨⟨Z491,(R Z4444 u106 106),Z491,Z491⟩,⟨Z1404,Z5547,Z1404,Z1404⟩,⟨Z2347,Z6851,Z2347,Z2347⟩,⟨Z3326,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R Z718 u94 94),(R Z4738 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1800,(R Z5798 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2545 49),(R Z6982 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3641,(R (R Z7653 u40 40) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3915,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u65 Z118 65)⟩,⟨Z1049,(R Z4985 u76 76),Z1049,Z1049⟩,⟨(R Z2024 u104 104),Z6412,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z7125 u94 94) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4164 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1293,(R Z5158 u106 106),Z1293,Z1293⟩,⟨Z2244,(R Z6748 u82 82),Z2244,Z2244⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z4502,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,(R Z5569 u106 106),Z1492,Z1492⟩,⟨(R u126 Z2384 126),Z6883,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3433,(R Z7396 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z741 15),Z4765,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1828,(R Z5841 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2635 113),Z7010,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3684,(R Z7696 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z180,Z4016,(R Z7837 u116 116),Z180⟩,⟨(R u22 Z1094 22),(R Z5019 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2130 u106 106),Z6540,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,(R (R Z7157 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z382 88),Z4336,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1310,Z5183,Z1310,Z1310⟩,⟨Z2260,Z6770,Z2260,Z2260⟩,⟨(R u126 Z3220 126),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4596 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5626,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2476 u40 40),(R Z6912 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3510,(R (R Z7470 u40 40) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z763 15),Z4835,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,Z5992,Z1871,Z1871⟩,⟨(R u113 Z2727 113),Z7029,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3738,(R Z7726 u94 94),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R Z7756 u116 116),(R u65 Z26 65)⟩,⟨(R u20 Z922 20),(R Z4907 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1932,Z6168,Z1932,Z1932⟩,⟨(R u126 Z2796 126),Z7058,(R u126 Z2796 126),(R u126 Z2796 126)⟩⟩,⟨⟨Z247,(R Z4084 u76 76),Z247,Z247⟩,⟨Z1174,(R Z5047 u76 76),Z1174,Z1174⟩,⟨Z2152,(R (R Z6648 u40 40) u104 104),Z2152,Z2152⟩,⟨(R u127 Z3049 127),(R Z7187 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,(R Z4396 u106 106),Z455,Z455⟩,⟨Z1381,Z5512,Z1381,Z1381⟩,⟨Z2327,(R (R Z6836 u94 94) u116 116),Z2327,Z2327⟩,⟨(R u127 Z3258 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,Z4680,Z693,Z693⟩,⟨(R Z1760 u106 106),Z5759,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2532 113),Z6944,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3577,(R (R Z7617 u40 40) u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R (R Z7797 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u20 Z984 20),(R Z4970 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1968,Z6264,Z1968,Z1968⟩,⟨(R u127 Z2852 127),Z7106,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z295,Z4134,Z295,Z295⟩,⟨Z1268,Z5111,Z1268,Z1268⟩,⟨Z2223,(R Z6728 u116 116),Z2223,Z2223⟩,⟨Z3094,(R (R Z7224 u82 82) u116 116),Z3094,Z3094⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4460,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1414 20),Z5553,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2352,(R (R Z6865 u40 40) u104 104),Z2352,Z2352⟩,⟨Z3380,(R Z7351 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R Z722 u94 94),(R Z4745 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1811,Z5805,Z1811,Z1811⟩,⟨(R u49 Z2551 49),(R (R Z6989 u94 94) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3649,(R (R Z7671 u40 40) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3990,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R Z4993 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2029,Z6448,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z7132,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4176,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1297,Z5162,Z1297,Z1297⟩,⟨Z2248,(R (R Z6753 u82 82) u94 94),Z2248,Z2248⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z576,Z4554,Z576,Z576⟩,⟨(R (R Z1496 u94 94) u95 95),Z5575,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u126 Z2394 126),(R (R Z6894 u40 40) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,(R (R Z7427 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z746 79),Z4813,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1838,(R Z5848 u106 106),Z1838,Z1838⟩,⟨(R u20 Z2654 20),(R (R Z7016 u40 40) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3703,(R (R (R Z7713 u40 40) u94 94) u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4032,Z7845,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z5024 u76 76),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2135,Z6568,Z2135,Z2135⟩,⟨(R Z2990 u62 62),Z7161,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u88 Z396 88),Z4348,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1330,Z5421,Z1330,Z1330⟩,⟨Z2273,Z6778,Z2273,Z2273⟩,⟨(R (R u126 (R Z3227 u94 94) 126) u128 128),(R Z7270 u82 82),(R (R u126 (R Z3227 u94 94) 126) u128 128),(R (R u126 (R Z3227 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u79 Z646 79),Z4612,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5635 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2493,Z6917,Z2493,Z2493⟩,⟨Z3527,Z7474,Z3527,Z3527⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4861 u106 106),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1896,(R Z6036 u82 82),Z1896,Z1896⟩,⟨(R u113 Z2738 113),(R Z7034 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3758,Z7733,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7760 u116 116),(R u65 Z30 65)⟩,⟨Z962,(R Z4913 u76 76),Z962,Z962⟩,⟨Z1942,(R (R Z6192 u82 82) u94 94),Z1942,Z1942⟩,⟨(R u63 Z2811 63),Z7070,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z262,(R (R Z4094 u76 76) u106 106),Z262,Z262⟩,⟨(R u88 Z1218 88),(R Z5054 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2156,Z6688,Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z472,Z4412,Z472,Z472⟩,⟨(R Z1392 u95 95),Z5519,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2338,Z6840,Z2338,Z2338⟩,⟨(R u63 Z3270 63),(R Z7304 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z697,Z4700,Z697,Z697⟩,⟨Z1765,(R Z5772 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2536 113),(R Z6971 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3594,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R (R Z7801 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4974 u76 76),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R Z1972 u104 104),Z6280,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2881 u24 24),Z7112,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z299 u86 86),Z4142,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1285,(R Z5120 u106 106),Z1285,Z1285⟩,⟨Z2235,(R Z6737 u94 94),Z2235,Z2235⟩,⟨Z3100,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z512,Z4484,Z512,Z512⟩,⟨(R u96 Z1433 96),(R Z5559 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2359,Z6869,Z2359,Z2359⟩,⟨Z3395,Z7361,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),(R Z4749 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,(R Z5817 u106 106),Z1815,Z1815⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6994 u40 40) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3665,(R Z7685 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3995,(R (R Z7828 u40 40) u104 104),(R u20 Z149 20)⟩,⟨Z1075,(R Z4999 u76 76),Z1075,Z1075⟩,⟨Z2089,Z6472,Z2089,Z2089⟩,⟨(R u113 Z2946 113),Z7136,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4184,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1301,Z5169,Z1301,Z1301⟩,⟨Z2252,(R Z6759 u82 82),Z2252,Z2252⟩,⟨(R u127 Z3162 127),(R Z7249 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z586,Z4568,Z586,Z586⟩,⟨Z1506,Z5581,Z1506,Z1506⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6904 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3456,(R Z7439 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z751 79),(R Z4819 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1853,Z5869,Z1853,Z1853⟩,⟨Z2664,(R (R Z7020 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3716,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4050 u76 76),(R Z7852 u116 116),(R u1 Z201 1)⟩,⟨Z1141,(R (R Z5029 u76 76) u106 106),Z1141,Z1141⟩,⟨Z2140,Z6584,Z2140,Z2140⟩,⟨(R u126 Z3002 126),Z7166,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u1 Z415 1),Z4358,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5436 u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2289 u106 106),(R Z6790 u116 116),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3234 63),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4632,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,Z5650,Z1712,Z1712⟩,⟨(R (R Z2505 u104 104) u128 128),Z6926,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3536,(R Z7567 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4873,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1901,Z6064,Z1901,Z1901⟩,⟨(R u113 Z2745 113),(R Z7041 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3762,Z7742,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R (R Z7749 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4886 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1920,Z6100,Z1920,Z1920⟩,⟨(R Z2774 u62 62),(R (R (R Z7046 u40 40) u82 82) u104 104),(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4068 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R (R Z5037 u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2145,Z6628,Z2145,Z2145⟩,⟨(R u63 Z3019 63),(R Z7175 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4372,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R Z5481 u106 106),Z1366,Z1366⟩,⟨(R (R Z2294 u76 76) u106 106),Z6817,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3244 63),(R Z7282 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,(R Z4656 u106 106),Z671,Z671⟩,⟨Z1736,Z5694,Z1736,Z1736⟩,⟨(R u113 Z2525 113),Z6934,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3553,(R (R Z7585 u94 94) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,Z7765,(R u1 Z36 1)⟩,⟨Z969,(R Z4919 u76 76),Z969,Z969⟩,⟨Z1955,(R Z6212 u82 82),Z1955,Z1955⟩,⟨(R u127 Z2837 127),Z7095,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z277,(R Z4106 u76 76),Z277,Z277⟩,⟨Z1247,Z5102,Z1247,Z1247⟩,⟨Z2191,Z6719,Z2191,Z2191⟩,⟨Z3071,(R Z7200 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z483,Z4432,Z483,Z483⟩,⟨Z1398,Z5543,Z1398,Z1398⟩,⟨Z2343,Z6846,Z2343,Z2343⟩,⟨Z3320,Z7341,Z3320,Z3320⟩⟩,⟨⟨Z710,Z4724,Z710,Z710⟩,⟨Z1797,(R Z5789 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2542 49),Z6978,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3635,(R (R Z7645 u40 40) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R Z7815 u116 116),(R u65 Z115 65)⟩,⟨(R u22 Z1027 22),(R Z4982 u76 76),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2002 u40 40),(R (R Z6323 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2889 88),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z309 15),Z4160,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1290,Z5154,Z1290,Z1290⟩,⟨Z2241,Z6744,Z2241,Z2241⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7238 u82 82) u94 94),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z4496,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,(R Z5566 u106 106),Z1471,Z1471⟩,⟨(R u126 Z2377 126),Z6880,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3418,(R (R Z7382 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z736 15),Z4760,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1822,(R Z5838 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2632 113),Z7000,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3677,(R Z7692 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4004,Z7833,(R u20 Z160 20)⟩,⟨(R u22 Z1085 22),(R Z5015 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2107,(R Z6516 u94 94),Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R (R Z7154 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4324,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1306,(R Z5175 u106 106),Z1306,Z1306⟩,⟨Z2257,Z6766,Z2257,Z2257⟩,⟨(R u126 Z3208 126),(R (R Z7254 u82 82) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z591,Z4582,Z591,Z591⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5608,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6909 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,Z7451,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z759 15),Z4824,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1868 u116 116),Z5968,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2706 49),Z7026,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3729,(R Z7723 u94 94),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R (R Z7753 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u22 (R u20 Z876 20) 22),Z4899,(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,⟨Z1929,(R Z6128 u94 94),Z1929,Z1929⟩,⟨(R u126 Z2790 126),(R (R Z7050 u82 82) u116 116),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4074 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R Z5043 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2149,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2149,Z2149⟩,⟨(R u63 Z3030 63),(R Z7183 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4386,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,(R Z5491 u106 106),Z1375,Z1375⟩,⟨Z2316,(R Z6826 u116 116),Z2316,Z2316⟩,⟨(R u127 Z3254 127),(R Z7288 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,(R Z4664 u106 106),Z690,Z690⟩,⟨Z1754,(R Z5754 u106 106),Z1754,Z1754⟩,⟨(R u113 Z2529 113),Z6940,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3563,(R (R Z7612 u40 40) u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u1 Z42 1)⟩,⟨(R u20 Z978 20),(R Z4966 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1959,Z6248,Z1959,Z1959⟩,⟨(R u127 Z2847 127),Z7101,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z288,(R Z4116 u76 76),Z288,Z288⟩,⟨Z1260,(R Z5108 u106 106),Z1260,Z1260⟩,⟨Z2217,Z6723,Z2217,Z2217⟩,⟨Z3091,(R Z7217 u82 82),Z3091,Z3091⟩⟩,⟨⟨Z502,Z4448,Z502,Z502⟩,⟨(R u20 Z1408 20),Z5548,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2348,(R Z6853 u116 116),Z2348,Z2348⟩,⟨Z3327,(R Z7347 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z719,(R Z4739 u76 76),Z719,Z719⟩,⟨Z1808,(R Z5799 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2547 49),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3642,(R (R Z7668 u40 40) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3976 u76 76),(R (R Z7821 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1064,(R Z4987 u76 76),Z1064,Z1064⟩,⟨(R Z2025 u104 104),Z6416,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),(R Z7127 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4168,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1294,Z5159,Z1294,Z1294⟩,⟨Z2245,(R Z6749 u82 82),Z2245,Z2245⟩,⟨Z3124,(R (R Z7242 u82 82) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R Z562 u76 76),Z4504,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1493,(R Z5570 u106 106),Z1493,Z1493⟩,⟨(R u126 Z2388 126),(R Z6884 u82 82),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3434,(R Z7412 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z742 79),Z4766,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1832,(R Z5843 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2636 113),Z7011,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3686,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4020,Z7838,(R (R Z188 u76 76) u84 84)⟩,⟨(R u22 Z1095 22),(R Z5021 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2131 u106 106),(R (R Z6544 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2981,Z7158,Z2981,Z2981⟩⟩,⟨⟨(R u88 Z385 88),Z4340,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1317,Z5187,Z1317,Z1317⟩,⟨Z2261,(R (R Z6772 u40 40) u104 104),Z2261,Z2261⟩,⟨(R (R u126 Z3224 126) u128 128),(R (R Z7262 u82 82) u116 116),(R (R u126 Z3224 126) u128 128),(R (R u126 Z3224 126) u128 128)⟩⟩,⟨⟨(R u15 Z630 15),Z4600,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5628,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2477,(R (R Z6914 u82 82) u116 116),Z2477,Z2477⟩,⟨Z3512,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z765 15),Z4836,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1873,Z5996,Z1873,Z1873⟩,⟨(R u113 Z2731 113),Z7030,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3739,(R (R Z7727 u94 94) u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,Z7757,(R u65 Z27 65)⟩,⟨(R u20 Z925 20),(R Z4908 u76 76),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1933,(R Z6172 u82 82),Z1933,Z1933⟩,⟨(R Z2802 u86 86),(R (R Z7061 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z256,(R Z4086 u76 76),Z256,Z256⟩,⟨(R Z1181 u95 95),(R Z5048 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2153,(R (R Z6652 u40 40) u104 104),Z2153,Z2153⟩,⟨(R u127 Z3050 127),(R (R Z7191 u82 82) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z4398,Z459,Z459⟩,⟨(R Z1388 u95 95),(R Z5514 u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2328,(R Z6837 u94 94),Z2328,Z2328⟩,⟨(R u127 Z3260 127),(R Z7292 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,Z4684,Z694,Z694⟩,⟨Z1761,(R Z5768 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2533 113),Z6945,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3578,Z7622,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R (R Z7798 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u20 Z985 20),(R Z4971 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1969,(R (R Z6268 u40 40) u104 104),Z1969,Z1969⟩,⟨Z2855,(R Z7107 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R Z296 u86 86),Z4136,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1274,Z5112,Z1274,Z1274⟩,⟨Z2224,Z6729,Z2224,Z2224⟩,⟨Z3095,(R Z7226 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4476,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u96 Z1421 96),Z5554,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2353,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2353,Z2353⟩,⟨Z3392,(R Z7352 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z723 u94 94),(R Z4746 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1812,Z5807,Z1812,Z1812⟩,⟨(R u113 Z2572 113),(R Z6990 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3654,(R (R Z7672 u40 40) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3992,(R (R Z7825 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),(R (R Z4995 u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2083,(R Z6452 u94 94),Z2083,Z2083⟩,⟨Z2935,Z7133,Z2935,Z2935⟩⟩,⟨⟨(R u79 Z341 79),Z4178,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1298,Z5163,Z1298,Z1298⟩,⟨Z2249,(R Z6754 u82 82),Z2249,Z2249⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7246 u82 82) u94 94),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z580,Z4556,Z580,Z580⟩,⟨(R (R Z1497 u94 94) u95 95),Z5577,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2396 u106 106),(R Z6898 u116 116),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3452,Z7429,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z747 79),Z4816,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1843 u40 40),(R Z5850 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u20 Z2656 20),(R (R Z7017 u40 40) u104 104),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3704,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4036,(R Z7846 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z5025 u76 76),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2137,Z6572,Z2137,Z2137⟩,⟨(R Z2991 u62 62),Z7162,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R Z401 u104 104),Z4352,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5424 u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2274,Z6781,Z2274,Z2274⟩,⟨(R (R u126 (R Z3229 u94 94) 126) u128 128),(R (R (R Z7272 u40 40) u82 82) u104 104),(R (R u126 (R Z3229 u94 94) 126) u128 128),(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u79 Z647 79),Z4616,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5636 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6920,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3528,Z7481,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z788 79),(R Z4869 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1897,Z6040,Z1897,Z1897⟩,⟨(R u113 Z2739 113),(R Z7035 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3759,(R (R Z7734 u40 40) u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,Z7761,(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R Z4914 u76 76) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1943,(R Z6196 u82 82),Z1943,Z1943⟩,⟨(R u63 Z2814 63),(R Z7071 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u22 Z263 22),(R (R Z4096 u76 76) u106 106),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5088,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2157,Z6713,Z2157,Z2157⟩,⟨(R u127 Z3061 127),(R Z7196 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z475,Z4414,Z475,Z475⟩,⟨(R Z1393 u95 95),Z5523,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2339,(R (R Z6841 u40 40) u104 104),Z2339,Z2339⟩,⟨(R u63 Z3272 63),Z7305,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z702,Z4704,Z702,Z702⟩,⟨Z1770,Z5775,Z1770,Z1770⟩,⟨(R u113 Z2537 113),Z6972,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3595,(R Z7638 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R (R Z7802 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4975 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z1973 u104 104),Z6288,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7114,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z4144,Z300,Z300⟩,⟨Z1286,Z5129,Z1286,Z1286⟩,⟨Z2236,Z6738,Z2236,Z2236⟩,⟨Z3101,(R Z7233 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z518 15),(R Z4486 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5560,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2361,Z6870,Z2361,Z2361⟩,⟨Z3397,(R Z7367 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),Z4754,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,(R Z5820 u106 106),Z1817,Z1817⟩,⟨Z2594,Z6996,Z2594,Z2594⟩,⟨Z3666,(R Z7686 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3996,(R (R Z7829 u40 40) u104 104),(R u20 Z153 20)⟩,⟨(R u22 Z1081 22),(R Z5000 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2090,Z6476,Z2090,Z2090⟩,⟨(R u113 Z2947 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,Z4314,Z349,Z349⟩,⟨Z1302,Z5170,Z1302,Z1302⟩,⟨Z2253,(R (R Z6761 u82 82) u116 116),Z2253,Z2253⟩,⟨(R u127 Z3163 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z587,Z4572,Z587,Z587⟩,⟨(R u22 Z1508 22),Z5582,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6905 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3458,(R Z7440 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z753 79),Z4820,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1859,Z5956,Z1859,Z1859⟩,⟨(R u20 Z2665 20),(R (R Z7021 u40 40) u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3718,(R Z7718 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4052 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1150 u24 24),(R Z5031 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2141,Z6588,Z2141,Z2141⟩,⟨(R u126 Z3004 126),(R Z7167 u116 116),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u1 Z426 1),Z4360,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5447 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6791,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3235 63),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4636,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1723,Z5663,Z1723,Z1723⟩,⟨(R u49 Z2509 49),Z6927,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3539,Z7577,Z3539,Z3539⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4874,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1905,Z6068,Z1905,Z1905⟩,⟨Z2753,(R (R Z7042 u82 82) u94 94),Z2753,Z2753⟩,⟨Z3763,Z7743,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31757 ok31757)
