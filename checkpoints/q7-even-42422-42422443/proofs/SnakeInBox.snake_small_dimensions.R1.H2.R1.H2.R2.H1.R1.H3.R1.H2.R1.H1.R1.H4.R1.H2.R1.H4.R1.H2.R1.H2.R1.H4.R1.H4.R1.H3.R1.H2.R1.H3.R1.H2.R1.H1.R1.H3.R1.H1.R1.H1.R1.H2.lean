import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32929 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326259) (lf 7748524324844804292664) (lf 57349)) (node (lf 1319067) (lf 1008913531397734458) (lf 1319067) (lf 1319067)) (node (lf 14564270217) (lf 9298276000423524368428) (lf 14564270217) (lf 14564270217)) (node (lf 16846250187) (lf 8117233999950018412552) (lf 16846250187) (lf 16846250187))) (node (node (lf 1122313) (lf 3195235) (lf 8560199086184591867974) (lf 1122313)) (node (lf 102816082665643) (lf 774698306382430224) (lf 102816082665643) (lf 102816082665643)) (node (lf 981902380672499858) (lf 882780300131205128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867061) (lf 7748299120674179547148) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035172900632860393480) (lf 963877532305375248) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 138548935098396) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956382669815962) (lf 1004423674189283364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 9932996628) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 13423370312) (lf 14429905047) (lf 14429905047)) (node (lf 137451504222362) (lf 123157516910646) (lf 137451504222362) (lf 137451504222362)) (node (lf 1990851) (lf 1004413780731969604) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 1044925281288912932) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204359) (lf 3260741) (lf 127556503011396) (lf 1204359)) (node (lf 6509830169) (lf 1080977173353726030) (lf 6509830169) (lf 6509830169)) (node (lf 1663173) (lf 8265123228703135580212) (lf 1663173) (lf 1663173)) (node (lf 7584211051) (lf 765686710691774472) (lf 7584211051) (lf 7584211051))) (node (node (lf 1812045835) (lf 3457393) (lf 990902976481296458) (lf 1812045835)) (node (lf 11611234445) (lf 9298167898639304491024) (lf 11611234445) (lf 11611234445)) (node (lf 12544308438262509879316) (lf 9396019212) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986896983) (lf 107761535320076) (lf 7986896983) (lf 7986896983))) (node (node (lf 3422724115) (lf 109964249595928) (lf 3422724115) (lf 3422724115)) (node (lf 828761849185206420) (lf 1116978477548601372) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101305051) (lf 1004403883382341674) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419804) (lf 990910675210174484) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107144219) (lf 16107462768) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 131954818023496) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1044943972181205062) (lf 15369543845) (lf 15369543845)) (node (lf 3408145) (lf 1044953871946678310) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 14765719644) (lf 4630618117)) (node (lf 1351717) (lf 1117012567442522202) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 9150593976835685220424) (lf 16040714443) (lf 16040714443)) (node (lf 62129856946281) (lf 120955406614536) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559947) (lf 3187075) (lf 1044956067077619804) (lf 15944059559947)) (node (lf 96218744414351) (lf 16643981336) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191327264458147414166) (lf 9932627988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393833) (lf 990868891620835340) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29139004465171) (lf 878301993364799516) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 119858310889516) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 14966784056) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 7231925407792333471780) (lf 974959) (lf 974959))) (node (node (lf 51129237069837) (lf 1008913530458210348) (lf 51129237069837) (lf 51129237069837)) (node (lf 98531217821732469624815622) (lf 131955757547606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 122609640243282) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 8560172049193664806954) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 891820486144081988) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 8264843985735028801552) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1974417) (lf 8265123247394833252438) (lf 1974417) (lf 1974417)) (node (lf 7852679251) (lf 8560199052099731406856) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973575) (lf 1335363) (lf 1140973575) (lf 1140973575)) (node (lf 63225878437907) (lf 138546787287064) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626206978123) (lf 747687704472633380) (lf 67626206978123) (lf 67626206978123)) (node (lf 136904835801273) (lf 7748434233061047418900) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85771907383428) (lf 13087653934) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711622839) (lf 138550143057966) (lf 16711622839) (lf 16711622839)) (node (lf 876647) (lf 14966997074) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 972885282657959972) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572181645) (lf 1135014320561684532) (lf 121506572181645) (lf 121506572181645)) (node (lf 1477237857281687560) (lf 810742496564248620) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136904835899593) (lf 6051162634893771505672) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227943) (lf 972892980178993202) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 90119) (lf 3506487) (lf 945857084602859576) (lf 90119)) (node (lf 1269911) (lf 927851487487967304) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 9150485876150976970798) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930667) (lf 90169080578056) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 79791760533807327459983364) (lf 3342691) (lf 945864781184254022) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 8264952072126085890064) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995625029) (lf 122610043125768) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329169461) (lf 90169349013516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1224996691971784712) (lf 1116999919636250640) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64324987412517) (lf 810733700471226396) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555816989) (lf 122606553301028) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 8117450179329202356244) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759301641) (lf 1335380) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 109963645616186) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 122610043617348) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 101166210285606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3211591) (lf 14497136710) (lf 1335435)) (node (lf 15100813469) (lf 119859854393428) (lf 15100813469) (lf 15100813469)) (node (lf 14832722061) (lf 9298239976024551850036) (lf 14832722061) (lf 14832722061)) (node (lf 7449927727) (lf 801715508247674888) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033287691) (lf 3178869) (lf 1044953874899468370) (lf 5033287691)) (node (lf 1433647) (lf 11543085080) (lf 1433647) (lf 1433647)) (node (lf 12617996332616565440534) (lf 945832893937762316) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986667575) (lf 127552744914956) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 117660831105048) (lf 5570453523) (lf 5570453523)) (node (lf 101167217803412) (lf 9150593952646429409308) (lf 101167217803412) (lf 101167217803412)) (node (lf 14832853149) (lf 1004418177033715754) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025498824900700) (lf 8560280123490093989908) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10537361555) (lf 16644333688) (lf 10537361555) (lf 10537361555)) (node (lf 11953868501719538221060) (lf 119860592590926) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986815079) (lf 945866978798223434) (lf 7986815079) (lf 7986815079)) (node (lf 3522833) (lf 97867943788586) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 127558113624156) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 1135030264486920288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8781650092016033906830) (lf 1008919572671791182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723052) (lf 7748515291257270468616) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433773) (lf 927836086473162776) (lf 1433773) (lf 1433773)) (node (lf 123709622509769) (lf 1004410478975811604) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872528070710259515496) (lf 972867689397911572) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 46731190542357) (lf 927848736091652124) (lf 46731190542357) (lf 46731190542357)) (node (lf 828762948696850582) (lf 138550008840236) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1843297) (lf 1004418177973239864) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 972878685588095012) (lf 2105583) (lf 2105583))) (node (node (lf 10477894764999764770828) (lf 107214061338670) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 118210990497927) (lf 131956025983066) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642343) (lf 127557845188703) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408159) (lf 972878686527619122) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3244381) (lf 8560235113882099269700) (lf 2617434119)) (node (lf 100617059360903) (lf 100065222246416) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 9298276029010826690656) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 945830696323792904) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 107212047581200) (lf 5301723143) (lf 5301723143)) (node (lf 92487031319406406267060242) (lf 95667980976156) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 104576584825607806998102042) (lf 1004400584444756004) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1121531562716496056) (lf 101165002326036) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 98966516703364) (lf 13087703092) (lf 98966516703364) (lf 98966516703364)) (node (lf 32439015923739) (lf 113261777895476) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 14967079004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 972886382169604132) (lf 17249050873) (lf 17249050873))) (node (node (lf 990878240020267148) (lf 107214598209590) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128106595147973) (lf 8265042159511796252716) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 7231754255613330292744) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162411) (lf 1044932977870307378) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 990893080339775544) (lf 286739)) (node (lf 1826967) (lf 1008916280780783688) (lf 1826967) (lf 1826967)) (node (lf 12175256455500754599946) (lf 8043681235024925491252) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722662957) (lf 8560027915313891016712) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 79174032212100) (lf 3244397) (lf 8560280150977884684358) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 8265042144118633463824) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 46734814781461) (lf 122604674187272) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434528969722038816768052) (lf 972868788372684812) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731940489) (lf 1335320) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864341) (lf 7600896313666168111132) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057749) (lf 1004418176765280294) (lf 68725987057749) (lf 68725987057749)) (node (lf 9298289549712696230074) (lf 7748524305053594992660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345598996) (lf 14362894422) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17181376672) (lf 131953878499386) (lf 17181376672) (lf 17181376672)) (node (lf 7852630117) (lf 107759388057668) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 14496874534) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3375433) (lf 14497169482) (lf 7158066364012550996100)) (node (lf 303139) (lf 138551552344148) (lf 303139) (lf 303139)) (node (lf 14832672909) (lf 9298239979323086733370) (lf 14832672909) (lf 14832672909)) (node (lf 16175194343) (lf 7748461248061741924360) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 3252619) (lf 990907374527807570) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 12482723864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415315) (lf 76973062479884) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130743) (lf 7748515293456293724172) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 136352529055768) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 95669054717996) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218653) (lf 122606955954218) (lf 139103322218653) (lf 139103322218653)) (node (lf 140754468946140) (lf 1044916485195890708) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698111123) (lf 16912769148) (lf 14698111123) (lf 14698111123)) (node (lf 15369576645) (lf 138552290541646) (lf 15369576645) (lf 15369576645)) (node (lf 6912794663) (lf 1044946171204460618) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 111062083518506) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 15570206824) (lf 10000375941)) (node (lf 810742502000967812) (lf 1135043458626453624) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1695889) (lf 8265123242996786741326) (lf 1695889) (lf 1695889)) (node (lf 16175194345) (lf 882780301003620360) (lf 16175194345) (lf 16175194345))) (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417361) (lf 900815587817930776) (lf 1417361) (lf 1417361)) (node (lf 1117015867454570696) (lf 1004418175557320724) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872528070710259417144) (lf 91269397528596) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 83418980732527781374738436) (lf 1008913529384468508) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107986125593821334) (lf 109962840309806) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12987084341976450695200) (lf 122607895478328) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 111061680865316) (lf 2056415) (lf 2056415))) (node (node (lf 10478164980977407000588) (lf 1080971124630487086) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486430125394151096454) (lf 136354475212896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 14967046260) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 14496972850) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 118760410021956) (lf 11208302727)) (node (lf 1035923583015338118) (lf 9664364560) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033483997203) (lf 666607518017028104) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315699) (lf 118756383555592) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 13087408144) (lf 11745222795) (lf 11745222795)) (node (lf 102816485367955) (lf 109961632350236) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003407855819) (lf 891802890870972452) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615731) (lf 828743703081713684) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691192343) (lf 13087719478) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124557991190806554) (lf 123157382692916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876163) (lf 884831) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 8117513238520078680100) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 1080971125167358006) (lf 270351) (lf 270351)) (node (lf 128107668906183) (lf 927836086876094508) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 630578721870413832) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 127555697705016) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 111063828348996) (lf 1204357)) (node (lf 2214830105) (lf 113262784577614) (lf 2214830105) (lf 2214830105)) (node (lf 13893197963) (lf 981883680853753908) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314407980) (lf 93467615510536) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 109960827576454) (lf 3285391) (lf 108859436662854) (lf 109960827576454)) (node (lf 59926403964965) (lf 1008885487811330064) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 1004392886252634124) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147507) (lf 7231925394598193938444) (lf 8121147507) (lf 8121147507))) (node (node (lf 1187977) (lf 107214061027352) (lf 1187977) (lf 1187977)) (node (lf 101716973740197) (lf 9298059818845317169180) (lf 101716973740197) (lf 101716973740197)) (node (lf 12839492374438441861204) (lf 1044957720237375526) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732019293) (lf 8117513229723985657876) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 13422461000) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 118760544133190) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 7748515307749944885286) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 13556940874) (lf 2483101701)) (node (lf 1351843) (lf 1117010368419266646) (lf 1351843) (lf 1351843)) (node (lf 43435743043599) (lf 1117002666804412488) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 108860778528776) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3449251) (lf 120960775520348) (lf 13624369291)) (node (lf 16040452267) (lf 14362001432) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415255) (lf 1004393986301149204) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781943) (lf 891789699281633292) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 10469531676) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 109962706092076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 794719) (lf 1004410480989077554) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 972868789983297572) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 900827139401121836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834058006599) (lf 16107044948) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 122610043732050) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 11409391658) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 972886384317087812) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 79170474541072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1974473) (lf 1117015860944044116) (lf 1974473) (lf 1974473)) (node (lf 2105585) (lf 972886380290555912) (lf 2105585) (lf 2105585))) (node (node (lf 11611119757) (lf 3441023) (lf 11611119757) (lf 11611119757)) (node (lf 1466419) (lf 1080962874132037656) (lf 1466419) (lf 1466419)) (node (lf 1117015867454570696) (lf 1044916484390510612) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775325369) (lf 93468420816916) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83418980840616371656237060) (lf 11544059948) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136281) (lf 119858445107246) (lf 66524279136281) (lf 66524279136281)) (node (lf 9445746397716005191840) (lf 14966898758) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1153058960071049438) (lf 127554355527716) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 121506572230797) (lf 963877534721294388) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259987013) (lf 138555109113976) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860028488) (lf 122610311397468) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3309861) (lf 11946328114) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 990899677946413124) (lf 11208417415)) (node (lf 32438747504683) (lf 131951059927056) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 1004403881100640264) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306159701) (lf 1044909887589253128) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7600842263877932630150) (lf 878304191582781456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 119857237147676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956933029675210) (lf 1004418176631062564) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332411) (lf 115458653700116) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 13087752250) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 109963377180726) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 1826932) (lf 1892547) (lf 1892547)) (node (lf 2105569) (lf 118758262538276) (lf 2105569) (lf 2105569))) (node (node (lf 188431) (lf 927848738104918074) (lf 188431) (lf 188431)) (node (lf 13490495625) (lf 1135001672419541036) (lf 13490495625) (lf 13490495625)) (node (lf 7315742763) (lf 7231790284410349322248) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 7748515317645549535288) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 972886383511781432) (lf 155653)) (node (lf 1319063) (lf 1080971125435793466) (lf 1319063) (lf 1319063)) (node (lf 15638012041) (lf 8264952088618760306734) (lf 15638012041) (lf 15638012041)) (node (lf 16846250155) (lf 666607519426314248) (lf 16846250155) (lf 16846250155))) (node (node (lf 13745036271623) (lf 3228003) (lf 972892981521170502) (lf 13745036271623)) (node (lf 102815948431499) (lf 8264916043329066860560) (lf 102815948431499) (lf 102815948431499)) (node (lf 1089988771729391762) (lf 1004410478170505224) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306045013) (lf 972858892767887372) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10035172900632860393480) (lf 981891930814890000) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 6641602571436743295004) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810525) (lf 1044925280483532836) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 9933062164) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 13825761358) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126002723126591642) (lf 131953610063926) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990819) (lf 945863680263340100) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 90167738990628) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3293509) (lf 13154222148) (lf 1335431)) (node (lf 6509830161) (lf 1117005970372755534) (lf 6509830161) (lf 6509830161)) (node (lf 1810635) (lf 9298140896832749518900) (lf 1810635) (lf 1810635)) (node (lf 7584211047) (lf 97865662087176) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885787659) (lf 3482023) (lf 1044946172009840714) (lf 2885787659)) (node (lf 95119232770189) (lf 9298239956233342550032) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262509764628) (lf 14966423564) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986896951) (lf 111060070252556) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570207763) (lf 113262784528408) (lf 5570207763) (lf 5570207763)) (node (lf 101167217918116) (lf 1134992876326518812) (lf 101167217918116) (lf 101167217918116)) (node (lf 139103322218715) (lf 14966669354) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227619436) (lf 1044953870738718740) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959644179) (lf 16107044931) (lf 3959644179) (lf 3959644179)) (node (lf 1728707) (lf 136352864600136) (lf 1728707) (lf 1728707)) (node (lf 127558718357668) (lf 108858899685446) (lf 127558718357668) (lf 127558718357668)) (node (lf 3440913) (lf 118758396756006) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 15571026024) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 1135026965952036954) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16040714439) (lf 9298167929425630068808) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186217) (lf 127552476479496) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 24740957888523) (lf 3219847) (lf 1044956067614490716) (lf 24740957888523)) (node (lf 131403384971407) (lf 16912449560) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571222) (lf 9932890132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295481) (lf 90169885884436) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46731190509587) (lf 878304192388087836) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 1004410481391730744) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 972875387053162532) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143888187405) (lf 1080971124496269356) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 136353804124246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 122609640308818) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 882798993238163498) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 7748542345840383574084) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 94567664025616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16175079625) (lf 9298167939321234718810) (lf 16175079625) (lf 16175079625)) (node (lf 7852679219) (lf 972892977360420872) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 117660831105059) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319406406334308386) (lf 1117015860944044056) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 50033349713947) (lf 1004393987374891044) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410315186392) (lf 972875385979420692) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 98966516703378) (lf 12080021539) (lf 98966516703378) (lf 98966516703378)) (node (lf 16711622837) (lf 100067638165556) (lf 16711622837) (lf 16711622837)) (node (lf 942183) (lf 1769567) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 8560172045895129923620) (lf 8658034801) (lf 8658034801))) (node (node (lf 720662262378037388) (lf 878304194132918326) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1477237857281671176) (lf 9297969755648862617644) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136905372803273) (lf 6272523563778688778248) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260711) (lf 945853786067976242) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 1044953873154637880) (lf 155655)) (node (lf 1269903) (lf 109964249694280) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 9150512897748741242926) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722712109) (lf 7231862342004387381256) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9740205138888510980100) (lf 3178857) (lf 1044953874094161990) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 8855247882485865283600) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045651) (lf 990866691188293640) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 7231862344203410636812) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1224996691971768328) (lf 1135014318145765392) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64324987412501) (lf 8043591149838238384156) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605909) (lf 14966636582) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 8560172037099036901396) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143619751945) (lf 688195) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515681) (lf 12482936890) (lf 1515681) (lf 1515681)) (node (lf 7852597349) (lf 990899676537126980) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 972878685722312742) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3227975) (lf 120959567364166) (lf 1597579)) (node (lf 1319057) (lf 123158389325908) (lf 1319057) (lf 1319057)) (node (lf 1810629) (lf 900819986669961270) (lf 1810629) (lf 1810629)) (node (lf 7449731119) (lf 101164197019656) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3228021) (lf 118761349611602) (lf 2885902347)) (node (lf 25841409253391) (lf 11677319192) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248672278) (lf 118756651819020) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 9396125708) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 119859854393368) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9298167905236374257692) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 122610043404330) (lf 139103053766813) (lf 139103053766813)) (node (lf 140754468946140) (lf 990873289130475540) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10537361547) (lf 16643981379) (lf 10537361547) (lf 10537361547)) (node (lf 11953940559313576148996) (lf 123159127523406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 118760812568650) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 101166478721066) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 14764834908) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 1117024659922944112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695945) (lf 1117005965339295822) (lf 1695945) (lf 1695945)) (node (lf 1657395039200723048) (lf 972885280778911752) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887652990688889487364) (lf 3441021) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174669997) (lf 94563637493784) (lf 16174669997) (lf 16174669997)) (node (lf 136904298930391) (lf 1004411578487455764) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955258445950943288) (lf 8117306064141126238228) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46732801155093) (lf 107212853379100) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986675685277862) (lf 98967723868206) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1585337444088922204) (lf 118759604346936) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105567) (lf 828752499174735908) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 963877534318641198) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023044231) (lf 136354072559706) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129454243913) (lf 14496399455) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440927) (lf 107764085456946) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 945863681672626244) (lf 4765048839)) (node (lf 127005875364007) (lf 102264245534736) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618231379) (lf 9298276037806919712880) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 990910674404868104) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 734172510832263184) (lf 5301985295) (lf 5301985295)) (node (lf 102816619602099) (lf 98966515908636) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733439179) (lf 1004403882979688484) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302006923448) (lf 7231952420594004721684) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1237015) (lf 12214255651) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 12080283700) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 15570108479) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 8560181053094384680996) (lf 17249050865) (lf 17249050865))) (node (node (lf 990879889489035404) (lf 963877534855512118) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14564270279) (lf 8855337969871575646252) (lf 14564270279) (lf 14564270279)) (node (lf 1117020816129425608) (lf 7305541231908302716936) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195179) (lf 107764488110136) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 1044936276405190712) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 1080973874818842696) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 8265042163909842763828) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930605) (lf 738665112927502344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900799099506311300) (lf 3260781) (lf 990900777458040902) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 9150485859658302554128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158293) (lf 666609717040283660) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676543674628493180980) (lf 747674511205515276) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731940489) (lf 548888) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 8043681221830785957916) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555767837) (lf 122610043371558) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 8117459186528457113620) (lf 2072701) (lf 2072701))) (node (node (lf 10330428896601853558792) (lf 14631067738) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1597507) (lf 136351925076026) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 122608700719172) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 127554489745446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3424585) (lf 120959835799626) (lf 1089541)) (node (lf 319523) (lf 981902379597906006) (lf 319523) (lf 319523)) (node (lf 120959836651660) (lf 9150512912042392404040) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194319) (lf 972878683709046792) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 3375481) (lf 1044950570056351826) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 13422362648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441748119) (lf 122604942688268) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 972885281047347212) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 138551552344088) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 98967589650476) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353181) (lf 11945893938) (lf 16980353181) (lf 16980353181)) (node (lf 16980590812) (lf 91270471270436) (lf 16980590812) (lf 16980590812))) (node (node (lf 12550627467) (lf 16912449603) (lf 12550627467) (lf 12550627467)) (node (lf 13490495621) (lf 14362001492) (lf 13490495621) (lf 13490495621)) (node (lf 16040927463) (lf 111057922941002) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 14496907306) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 950380) (lf 11074117765)) (node (lf 1026919682631049378) (lf 702640708586242064) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 16175079631) (lf 1008923970718318676) (lf 16175079631) (lf 16175079631)) (node (lf 1974511) (lf 882780301540491272) (lf 1974511) (lf 1974511))) (node (node (lf 10537279629) (lf 3359103) (lf 10537279629) (lf 10537279629)) (node (lf 1974445) (lf 98961684070424) (lf 1974445) (lf 1974445)) (node (lf 123159866687688) (lf 118757188689940) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872528070710125199416) (lf 7231871355800711905300) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 83418980840616371656237074) (lf 1116999920441557020) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1515577) (lf 113261375242286) (lf 1515577) (lf 1515577)) (node (lf 1585337444088922144) (lf 13154115652) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 115459727441956) (lf 2023663) (lf 2023663))) (node (node (lf 10478164982626875768844) (lf 1116999921649516590) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8486466154191170060422) (lf 138553498501216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040712) (lf 1044956066809110620) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178789) (lf 120958225186866) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 118760410087492) (lf 13355786375)) (node (lf 1035927981061849222) (lf 117657408552976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618214931) (lf 1004384089891045384) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 8560280116893024223240) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 878296495001272336) (lf 13892706443) (lf 13892706443)) (node (lf 133603213615283) (lf 113260167282716) (lf 133603213615283) (lf 133603213615283)) (node (lf 120410684874907) (lf 891802892548751396) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 107762072190996) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 12482723875) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 131953475846196) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 1826924) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 945846089486581796) (lf 17249018081) (lf 17249018081))) (node (node (lf 221207) (lf 1116999922186387510) (lf 221207) (lf 221207)) (node (lf 119310502125705) (lf 963864884029325356) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 6051198663690790535176) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 12348915768) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 115461874925636) (lf 1335429)) (node (lf 2214830097) (lf 963883583041880142) (lf 2214830097) (lf 2214830097)) (node (lf 15772377291) (lf 1008905279020630068) (lf 15772377291) (lf 15772377291)) (node (lf 13429788191944845590572) (lf 7231889363602151653384) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 109960827576452) (lf 3375473) (lf 1044953874362597450) (lf 109960827576452)) (node (lf 59926403964941) (lf 1116971880478834704) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 747674510333100044) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147495) (lf 101164465455116) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 98960543219736) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 981870486714220572) (lf 101716973740181) (lf 101716973740181)) (node (lf 12839366271999406669852) (lf 91266713640998) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889558125) (lf 8560235087493820203028) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946378259) (lf 15033172035) (lf 1946378259) (lf 1946378259)) (node (lf 680003) (lf 117661166649416) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 122610043633734) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 882796794214907942) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 14497235026) (lf 4630585349)) (node (lf 1368227) (lf 1135024766928781398) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339945998) (lf 1135017065582329928) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 111059801817096) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3473785) (lf 127557845221480) (lf 13624500363)) (node (lf 11745419407) (lf 14630469656) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 1004396185324437524) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 8117513225325939146764) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 13087506460) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 113261241024556) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 122610043469874) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 747687705345048612) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 927848737165393964) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848834) (lf 16643981396) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 990907373118521426) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 11409457194) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3359067) (lf 8117459212916736180292) (lf 1105927)) (node (lf 1368103) (lf 85771570872336) (lf 1368103) (lf 1368103)) (node (lf 1646737) (lf 1135030259721961556) (lf 1646737) (lf 1646737)) (node (lf 1990771) (lf 8117459179931387346952) (lf 1990771) (lf 1990771))) (node (node (lf 6346382602072256233604) (lf 3473791) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32439284441139) (lf 1135006070465789976) (lf 32439284441139) (lf 32439284441139)) (node (lf 136354476007624) (lf 81371108990996) (lf 136354476007624) (lf 136354476007624)) (node (lf 141303956185305) (lf 7231889370199221420052) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 99516339626131) (lf 11543273516) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279119897) (lf 123156980039726) (lf 66524279119897) (lf 66524279119897)) (node (lf 843877) (lf 13556768842) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 11006738468) (lf 2105473) (lf 2105473))) (node (node (lf 88521223348365) (lf 981891933230809140) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 7379481350381815316524) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 127550597431391) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326245) (lf 882803391284674610) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 1044942872938086468) (lf 13355901063)) (node (lf 58827831894059) (lf 136349106503696) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361377491) (lf 9127321608) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306159669) (lf 1044909888126124040) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1187857) (lf 900827137522073616) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 123155772080156) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8191345281055680184474) (lf 118758262431780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255266875) (lf 14496727060) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429642899) (lf 13422362659) (lf 14429642899) (lf 14429642899)) (node (lf 102816283967642) (lf 12214501430) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892515) (lf 891820484734795844) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 118758262603812) (lf 3162371) (lf 3162371))) (node (node (lf 516119) (lf 107214866645050) (lf 516119) (lf 516119)) (node (lf 128107668906181) (lf 8265123224305089069100) (lf 128107668906181) (lf 128107668906181)) (node (lf 7181262891) (lf 7305577260705321746440) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 972885284000137272) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 8560181064089500958776) (lf 286725)) (node (lf 1319055) (lf 1116999922454822970) (lf 1319055) (lf 1319055)) (node (lf 8560262138234951729288) (lf 8855247898978539700270) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 6272631650169745866760) (lf 15772246187) (lf 15772246187))) (node (node (lf 13745036271621) (lf 3260771) (lf 8117513257211776352326) (lf 13745036271621)) (node (lf 129205167038635) (lf 6862999522521609830416) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089990970752647314) (lf 909801897895477256) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528305913909) (lf 8117234002149041668108) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1224988445433233416) (lf 1008913528579162128) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864371) (lf 774704903452196892) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555817045) (lf 90167202013220) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980598971) (lf 7748515297854340235284) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 13826023502) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 136351656640566) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 1004418178778546244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 93469628776486) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3342661) (lf 13154287684) (lf 1597575)) (node (lf 10805813393) (lf 1135020368882270286) (lf 10805813393) (lf 10805813393)) (node (lf 1663117) (lf 8855446060660679245876) (lf 1663117) (lf 1663117)) (node (lf 7584211023) (lf 972875385174114312) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3506545) (lf 111058459918410) (lf 5033271307)) (node (lf 11611185293) (lf 10469212184) (lf 11611185293) (lf 11611185293)) (node (lf 1761367) (lf 882782499154460684) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 14496661516) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422740499) (lf 13086916632) (lf 3422740499) (lf 3422740499)) (node (lf 101167217918100) (lf 8265123215508996046876) (lf 101167217918100) (lf 101167217918100)) (node (lf 123709890977949) (lf 882798991828877354) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227619420) (lf 118757188796436) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107127827) (lf 16107724912) (lf 6107127827) (lf 6107127827)) (node (lf 1613893) (lf 138551887888456) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 122608834936902) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 990883184735125542) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 1769580) (lf 4630683653)) (node (lf 10773348927599370608674) (lf 1080987068958376032) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13893165199) (lf 9150666034429723279432) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132323242088) (lf 9127690248) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559941) (lf 3375485) (lf 120954064568412) (lf 15944059559941)) (node (lf 131403384938639) (lf 810742494416699416) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 14966489108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122665) (lf 7231862348601457147924) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 15944596496389) (lf 900805692213190684) (lf 15944596496389) (lf 15944596496389)) (node (lf 100617327796375) (lf 131952938975276) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 1004411580903374904) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 8560090981101837107236) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521685) (lf 878301994572759086) (lf 51129505521685) (lf 51129505521685)) (node (lf 118211393167559) (lf 138552827412566) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 120960775348316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 8560181056392919564330) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 972892981386952772) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 95667175669776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101141137) (lf 9298276025712291807322) (lf 15101141137) (lf 15101141137)) (node (lf 7986896947) (lf 8117513223126915891208) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301739535) (lf 119859854393379) (lf 5301739535) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 1135043453861691416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357961242) (lf 765702102982148132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315186360) (lf 8560090972305744085012) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 98966046916740) (lf 12080930868) (lf 98966046916740) (lf 98966046916740)) (node (lf 136351858475188) (lf 102266661453876) (lf 136351858475188) (lf 136351858475188)) (node (lf 843811) (lf 1827032) (lf 843811) (lf 843811)) (node (lf 8658034785) (lf 882795694166409252) (lf 8658034785) (lf 8658034785))) (node (node (lf 990879889489084564) (lf 900827140072210486) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13490512069) (lf 7600959372857044434988) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063176) (lf 6789032397843495747592) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309863) (lf 1044953872751984690) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 118759604715576) (lf 155659)) (node (lf 1826971) (lf 963880284506996808) (lf 1826971) (lf 1826971)) (node (lf 58829174300683) (lf 837768492375031860) (lf 58829174300683) (lf 58829174300683)) (node (lf 68726792478765) (lf 7305649318299359805448) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9740205143286557491204) (lf 3211625) (lf 118760544239686) (lf 9740205143286557491204)) (node (lf 8633913991695816810658) (lf 7600896307069098344464) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132995624981) (lf 1044909887320743944) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389300) (lf 7305649320498383061004) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731956877) (lf 107212852920344) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 8855247889082935050268) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398294557) (lf 1004410480183771174) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 882786898073387028) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 1597524) (lf 31337759285257) (lf 31337759285257)) (node (lf 2105529) (lf 119859250413626) (lf 2105529) (lf 2105529)) (node (lf 7047258181) (lf 1004423676336767044) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 107763280150566) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3293511) (lf 127556637229126) (lf 1335443)) (node (lf 1843361) (lf 131954482479188) (lf 1843361) (lf 1843361)) (node (lf 1613965) (lf 900822185693216826) (lf 1613965) (lf 1613965)) (node (lf 110620845065368920025317422) (lf 7231952413996934955016) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5033517067) (lf 3277173) (lf 8560280157574954451026) (lf 5033517067)) (node (lf 61026049810471) (lf 12080021528) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248573974) (lf 122610043158540) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 9396191244) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 123158389325848) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 9298239962830412316700) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980386013) (lf 1004423674591936554) (lf 16980386013) (lf 16980386013)) (node (lf 17181942010) (lf 990873289667346452) (lf 17181942010) (lf 17181942010))) (node (node (lf 12550643867) (lf 16644595832) (lf 12550643867) (lf 12550643867)) (node (lf 97926681115941660810297348) (lf 131955220676686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 122610043666506) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 828755797709619242) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074084997) (lf 3277139) (lf 14764900444) (lf 11074084997)) (node (lf 99517413499013) (lf 1117024662070427760) (lf 99517413499013) (lf 99517413499013)) (node (lf 1843407) (lf 1135020364117213262) (lf 1843407) (lf 1843407)) (node (lf 1657395039200706664) (lf 8117450172732132589576) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887652997285959254020) (lf 3473789) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433745) (lf 1008900880973791256) (lf 1433745) (lf 1433745)) (node (lf 136903762043081) (lf 909808494965243924) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872528070710259515448) (lf 8560027921910960783380) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685277846) (lf 100067235512366) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1585320401457348640) (lf 118759604609080) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056439) (lf 107763145932836) (lf 2056439) (lf 2056439))) (node (node (lf 10478164982626875818004) (lf 981891932828155950) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8486466157489772093634) (lf 138553095848026) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500755017) (lf 14967046252) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473695) (lf 108863597101106) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3342685) (lf 990910678431400004) (lf 9597689991)) (node (lf 819750800901554310) (lf 109960827043856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 63227757764691) (lf 14967046207) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880243) (lf 1044953869933412360) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 878287698908119056) (lf 9731956875) (lf 9731956875)) (node (lf 100617462112403) (lf 100066027552796) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003542139091) (lf 14966620196) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058409375531192) (lf 7748461254658811691028) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1677910035) (lf 12215148598) (lf 1677910035) (lf 1677910035)) (node (lf 11585104751532957909018) (lf 117659824472116) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 15571083368) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 891802893421166628) (lf 17249050849) (lf 17249050849))) (node (node (lf 270363) (lf 981891933365026870) (lf 270363) (lf 270363)) (node (lf 15638012103) (lf 9150485875051465343020) (lf 15638012103) (lf 15638012103)) (node (lf 1117024664621465800) (lf 972854494452875272) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3244331) (lf 14497022008) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 101162855268408) (lf 1106053)) (node (lf 999887088542466190) (lf 1117002671837872200) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12175328519691862294538) (lf 8855337974269622157364) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 738665113464373256) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 900799099506311300) (lf 3342701) (lf 1044943972449714246) (lf 900799099506311300)) (node (lf 1417261) (lf 9298059812248247402512) (lf 1417261) (lf 1417261)) (node (lf 64327672045637) (lf 1004384090159480844) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676557187076642734132) (lf 93467883945996) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10805715085) (lf 1597464) (lf 10805715085) (lf 10805715085)) (node (lf 11363716796102272647188) (lf 8265042150715703230492) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 68725987057693) (lf 990883183862710310) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084845) (lf 972888580119150612) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330428900450345598984) (lf 14631329882) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 565315) (lf 138550948364346) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 122608700784708) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 11140956198) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3162443) (lf 127556905664586) (lf 872488965)) (node (lf 352291) (lf 1008923977362178134) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 963880277192114248) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 8560117987306438590472) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 3408249) (lf 115456506429522) (lf 11476787339)) (node (lf 11745452199) (lf 13825064984) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415303) (lf 738671709124853780) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 8560172032700990390284) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 10469269532) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 100067101294636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520860) (lf 11946156082) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17181941980) (lf 7305658340891777351716) (lf 17181941980) (lf 17181941980))) (node (node (lf 14698111115) (lf 16913031292) (lf 14698111115) (lf 14698111115)) (node (lf 1026930679425286276) (lf 14630469716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 122609103372362) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 120957688315946) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 7453376426261984362564) (lf 11074183301)) (node (lf 1026915284114751620) (lf 9663873040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101190289) (lf 1008926169741606996) (lf 15101190289) (lf 15101190289)) (node (lf 17248952553) (lf 7453376393276635529224) (lf 17248952553) (lf 17248952553))) (node (node (lf 11611021453) (lf 3383707) (lf 11611021453) (lf 11611021453)) (node (lf 1974417) (lf 981883680853491736) (lf 1974417) (lf 1974417)) (node (lf 136354476007638) (lf 122610043224084) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775456473) (lf 7748380189865518874644) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83418980840614172431630340) (lf 1135014318951071772) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 11677630510) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305049) (lf 14966882372) (lf 15101305049) (lf 15101305049)) (node (lf 2023647) (lf 14496858148) (lf 2023647) (lf 2023647))) (node (node (lf 86322065875085) (lf 878301994975412276) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 136355548954736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757368004680) (lf 120953527591004) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195173) (lf 127555295051826) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 8560280149878373056580) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 119856431841296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 738665112055087112) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1126035163082014898) (lf 990866692060708872) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 11745222791) (lf 878297594512916496) (lf 11745222791) (lf 11745222791)) (node (lf 6863008549520194945170) (lf 10469670940) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003407855771) (lf 909817291058266148) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 108861583835156) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175955) (lf 12483584058) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109995) (lf 136351522422836) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 950335) (lf 1925351) (lf 1925351)) (node (lf 2105593) (lf 990910676283916324) (lf 2105593) (lf 2105593))) (node (node (lf 221199) (lf 1135014320695902262) (lf 221199) (lf 221199)) (node (lf 14564270277) (lf 1008900880974118956) (lf 14564270277) (lf 14564270277)) (node (lf 8255283307) (lf 6567707497755597504520) (lf 8255283307) (lf 8255283307)) (node (lf 3457327) (lf 12348981304) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 14497120324) (lf 1597573)) (node (lf 6509830173) (lf 981897981551394894) (lf 6509830173) (lf 6509830173)) (node (lf 14698504331) (lf 1080962874132299828) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314358828) (lf 7305676339897124077576) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1138699) (lf 3408241) (lf 118760812740682) (lf 1138699)) (node (lf 59926403915789) (lf 1134986279256752144) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879364) (lf 1004393985764278284) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121147479) (lf 972878683977482252) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 107214597963800) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1008892084881096732) (lf 99517816152213) (lf 99517816152213)) (node (lf 12839492372788973043740) (lf 122606687453222) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492573) (lf 945837292856688660) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1946378251) (lf 15033983072) (lf 1946378251) (lf 1946378251)) (node (lf 1614019) (lf 119860189937736) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 990900776048754758) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 945847188998209574) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 127557442535506) (lf 1409392645)) (node (lf 1400995) (lf 1008926176385433690) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339913230) (lf 8265123239698251857992) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855513644349823500462) (lf 115457848393736) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 127557845287016) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 15033171992) (lf 16040452263) (lf 16040452263)) (node (lf 135804116164759) (lf 1004400583371014164) (lf 135804116164759) (lf 135804116164759)) (node (lf 9150697582724241866934) (lf 945832895347048460) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 878297595318222876) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 11543412780) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 122607492759602) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 93469494558756) (lf 1007735) (lf 1007735))) (node (node (lf 15944730714125) (lf 107213927120940) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 16912449620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 1004423677276291154) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 7305793452179133595690) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 8560181070686570725444) (lf 1006706695)) (node (lf 56628540203047) (lf 6641530507245635469328) (lf 56628540203047) (lf 56628540203047)) (node (lf 1974497) (lf 1117024657037197396) (lf 1974497) (lf 1974497)) (node (lf 7986913395) (lf 891787500258377736) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 63225610018867) (lf 109956800512024) (lf 63225610018867) (lf 63225610018867)) (node (lf 1794139) (lf 122605479493652) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 97866467393556) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 99516339626117) (lf 13087637548) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 131953073193006) (lf 12416639157) (lf 12416639157)) (node (lf 876645) (lf 14966931530) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 11006804004) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 1008913530995081268) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259986953) (lf 7600842279266732589100) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 127551134302271) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162407) (lf 972886383109128242) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 1044942873474957380) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 138548129792016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410953375891) (lf 9127583752) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329415253) (lf 74774576201736) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9346855575561) (lf 927848735286345744) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 131951865233436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 122610043355172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 120956211920916) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 13423108168) (lf 12282159239) (lf 12282159239)) (node (lf 137451504287914) (lf 117659958689846) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990891) (lf 1004411581708681284) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 990882085760368676) (lf 3187075) (lf 3187075))) (node (node (lf 778263) (lf 963877535123947578) (lf 778263) (lf 778263)) (node (lf 128106595131529) (lf 9298140892434703007788) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 7748299118475156291592) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 8560172056890246201400) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 909828287583830072) (lf 548869)) (node (lf 1826977) (lf 1135014320964337722) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 9297996778346138517550) (lf 1663051) (lf 1663051)) (node (lf 1126030764498567338) (lf 6567779555349635563528) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 40133852274697) (lf 3309923) (lf 8560235114981610897478) (lf 40133852274697)) (node (lf 102816082649227) (lf 810727103401459728) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 118756383383560) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329300565) (lf 6125057699778824273932) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1224996691971784716) (lf 1080971122617221136) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 29140480991253) (lf 8043555121041219354652) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057755) (lf 122606553235492) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 972885281584218132) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301653) (lf 688163) (lf 31337759301653) (lf 31337759301653)) (node (lf 516151) (lf 138550679928886) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 118760409915460) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 97867675353126) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3162439) (lf 111063962566726) (lf 1204363)) (node (lf 1319069) (lf 117660831105108) (lf 1319069) (lf 1319069)) (node (lf 13624713357) (lf 9298167918430513791028) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 8560090965708674318344) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885804043) (lf 3539313) (lf 990910679370924114) (lf 2885804043)) (node (lf 95119165653132) (lf 774704900767711256) (lf 95119165653132) (lf 95119165653132)) (node (lf 65426781003799) (lf 891789698409218060) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986798647) (lf 120955675049996) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 117658683621400) (lf 3422773267) (lf 3422773267)) (node (lf 99517749035156) (lf 9298140883638609985564) (lf 99517749035156) (lf 99517749035156)) (node (lf 16980353243) (lf 1004410480452206634) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025499227553884) (lf 118757188861972) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6107389979) (lf 16643981347) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910847266882) (lf 13825114190) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449944167) (lf 122608835002438) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 990883185271996454) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 1769588) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 1117015865977405536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040714383) (lf 9298276015816687157320) (lf 16040714383) (lf 16040714383)) (node (lf 1657386792662171752) (lf 9127755784) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 24740957921293) (lf 3391869) (lf 127551134335080) (lf 24740957921293)) (node (lf 1071952929991475342) (lf 900814488306286616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798001593970114710) (lf 882786897200971796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 7748371182666264117268) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29139004497941) (lf 900827138327379996) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 136350985551916) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 1004413779926663224) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 101166076067876) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 927848737299611694) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023060679) (lf 123159932829786) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 122610312216668) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 101167015591986) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3178845) (lf 8117513256112264724548) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 98965710602256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1080987069697294480) (lf 9298240000213807661152) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8255332403) (lf 8560235080896750436360) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723147) (lf 136352529055779) (lf 5301723147) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 94568469331996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357895706) (lf 1004396186398179364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315055288) (lf 801722105317441556) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 810733704834072708) (lf 12080144436) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 109963242962996) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 14764728412) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 882795694703280164) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489084556) (lf 927848737836482614) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 119310502125765) (lf 900814489111822380) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621465828) (lf 76974940848136) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326247) (lf 118759202127922) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 118759604781112) (lf 286731)) (node (lf 1237135) (lf 981894683016511560) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 900818887158333492) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930661) (lf 972867688592605192) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 110510650499207) (lf 3178861) (lf 118760544305222) (lf 110510650499207)) (node (lf 8633859947400709554314) (lf 9297996761853464100880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135158341) (lf 74774039224328) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582258228) (lf 91268860657676) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1187983) (lf 286744) (lf 1187983) (lf 1187983)) (node (lf 64325255864357) (lf 9297969746852769595420) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605853) (lf 909818390569893926) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 882786898610257940) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330320810210796666888) (lf 14362632278) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 2105505) (lf 123157785346106) (lf 2105505) (lf 2105505)) (node (lf 7047258149) (lf 1044942872669577284) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 111061815083046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3342663) (lf 13288505414) (lf 1597587)) (node (lf 1335331) (lf 136352529055828) (lf 1335331) (lf 1335331)) (node (lf 1810573) (lf 9150485882748046737466) (lf 1810573) (lf 1810573)) (node (lf 16175194347) (lf 7305739390291907379208) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722763) (lf 3309941) (lf 990907373990936658) (lf 9597722763)) (node (lf 61026049777679) (lf 12214255640) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748167) (lf 990868890211549196) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 7305793435686459179020) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 131954482479128) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 9298275991627431346204) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 122606955888682) (lf 15101304989) (lf 15101304989)) (node (lf 140754468946140) (lf 1044916484659019796) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698127515) (lf 16912449571) (lf 14698127515) (lf 14698127515)) (node (lf 11953940565910645915652) (lf 136353267253326) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798631) (lf 990902975072010314) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 107763548586026) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 15570141288) (lf 13221568645)) (node (lf 125906229502117) (lf 1135039060579942512) (lf 125906229502117) (lf 125906229502117)) (node (lf 1974479) (lf 8265105228598277226574) (lf 1974479) (lf 1974479)) (node (lf 16175194345) (lf 8560172030501967134728) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537246859) (lf 3506557) (lf 10537246859) (lf 10537246859)) (node (lf 1974447) (lf 1080958476085461016) (lf 1974447) (lf 1974447)) (node (lf 136904298930377) (lf 1004413777510744084) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164280) (lf 738671710534139924) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 83417800140907063963435012) (lf 981891931620196380) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986675685179542) (lf 102266258800686) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12987084341976450695200) (lf 122610043519032) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 108862657576996) (lf 2056431) (lf 2056431))) (node (node (lf 10478164982626875817996) (lf 1008913530592428078) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7896134315035445444742) (lf 131956428636256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 14496464959) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 111062620389426) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 1044953873959944260) (lf 10134560903)) (node (lf 1035927981531652258) (lf 113259361976336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63228026200147) (lf 630578720997998600) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315731) (lf 118756383490056) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 10939924496) (lf 9731956871) (lf 9731956871)) (node (lf 133602945179827) (lf 102265050841116) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139035) (lf 1004410480049553444) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 972878684514353172) (lf 2056315) (lf 2056315))) (node (node (lf 1677910023) (lf 12214362166) (lf 1677910023) (lf 1677910023)) (node (lf 11585104751532957843482) (lf 119858847760436) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 884799) (lf 1990885) (lf 1990885)) (node (lf 2105597) (lf 891802893958037540) (lf 2105597) (lf 2105597))) (node (node (lf 270359) (lf 1008913531129298998) (lf 270359) (lf 270359)) (node (lf 13490512009) (lf 9298059827641410191404) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664621449416) (lf 8559919828922833928200) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3309867) (lf 120958627840056) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 108864805060676) (lf 1138821)) (node (lf 1318945) (lf 1135017070347386952) (lf 1318945) (lf 1318945)) (node (lf 14698537163) (lf 9298059832039456702516) (lf 14698537163) (lf 14698537163)) (node (lf 13429734148749317144620) (lf 91268592222216) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 109960357789828) (lf 3211631) (lf 1044943972986585158) (lf 109960357789828)) (node (lf 24741897609229) (lf 963849490866536464) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 738667311078342668) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 97865930522636) (lf 2023543) (lf 2023543))) (node (node (lf 1187981) (lf 107213926793240) (lf 1187981) (lf 1187981)) (node (lf 11363716797751741415444) (lf 9150485866255372320796) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 68725718556701) (lf 1004423674323501094) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084829) (lf 972892978165727252) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10330428900450345582600) (lf 15033172003) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 581699) (lf 113263120072776) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 909835982755938374) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 11141021734) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 13556875338) (lf 1409359877)) (node (lf 417827) (lf 1080981571400237142) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 981894675970031688) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 107761266884616) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 3424633) (lf 1044956074325377116) (lf 11476885643)) (node (lf 11745452175) (lf 688152) (lf 11745452175) (lf 11745452175)) (node (lf 119311441649815) (lf 1004392886789505044) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 8560181039900245147660) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 10940022812) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 102266124582956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 14966734898) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 7453232293481722200100) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 900814494413422636) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 15033172052) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 122609103437898) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 127554758180906) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 7748524331441874059332) (lf 13221666949)) (node (lf 1026919682161262724) (lf 810727101253746704) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1843401) (lf 1135026961187029076) (lf 1843401) (lf 1843401)) (node (lf 1974505) (lf 7748524298456525225992) (lf 1974505) (lf 1974505))) (node (node (lf 10537246853) (lf 3408255) (lf 10537246853) (lf 10537246853)) (node (lf 131953073684624) (lf 1008905279020367896) (lf 131953073684624) (lf 131953073684624)) (node (lf 136354006221000) (lf 990873288258060308) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775456441) (lf 747678909788897300) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 83418980840616371454885892) (lf 11543085091) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136309) (lf 117659421818926) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272225) (lf 13288333382) (lf 15101272225) (lf 15101272225)) (node (lf 1958111) (lf 120957285662756) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230805) (lf 107214463991860) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646665) (lf 138554572243056) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044872) (lf 120954064437311) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227941) (lf 11946262578) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 990899677409542212) (lf 13355835527)) (node (lf 1400875) (lf 123154966773776) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 1004392885984198664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867123) (lf 990866692597579784) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892968591) (lf 878301992559493136) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 117658213859356) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003407790235) (lf 945846088077295652) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255332443) (lf 111060607123476) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838921751) (lf 12482797626) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 138550545711156) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 950367) (lf 1990887) (lf 1990887)) (node (lf 2105585) (lf 1044953871812460580) (lf 2105585) (lf 2105585))) (node (node (lf 516123) (lf 900827140340645946) (lf 516123) (lf 516123)) (node (lf 15638012101) (lf 1116987273641623596) (lf 15638012101) (lf 15638012101)) (node (lf 7315742795) (lf 81372987424776) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 7305793459875714990136) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 120959433146436) (lf 1138823)) (node (lf 2214797329) (lf 1008919579315667022) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 1135006070466052148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 8560054936911655288840) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 3441009) (lf 990902975944425546) (lf 1006739467)) (node (lf 11611234469) (lf 8855446040869469945872) (lf 11611234469) (lf 11611234469)) (node (lf 12544200348022960848916) (lf 1004403881369075724) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121147447) (lf 828739305035202572) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 107214866432024) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 1080949679992766492) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492374438441811996) (lf 122606687518758) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727329366109) (lf 945837293393559572) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 16107044899) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 123158724870216) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1004423676470984774) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 990910676418134054) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 14093811794) (lf 2483134469)) (node (lf 1466531) (lf 1080983770423492698) (lf 1466531) (lf 1466531)) (node (lf 13893198023) (lf 9150566955237920948296) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 14496628744) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3539321) (lf 14496465004) (lf 1155085)) (node (lf 16040452239) (lf 16107044888) (lf 16040452239) (lf 16040452239)) (node (lf 9076798002144061571270) (lf 1004403881905946644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 118756651991052) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496403) (lf 878300893853155356) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669491) (lf 117659287601196) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 122607492825138) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 97867541135396) (lf 1007727) (lf 1007727))) (node (node (lf 51129237069845) (lf 1008900885470511148) (lf 51129237069845) (lf 51129237069845)) (node (lf 98531217785703672605851654) (lf 123159664394326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 115455969452114) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 7748515309948968140842) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 891820485607211076) (lf 1543577607)) (node (lf 56628540137479) (lf 702640712344371216) (lf 56628540137479) (lf 56628540137479)) (node (lf 1843345) (lf 1135043453861691476) (lf 1843345) (lf 1843345)) (node (lf 8255348851) (lf 891787500795248648) (lf 8255348851) (lf 8255348851))) (node (node (lf 1140973579) (lf 3539327) (lf 1140973579) (lf 1140973579)) (node (lf 63225878470707) (lf 1117002666804314136) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278219) (lf 122605479559188) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956054201) (lf 7231925398996240449556) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 810733704834072708) (lf 11678277678) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 136351119769646) (lf 136901614297269) (lf 136901614297269)) (node (lf 942181) (lf 14093639762) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 7305793448880598712356) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506840682637) (lf 1080962877555081268) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259970569) (lf 7379508371979579588652) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 5460866824533992112136) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 8560181060790966075442) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 107759925035076) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 7379472327789397770256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089990970954113218) (lf 14966390792) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 81373255860236) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 18143082815497) (lf 107212048072720) (lf 18143082815497) (lf 18143082815497)) (node (lf 1482805) (lf 136349911810076) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 990882084351082532) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 127553281785876) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 13422362691) (lf 14429642887) (lf 14429642887)) (node (lf 137451504287898) (lf 119858981978166) (lf 137451504287898) (lf 137451504287898)) (node (lf 1925315) (lf 909834883244310596) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 1044925280752042020) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614215221262) (lf 981891933633462330) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638143177) (lf 9298167914032467279916) (lf 15638143177) (lf 15638143177)) (node (lf 16040943787) (lf 972858892499451912) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 882806689819557944) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p32929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c276aced50926123c7834ed59e2e126c83244838746120a769ced31daa126c7cc4ed38926123c769520b847201348e8856b04a948260cf81cca40f126c2499068a40b1d9429e920108d6216c42e88d5119221c442a854f03de12aa901c21d10fa07343e2c8190f8948060d386fd08d613928ffc70506f947f6144837c8aa714e42a943b5809e0ed28fdc5b90bd518c611c82b5053e09c400f828a8c5f18c43178584a3f321d445bc8b9116d47de29c821d0a26153a068c0d103d147d62dc85e6a3e737dc6f391f1838e39028f7c2b50519466e2d0919aa1633cb483c8491216147b63a3874d0e5547ae1ca804502aa46741d644838ce6120a8f4c76b0e590f1e2a286b7078e131276bced71f3a12447cd51e799be370c2488d94a3cb3c0c81f84912049120e09d8482a3c70144150809aa3c3013403880908fe3205c3f851df826212128eec01d004a02428edc04b02c247660108090a3af15142a084d4a3ab0bf40188287036706cc1c051d38e921cc28e8c07104e5473e2a1854508fd47362e085bd0eb10b9611b82e4a3970e8c0988482a3931c141bf51c78ede0e428e2c3a30905470e1cf83f10b6e0f428e0c23b0b7209ba332c0e3056516be2d78665066246fe2b482650f1e22228dec2250a6646e28ddc705070146e60d681e6a36f181405d8290a36b1d743408724a36716342ea47a58f4a2af21d4c395075146c611a80a304fd422e845906f07ba41623f4c29b0fd1435686a8404a1170f7c1ed908aa35f3a740c68e82a35b0f7c2c683ac8883110420f51ab80aa057a8d4c75f0e49469e02091a58b260eba3f4c5930bf20e5411a80a3008209fc3f483ae904721bc41151a38b42016412b47ad90de1eb28d0c6550ca21d62128c05304a1467e1ca81c7225645848cec8250f5f205c3d7519b80b2095273bce651cee123c7265199a33212642468e68a33339942498e76a32f15d42bb8710a1bb15b42b787108fe7170c86e47ed8ef208b41c847a585922aac1688a5505a62afc14a8913121e14e43b3822302ea15443d281ad036e2a942848aba8f4b14e41688a5504460b4c55f8767121e244c14a82c9155605d42a887a50a060e0415087e115861454552822703cd1f863b787308f4b1c143878ac30a0e2aea0bac2230ece14e4313838901c60d9c438887711aa228c3e387f311a61e9445091950566041c08486490c9609dc2d68061014600d42fc858904fe1fbc3f6886f11621e2444187e1002615a413281750d4607fc3a181990dde0e028cac6270712038c15851938c4e184c32451918a721d9c2a8518f911a1f4a8c6c39f0a8e15141ea518b8dae1b743ac5189815a09f23fcc8c10ff1461e11c831f00aa095a8c2d1850b32165483f51859eca16447b351838276121a19ac387066946063c9881ca2ff00ec1d5517d91aa1fca8bdc5390aa2072c8bcc87322ef23243df51758c9644368868840a2e71c0437f858484e308ec13850dd84764372295c7030a561cc28b8c6270c9521e643d8878a2df167c8b6c2a522d7014c12a516980a2444c01851678dfa069c1b651658e1a18bc3ac51638a861c3c3ac41eb8ce604ec17c41e983d208040f551518ad2454430d51618616126c0908156a2bf163c124515d8b6201ac1e0515b81161f543c9c8c30f251bb638287588dd31bb43a386e8a2b322443eb515790a623543d851558e3e186a8a9c77d1035454644788c110fd453e38f84990d254536118803f053a092a8a5c5f70c2d45260dd8156a28f17e414d8616a28b0464048514381b607540ed8214a2830eac30d913f903e22464588890a26b18fc16b47e9a26a1fa23c5c8230f161f64123513d809244b23c3c787115a1a4a89dc6bb03020d3289cc119012944de3e98246906b20d489ac8c1103544ce00f8017012944c641a88c10fa544be00f8017225b044c049512b8b2e011424d83aea25319c438782faa24f124c0918156a24b1664189824aa2471aec0c084c2a24308740ff854f0f8e2354438511f83fe217446487c8a23b1b4430ec7b910f622f20b4c59f04a5058e0b4801902c5026e05980da8133026c00a80988c331b5436d87588abb18742ae8618a237444c0af51198bee186a88bc39d07f60ed288ac15f004e444c08a80daa22704b40958214800316b400091098baa1f7688487dc8e6b151c31d84488e671ccc3a287348fcf112c55a478f8f1e1f9a888c7e5105b21bc416510f8e86192c469910d91aa226a413c8c110691df63be8826800b04bc0b24001800a00042d68262a217209c884c8c11115223646087e8909b1e1c42647818f022232883c13102c1441601381608ffb1e1c3fe48298f0220a2881c239063e0942880c59f04a943fe1ce83b4a1fb0fb42f450fb8c3643e641a88c1111d43de3af864a8fbf230c3ef50f58cae17a2879c23904a120f63c5883ca1e31f7c46187eaa1df1d8c366425584720952876c8c10fb9096611c8258a1d716b42ea50e98262059a873c10b21cb21dc871c8a30f4943860bd817f006105e60be81790061437e0718108a1bb01f413950db901a235446250d9816a0adc14950d7863604bc17c50d587a6112c1ea50d3840608240f350cd840a082c0f34e5987b20f7c72c42478462091a865d0cb219a3d741808fd8a1a31d14867c1ad06fd4336182830f1e7d432e7a38fc706123fd2864c05102cd) (ReplayFast.packedGroup 6 0x4a5e8be879ea52b05e41a7529381d610f2948c51525194a3e3878500a51b0874063922d24ce21dc0fa90e3020d4a2e354817709591a9e37a819f070a14543b0821d0a7221c4439880d22ee22b41b7836d039a073c3938725224a028c2fc86630242185c447888d0ff21f4413e82e50d4e18a444152638c4a498a944c01905f14a1e2b782f8a50b06dc27f5283a2ee1f22468c7270f8b1f144685281834e1bf41b7527f839e4914083527d8b7209c293dc1af09fd49e6312843aa4ef170c1e952758de6139a8acd1590c35499e10e9266a4d349a421d5273883202f2936c75f24da48b292bc6f511aa189c13c889b22fa203492b82b0a4e3105c937c1b70e1e13fa39dc149039919363a984c48c8f193439d8646a4db21cc43b88ad11421c9c39f8648a4d7013412b5269880e10ca933d22d22f2073a932c8790fed498e072843aa4c3438c084525f8ece189492c864aa4bb18941dc843ca4b701349195259a49e154a1f0c3b907c1495e0fa836ea4ab0684379925388d61392928d22f249f21e44525171a2e249368cf8108a49721043cf524982320262923c62b0565491687187c0a487213441052418de6139291fd22f0e4e48f64568872a47748b491cd0e5021148de41187cca46b0154919c59f04ad48764418870a40b1e34438520180da01bc10a51ef8f121f328eac1f90211439e873922ca35b07fc44351a5820e19248cfc7a9114d464e02480db2313007c048517f8b2e48728bdc0e50211458602690f2a2bf1d848aac515245d453e40a887ca28704ec33982faa28300540108166a24b1c942c88726a24308fc8ea511580a2445246fc051228511061d0844091bb14e489048db872a450246cc69d240916be11985ae91af08748bd454f8eca153a46ac75f2325234e2c8914e919316448aa48c78a764802461c03b2359230611d91ee8ccb0e2433248b9872a4692458c39522fd228e022919e90f717ec8c4486f80864492431c23122bd20660229160848708c412142b187120ac213fc23504fd09f611a827c87770e5c1dd43c1872e0f0219bc387066d0996119826484c708cc131426184660982133c23304cd0ace1c482b288270e642094339870e0ce2124c231049109161188244849708c412542e9846e0ba2173c23705cd0b8e11b82e287570e541d543a7872a0e9a1d7c395075d11de1cd8476877b0e5c1de43bf872e0efa1e1c397078511d61cd847489cf14ec273443b8a7e10ea3e3c8190f8d205640c88149017206440547bb90321eea3d4c8190f5107fe43d81fe8f8721ec3e1484590f6211240bc87b10c51e9e43d87a68f7321ec3dc4013902e004a3edc8170fb51e7640b879c8f2b205c3ca4801902e20023c4c86f0f111e6e437879a9143228c45048439146210a3fac8a30fe9214645c8850900722e440148579172215a419c8b9106522b646488c690bb232442e484f9192213a407c8c9101d220e46a88828f1b23543c6485b91aa216a429c8d510a5210646a8840901b2354406480591aa201244cc899115921ae44c886a90d322c44344839916220e23ccc8b10f3118b6461862c8fa323043e8477b91821dea424c8c110911d0e46d8742912f237c3a1488991ae1d0a443c8dd0e85221646c87429107234c3a1462d912e18b22b4c8850ad12206441856890ff22042b447d190fe15a23e7c8890ad11f36443856883ff1f3c0ff47cb8f9a07fa3e3c7d103fd1efe3e581fe8f1b1f1c0ff40138f1a004a3c4c78900251e163c280128f071e0c009477f8efe004a3bdc77b0025154610e85390aa221cc46487bf033e073446386f50e4a21c446a880d06160db2918c43f083d0dc61c2837086db0e141b6436f870a0dba274c53b09d1139629d84e4895714f425544a98a7a12a2256c53d095910f629f843c88230e64208441587321052207c399081d11e61cd8478a45f14e42a7454b8a72152a2a6c5390a99485e11e9216876b0e741da51d38e9e474a8e8c23b23a146f606991bca3bf0e8c8ef425184720942916c2232321460e3399182a2570e54895514d8b2a4532894c23f2251459e1c2916682d308e40b4515d872e457288bc59d222d440e02a910284af08e412b42538472094a224c54708910a2e11e828a851f08f4147428d847a0a3227cc54309f1107e1d0841ea1af08fc86b447f874611fa139c23b04e509be11d826e84eb08ec13a4291847a0a4286cc23d21b10bd611f82f485f308fc17c44878746121a240c3a3090109b611d826c87a70e7c1e944c78a8a131a262c5450989130e2a284c285fb08fc17e42f7847e0bda17dc23f05f50a4e11e829287ab0e7c1ea43d1873e0f421e6c39f07990f3e1cf83ce890b0e8c24244bf8a8a12fa260c545098115662a085588a03150c28044fd8a8613f227dc54309f513fe2a184fea4230e7c90851cf8746473a8dbc23d236d468e11c91a2a247151489141eb847e07aa915c04b23b2057a914c191244f21d43dac8b90f691f263e481fea44b01141d6522382ae46741d6485990f62162403c8b9100d48860d681e2a43f09b413780150ad6095a90ec69124370eb490cc823115d3b5e09091ea9da73b4c76b5217856e02d414752158f5a22ba909c07100fa1012162c759058a0852908c07d0b860f52907c23f0e0a1bfc17e40f181ea03c401843ad872a0eb2906c01d0ae209527ccc579004a)) (q (ReplayFast.packedGroup 6 0x15dc1395457856a09c2a2ac0a50195514e26d86af09a5513e052944ea8a316ac1ee8063077d513e2fb8412a36317e414d91b0a89b0cec139544b8e0a1cb2a24c5ad26a9511e2d583dd0ba9511619d82f8a8871ebc0aa54418e9a1d1c39653738d764dcaa1fc047049543ee05285f721f6104aa1ec03f007237a2a1dd243075d1f563ef87d4a873011c2cd83aea86f04a43348478a86b4f7c44354338b3650860239420a82f505c125543187be0232a17c5f90c3550b617388010f9d019611980a700ca004a3c7c78f104950ae3bd87aaa853123c1d75427a1da098aa12c5f90c2d508e1d7913f0c2d5086a0b8248a83f01cc9fa512d809244b2a0ec0730125506e00c80212271506624883aea82f1f6441183aea82b0a7412354138bf22322a08c4df0829503e1ef83aaa81b165401c8246a81716848b6540980e24fca3f7c7ef0f364f02a03c249253a0eaaa02c57d0525500e1878248a80300ec1d6918101154ffe25291c4a7fb00ec412881d0f2a1e04046835923654fee40387bea7f304a43bd53f7825e0bf29fac11327e7012c2008092a7e318740c853ef91321a4276bc49b1dad4fb6031808ca7d700549f4c02102c94f9e05180caa7cb208c45853e38c0a02ec149487f90fe17529f0c5f90fa14b162fd841290134b1440452c78b1e4b1c43153df8a7e03ac0ff53dd90521dfa9edc7890fb14f6605287d90f3603329ebc5ab07754f56257807307a54f4e05685fb08294f4605280cca79f155426a53cd8aaa134a9e5c5ab0fa144b6039912ca79304ec33982fca22f015c88b53bfa77e032a9e3c89b0c954f16146828b0ada005c12a53c382aa485434853c1814603329dfc7990fad4ef60f090c8a77702cc14553b987ba4ede2d593b580c60f029d9c3d90b5646ca9d8c4af23954ebe25783f10b6e0f4a9d6c669025211da56acad50a0e2b6a1fec01904ad0ed61fe83b4a757198c34843b58b3a0ed29d4c6270c914e9e1c286f5110519b6338866ca74b1bd439353a381d64b429a3c22301ca4d1c2a9422581a608940f353a180c200ec046918107514e7e0b98765273b08849cdc1910f6a21d42a9533d836e1c3c27e40ef8ec24cf2076c0ed01de00c29ccc77327214e5e0cf93958dea0db29c9c6b906a14e461148558a5f3088c97c538f8446154a9c6c6a902ee0cda9c5c515039d4e260b9869d09554e1e4038810a70b0b6419353839586184c55f53818a2a2ef2405c80b10f94dfe0bc803105da0d329bec6250c914dee45087c0a2d302cc11e91688bdf08742f753798e7e19129b5c35926d54dde1ac81710d3e0cda583c5070a2a2c1a9bac5d117b14dce0c084c6a6e31bcc91f536f844206529b6c69d0d994dae0b892a0826b04e409a8214a6d3079c8dc81ab05214a863b2822125414d9e0d68214a6cb06b41c05363835e106c27f52eb810e4baa939c0f324e54cce0bb9332a6c3015c0b25315a62a0eaa9afc1ad23914cc699881b7250a0e02994c20b242e0e022f7c19f0dfa14241b79329039d17b62f6856b0bdd4d76072821b22bf457c9add0e5020d4bd63b3822325e94d660bb86a903fe202419a47cb8f96041a94cc223253204229abc04901b5481629c8173240a154a9a5d34b03620bd29aac06104c94d4e0438194a69707ac9a582f6a6a308748af534f8de61c9a9a6d32903994d2e33884fca2531d34894834ca693012c049524d81c6493446a53478876210e4218876a68b03648dc516785b6459a9a1c51104424cf299dc17726754d060c084c4a67f1444936533da45e48f691e8724a67714f41c286a905b64ce619a880b112d48fe3b0923ea66f0e8c1d084faa66b06b40f253338d520cd2998c41d038306d427f4103a1c607040814f2d8d120534796532f8ebe086c30980c723494cb63e38846a6570bec1a65245821249140e647c58f8a073a994c7c3102523460cf86f511a2073a993c7b50f7d4a0e94181cca4db184c936532580c216b48f7532380a2026a990c05101b5154628a855090ff1e0443f52c3887a10ec2d592c308294c7e0d1836ca63b032c98dc79d10494c6613f8061262f1e243f753158baa4c4e3c0881ca6231c341428380a61f411c77d849b20394c36025930ba4020242984d23d245d4b7e10e814925be47da983c1af0a4a079a982c1b706fd4a16147828b0c0a4a12981d0f304a6005c980c56d051d4bfe3808290a5fb05240e552fb90ba21ca97cc0e5020d4bde94e83aca5eb189407291a4a5e7015412b52f190a64bbe43885528f0b05bc0b682e50ffa1e12976c1a9035600c2975c17103294ba60d781e6a5cf08541a282c68f97438c3e552e584b60d3a971d29f02114b860d691baa5bf489c0cb52c98c4e038c438887722fa438c45091952592041a96ec79d11294b6e14982a6a5b31db496bc7050e614b560988164a5a71acc3ac52d18c5610ea967c70906fe19b63368758a59b18ac15852cb844e46e2964c29b0c914b1e2ea87810fa94b1643c8552a58720f43e652c18082033295fc60305254af63868380a5771d3426152b98e06148c39852b781c6189c8d252b5a496041a959c0e3020d4ac63a982c6a55f1d8491752ad833e1bd41b752ab84f20dba954c845110d4a9e0438108a54b04f40c75259a4b21922951c223010e4a862a9922703294a7e3da87a2a53b1f6c412529b810e042c94cd0e50aa5) (ReplayFast.packedGroup 6 0x339ca5b8c690a0a317a673c4df1ada339c2128db699cf1b1c2458c5e9967352421284df1a8d32462a18bcc98cb1504103820d0a8632cc64f81e70d8e31a46328509165d2fee1528ca28d2304a4334942c8a6f33146b98bfb0d22525c29b8ce708463404648842119dd32466658d0898a3143c28a8c548a6f35cc34884230a6d1c7698991b28a6f10846b68589292e14dc38e8d2d1a4e0e54a3b8d290912469c410889918a219843cc4c51a92e34c23ccc71f0d151c762108d6d28ee1c746ca8d6d084251dc38e8c510b1237643cc865b1b86122433487e91a7e0d9c097831d05f531466b685ad0b56369a3ccc041072a17e414d823511021f448a8879910364f0428b91a68e3b17e411a85890e3a0e546658d9f1b7a123c3309237234d1c762fc829b046a16246c28d7d0e3a363229bc4211ada1624a4b8d2b28ee14dc6938d851afa36346ca8235053617e438ec39b0e3e19848a845378d7e1624a4b8407008252fc1d58825103e1e7444885371a5a34c43638d21063e1c7414a91028e3b150c2a388c90be2107c04e8027019a06ec8d545379a5e37642fc829b014601042c485410a6e150c2a388db19220eac38e87190d32206c412881f111a1e7444891b104fa4f049f38617070a143c28a80e30c82314495492d09a5f0a6c02094770d7e332c6de94bf0cc23242695d4971ba234ac6c48dc719970e5424a9413227e469a648c5f9046a16241ca83ab1036207c3e888910b92185a5fdc6911ada2fec2c7949727d2324401f82470fb2208c1d584211b2532461eb948d1b4a0f7464894bb1b992ffe05f82a697fb52841ec8cca97f734bc348949727d200fc6b6858f17f606ec5fe4bfb9a5e1a44a4b93e9007e35b42c78bfb17fb4f043cd87d928292fee3489497048202fc153949727d21d443a585410a86108c3988d6917f62ffc2848bfc97f715042a1850f160e2fea697c691292e35b465d9497084610846968d2f007e163c6938dc10fb2208c1d7848928ee34a26e0c03f1b814fa614e82971a5d4c6e1d7931b0199491610d9244a26f209ca274dc18b12505268ec1191a0f012c8ec81648e570f7c45846919aba1cac66286911a0e17dc05294770856355468e8d6d0b1215042a19429104a207c3ce8891019a186c6dac1bb292134f62d6806104c53476020842b1aa9341e6da8dc11a3a010401f8d932346341a68ed3e9192234746da8dc1014a0e646b69137103620943ce87db28f6341c02a8d3d02ce06ec0664d3d823604bc3bd82371a7944de9f48c911b6a3704a3b8d6d281e44dc683540f80aa52ba89bc58f281e44daa57c2572346161ca148d92a81f347405283990462163c3bd811b02ca015ca078d92a7d34fa46da547b8b1e091a9f4c04b1b824fa4a3d4dc1814a0e64a3b8dc11ada0bfca5e831f0636341c69e8231007e52bc09487d30ef6016c68e947b192134762a2854700c601846d292111a3952f63a587552979531e3a5820707211a463488d72a97b1b948eb8dcca7fb0f7c9fe46918e5610ac14a829d1ada162466294bd28ee33b402a91031aaa35846bc8d412852198424786c71042226434882ff21e552f601f8ced297a0a548cd54bd80823552a5bcdc30d8e3522a14c74b0a8215143aa9429075652dc3715429875652fc6c48dd1285236e2a58d31b075552862a2854707ae0f7c1e7807318e51cae3958cc4997315142a385ad0b5632e49088cca9b5b15042a284d28e5752f4a588dad28ee217c6e887510e96150c6dc848b09be1caca508dcc9b5b217c6d6532d8802492221dd32d087520f620094c68023137c1cc9411107620f442687cd002211e26bec5450a8e16b42d58d0d242235f2a63c04b298b01c404b4da78a8a151c68f92111b4d530e09782faa9830c2469b54bf8a8215141eb84d8a97b02fc219885f1b8d367e2a285470b5a16ac68b92111b3d52ee2a085452973100426954b787ae134aa5ac76724b152ce9278648a96302fc21954af8b1e00fc125543f8b3650faa56d3c1263622e2a55c6c9116e2212a54c87d0a990efe03585b1077d217e2a0854510bd21963c18839289d217e1fa84d2902b08843b2922f0ccf47e436840658cc61ebc2cb83950616206409086930d2208640d0866705ce0b9428784e502e2217c4328807102a1f1c9bb80652559529e0b982210ec25296914922ea94715b4148518d80e64632a50c71f18ad527e02b949d87ea43fa3c3c7871041504e14d9412a93715f42435443a8862092a4cc5410a862c8c62b850918b5525e2a18547292b02ec302841ea9271c7c59154918e2614d2074c01f01b5039e07380e90ef5523e2a2854328e152362a285430a8e0f341e78575003e107aa45c0470f160eba90ad2150d2552263a8874b0e614b3607592cca90f0874a42d47f245d520e091866123dd52063b3922d28ff493c325547d80e251ee0259144a8f3208c1d554778a8a150ca395475825e46aaa39c131090151c61d19182a8df0c4c124546d80e60f3a394c7610e514e463b6853127212c6e2838b1aa8d71c3c0db8380a8d317dca11c5932845199e33386f505cd49de03e9276a8cf14e4288867f0a9e51968fc86cc8ddb1dac3765463a626174aa30c06b04c5517e37085eaa8230294a08486f853a21ba710c2971c4137d66fa8309061637ca6facdf50626381aa2ec5b707a1516e38184f8a8b3))) (q (q (ReplayFast.packedGroup 6 0x642845c7670a953b366de8ecc901320249bb4e59a1163962a84c3df07ba3d7aa83c3df1c3154168898182aa071d5c3a9835106e60852a80c69f06b21b42a3dc76728f6154aa7fd327032153f638a8882a9f716c41e1461d832a1874366546183020d3a541d36b150549a6a1387d2a12b39e483d83db21291e2e023878aa26316c4a304df590f221142a585530a0607c4934478b8f1634823e2c1a10f8a4d3a0f7c6e10bd907b61208df51c060c1c71441d3a26210520e8c1d103da074a0cbc74f0e921cb20c9c19703de064aa7cc1f3039953d618994f4a9ef14549a8917903a553d624d8d268aa31d842a85313a3664c4c1d354f380f209caa78d14306a153be559814715e1199e3b28666a9db01f413854d380f2534a88ec69f223a4baa2e9c7dd0ba553ae6fa8e14a8cb1a04a328552a9d31a7ca0b4e599cda396472554e79cbe39ec1ec8e52a9cb01ec25b83d2a9c7021c73b54e184421a7c0b887650aa621d43da8807116e0cd40c8830b0d99370e7858dc31e610c5e0a58685062d537e3ae86810d99537600b801f012d536e34f8171235953663b294d78442154a074c01501d153561ad8b32905b1f94416915ca9a70d0413948319c2a0f6c7b743e187720f842568853106119163b18644a9a300dc70554cf86b22cd2a66c3b90959532e0a58190839306440f981c8a99304bc17c54c5966a2d1c1ac8aa8a0bf0f741ef905ea97f10042aa8466a97b2f845fc868117ed52ee01380daa96f04d424346678cce154a582c14b160952be18d81e2a93b00eca4e54a188060262a4ec08b230346044585289a5120dfa322c69f0c8a1b44a46c8b7113d51ee43b946f91421912a15d42b02ad30063448685180132ee01d83df00c234f465d808aa8cf198c09082e6a8c743b469e5459a8c60eaa3c7c72b0f1e34f2a2bc12119a150f645986cca85b007c1475429816e0a3a348c39b0d214d6629e9358a40b0884902529b843e4a6a220c5fd0881236e2c988da9a1b141468647998b221e62a0cc0452831505e3ae9466a6e3141c9b8538b843a4e2a9a1c76126854bae10f92eaa6631c3c9984f2d8a2e3cb26c2c2231b09349e2cd8d26a82b00fca0a4bfd8b1a2ff2437c23110dd503e02083aea7d3164c88c53df87124f7a92ac50d24a9487e11c921e8a9f14e42a74d218b36348213ec29b04f94f8601c947aa6c7011ca1e53418a524d8a983c229260d47f638691fca34f0e548d348c3872a230a43dc23510f54bc602691009a3304f45fd440d881a3462395c58d0e554b462cd84971a4d09f605185f904f94aa62c691e1808e09228e7c6bb268116d62d985b50eb146ae2dc9456866b1a7c19a50a9a45e210c21e509ba13642dc26f90a8a31b15e42b885e4a30701ec1e750e78bfa107a7f4c52909093b962dd83d09bb31d4c2a2817f098a371e03b82149b87125424d8f289b8316b41314dbd9b7a3fa41898ee49b7b0c241838f309b6f0c6c0f24da78cda0bea494c23b073e170c8b94927924e24a42c24da590d2212a6cac5131e413636235850d1e313616071935b24593606309875f0c9134fe0728625087934e611687790ab1349e02394169a3f02cc1484d178ed21b8a689c2270721344631294809a1b231c97d854c9a1708740e64ce3843a073a668c66305c932763b2822125e24e225fec3d92449217e3b392988fff4db442988b28ad3206c1d5440d8b8e103429b8bfd193a51dc68887ff1a3e123c24585691a19103620687ff999e217c68683d90b8e1ffc2c683ad103a1e0468991d70d7e4eca42fc85f1a251ffe022804717f6338a2b4c4311a2d103666880430b1e08c46c68ccf072e34a42a285430a8e1ffc6868d950626124c6c283a3230612048e78d390236009c01085770cb615f420f8d81081a320c8e8832b04e20b943fe8569056a17ec69347ff99a2010c2c78d8d027a333c2a2854309360f648f38d1f0746460c24091cf1a7e046c01085770cb60c1c3ff82e5065609ca206c58f04620e5c03182490fa61df43bd87d1081a51423ffd4790ffd33466c685c71b4a3344677849b1a11334609e85410a8a150c6688da70936479c68f8dd10902342c8e74da78a8215142a18d0d1b0a12048e78d891a17006401085770ade342c12b4cd1842215143aa854319a234346c283a3230612048e7834d00425162668c49b19a237426d2cd8d0922124c6ca4d8d8856217c6c64d9fa8a2364e41687d89b1b371c24c8dd09afb1cb429a4d478b420164a4e4d3182324782697c04328dd34b68c68d589a570cec17c8021289934a62d585ad199d013e02794c49a1709cc1af84d499cf0134a624cdf808a0eb440d87f902420b949bb91ea99bb207c448861499a31d2c2a085450eaa1b9426a4ccf9ab215142a392111a1532f618d8004997743b43c84cb9863604bc65bc05102c93256059828e97fb337429b8c9519a235b429b8c95196e2ff46734cb797f632dc1188cbb19be32f46b68cb90b1e0e643e68823199e3324690c0470755333e29b842d192932ee2fb85f9199e525c65d4ce7885a3322668c425199d32f62a285430cc2198c668947119792fee5fd842f19cd34061ec8d8899cf14dc6514cb38efa4572648c22321cd319611a858927c12fee3a8874b0e622fec6bc8d690e3e35ca5fdccc50a6e35a43a5875517f6440c3728d6d0a82319464894771966) (ReplayFast.packedGroup 6 0x381474482991d29381614e8e04ac134074a038f548c7b16cc31e5607878a473ab02c869103d501e2cd8047280d3cc685984911e61486e2cb80450936486c34a56038a2614345e34b8d8342067c5c6560188b6136aa59c7672966422a2dec5bd04dd49463b392510c9157fe26d8e58abfb10ac20255fba6e61352afcc5b32bef167c2f4515b8b1e0f74031915aabeb140c398555d8b3e557260ec21d02923072702c29b1e79378e6f1829b053a3812af9c5bb088618f2af8c45f09b557be10e8221154957b624a83ae9bd737ac1ec8deeabd70f7c1ed9096a5ef1f6c12552c5815a4b128f7c495091239a27bec50515f13dc611591c69e6b01ac8f74ecb9ee23b2c2498f7c9de350fc2cd804725ed3bb603080631e693bae7758ef1091e3bb28f5c123092247aa690d43f253a3482adfc3292b7e0c8aaf4c48f22fd3dfe2c9858d1efd579e2c785950b3641eaaf2c5bd04e1578e01d917ea013578c24d84912011578e7ff84931ff1578629381b89c0757846fc8dfd091e380aaf0d5e10936124473455e19ca6124c72455df9036209c20a54858cc21a4a710c8350825384e3b394849bc7378c14c8de09be337c47108e12abbb16242c9906ea2b700e48ad8248abb7011424d917ea2b30a748ac55a98ce656a2aecc0431bf1575e2c99184abab39148278f5b204600ec395929d10c5574e3b3947e99c7087467153f186b24fc2ae8c76704424962ae7cea9053a3d62ae6ceab1f720a5c7ad47578eae572e09a8480ab9309e496655c7aa161744a3f55c58ba2192aae1c1a10a12342a3c5c59b0f155706845924fa49e191aadfc12f02c13ade1ed8eb69b2b05246ca52fd84324bf2adec7490ea61b92addc39f073a1012adcc6f30342143c272514fa6a2453c95654658eca5192ad0c7570bfe0a4cad080b504290cd619a81f306d956de8a19372ab6b01ac13255b3810e064a39dc5170e7545563ae915487c3021c2e8869d02e60f82ad8c35b2ae1436e86d92acab5f0f1426355ad885e34e2ad5c8ad0e4156a609d848480ef01dc263558985d656241bf54fb80d653eaad3c049012542a63b090a8839308640a381c8ab4b17dc8a855a382b6078a671c19f19c54c2628a9308a95f06b4a57837eab4302dcace4c1782421dea608cc171826141c608559fa08640741ef8e3eab3b17fc149559b8a12144c61b55998b760f327e3cff51dd20c2c7e346d3aa9a1b4aacbc593293955ae2bc956aa0f341e486183d9212556562e88e732b2742441ed9074888311042195591816202bc10a407780ee0f42ac7c5ff051d563605b8214ab17493c845558984120d32ac3c017051d55fe1ac957ea9f3052428b876129f14d0e37a9342aaef55dc3d850dba1b64e9260ec513183946d6340876523694e2e28481a111b93d1628a8f4527155616a4686ceab0717fc146555182e61a741ad9550ab0341142aa904aaaff1d7410c81492afb19fc9f8557b82922daaabcc05301350bce17990cea94b1d84a5248438772210c2a955338a26052410f80870a9a555443981f32a65210e42192928ceb11ec33a557783421e325eec0e317b9118e23184d6aaeb15dc2be863ca7e305c434f93f0aae7067c9ef5157a2ae4e22982c2f3260950a61be942906fd55c63b081470a2a53e2ab7c3eb098d55b634e93a6aad715fc31e4691846e1a42a52c22102961444a525569878a12faa0bc221282d559e0d682eb06fd559611d823f0695558e8fc86cea9f30864917887510e61ed48bb94f9032146d68da922eaac312844278854aabf2174444555d8b66179aaadd397033e4d32aacc2f306fd555e3ae867f0d99555628981490a9a554e913818eaaa3052c34293f0aa9f01440b0554d87460e7c25f49c1847e0e8c3398584937f26fc4e08584a7370bbc1a64f4386163d0a914c221029248a48fb508182e632749b6849327352c0e37e81a709c92b2e7b583db1ec52a9e2e88b448e732c0c5628acb029a2a9a369d0e109891b3e36987390d9d395672a908107be4152aa5c1af0909552637a95478cfe1c92aa2c0f90429550e344814d094155063428681177946d643a8873116e22b4366873d2369338e671854caa2b1314a8a84beaa7f02d4147553da38a1402a9dcc4718761a1460b553982962bd2a9bc22102e23072a9ac19f2a6745dc68555318cfe1a0456953b3a05e41448128f9722621f749d9552f8d122dd2a96c6810cfe2daaa95c80f0f914c2698493a4aa3b1a04a8e55298aaa1b8a0e8c14903a122d645a86cca7e34fc436654f7828e53daa93c7650aa5549643a88510941548e013802101f13076914854c963f06041a84b0d828e4d4428a887510e61ed48bb818f03e6342a394d3090e5105de0bb84aa960b2c7c5828b0c963f051c0a48c1c960b052c58f4b03aa462c145815523828e05245f055218e921d4ca8fc3630dc9480e901922e96fb05c40b98b7ca9d70d843724f818442087c53b4f45a2f248ba766c76517a936f66de8ecd1e8a3e02671d17919c507b60f694eaaa3b1c8c39e86cc8c8b17443224f4586160c4c7a2551b905a44c2713ce110612389aa8cc7610a2248baa8bc46b095551ee110947aaa2b05ec242550f82e6543aa89c2eb2391544610483508f2705c419a477f8f261dfa404c7651011543e1dc950d8d3a12b245ac8ad116920261108808aa171d9c2a9537782e2)) (q (ReplayFast.packedGroup 6 0x5b9e35786bb06c95b963b7944aadc73c9424d90beadc316fc35783d4a63b469c020931cadbf1abc26156dda17a126c79156db808a0eaab6cc66305cd5b5e02096d58b1a16b4a2c56d3843a142491755278446549a172c663060a0b92b45cb39270f298c0438aa8963f1aec58f471d87be1c743954fdb9fb63d9a999c4eb2b511fbe3f791b0a2cf0b6c8b3938726654846b459210ada30a7c88156cf8b3e461ab66c43f0bbd5b2e33584848bcb15dc2b785e4ad93195c2f656c786120c4c76e56c59e060c1c7ec554185fe5502b61d04d0936407a87cd0f927f94fee0b893fb0f2519161ac8644ad83067c0e747c58a1e1f12adbd5b722755afe06c81e6ad7b1254a0756bb87be527212fc7f90466198c09087d10ef6097c66852d38a8a4b4ab5cc35d04e54f0e33682fc83e3198409193c282170aec1384105820a07c408556b7870e05c43e356b584120dfa427d22f0946213c43956b3a45e4bec27355598e125562b58c7050fc15abe3ba822b072150062c683df28015ab67de86e92d571164269542d84de09b42ba942cad531dd4689524fa49e48b2b53d05305363eeab39c7752ce55a969c38336ad4714cc0f4558d851602d4ac656a18e061cc2b4fc35d28c15a761b186e8ad37189cb4cc76728fe5892964c76725925892804c4ed08fd3bae8048eeaaa5b54b45bb5697ab524dcab4ac46b271119a60948668aa0b541410a5693847a08e41535691ab520c8a7edc2411e823f6c1838f0ead1f164c2c68597218d41662ba856d0bcd3b9e7739058ad1b15e42b885e6ac2308f4b08568ba2461fcab44d1cf2d0f53b4a3056858d620d32b41c59d0b6e0fa42f55681a5da078a172c5ad065a175444590ed0ff2099400582e4ac2f015488054df846a028c3bd508380b2585a79ac2331e693f8e98e88b08e531d843944ee7a11e123c8414ee19fc63b9c2478ee09fc7126c2488fe2a4d349a4123433586ae0b6c34f86f5066a22cca6f567f844e079219ac805101a0cd29bcd3790e4559f60d782290a4a0792b3dc50b118d59e6043818e8f97038c3e5567790ba2152abbd577032118e631c8758aceb16dc1e641b1836a06c2b39c3611a2559c61a987ecacdf0d743f6566b836e4a3c241966aacdb06dcb35c70f06fd59a60eb8160836306c4018511d86b24472b33c04b220d4a3e0db928e8e1714ec29c8c548e0f1c1c3858584accb015c87f4da58b2e3692b31d5a92275598600d802d02c1441600b9104a7ab14fc29c8c489957015412a4ca980a6036a653c4951b89324e0209649106a0eaa1f9cca91926329c637857719560fcc9ea565f863a00120d1c40f0346593ab2ec7712cb71abc371565980420582b2bd3b11b7d595615482d6ac9314fc29d96488cf719ec3e84c939952324c65393b11955594e24a964f8a7614e4b2752438376441a6d2c48f075a490c23ac53b0a7a198423a45198a7614f4330848b0a32369423a45198a7614e438f848b0a31594601091c4ac9b14ec29e848f0cc2593445c564f8e3e1462b26d24308e9103e29f853b0bee103a9ebc53f0a7a4f5ab25c5a50bd159260528410ac8f071c28d56458822068e413886681572234055827f03461dea334c66905c9590e2448d26a7fb17dc20a53558b5a018440d93fd21da4d52b20c0590b420962a84c6250a26521a0acc0eb02b13f0602680710129384635887588bbf01f470845db8bbe176c2c24fbd8d5e1b927a0cf4106260c2476f4e0d9f7a3f041ee8e1a95973834a848acaa31f299c0438aac9c23170c1e84def9c2239846f78e1f0b3200fc43d918f049538367088e0b07b23832b1fcbef17be1a045f6563d8d6e13127a0cec506163d02a9dc5750ada17aa17bc66d05ed30e6a9d952f181e1a0461c534d833e4d3495649d793ae28c4528868513c1275ea978a2f0d02275aa97c67f2a5d19ae337866b0eb158ee35987590cde131ab1cc5b904e558de10d80c7039d58d6379850b0e4158ce0ad815d01e158c63b085110d121bd491ed23d0a95491e07592469a9f353c10a562f8e821b42b16c6ad0d561612b15c77506c6344aa46d48d2b8954360b9950ca6a7087c9a956238bba588ab14c74d099a345aa8fc76f2a3d589e02a90f2ac4b1d9c9c756238bc245cab10c3ef2839587e3b1938f10ea21dc45b88a10d921d04325561d8d5e131228ec4992256581428e561b8b3a43fab06d60d173156661e695992c2b16fc3ac5541aa825852b0cc56b04ad585e2d090fea167122424a90b29b8726e49038dc2ac2b2dd45dd868917b1584e2e88b72ac2308ec16355858ba25614ae252b1a5620d42851d0a32186137c85955c58ec657120acc62b2746056415949b99e6241f24dbc9b7137200c2b07c20b03c958365dd85d11771582e10d80c70f89571e3b195c6a9e306048e7912329da53c29edc5df0bb645ca0acc8450fed054e0ac800302a5090e9ed8242a90f1d9ca4355d3a17a0f7484755cd978e2f4c2878afa9efb144c7be48d98a0a23620d9c28303653dfe2cd8f7ea8eb0c74a3a539b8d6a4e6a3c9c3590f254c163879304a52718ac94948638072218aa0ac59528290bce38482f2a8c31aeca3054ed8b8653b29a0c70b268110ee29f843a8f0b05c43c255bb8a661cca86ad5bb21a9554eae9950a9dcb110c772529da53a453274ac2212aa5381670295cc8b6716cc2ce85e89c0b) (q (ReplayFast.packedGroup 6 0xe741cf83a11ca95d4e07280e32ea55cbe1d083a32e5d279e1cf83a313ce4dcc50d48f7873e0e8c47b576787ba0f7c82b4a3b873e0e8c0b9817114755d961cf83a3138a4dcc4e55763873e0e8c4c8937312e15d861bd837d04021d141c854358c5650d2bafc0d903d15d76519937313d956aead58872aeb70e244d689ceaeb30374b7a5757947a4a3c50057558c4a189cba9ca1f2e1e273aba8c53312a15d3eb8789c8addf0684b77574d88ae282aba5c62714415d261a98390ae8f1ac43735705841a1d6278ac29d1ea928c61ce83a314625c14246849720c928c61ce83a107463c1c78a8f171e42137c2448a30a3c3166c8f047fb865a1fec3345745935a27223fdc7fb0fbe56d2b8ec1ad06f5522eb8e9624a05340a41ec9042a8b7166ca454a3187420e8c514945b266e5c0427c8a3104021d142ac9720812b23a408c88e9004a007404a4fc99f920c24807574388ae14d2ba0c76127155cfe31f843508cd5ad6934811911d149a68ee88e8a1eb16c493448e991d215c41ce8579073e5cfc87a8e5886970bac1a583490e9a5ad2b9fc8e9130151fe2c988b0a303189c3128a232e1e274a4e1d181011926fe3a687450dcd26ee3b486e691d3115c1cf839d080a195c4d2899d073e0e7420285c70cae5cfc4dd8767137e58942a9822105a223a24dfc767073e0e7420285c710ee22843258625089626124ddc5810ae215fc2bc89c308ae116c22589bf11e626ec3b396250c4a51fab9fc295073e0e74202865708b626b416b55b58b6256d2b9ec39d07463b5676a90731e4e1244855573b8e9a1cb251dc9f526e628eab9cc9b512c2269446a895cae6f0e1c1c489c4ae6b038cb63c223020d4d6e111935b245d447e88f84e4a4ab145410e876124aa4bec91745238a46516aa29c4d328a6131a4d6c2cd13595a361ce83a101a614cc21949ad935a5a34167893b05922574299852f11e2269428189b524da2672b62d6c72d89281e50381e2ae670d0c13956fd84464942b46c9ad2d1a0b24b7e57318a7e248ab7ec95d059e5bf2b97c92b251e247ab91c3a1074627dc9478a0eadfb23c4063821b0a065c3c1d083a32dfa288407281070f4245dcb1b96c10342280c9478a3eadfb23c4b8789852e4626d2b46c9ad05920b3c29688f10a065c3c4ce895d018e2694916887721c64be44c255d5873e0e8c0b881732b9b27bc9b98a34a91b184c9d248f791ee4dcc48052f584020e42906d4d911d126b64d688f0a3cf133c69c5091920e23ec2e888fd0c4a0e7c1d1905d077224049b988f711f617443b188e9291a540282ec39d073e0e8c848905d0912421a4d6c9ad2df9290e5218a470ece2932521c7630eca29124d6c9ad13ae0b3c1649701044e5c3c0128579073e0e8c689898d0fda1dd4b468a4304e64dcc1ce839f23ba13542028e59210a285c2858a0e94871d1c8f3834f1486434a8f3c581241a00bc8f3832305fa46e4521c0bf1485479e2c0920d005e0be48658968940f06b417e49d7844e471a4d6c733059e0b24113970f005e00744eb91e7140e06b48dc81e5017e0594b158a4308ae26d44ae89a50c2626144d6891512e226043128644948726d44ae89a50c26261497a899c940f089c2c0802f003a0bf4ae681e5140e58ac0b24a07803a089c017858105fa57340f281652d1a4834b8082ff23ba281c4ae8a430c262692521c39d2ba9281e5278a07144a290c528893313ea18943b18385034e14fc07286fd2e5b087ca6d55cda41a0e741d095cd064e075421955cd805e00740b2920d134a25a44da895d0c2657328f3c2270b0200bc015857f003a0d740b2970d03ca082c0d6829105f64ac24ebc98d071a5c041138581005e00942bf839d0af200741d182bd04e60d0c1b0835d02ca275c0f291e7035a1c443ac56fd80560074b7e82c901b55cae4a0937312995ca6063935cae4f0d8c3f6545b87420e8ca2d57258c4a52d2b91c0e50c4a4cbab90d7210a2e14545155721929614444a8490d929624344a3571f899a1abcaa6571d90ee438c97c571b85d60c8ab8cc6ef0a0114962929700ae2f1abc265954cae2b137c733571387420e8c381852709f15c462949700ae1f18ec1cf83a101ee1122b86c20904060792842c39d07465c22833c39d07463c4c794d06709263c22789c39f07463ca41ec908509223c4a794d0ad09223ca2b85c39f074218cc2245709a14e41b424790b8ae0f412c7da82991ead5c161ce83a3214e41b42488f20ae070364219490d921a0f5c012839d003a23b404980871cca37e472684911c0137e624684891bf139961ce83a31bfa399424b8e48ae0306bc99b505b87ba416ab7fc39f0742187c312844914315bf61ce83a108654a5e97c929725995bd61cf83a101c60394b7a4db78ede089c6db56fb873e0e8c0b881732ded1cd607b8734adf30e041bd87451b6f36dc68956f793d24dcc51356f594321cd44e456f38352056c0f251558cde11fa405c22122aa202c3c955cd9e023d6c18990529efb3df4ae656f18eb213c4b6556ef843a142490156ed8a2a087491f4fdb8ed2134c3754f419e823f6a9b7c17106b24dbaaa2d5912a891ca634487289dc73c9c76483091dc55ba618790468e53144439456df979e2ee455f8d9515f9579eb748abe9eff05ecb6f4f65abce3dfc7b285891ec55bae7bb86c71ef55ba65ea835b16e5) (ReplayFast.packedGroup 6 0x1d7437a8385073a0e7c1d18907147a27bc29d81a7126249d44968a45089e287c4a48437146e3b9a4a4c75d0dea0e1444188c52a9124b6483875d2eaa221445b955706b224b2498c67f0eba1bd442d88c50e4924be0bb96772cf5248e4918a19125e221c3159744925f21e42a54923ae1e114422789c911fe28b4b128627243923f61cf83a326e61354b5a46fb88be115c37d48e588de26d227cc46f136a06ec1c280ef073e0e841d186f50eba239428197210a1e145c22f845d14521a8447f8a2d266e13e4226820904161d3450c96f52dfe131c29f8887144e115c422925d1415239647288fd124924262aa843291fb239435080ef0eba1bd40cf838504325bec4d689c911ce286447e845101c623fa47ec8dd089a28aa473c53f2869239607781bb005e0e7400e83a30cfe05848f2446fae2611ba3bfc539073e0e8c90296b72e551a1e3bf808c88df11bc22f868690b31a74aaf88c68d0f11bc22b86870df7009400e84d72e291a1e23783850d0e1bf437d845d08ae463429681a70a7603bc1cf83a326e6216447388e511f703bc47f8a2d13d21d8c47ac5d12239239e50988fb13ca1d8c31280e52e592396012801d012610d41c2909101ca087c04388e313e205c41ac932725d5238e1ce839f07461744aca8e4f0912399a44bc39d07425c0a42cc53b01de24bc72b89210ec618942e8910e8df711bc22f86fb089a03bc4a488fd08ae4e4422e84d71246282451084a50ec6174488e89e68df71a1c23780ef004a0e741cf83a107461bec50c850d0a5a117422b8a21231a28242e89595213641d49f98f128df7113423746a181de0e7c1d188e28d0f03bc3438a3f0ec628a4237839f0746117c2968457089a240c8c68a0f143a174482e83b914664dcc4f6911d12551a1e22e846f926226945218713070a03bc1c9846f1452239451e84390a721a1c50e970f08a22734481862704465894964969b10e252d42e485cf11061be437d91508d0f14e421c8385073e0e8c312868711061bbc350894f043a067c8fb887d135a2734075892b240a5adcbae46a18a661f82343c87123ee58944a7968d120511be521838501de0e7c1d1853b0dfa069c237890714565d5444388590d0e27bc9b98a3508d64e2449646878a76290cbaa80ef120e220c44d88972eaa1a8422d86868d432414ba9892d043e5ada0bbc46b02ed1a1eae28a1088df290c237868708a21a843128627135a271a350c6a11319238e34e869f2ded1a8652186fd0a760e1407788d90a0a152c43888830d3e5d8a343c6fd0a760e1407788ff11b223dc34f8687110621c490646878c4a189c47e970f11e911be0d386fd0a760e1407782232c4a21c4237869d1a1a1a1a237d62510e214ec077839f074611bc513937313d21a7c343c8830c4a189cba78a1888df5894438885b044614ec38985052d661394237868711c61a8434f88830c4a189c50d970f13951a86b128877114221c41c9888b11061924a40869b0bee173c8a892c9135a5d92343d62510fa21c4111839f07461a1c44588830d2e131c0b587c701c60394350488b8c4a189c350c9e72e1e5d92343d62510e21a7c441861f0c4a189c4d6962510fa088c1cf83a1138e112406e96b7123119f6312862b13a110e61cf83a30d3a1a7cbae43e1a216511a077c67d07c2291c29c88e7072627cc5268a43230210e4438887722fa210487188a101de220c4d689d30d0e242411191952752038cb4d85f92d6a04242c485a909b60f5c22585d51446222c949877d0fa21a849dc468787c25804b5a40ef81de29043798a510dde1dbc396467d871226b44e9443987c2291c51780ef148214144f98a430a9503be077971112a503be51783e1148e5c4c528851107460e849478a050dea13744f98a4d2302290c4738393073a0e7c10e91f7033e21c443980ef26123d14406884122ee1a1c33e8609255a4824b5a80a309b6124c24d844b07fe41a48319057144610e49614a15844e06b4b7c49f387c224c622c84db2d6910ee22c84da87c3117422b8a2f142a46341f08a511262290429289530a2e10ec017839d003a0e7c83c816120cd24c61f08a51231a28545178025073a0e7c1d1850b126210ec83c908520ce117c9f994e312110f862268a2307c210ee2aa96b487c3148c8c68a15149a4604012801d073e0e8c22f843b012627cc9b983e0887724c450a8025073a00741cf845f1212024c043843b1cb7393472d83d91ce510ee22f8909043e03940b883870a46290429d8a2f25b228140d3843b0f1a137c3d892a51cc91b3e36686cf0d3e421a91bc58d17fa16ac91b57698c4e521a913d2270a9d5c5604988e8ab9b086410f88eca593088c964508793ca17444f84e6187420e8c44193a70de65d5a72bc5810ae215fc2bc839f07461a7434f892726e6247272ac44f05ad210e315884294731ddc6894a37948e241c49695d5073e0e8c2308459120a284426c821f010e4dcc30e835913dd241e1cf83a30d3a1a7cae643e1873a0e7c1d18e55146e0ee41f08a391cc2021c4838e57121139861ce839f074624c44978e578ba2565426f908694730e7c1d18e5b09be395a1f0c903147e24ac1f08a40946f16042b8857f073a15e41cf83a3124e28e44808a371466021c2e897152b2939562c085710afe15e41d08e550772249c51c8901146e021c2e88e609cab))))) (q (q (q (ReplayFast.packedGroup 6 0x438c084917b01ba5c2c4c246458c8a22f622c89a48c8b191444bc89712291bee07783610df5225e4c0808711e11c660d281910296263237dc9a501de1ac43b886570dc91a8671783d91c691a5e1ed83df200919f60d2839d073e0e8c8008ff907b638c20bbc6a902ed069648a867d08be069233ec67d0c7e2674110950b10ee22840d28353135a3dc416897388cfb0694322c2d5134918ae7de84d30dd106968ee81a489f35c7c07741a5834a23a20fec7690dc906961a981a501de1dd44d681fc8957080c1c841a586a603bc4d696a9034a12ac07784cf099a57344bc88f1132226344ce897112c224ec29e80e3033e144cb5b94a8895712ac01581a50afe26b41498025003a024c1ce839f05ae25e4478898112c2257404382791c3a386c1ec86571c3d12ae4d6835305a623c44c08961134a087c04380e30212438c43b96250fda267224ecde31be110de1ef8fc48813069c0cf8a0f128e149426941a586a603bc4d68775072208ac20481a511e2038c4b0440981de1dd40fec39104063e6412d41a586a626b40d280ef0eea344c0fe87ed12965cdc4f48171133a0e8c1d0928f136a5d044ca425b8d620d3a0fec353034a0e8c1d0928f005e0e7400e816103fa1fb424e853504b605241a5cf191e12123c858425b805e00740b081a507460e8494787ed0a6a28c40778775072208ac10b89ad12aa24f44a78951072623b4a8c84cd10ea21c44a6885722fa11ac0b984ab0e821aa4332894104b60d2a0fec02f003a05841a981a507460e84947839f03fa4dcc204814b086e25544a7894d0d1211ac78f4437805e00740b0973d136a3cb42aa85348813278449f89db13b249543f689dc83fb1604017801d02c226b4012839d0af20e8c17c82751da607f41aa832d127e3b840a48ede83fb00bc0d2801d02c20e741d189f513aa1a248f241a581de1dd4a2540ef89f224ec4c680ef034a4d7c0fe84090b0200bc00e839f0746059417c95fb2e7907f607781ad034a4d7c2998db681df13e448a8437044203bc20481a503fa0e7c1d189fb128618acb89853313fe14142a788750f6a19140c8813d14621354b8691ed098d19160d2835313ad13e607784370eca24540d281fd09f227ec8fb971310ea27fc42b862b24520d64b4a867c8c5724540fe817102e619f227cc1a50e0a1dbc39681a4886f245420481a503fa03bc5158a012eb65754b898a3d09f2241410f97530ede18ac21b835306b20d6c1c889ef13ba0804a89462b935a07f42048a01034a00ac2bf89512ea2225c35044378a7610da27cc409034a5c4c51e81fd140246f44a881a1122a28ac0a4821908a2287c29d95d52eb626b44e7876f045603ac1c8835329fd127624e85050a26253a24ec9510a1a28f221cc03b138510de0a49576881714340438e00881306940fe80ef004a007422f852d08ba115c8c6809325b227ec4fb8a0311f2247c04388e2872700bc00e8161121906960d28393149203bc1cf83a30df611749b9893308be293c4fa890b0ec6115c47a8a16872726340fe84370726145c2058409086e117421c88bd03fa03bc1cf83a3147e1bec31293732e5e27b4322849c881303bc4c6867f086e142c204443788722634077867f0eba069445e853f03fa0e7c1d083a314025d6c483928f147a58d484c88c51cc210dc8524439834a26340fe83a107460e4c28597570726263428587190a2e03bc33f875d117a14fc0fe845d08ae4634b91840b087228fc31285d11bba52aa205c3a107464a3c292894287272634077867f0726102620486f308ae07f4012839d003a0e7cb91845d08be463404990790aaa23a2204c98d01de19fc1c9840b09f222f420484370eba14fc0fe839f07420e8c39288c511061a5c34e869f0cfa4a3c21c86fb26e6553426480ef07420e8c22e8555231a421c851449d88ae5c8a205cdcf0aaa375a204c39d073e0e8c773855521250e4e4ce81a5834a152447e41a583fa25e4077898d136a14442a588790eca22f429f83a107464a3c0d283870d3e26b41c988870de626521c9c62b12c106961d183a1251e27b44d688fb01de1d944da898d0a22152c43988ad2c6a1bcc438884110ea214443c887d117a14fc01283930af20e7c1d1973704ea271431580eb27464a4c443840b08121a5c34e86990d3627ac263891d02d608843e384e3034a12742508f9d0b26011479a48fb81de263433f89b4917b261445e96b50896136a472c46b095607cc92048bd917a0f5c4c681fd01de0e841d1845d089a28848c68a2513f2174433f928f217a28742aa90a2917b115c2268a088f730e24ba246cf8d3e248a2a5c7650a9513e61d084f921411a8614792e08cfb0e7c1d189fd26e6278a27cc555213911be10f93f083fb1a841cf83a30df611749b9845f03fa249447d974c83fb11bc35084f90a5e117c1cf83a30df64dcc22e85810afe0d9c29287110452150407788e50eba1bd41c2867f135a1de422b844d231a424433e956b0eb21a5cba486cf117a22cc3dc888303fa14ecb989353141d1a8635084f989f224ea350c8e50d425c044988a2b147a142c4964931931a03bc472875d0dea19fc288923c92470d64a0b46a18a0603bc472875d0dea0e1449886a1145614e449149318a0614a407788e5126224b233ec67d2e96271a498c5030dea19fc3ae923c925b2394077867f11fa) (ReplayFast.packedGroup 6 0x223c44a88270fb64b14a1f8f8f084e3e32155c0290e32057c4cc86ef05560ab438c86ef00460e243b782d105a624dc4d088ef033e0cbc0b88910855b1c6415582ad0a720e241b482db0f6e15ce16985728ddf088c10e82d111d515ce3b2876714961ee44ef436d847e08ec58f815f047a008c8ff871907120b441698975126e26644d0898f122223bc0cf876701c648120afc15f12b10cbe29c878d03fe21c4409922d06da140c377873082bf00a438c827902bd00a6014832f05a62562197c02900461c644ac893713322684168876711de46543fb8879245a5b4c281899305ab1c0c3f0415f847e08f401191ff12e900a649b802900460b5411591c706a6057c197899882bf08f411c8f3d047e3ea4016801b12da0d744b2815f060e3b62197c23d047e3ea411d8f85065e26843b3891124522622014c2950052006c06d889686630db4474836e812701049e0402380460b444ac88e1012615cc4d84093918e23844d8823f047a0df4377971d01261c64313875f0c261c641c4823f047635c47ca8fd70662264c49b88830a1e23149a748c791da231c4b648ed80460b444ac89b111c215ce3098719047a15cc7dc48e180460b544d048c7847e08ec11e837d06f61d34a88464581b210f611392e8804710f416982950046266438c8239047a23bc4d089b10c8a25d44638937044e23845ff8d8491c3140c2838993035e5afa463c239047a14540cf8bff24cd19164708719047e08bc11e971d02ea4d4449b443d8e320aa421e82d68ae709e44ba443d92b223bc38c8023133208fc014823d0036225c05f80db2e3a25d413c9297089e260a011c023003615cc048843c8ae7231c16985730af6115c2f4443d918e0b4c4d088ef047208f43228937054e086c38c862701c602fc083879f1082115c216844d12fa260c012843c91d309ec2d748e38cae0b5a463c7190552222e22e82d68eff0aa489a47198efe26644af82cd0e311ee6b1588c68e33222c4ac895f0e320b3c4c188ef1342589443b90e30f72225a463c23f04720d8cb308320912f08e411e8e0491170b244af47b9817e4be23dbc36b065e0cc48d6477f88be115c3db895f12fa14bc47782290e321fb41a989831222087c043917b0f461ed49758193027a07943bf896c8f6f23bc22b895f059211744be871912b224dc10d80c71342260c31280e5265e041c4d8879f0f4e14b442088a51a724974ae2898f099626a23d9cdef1cf51dfe11f823b047a082410592b08e3303dc31d96108df759dc463467d8d5224ba322c0d92d2516068268f5706123f4a2bfc0d9260d15e632b85e68ae31d7ca464093836e024a292c637058d148e1ae8d1289f308649cb8515102621e495744658e9a1d1c97a837e87730ee44208853087a1d04a66440b82e21ed440381910f2604f49c242e384ca158c171440987b6165c01d832d2b6a51e43f243a3895e49da1d0c37f06f60e7e3018c94873b2b643098ada8727158466e4113a7ea044c897806f00da237a1c1cc43162a143c61e41fb8b5a163c2ea41c98ea61d2437141a58d5a1712077cc37185a30d48b38c2a81bb0814b074097803a1c2438685da812b143428b851318c5024e11f823d0e1e0e0a017c4db239d00960128e3707ba4082012c3db07b2390a00ec98d004a25a407781a5005e0e7400e83a306c658ac0b08eea8057165c1d64025922a025c06e81a5135a0094110950b10ea21c4439887710fa1ed48be917711421d9c01581f903e607ec0b8817311165d9496488d50562496447b8a3b05360724b46877e8057088406e950b10ea1ed438c4025933a03bc01284cf08ca49a2012c0ef2e2e0bfc0d2802f004a007404a816508be024c2aa839f00560e4c29188ff2df6021c9a99759043e4b8a015c571003a0bfc04b829504b200ac2bf83a107464a3cb80829101b638121cfc09501de117c2aa9717081214942c0410384464ada068c7672739025eb5a84f901a203bc012801d099e025a068c01d2d6a03bc27c802f05fe05942aa84cf004a00ac1ce80d1136e26f448b814b073e102c043845f11e5034600e80ef005e0bfc0b28555099e5c5c08185250b0203442bc4581803a00bc17f8165073a0e8c50689211416283c0a5846b1e0a3c6424a8f1e8af3007401782ff02ca0e4c4c68523873a052c1cf840b010e24042358902881737e4700439f873a0e7c1d18e651e220f6c782439381de16042b8857f073a15e41cf83a3124a249c495846b0cfa399437097671b85040e00e80ef005e0bfc0b28555099e5c5c2c085710afe15e41d1845f072610240818925124e05346c6892b0a463cb4499410381de5c5c0d295cd028e102c3dc8a272df623fc29e8191010e5d643db8e01020653fa205c14701de5c5c32285230df628cc20589008df70e7c1d18d8d120611340438a1d077237ea322c39d0746380c7968644881303bc2678393003a00bc17f81652e2e06941d18a0d1242282c0b995cd028e36340c88a0f2e461ecc291840922ee1cec50b44f9933a1bec27c80dd0ece069448a8991131a05cc0a5939c8df7260406e863f07ae1bec233970f112e23c406e8767034a5894111887721c6238c08480e31231225e1eb889691c7088c04391d5254522f61ee8ff68df70b444ae4645810e242a06ec6450df626944b882d511e222f44c08915034a05c49a9821f0f6e)) (q (ReplayFast.packedGroup 6 0xe41088207075a084c6b68d2923ae36b41eb86bf258d084e37091d684230844644897519fa00e41d680951ad2084c2cd842f075632b494e8dcc842702541098d688423322404a8d69042235b41ef821388563622108c99d127908362b785e6840f084c1088207041a10c41eb895c8863081c1088213041a10c44aecdad1a9d10c6103821108620eb41098545041a150c6a783f51a8635448eb86bf12f910c64ba8ceb18f2084c10885410a8a081c1068d4f09aa32fca3b8d4900720eb435f843112ba445c6a88d451a8619841ed95e8886300e41d680951ad235b429b8d29193e4b1c21883df1a8526062cb899292eb25d4a63497dabb6196c330847f1a9125d64ba89650ea125a6152825092cb02542178d6892870ffc2f64751840e08340f180951ad21d443a585410a8635f249ec3d712d226046cd44278a82151437083fb09a1103614e878a875b35e44ca85410a8a0eb44a18d64875b25f469b83ad19da0c4c662812f05fe02546b48537277a328a1d6cd79081a328c2138d23046a0eb2213c2ff054609421d6c5430a8a2594a3883ad17f610346518d731ac2124c0918661073635b42c58d29131231943e7881b131e31fc01b893d1186004c6aa80ad084e35724c7c5430a8a2594a3883ad17f635842498661073635b417f91a324d635542b592371a5910362a1854512ca51c41d68bfb1ac2124c330839b1ada162c69482ff081a348c11a89890fa2206c8d18d55234e35ca4c4c5f91ae5103617f840d23463552206c5430a8a2594a3883ad17f6525c6ae80a5007a35846b6858b05fe50642068c7f053e4582206c93d1036150c2a2899512ca51c41d68bfb1ac2048c1cd82ff0ef608cc206833b056a487a4b2c97d1a6d0eb617f859f132a095c00a898900a605a492d89752346263c4d68d6118fe35546518d5912ca0e6c09184930b2e018c1d6881b29be0a7c69149ad932a25d46624995932a35024d2c027052125f64be830b1af125f616c897c933b02542158d6892fb26546a08cc512fa33b4b678bfa932b265417f899d1af20c4491a8cc493430054138499d932a2fec1888d7893330a6ca56499599da0c3c6bc499386163b5a4c8d12b10361fe4090866328ae165c895894b10420d649f7498f931e011401d8c72931f332401b8c82931b0a64a174669865a19a24c4c5450a8e16dc1ea4985823252824c1c59b061a50824c0cc8907b636224bed4c11af125e62dc85e892eb5b3c68c4971a936107a4b6c2b505420b5a4b4c5450a8e59d24b2cc7f07b635624b0c32b05f1257e0228157233a0ea24aec5450a8e0fc4b3a49538cc2198c4a98cf892ab198c4934953a91e33a24a8c7db23c1253e2e88afe929b163402283ae929744ac022944292930054b2c40958ea202543a595f489bf4d54395409589be02544a49498812b15042a18095129614142858b2a9297150c2a08095164e1444592494989be15042a1894916362c724a4c5410a8631424a3c0e50c4a184c8d249438dc2135226fc20d0a06081c0f381e5128651dc2a18d61085a10946aa8d5d1ae6122426f8c570e3e35e24a1c50329112506a9592aa927f05cc9ce493d80c2018c667472f8dfe1cba49dc0150ad60f4249bc52f273124ce3b092a28957233c40b88cb10ae2392232c35d08ca56241a68745095524c63ba84ab2d0924be00b9188925b0124985492ba9da473a1f0c3e1277107c6188818d03e111de091849108ed249e2cb84950e3e1e1c45c48ff91fe05ec2604925836e1c3ca35837f120e07ac9474923818e457a490c7972781247e35786e6923b1d9c325491981c624022ecc17102e6176248bd1772c6d245603d8dc6922317842ee802c921b143cb05490b836e1c3c99e848306fd241e05d8605051d09eeab382eb02f209ea482c6e507fe134a481cf5d06163cfa480c223247523fe25f91cf0d660be223cc12308f115ee2bd85b90b6e01fc01848fd8e061cb247dd33d08524a3a416c6f30a0e220c43892ae848708c4121470780ae4b522ecc82d2b69175e2ec855b0bad16ee2dd96148df7444489841778df605da00ec01d0e0d06c600e81b091f30074b4048f7803a4bb247ac01d2c4523ce00e93da91e30074b1648ef803a58ca476c01d2529176e00e85da81db007407648eb803a4dfa474c01d22d118be00e862e91c3007489048c7803a45ca0bcc01d02f1161600e90e080630074018402d803a161200dc02d0036059244bc3f10bd11ee634485110e491ede28a94808ae708742b947858cde40223b6c5972d791c66026825481e30074154871901e1019629d80648e870e1ca6d473b8eba5472377c221210118a610e92028ae71d84984452d84325552205c21d16190db611b87848667086439d432f843253da18bc62528f50b7e1ad8316855b0e1c9ac41a98352568a155c35b29c109ee3a683508047164c30a4007800e56ec01141038ece040a117d4d906b2102c43a4007800e008c0afc52d0e6500a63b692b8800f0db44b6823f047a008c8ff897502be0a5401480230e261c6411f8239045e08ec13d82ab1f0e3ccc16f82db055a18a47ca85950c36454444a800725ed0ab611f823b05563e1c16d802906d60da438c827b02be2664377853907120ab415985730fee1fd40ff83330e850ab611d8719005203ac11c8f3302be0a540118713047a0a9c7ca85950c36) (q (ReplayFast.packedGroup 6 0x332670482991c31268612990f30ad626820f8c03703e1228e301828c80cf228c0334cc58c06150a65fc18d1585283e04a8a0f0429328e3b886e32cba328a656d05320463c044c08fd6964f408c72283df209d28be7f9829b1f5510de5938437053628ba651c74d12f9327e0c086bb042a0de42a14c9996ee2b0c1ad8bd899132b2c517829d164d23de03f88f6990719b41934a61843e298263fc35914d131e653d8087174531de35a83509297126c4a544bb8976150a639c60700591c3605b82908e131c34384891098db2e3c37a8bd298cf167c8b546d18ec61b42631c7650eba319a2cdc5970b36575c7c14c619daa2ada62fc7530e921b9a58ac5430e962c52628c74d18a1315e5598b9f15e236545cc4c518c0e1ad2621ca6906aa295251fc01f147d30de33591c4986b08848da49c58eea2712616c09507a530ae393826c964f2c9c6f583df1d6d2ffe8798253002e528a5fece6f20e20f7c85d4bfba1e6094c00a8a2696571d541394b29843a086c53b4b279d5e3ad41ee8de8964b0d0c2a148ff83d623fa590c49706952c6e1a5849b21612c56384802c8d6f4b4c35b802c96271a7c1ab9464860f3b8c1838f431ef52c362be829094bb136c7de84d28e5308843944a598a2248fa1f0c6c707c1295e8d78dec8ceb007433a4a518cd6293e09a91c4949b316462f85151641292e59785111651292624d849920d91ae62dd83d08d6b1ae435a802c948f0074522c1b109fd290e148857d05f91806300854294833a54a6b41ed9e8207b41ef8dbc947f009c0c14a3d8cda435a51dc6d90dbe150a51bc6710e21284e7548a131d4128d605a80f894673fb482186c7208d28c690a8156945f425482f8e5107b2397221bce0d145e10dc70e4a2f87b20f6c70f4a2d895e0f3a372c8f10dc928660128a19202d0b96363858b05c907f650e874d03f90e8605983a1051528ae05880da94530e5c1cc9026944f15ac1394a258b825cca511c49520a128165028ea8944338fc50fc18d1df523ae35d8181131223aa50ec7690e59286e13988f702f20852474c74d0e8a1b920ecc1df03b208522adc03b00c2156a3acc0b30eb24c822adc08b293a1e442ad94268eb302cc3ac81db00f223a250cd02d07be38e250bcff506263ba2509c3df1bcd2846257903c941f12dc1e74a0d8b1a5162505c01913e128261888f5c940b1b1c7564a03825e00c208ac115021a0852500ca011406295c0a68a52940705240a58a5c94032964543814714bd27fe2c284c693fb06c427e49fb8042121a4fcc133030527de2cc8d2e93eb161426041d38bee074a4f9c313208d27c633682f889ef13dc4f7c601083d13d627a970493db0de414849eb803a13fa4f4c3790525025e04b8542884f029421343079dc60c4c1838fe693cf107427d49e58a2a141c58949e3a6de0f74a804903a8d656a2232d6c512063b0a175c2eb08c90e8e1f383a293c3150c04a8ee48a83145c2a049df81e20b1a4eec2b5120d1f261f583a28cd30c14334472780f201d410a40a98242198c18585972256252c40d882510421fe441387af1132515c17392c510324eac3498171033e4ab410c875d10261f140ff80a90821019e2cb80410cc60e5c090849b2256260418589cd1036208410c917f037a1fe444c945705ce1a4c0b886f50eba1c9c86d88ad29be019c3e444778cc211da4edc42b204527662c590ea811f01bc04789d580da1d624e9d461090527462cb9224939f0c2ca2b49cd893620648ce802a9397009c0b249c983aa08521a5c34b13923c7c24a8f04939312242458f0e938f02dc10a49c58d6253aa48ac22724411bae35784cd0dd5025604a891493870254985492d812a24b22ddc0950b75044e04a811285ef025417b49bd812a55124dbc0952de126d604a96ca93630254a824619812a18624d6c0952b19267604a93c28c73025431c4995812a572a4c9c0952c75263e04a8da693130254ac8466b812a19aa4bec0952b3125d604a8e108b6b02542da4965812a4682376c0950dd919b604a866c92bb02549b348e9812a23a209ac0950269254e04a930c927b02549734905812a4b3a46fc09524010b1604a82c48eb3025446f4755812a47323a8c09523151d2e04a91648a8f02548894545812a44522a1c0950eb1085604a82148a831d74aa34537812a19aca5b443191e21b9a1d6c09503aa446a108c095122a0f42001c00d0006032a103c11f037a055a04ac905012a0f5c10883a50a8e1514103946d1b3634043a84095840e10c448283ef0806366c6b683ad1b7202542a08dd0812b02546b48537085e32b22a0c211091e16345fe882510421ebc44c8754875b10c41038905080635b41f78d9b18da084404083ad0a8215142a1846928ee523c6e88cd51a76011424d8bfd0e96198c40d88251042576c3fc87af11321b1c032945710324dac0b8821918c2455c0ca49058862100410347558422126c02283ad012a35a42a08543224e36d4a424751930a35b23a5c211291e37444c08d3a886349241034427a29a00fc9df42138aee15bc2f44211933a081c2a0854529723622103c2070a8208441a9874b0a8a1d5448291d6840f25d41098207042210c4677842712ca326429b813d0ea110c64b289750426326463b8211040e0eb421886bf0dc235b429b8d0907be254c24d95e28863475c108421398fe) (ReplayFast.packedGroup 6 0x2a94561972915693c260288eeb02b6033c0184f07a38e08048dd4f05856a50b235ec5430b761af20dcc01f03721c9a777c28905ad18c64e993c884eb18c415a82eb19d609d2517ca2f1d353baeaa79105025a04ac08a93209dcf04cc17e49bb80ae586a34ac9bb0ed25cea347c3f71bb9157e34a855f0d1d3b269be910d1a7d2436309875f1219210e16794ec862f0c5c22c8842955f03948544317862e2abc39d8fec8a8b04342a24df1a986432a557c3171fda579c5578df113ae2bac5568b6b02c6052477d4df19dce579a557c3171fda2abc77389d7154a2b046f8814d156d37c67648df11e4e589c7bd4df18d8e37c4879816900aa3c8a764c30f1d913b9e76f8c98955f0c5c7f6835b155e275c57f814702c63bea764c1631e4d37c618781631d912abe557835b1932184c3948bba98af34fc07292b4955f2f441ad8abc86af315c5608357155d315e1ad8df0862f1ba442185c70bc6315c7738b71137e1dd43968b73155a2ddc30983171dc7112c5b44ee1ad52058a76fc613208939ce15c958e98af2ccc62b81691ce63d2274acb3d15ce542459d4e73966626fc62f900f1f920c4c777812f0eea25d44f8484390863b8c4218b331fda315e74a87752e8d210e62b85031dd6210c5ba8b7116ce2ab43b28221245e21dc8718e7308c23c12739caad16e208845b38b750bda2dcc6fc8e6d2b8e021c3138a67059a2d2a421ceeb1fda3b5c76f8e7308c23b845608abd14aa0d5c1118843155d39ce7758fed1dae17b47398ac1157e174485e830f06225bacb138f229ce73bac2f68fed1dbe3b5c1ad8ee11be239cc8cd90f304a60b3472c80150ad65a241e94f0594ce0b3c04390df16953bae62b89bf0dd2171c7758b711e0a195c5b94f058a0657043098a1d16ed3bae3748ee782d239ce7398fec9d6b3ad45b34ee38e7638ccb458b471672118455385ed20152ae631394b490871d94167844f2d122aac55a884315713b861ad8c789dbf39c418783111c1e589c6ff4ed79bf62e8a75bc5b70bd13ad6559835516f13a5655483551669315e7f68e951d6a466c879825104a605a400a80550ad607a4399843318ae10fc20b8e59070630e485c4eb59ce62dd475a865714653ad62f68df920853a567f68eb5166626fc62f8e950eea0e4410282010dce1aac37496a90cae25d40b48ddd05ae393c0748993058e347c944809a9d6b1ba40b48e729d2b1184b5785ed1d2a466c879825104a6005402a856b03d2114462bc3d11cb2315a74ad6af1fda11842f68e7314662dd2739d6e91ea9285e50b8f469ccf04cc17d4e659d363d1c14e8ff29cc34cf40f5966c9cbb1c241be4e578242048c7f04e51ab9e413a727d0451e2a3a92718c04b03ba075c4e14e2f899a587270fc48306953876b3685349b5b08246d644fd803a13f2628c75318a1386e5ba8b6306b22ab2708d69709a92c8602292229637151c0b2434b96360d2c24c8b209c1b1ac437144f5957a13d45524dfb96ce0d6c55944f5955a2ac42a88ac2826f13d46a84133826e04cc10a4df996ea584c5b34df186aa2e126a0d17b233e4df239dcb4729aa2aa2300c76f1a8117f62fe86008c7322dc456873a858b18e4a6982c4932725d4595464d8c9a264a478c8f113751dce3b995289bdf081422444f995662e7c5788ba509f22e224c8c49b132137ae1b9940505f9378e5e08bad179e210c5ae4ddd8aea15b42f44d598c0635641484dd7adba41ba6e8c1ad1aa9373e3a687450dc537369f1966d2929333e2aa8cce841b15dc1064489891242aa6e3c6272ba1370e8368d211ee936f659e8b4915522d1c59a957f15cd253e4a78afc8d6b1ad44764db9a24656a44954db7803247626dad0471df612648204dad8406078a04bc771012d023e00f808e93230c2c4c841f1892607c26d3c5172a8512ae28584aa8227100408947b98ec21ee26cdc221299535ce3ae8d7291f3001c47c49cd808a2732103c03d040d26362ca898c9b1b23d4b14499980822662631c2a32af1279e3b18c62836b06d44f34d898eca47da498c361126134663388d189afb17042a14065900201926bcc03b1fc5239e1c488e69ae70d64abe4d6d870e4fea055c23501551bbe3b286ee8fdf0a6c3f74d698d7653c21d4c04528860ea26b2d06d20e612647834d61a8d651c2639c00718e52c862468b2120d535762ba801f04e123b6ab288ec9417282c12b40ed800e03b26acc375064d31ce3178c7291e723cc8f44d55816e0a4a58dd0b116363ca2077c0ef181d354609a89b49a9f1d84ad5922e8d6f1adc2a14d4980aa0c748794d45962a0bf26a1c72704e11a163b286852ac647da6a0c7030a8534ee0ad815d006134de24d8493203534be3428b3c97f32c7ca76937297eb1dc432886d7012d24ae4958b1e960f2fd45838bf897373e7c85b8f7519ba41b20bbcb8916f22e745cd8177173134b65d28b9f0a2a2bc2694d38115e9348e10480bd02f134661bb813705f90a5e7da8ea7052e3d5a51fca3f0429281e50383269a132acc5d28b7916ce2e7c5cc81712949340642b928a99fb151c0b04cf98a2614445804cef8cfe2e624c9c9932c7a00b2174c12905d127967ac82991f6d0e0e1c189e52b362c622e9c5ad0ba65122676cf3305323e12675c015003e4c0412a4ce98ad615d4ac3825499bb011cb6a4cd585363eda667c02f09b1)))) (q (q (ReplayFast.packedGroup 6 0x1b26111821d14a50df645986c8804744fc01141b383660df4178838100620824105807e948f19ac23f4a2194420c3c1828e06944338a41808e1492db411c80e848f207500b6142802c91e32dc45bb8aeb229e2d92419c32327ee0ca21abc3571c351f5615283288e233fac3c58f468ddf001c58a874d18e619b41be46e781f2151a0dcc02103711aae53680c715e11a9e30187108c8f2e84271c613174911e6abf8ba288db1d546a142758bbe09d21f1c13305f10f2622b85ec804f1fb401343b39db239fc14d8f00862f1d343558c7284d70f2403f42458b6e30b2013c3e30dd2156c1f18027062e2d0c5548b45168e14e43b3824516721744a6b900b1cda21c4a67968b05d63dc41668b3716922cc4b4486272ada2cfa122c02716862aa4110855b168a1d9c29c8317048a533c1758b3704d63dc41668b4916625a243138b3f0d3a4e9c977426b8ab6009c5a28aa916860f8c531962510ea21c442b884108f210148cd802715520914a67831705d62cdc23680271686156c5a28a632c4a21d442b8aa9299e21c44208479239e2cfc1f1840504420b5c134826b12b20ec421083b308562cf45238d0d168111b60138aa9048a533c2ad8b4514c62d0cb12887510ae21c44208479239e2cfc18b82eb07c60bfc5a18b4514c6589443a88572a1a327434e887110ee228459b87670a720b5c15484e30b92173c420895b12ae112c3ea8b3d167619042369263274e5692271cf771cda3e8432385950072020c87a424588b6156c0138b4515522d0c1f18a632c4a21d44388857108209148cd840508f30edca868d3f167e0f1459d4245804e2d0c2ad8b4514c65894438884110ea22dc5548e3301060f8c80585cf0b92352c1eb82210ece14e418b82ff1e9209143e9877d10921a9c1f29003078251440b9936d193a1bbc49f80e524c61e3433084e308f11a9e1eb831705fe3c522adc3e30dd2156a2dfc6a726a1156e2308027059e1164b458b431552298c7c08b4716625364071923887c7171c013855b0cae16fc1d28b3916862aa45a282210ece154c4b6887510660f8c228968a8b7f156c37384510ab61b9c08b8657004e171c4b685be8dcf195c1098ddd0bda009c003831705fe5a2c16b84671c961dd4b15863b0dce1cd421184171cd6288470796170b3e37fc4788497160d2886b2192d11cc6477c6ff46e78bda0bfc2db85e90b3e1b9c7388e0f0d5e349c1e9848f004230dc731496d96862d1459d822124bd23ae5a18e95168916fe5668acf15921d9c312864b1bea22922adc0270b8e2d0c55482210cae2d14a85887711422474190c62508962cea09bc1370429009e01386e9004e0c847f6855b1c9e1a54b0b904514424e0a2adc317004e45bc789916f022e58ac8f1832884f752d431287e684eb51841e691830b7e0d3a013c317004e3a7413a80fb0ab625b48cd8a5711d6156c4b6919b04ea03ec52b95dd1f22410c71f901d07be09ea52bce33201640347fd8f8b00c25774b5d4275862e156c013896d06420b5c1548e9d233609d427c88eb97fa23aa27cd59f09f123ae85d8e6f20e23e8c2c6827a89f357748218f911c7e34f43f288231162407213dd355116109d6719900b1ff61e3c7c54027822e25b42ad832105ae009c13a82bb057a014c8cd823906420c5c233842f084a112439987f300fa49dc175913b11d60b64113959f09f109d6013832105ae25b42ad831704ea0c8413d8d130e920b1c07b846684f732a405782c70c76119a13ad16b1fda15b4029919b047202cc6318d1f04ea09ec72c8eb2804f25b48cd855b080a009c90987f3208a466c8b5856b00a608e41908317089610bc86a8733227623ac18e82272dbe3c3c3098bd3160236545de4027862e0c844b6919b0ab6101413a82d700a610bc0138d13044e5bcc3a489de804f156c8cd8321062e101413a82d722d615bc2b58053195203a401380af21aa0b1ca30874f11c23bac1924275a2d615b42b58053047209d40598c63242e347c689822712ba09ec868807b0b0a27e24b6ce4f0ab610b418b82ff2b3e58223ead0bb1cde3e8c7bc88630faa34f22adc3210bda116c190905912da319c88080170b3e3fb48fa9617233617b41eb82d705523c64148891514ae407471f8f91143e156c0638aa494af37b452b8e9092db0c842f683f71c9e045c18b832112da17b41eb82ff280e40724b6c3211ef225b47894b9b8c762e6a4b6cf610b26383c16b82a90bda0f5c4b68f3907da3da4619d13127ca1f92190c6570dd20c5c61983211d3b0a3478c43219866195c190831708b23c6431f919b1d3a567c16793c505d63ace7888ab29d3b38cc8058ffb07be3e2c8058e9d2dae3fea619c32122d615ac32b919b08b219647598e5918653ace32c8d131d071184074844f07a130ce05f84611a2610bc2278733146630ca52bceb314ae3a0c75f849b27413c66752904505363eca619cc33188e3104549935d162d3c567a494071ff50c861908317051a3c4e7aa904505323eca190c3211c9d3c2670783dd1ed12e6e07b82c6864310b42308777062e344c227842f0ca6116432b80e9000e0e441018b9b0b461cc48f68f090e0a231c1a783210b8a4f2426183ce97371ddc689842f08b2195c31f959f17353c465bc835917452e6e6968b9a9abb4af4016428d856a3c14175828d1aba0a2a787cabd14aa) (ReplayFast.packedGroup 6 0x2b227f2d33d08461402521c0b702660dcc5214b25857a2c92586c0b706e62c347334fdd9c36131a565c13315953dde18590509e135a3c784907d0b2241ea784c5890b1641fa712c5910c3644fc8954335866a2cca565c3e32aea27c24b8c69715960c3c6f647878b2e1e1a05cc139017213cc4b843099ff60c247f28f7686133c241848e2507ba3f72713ce271cf53f7e7b5909706123f7a7f2c3091fc92a9e5a38aa7167137ae10a81331bd53c3e787906f129d109e81a904f1eb2109c75450758c8253f2838cb490a2a2d0a837c50f0a2a2f1a802d0051f022af229bce312455121e29b9523090d41b68b1833f2cd941ae8128fcb06163bca834c7610aa5419e5a08b430a0e2d22529c2991f5d1f2e10f87ca84231cb452982109bbf01046ef48ffa39e23fa82ac0af01f13c2e45e954e9d2b1bd491f4335966e2d2459a8335168d35f65b48b711d2a2ab26a5c395072e4152627c5390a7a14fc6274c6998d2352c5e94d558eba1c8251fc26f0b7a465c6be45c58526355405a8a3e803b150c2e2801c9ca7059496a902698473c2c7294b2f8ec61d7c5974a0994123fba610d1050dce058260fcc1f1846309c2858c20a0cb015cadf50638cb611fa6f8cdf10619251e3af8946986b0d6c61a4f9f800e3e7a7fec12d2cd137ae05b8dea884f0a742134e6380ea3ff24f3c54913cd280e32b8e62858717fc16144f7817213da11fc23f140502a624d80a886631cf41984065808a0192684ceb51a11286e11d8a1a84bf0c2c12f5061843649fa416c53b1059278e3b289e2875b08041d6505f872e48da82ec6210c461f4260fcc1f1835415e5e5850917a140ee7398f4a9d8322642af49eb93d615bc8e540bd8412083c05e4ebba2b63902742ce851d82124c75d4a05940a3a6a814c8bd2191409e09584c69e4f04bc793501ba2761352793d4c91e4e0bd2807c52f03d14036567834ca0172f447e3cb8106b22af27a5c9a50a8539de1f587348d93088436442c3858654fa47bd0cd21a623dc0f34a179e961e2c7ff4a099eae0c3c826430d942e0c345048ec29c371d1c70d4d6d81c635b2186c30d061e3c0a724ce491ced24164828fc6a01304cc17a50059f021b224f9cefb13e63d523ffc69d02e61ffc256500394ee29d446c8a6aa0033c8485c8493214d27aea3981af13d53ff6160826c9ff7574c7384ff9a05240727fbc0191fcf51142bb944c9ef312647bc4137896612c409b4fe38b1a4c4a30ec69f02e218727becf7d1a5106e60dc82709fc329a4535833514f93f26812902f07b6391a7c7cf8f03d13f161ba86a09f3741848ae8f9a9f631c241bf4fab82ba16147a04f9f91de3dc2634ccf91a5129367cf90469497293452585130a2e31a2117c221045d3e863138c029f3f3bec1858fd08d9b1d9436644bb8cd612ea7cec31b2cd93e660f391b91aa93bc67aa8ef120393e3e0b2812d03cd37ce01d80451be53e2e2418f15064d3e167a0894893d7472ca39857713d53e0e24b84951e053de624a8ef29eeb3c0c24b90249ee3082c10281e286a3272c0b28179025e0d427b4c33d067e0ddcb8282149ec33a448cb4a078c4e221a0d4c1a9140d31ae5618abb0a0e2af24f3c9e70ec21d9c6354f4984465c926b0cd6122852d4e313862516a53d1622b84d49e870aec1a08f4183ba075c10a4f3986c2136a719cb1f1c66448a4e5c01713953cd658f8e3326e512ee8ef84ed09763c5205ec0bd0b093ca67a68fcb06124092793c67126c90dde10a83771ccd3c8e38191549e3f133c26583ce9e3711945b54f158cd6472a788ce41203e0f7c8244f0fa6ea2f5a785d0b31e1511e65bc8ba515e211e4559448989125c22785d069091641f2511ca232041394e8619075091e42b2724d1ef1c92122c7294c1f983e141c60c4dff82c61192244c489092a37fa244c48920e5308e2828511184534a66948bb69d3b5b0c77e4e9584425c92748c1af09f539be38282f69c6738ccad44e6b83d246e4a614e6387fe07ba725c3df0f1538cea3591428f970e243e54d418ebe3502716d575190538a68238fd106123d5270dc74d0ea61ada707c2d10131381e5cd87f30e6937fe24590649207240c9e44df59eae3b0c0e38e88960f07244f884648c2f2c1c30b49b99372481c78d848f1e1537b6a7395eb20c20f7483e4d95aa0e3eda4f6c0b713d926963018375134a26726aed5412a5a2dd26a5c51715f5248e11189228d571aac59c4d438bf217dc7d84905920a0c441828edc920b3c0c1818fd8805b24140168d42918f011401d8df68423231c39640f3812a085410880f30061271e05a89c69a8724146ae48bd803252ea350c12f131d1a5e45e86970d41008e24a871f0045156e22e855a9a4f06bc8cb4d23956e2dec1ac8bba8cfb2cd45a48b37167a2d0433e8b3e8ddb56f43764d0d83ca10bc0f14bdd810e088c91c94d68ab7195c2ad87712d591a9e1ba86a68d5b45ec5ee8108862f1ab418b4cc999923912674c9070865025e3b88007012e263a662d46109a5008e01188b88df729dc52d8a7d0ae629aa1dfc6fb077d32766628d1e98e733a41e848bd9ffa22f47164bfd8bf2508a2adc2d308b2136c2ad4b07a27e0eaa567c20f1a452b36336832490172d1c5a18aa915ce2d244058b3495933ebc14d902294af0154b2f42598ade0962529c74d0b890e4e1d583931419)) (q (ReplayFast.packedGroup 6 0x176c2879086a36b0124b1051af8c321d4401351a580c64f749dc46758d6619d28d0c1e915cd437e2c28fdc9e1708dc9fc4dd9854a3c2c4b4831f054a07540ed90df2341130601880950b0a376426051a1925a009a86fc969063e0a9486f834994720b5a0bec17d069146762ad82d6a1bf25a4b15800712d207540ed805121be23bc10a8585231b3d1426b50df8166001c4b481db03aa23bc10a831d063e437c163916d0ad653cc89d962b23171fb426a50df816625a40ad831f054a014415e90dea3130784399518595862e1c1ac8bd8a2130a8496582c90525437e6898a390e92437a7f7cff51fde1c7c7f946f9a2125122170c6f905c24c7a8c1c0412635460624b9173808a055c8ce83aea2e3347c38681e2a2d302d416190a90ea1459e0d68f2706f5459615c863ca2bf165c34943e38cda0f8a747cf95053a3a3a0d8c1b10909456e1868b74a2b34564a9c8aeaa2b3051cabd5157843255ca42cc38510b145562cf897894271d343a387551425450e36c84d6867f1d1c19f89f0a2831dd41b09746a27b23d40fe48598dfa14ec42c5135854a0c641284ec1a2560c447608820959f2b3c628834e93a3126c4e8512f8622252a2ccc5990072500a893c35d23a101c6038913ca0530facb6645458a8a40a20b3c11b02cd44861ff80269d6f167c75b4dc18552370288ec29f2335446e2cf85b707e2517a88ac3d724910eb68a0806d002a0eb40ed88dea17b04649f950739ce241cc1ef90bc9bbf0eac4588ddea2275184a7695b6a2230fac26d510da4ca4652885c26905f943d69f18432a1d7189caa948f5800e23d2870c59d12f1437e4ef82d6a1ab1134a4a472f8e5e477a867d605075d430e96e809291ef001c47b45318a621cca2edc03f27b21d6227fc5db1b9d130626284c10e8e1d3427f89b4981718943138c0aa12b471424441a98a4606a2848cb9b08cd3da610581ad21210f8e7b483e29a5715bc2b58d2aa05707a47378ae69e3f07ac99e934a9e1f06849294d9b843e251a644c4ed1aa124ce23080988eaf1d843ab8932946321dc0fc9260910b198c0908a3090bb05c41aa8d9a90ab4a843abc1f925310ee6072917b07721e7a15fc2bf0ead07de34e86f308d64e2442a885710ba22140fb9240935b087c043917081a3034464440eda19a058a068c31f01a2045c1b1835d05a23c3c69c8e4f21750346068813d06a6140c6448363063e26b40ad81e101da05ac22f82d11e3e393c5a38b431a5e2aa278fcc8906c63c3e22f96009d9b3c3c3b38ecc9e1f2f3c3b18bd09a5f08849138190935b034411589ad02c13226068822b02ca26b6087854688ab03441158b1a86f326b41bc80b70bfe50a2068c45500a20154727845b05a20b3409e835308c22aa45a28b311672189c22f8b4304420344ae38171168e0d8459a44559e1e116c168804b059a015c00a813d06a611840f78c8915522d145988b391666189c6978361166a05c40688b4308aa3c7c50c4d2f96722d1c2308b451a5e5612644c46108b607bc168838d0096014402a8057002e005409e83532be20d8422f8451059a40ac64486b921523812815c46115662e845bc8b9f02e20342787c45b05a20144166805506c60574af884611c9e2a9c59e845f20553aee854854291eb23d450e427f8bf209fa716c04129624b024ffc6af13fd34a614a80268d1b17243464c6998d234a270dd53b08b241624a0c38501c625026cad0e5020933ae04c802698e7125ca194759807e091a160c2c10eb1289654980c7162d274e32b89429207274c48149b78616519a326c2b5051a4c0a25fc21b128d02f670d864d097e02f40bd89b694270d0c137422f973e2acc5d1822f16f1202e5d28b990a162e72213c727144904ce1ae845108be116c11582cd022e04cc168810f1426109cb7284db278a202a509d0a109b6202e86790c2884f1184213919b1b2a28645098ceb18e5109e2308aa715ce2d0c5a28b3120e25da2099c117059a08ac22882ff08c20c9c168810f071a04cc84a8e2d05fa5b94213810f05b2114422f845b08c2202c7028e4f148636545078c889017117c4054427821e0b64228845f08b610ac210933110163814521846101f6393c5078d95084e3c3c75d442781f6109a867c4db1e31432626d956f09a9430e2308aa7208542ee59a8b47155208bc5a14cd599aa413a85bc4db1cd942ce723902507be4142858c28f0516180c86750ad8c4e5612854c603051d429e86991b9135939be77d8ea5038e4102333c7410ccd1da63b481971cde2872852c019250d428e03d8182a14336b44d68dad12b92c3619e8b0ca1372c7c0c08b0d961a085284cc4b3149d1a9e33686a70a8527ee4fd83d4a12f16b413240ed81da3d0284ace2d0351424e39e86caa1231c3416350878b2a4564a0a50858b760f4a82bcb1f27260f524f4d05715fd1b468fc86d0816f02dcb82860313d142061e783cd002a586283fc0a527f9253e4a78af0a0fb17e4712507ba0fe39f41ed9098a0572b9c5a28b431662144cbb44c01ad2e44ea2cdd52f18022f8a12cc01904b108ee2cd918480fb08ec03e80309d7740ac8248ebb1ead41e6a3596e50a6936563238d949fd71ccc8ff95e09b2b2bc45d08b971b2a2e7a172cf8d204a3f2c1728fea9ff749545a04fe588561cca6cac21d2e492b263878fe494272c9c509829b1b2a) (q (ReplayFast.packedGroup 6 0x5254ba184328b5f4cb478c41df8f0e00aa001c31f00063c02093c3fb210504962c886932432469a056c29f236d000e00182a5015a000c18f8f0306323b7433182ff23363bcc4638927159502b60018053063e3c0c18c8edd0cc608dc056859106ba04940938ef70732077c880920b1dfe3b442d691510e3e2b2a0efc2a50005049e2128002824b000c18f85f10bf23b6415181de8007000c924831f0006100477d406987f2420a001c31f1cfe3c0c18c8edd0cc608dc0568591024a3b642fc80031de6049c2fc85af1dfe01a476885ad0fa20e642108ef68b5f0fdc1b196c8824f223c464812680d3223413e82a929da3bd41cb85ab18c9000e18f8e7f024a3b646fb80351e060c6476e8663015a0bfc493800306d60da405185911982330c2d780691af116be1ef871880d303fc07e80a30b220e542fc80350cc608dc45888db1c5a185c40d871b039a417444687bd04fa45f43c688830cca01a42d74125863e39fc6fb80351e060c6476e8663015a164417f8277024a447477989270006193414f8ed1236e4f1477b82a90bee02944f180fb01fe4e1c46d934d1c59278e65d8718824f10ac77e4125863e0d9c001911d1de5000e18f8e7f1bee00d478183191dba198c6608cc3015a164417f83a5124e000c39591a71bbe3bfc98783db22363bd2001c81b104a1fe43ce82e7001a04940018127258203f407f9282815b0c7c05687199dfe280c77d40ad863e3c0c18c8edd0cc608dc056829505fe278c6fb87190ada28340efc1df1a3d283618f82ff1e0602b418c8edd046e198c4f18df7223a3bcc2c88e7f0082283488a83aa941b0c7c17f8f03015a0c6476e82370cc6278c6fb864d1da216b488e8ef3072a164440d88210fa22264306915f265a4c3a4f1c64d1da216b488e8ef300760f7c4f186132da9230e3499219118527ee08c892e83bf0c7c0888c63035a59fc0ef892c93c70f7c01d868d141902b618f83b3052a3c0c2c8831905fe466c633916b1dfe15ac2b789e3046a17e47798edd072a198c56e8df7118e249c77e80ad1186206c3e885ad0b563b4477a835d0fe502b677983df072a17e411a8f030b224c3c2478ef908523bdc056947f1036209c3e893d3082616ac26e843513f63bd256ecef3072a3c0c17f91271da216b463288a914a62b2e2178efc94a7164424a871f0d25278e18f8ed88d1b0e542c8860b0e56206c41087d111321a3249dc0612d7524961a08c2a8bb32ddc3098b32893b3dc4850445194a63d32115c1f310e645dc97e410f84ee51aa075c45b005f03ac01796af08be0b4406882cd045600bc3ba846108a2043c1b08acb093a2d9c2328ba116a62acc59c81170bb2191cadd96e522b2424a2eccab32ba22e7a24ec0d1059a08ac017877508c2114408783611596045c08c82d10bb22ccc5568b69093a38145b18171169609dc85092cd15d61fdc10c915727be2d940d0892516dd12768cd816909391766232919b02d243cc12980150ad60f4450c449da60643cc129893b086d03ae8eb802f88be0b34230849d16ba12742308bd5093a11845e785d929b221c44208875116e1ed41108765093a03ac22882cd08c22eb46f19293076e278c0178b828bb312742308abe893b03ac24e85d10ec611441668b532b8a227c4528857116e211456e8bab157a2d6ca87950125262efc2ec8b8095bb0b342288b532b8a226c8be82d12b8e0884af78aa915562ad48ec95c91561127607596c908a2045c08c82cd05a211846058ac11d9a2f445d78b4716be0884a6b955310e245f442092cd252609dc1db83dd093a466c21b45d9876e00ba075c2d1059a2fac56e8451059a2e7c5d18539172e2d44559838901d60884a6c887122fa210492392cd252609dc13c85d917121e340cc91ba95bb0b442308add059a191c5f54add88a2045c16682d108c22b746228c0918822b7c6238bed1816495c1108c2f24a2140c28a92cb162d2b765d282d1059a371c2308b9f174247bc4528879211653642888adca3df23545a851dd82d21b8a5f5c46117d22b1c5f58bdb154e43ae11090ea9b8f11845f48ac717d6371c5ed51d9822e046416891d9071a1dd426d8026a3b3344c0688914a3af0d8cb5751d58c4e0aca849c29521e6094c88180170ada0a441d947378e6e424a8e6c0a30b260e542fc81c3037a00d446d8617116235e43af881b01fa223413e86270c9622940ff811d00be537a8b2c1171bb143c687882609e170e6c78541d38b2a074a854c5ff22c93c3e2c9914a8ceb143478745838b0619d24d2c7451349403685492849f6314448e6433f8ea60cfa085c0750215352e1cc8d4a9393076c4e44b0785fe2c1a0d9c0070365019624d8064872716241c94351aaca403200dc01b06a1185e2c98616805b001c016482d8ec220b2338c0071f610dde33883768ceb15dc33a49a58e9e269272ec0071cb919162948644a3a321c48be887d07121f1c159816b25c9473611092ae9d9f136c6754ecb94624a8275ec05721d13a163b1875f188d3a067428e811e06123475e4e81891612647404dfd891637f2763cecb1d8e3b3c2468f729d8f122c24c8ec693f712bc4fd45ef84f217ba8dec2a1242d421e030803b0b261cac1ef85ad10365b54a4e84390e3a43b4321821f27e25122619c3db1865193614f864c8bb70a74a2d41d3814a50540e985f7053a) (ReplayFast.packedGroup 6 0x10842158db5205e40e45148063079104760488e4681171cac4128795103643b41ef85ad00c234f4a248fe3274235b404540c387be5b52054ceab038e412a01ec0bd0122000c18c90831e1202a4061803d1c6e04cc80f8fcb204640948108423046e04843319019073202942fb93251f1a055c41f87cf289e16ac21a811c82af048411b88010026273c031832b0fe6405a099d0830152030c80f9083018610bc750403d807a00dc1e3842f1c9904762ef90168187000c04880bd0152030c18c90830239047e3d7879d029e004c04180c8823b414c7ec8121046e01141ca8f09023a413421190b31d5a391c81c96db014a206c4128013104e0184031944f1f2e40bc21a85de823b10bc82640c3872a02a405e90831e12000c17f849b2256206c41288210ff21ebc44c80c3017e10bc212811d046e04843318819139e26dc9d5894b22be359c824903320961a7c36282190bee5b042e587d0823b0c647e940c3800644ac41287af0632030c40c8e970006126c89588250f5e0bfc0228157001a20640a9879d01220c640648e23010e2e62061c0032256208444c882510361fe424d8045072a02a405e90831e12024418c831f05fe030c7eb82370242198c4db93ab1296457c2b98e451d562c9c35f81c50266560454840c385fe0c7c18c8003012202f484180a9023e108c784835301863a5c001912b104a1e7440d88270936011405480bd21063c24048831905fe06f40e18d351c4634cc7ea8fcf07be02942fb93fd0196031c07e8e2509c61c541d491eb023a447a271c045072a04fc4bd81c48197032c49d829b039f3e1c3268fa8818744ac4108899104a206c3fc849b008a0e5411b81210cc6273c4db93ab1296457c1c3869f043205c438d84e30c1a1f440e780c30536097cb5292ac839f067c0e78ca11d52172e3de84e98b4e4e9a271c71b0432067c27181cf19423aa475187bd20ea51a2271c2190dea067c3ce839509c603040e2801318fa38ec72180e1235a1904a3444e3833e032c9f39455013e4ab46ad952a838b03040418012823f44ac412879d0f5e206c3fc8045072a10cc7e98121103226dc4a591f306ce3a9c82580ad1f6a0a6c9f3808329bd02a605e90831e1202440018319063e0bfc28180a9038a16bc0f48433080e138c24b83af2302209441081210246047c3d7889910d63f640a98fd70e3e294c28e855f0a3e197c27492fb29b1138e2818733204a408c38f8b00838b02a48418425017a3c24048800306320c7c0e284e320463f5c59389cc838b0bfc7ec90b3204a04847c18b208153140c3999083017a02440018319063e0bfc0dd81bf038e07143c28425015242cc8129053207201147c188b910360a9408b8827195202749fe850f174902a605e8f090122000c18c82ff06a612642718e452046413c81b8d6f1fae35c45938037072a5b6c4c080a9046e048433195db1036061407388c30d8a1b0487687f90f7e1c5c47389cf100e34f419b44e38a061ccc05e809100060c6438f85cb1c463f2c7e78fd5006e17dc1ef802309c638922e5c71f0a061ccc05e8f0900060bfc11b866311a622a445788ab10462244895902120320e642fb91190fa2185431f85cb0c8d1e160e385af1d423ab475589551d2d179e82481c71d5102f632b80bc8b5f00f41e340bd817a16dc2cf90fc81ab03548b540bd8b3e45b405e83f721050f26052942a878f00dc0228de886d734dc8f240bd8cae02f211cc7851da902f61b185af0b3e179c2f6955d041a41641e483c70b8e000c18f823906a628344a1845b08962924126838b071a0a7c16485b5017a293c2438ed506d62bd2527c36b15ea3b54276887a86d739bc28187851daa0dac6304a4984aa005c1488f1911d5283611381e292bf5adc45f9500902b1d9c9ad45af8bda0c64b3683c706f61acc1e4831f0b5d1ace219844b292916be48a91c91c390f261b183c8878f195c1b1820b041208042cf85c7063e0d4c10685e7128617b41e3845b08ae112c5278ed518c216bc1c685b48b5f13dc219850306d70dac5dc8bb70442554c3a0881486d7316462e8c4b1a222a6a048d32d0b5e0b44048836b01310246506831f063216bc168892f1b6e01341c5809100da231c04c800305fe08e40dd86452ebe4cb435983d707f2395c4af901c86d70fe42d7824f141a45b418f836b084639bc57a4a0d863e16bc1688099265a2832359c9951fd21acc3694a0d87f24c3a4f1d0010932123485548dbad463faa43dcd651492125c85c436b8b5e093c14a800306320c7c17f916d053e4c3c80e8395008a411c2cb912b10362094410881f111a1fe441387af0f3a22644488ea51fa241148188fb32782513c10394550242198cb6c8cd12756350c7129425014a21ec1b5821b02aa1a7c3af836d11cd185e08c8616918f01343c3c0732289185e1eb941d1ff116be2d78111265a0c7c8cd842f009a09542b792f11e12000c18c82ff0132464c6db83d7037659fc0d7848506961e1a2d7c31f063201348cd82550b5e445459c81190122016c6db856f25e23c24040800305fe4cb422b8617037607a47f48ed50f0f395c590901c8c2f3c24573930f1d4a411c7e8901d0cc6048411b803d072a5b6c1d4917f10361fe43bd89cf01822a0a2f8c459126516be9248119009a09542b6919b06320c7c49785af0522112cb3689152dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101c1318ed10c9a3b6413e914727ce50bc15480e30c4e05643af94ed05663bd48be9451278d098e1318eff05323b0c0308f010b26035473f88b1104a1e54128803b011a1c647748a1f07fe2ce414f84231e063b646658efc84c73c042c988b1103a1e0440d90ed0532098c76140d59e0251fc14c8ec304a23c042c9881d0f020352131c5ad26aa51248d98ee906561afc001836481ab45bc77f82a50102077c7818ee9004e035477a83eb1671094614c8ec31e02164c14a82630c9a3b641d9823522de077c1288eff1e063ba417f86c706de20743c085d70baa184c2b1868c86df51fc78042639da2098c061836f1dfd030e01d80c286df3b44131829505323b0c04080a70ab6009c1ff8ba084c7018414a82991d863c042c980eb0c7e22c440d90ed06de3ba426f8eff1df6167c16b82a904c60ffcb25436f80c20a5407580a71dfe370416b429986de3bfc395881d0f020f7ca038f0107d20a6476c8295007603ac2288ed1056a0b5c31f83930bae1a0478144518e5620743c0881b07be08c42c9839519ba16b484381fb0c1619ea1f4c36f1c963bfa1b7cefb04820e9432b8a0307fe0fa41b78efc87d303ac7808555085e119c73f84350846505477b91370fa50f2621782a6878f16742db83e90bd10ea61eb83df07b63bfc75b8ef486df3bcc7618f03061a3de4a19433781d60b5a18fcead1eba0a74829431995fa031c5a242c38e6e1c8a157c389140d0a8e2d686f884bf468c153420787ee16ca0efc00304a1073e1618eba829b2adc552814d155906fe0c681c702a5055e1cc80a510c904ce2c9829b21865092092d0f104f9047e2c69314823b04840a740e7860a4eaa06ac6c7288d032e47f8d60817b0d8413640a988a2408a053c00302d102465778af915ee236457d408b8006468a033c3ff1b0d01960c58185235901762c88663006e077c4e895db0e361c5440d805d103900f624d8045072a198c0908125234e252c8b9871b0e2a206c4108219037a1fe444c89cf136e4eac0b892ad0d3e2044409880f100e07fc4448337013e17cc12f400386a60bfc0018091017a00f41eb811d01525a3c03280670936011418c8d351faa34cc05385670cbe1974330808b0a061c7c011873324361d8c320888308b6115c4388a7d2c4a2f4a045ce231faa34d41eb96db104a1e743d7881b104e22340228fd3085e108c74b8fcf040e0294a2780cb27fa03fc272808b10c23e1c3fa864d248e09f47d440a786320d4c17f8003012202f401e83d7023a02a4b47806500ce3f54b6d881b093601144938fd31fa20e5421183eb1f9e3f342fb85ab20be319411981ce80cf5b6c41088991036209c40e80450cc6249c0338d67081e108c6ad40678936198c8af871527561d743fc89cf0d3e26040b889cd043226dc0cf839500ba390c033819506de1ec42748c6480bb27344c082190ff226dc0cf89cf0cc6048411b849b008a0e54033836f0bf21f4402e895f0b4e1d0a02ec05d014e1dea033c69f070e05c40908237008a0e544088813101e201c45b81ff1112337ca8080e70b4e19042f982af0c59019601e83d7017a02a4b4780032db6208444c881b0ff2047424d8045074a0e540488319063e0bfc6b88fd71ade39146568121139a198c4db93ab043206140dd915f06ce1d7408f878500ca3ee41518c631a3e15b406a406585fe0c64001809101520e9408e803d07ae3f5c4e68395008a02f4b4796db103635c46b78e4502421fe44db831f195a08640c2849b10422264331915f27561d7408f8785104a21244e7806700ca209c9e98425206d047e0cf93a511a2436c46794df00ba07fa033c9cd093611dca1b850f269e1f1446580671a0102a60549023015200f41fa9044815302a42818733023a000c24c803d063e1c7c08f940b03d22c8c0e383f51d49047e08e80a90e3e1644001849901220c6417f811f0f0a16bc4428fca823f000c05482ff0632024405e803d023a1c7c2c88499204238dc7e58037046e198c44288d3037622a480e845b084a0fac63190171a96350c9e540a98152502c217901e815302f4001811f0152179c21590208153047c0548091000604cc2d7901f1d42047418c8fcb0cc6000c0908237012238dc2c5803d084640641cc85f7014a4c947c681570f9e16ac80e83eb202d04ce01e831f07ea10ac73740a98006276c054411f823e00f41fa842b2081047e08e803d017a0244001831905fe3c242d78e371f96408c810901f1d4208dc0908663203a108c1f590191452405c2fb80a50b56047c3e7411d826640940df80bd02663c2400183191fb2048404882ff023a1e148c0411da09a0bfc00180bd06323f6411b8121023a04cc78481bf007a0f5cb6d88251036209c4468395006e35d48298d771d5a108c81c80a5289e1dec9fe811f01ce017c03080630342070c3e38f97108e1934949827d1f7506fe05e9051007a0f5c05e81331e12000c1e496db103643b41e3842f08b2116c05f811d06323f64090831f037e3e9c69e82a52ca906feb6d881b21da0bfc7c191811aee3e5c1d481bf00c234f40c287cb28010f260999024878f04cc812842f007a116c05e81331e12413400183191fb2048417f918103760a948b680e90ad65ae2099d40b0266000c75681c708564132099c003023a00dc18c8fd9024208dc01e831f05fe502c75683f507ca) (ReplayFast.packedGroup 6 0x26ec2b78db31bb64ec405284111b4620dc2d5882907864ee402d90bd191d0f866e583bd1b2200ac1f28da3084236cc1f080a51aee14fc29d84eb0822336c41d8057109a43fc23a856f2cad0f962b08ddb077a36442158dd507ca35dc29f853b0a7a14e405284eb0822336c41d8837109a21ac41484750a364ee46df81bb2cce323a275c0a50a7e14ec27545619b960ef46c8853f0a76445c66d842b1baa10846d980a509d7591439b43e5884236ca1f0c42b1ba90ef66e58d770b2e00ac1de8da307c236fc25780b91b661c8c24a93cd1ba902e6257843f079e313c05c855701290f866bb8597091e1c8c23a8db3109a108c410876d1ba90ef60208d770b2e0ef46df848f287611d21dec3bd07b6323c08c8d770b2e00ac1f08dd50aaa0f9424d8cdb2cce4d240258ffd03ba237a1f2c53b0a721c8c62a84eb1b650f866bb853b0a721db424a882110d6146c0dd81c72cce336a1dec0411aee165c015853f0a7614f429c8c931b4a36cc6df83e11baa1db424a881b10421df44358301077a146c647805b038e04649a48cda87c314ec29c855509d630f2015c02b07c236446e583ff0f8a376a1f0c3f51b9500ae1eb8d7700560f941fb83f507f2164429e8d991b92321c1f093d71a9a20bc3ed87cf011633ea1ddc1bb27a1019e2108dae805700ac033802b07da0ffc6cc83d700821a3440d877d0056100c1ff8301190d00ae6bb85910f820a541eb853f0a7a1fbc6c7804100561a346498da11036207c6d8877d11220eec2b088c90f951fbe3e28d528f831f043f783f51aa51fbe6e587c107ae14fc29e87ef1002354c1fb83f91b42323403183bd105620e4a2784211b6120061f283ed1b1d1fbe3e087ee8feb38c48ed47ef87ae361c1f283f91b32321c9eb882f0fb6466c67d87cf853a4f823e0c7c10f8b00ac1eb8d770b2e324c02087c51b66368c38c8495084637523e2c59719260104346881b10421df443593d71b2e108cb298d9c8f8300ac02083d70f820ffc2008da11bb63234346915306011f061eb8d770b2e324c3e0853f0a72115c2258c4880570f5c6bb859719260fac3e2802a8f97108c6e947c59aee1f0665384231b5500ae6bb85971926010401588211b9636ac435964f09db108c6e244b18cd63c548ef84b109da150a3d8c11918dd1e166cb83012cce321239bc53b0a72591a391d649106a503a38cc3d90056454c9eb47178fb621b237cc4950936335a353c0410d1b164c1d543018a7e14f403183db0779091e2d5853f0a7a01ac1238d9307850b8e196830105c519ee90f82c917f5199e0438455253e063a16ec2dd0de24ce232fc62701c6182430785391b0a2404916803510e245f4406919523aa1fbc9e08061274e1e5c05583308cab0a14153465192ba399a323c8311ecd18f63c78f888c5b0a846e881e28c2b02541e74195810e087c43a88770f6a438c0ca860d83f21152305c45905ad17ce21684048baf0254a2e45cba2020ca223ec03108fa27f22d9c61324a116be2ab8a0e8b4f46647818dfd1c01162e4f190011e06122c78b4567882e1cd22acc1d51a76076c04a450f973e2e945d08ba30ace29b4111850f171215648c888770b1622843238d810e7e33bc6a7450f8b4e2e7c2b38a6d04462e944f3850f017e16bca8c8b988b5f2e8c5d08b9f10e622b42d78aa70b6615c22d7c873115a21e437a8ba10a7216bc8d485b38a06141c21e8b9c8b5f1bd45d086c1055e0b245a845a78ace29b45d18ba1174a2e7c4f38539129e34b4948935110e221cc456858b17120e1437a93a50e4a1b0483a458b967225fc4bd82c902ea2d422b9c2d9027a0a622b3cb9f156608845d08ba513ce0b44553855310ee228416691ee8ab314445cc450f973e2e94287894f174215645a89257167219145ce85071b0a0b445364559859a29b41648b9f04462e9437a8aa70c8e29645cc450f8a2a08749a891792d8113a6b1380030721138eaba866a894f4eec674445bad162a9c39d8e3480ef083c03b4455843e4a9a228d3eb01f22c6a223c21926ed0dce23385590a5e058a11ec37308a2111c1b982b90479111e1c5837308a204bc18d833f012e42a42ff86dd08b61b84af9844711fe11546f5831b27d627e2228c6dd06361d44350870508a1115619e833b2a065682228c31b025e0cfc51e86a120da1a9a1b9c31b025e0cfc1c58451067a11541c6845b094e083482c94c306ea0dcc2a18215088e18f2253c6511f8a2592228c38d08a1115619e8b0d138e485c15b81cf0caa416204bc651012d08f618d823d22d20d841c5845520122fd416b445b85020ae43504451a1ae28f4328820c87d3571c2e886668767058c1d4c14701a90e4e2fb95de86df105c2244327800634ac12b4299864e000c1924263800649aa128c65721c103561288ec301aa3bcc780842d084210ac73f8ef703a63bf2128c25101aa3bcc1fa8efa84a303548418ef281ab03546fb932d1df5035604082991d8603541ed83df1dea3bec77f911b0ab60ea20acc4cb08cd0356780859301aa39fc458881f112220943ce881b104e1df4128803b1982330c0ac8ef70bee0294a2794551e1e4fa420a8e2d01ca189407f875f0a1e068437981cd0f7a1f04420885b0f1a220c4508d3f2482129c9dc864a82b33c042c980d51cfe22c440f8891104a1e7440d877d111a094414c8ec30076)) (q (ReplayFast.packedGroup 6 0x10bc227842508ba116416986570ca61dc40038075034a0d8c4e2838b12d2168c05c83170dde007417b8a190e662d9c5ce8b9f174a141c2c040b9859e1dc423080b3094e0e7c64a900d0e9628ec2be86af1cb2121c2448b9880eb10bc22782d30cae194c3b88461059e02f403a8a1306c627141c580e900f21ccc2a18f0504de02e41bb971d1a4d01d603a9054879711641afc6570cb2117431541ed86ba35a2038c42d085e113c22e84590e8607b40108071196e01c43a187230db21b84216842f089e117422c81ed0042177c1af83cb095e18bc3b88007163e194c4b4898f0b462c52317c42f085a0d2c3b8865313e225a478d435f8e461174b5540718e861c8c36c86e1085a10bc227845d08b207b4010800709a60f2c1af807112910d7e00185a30ee20d7c14c862f0ca619b2317c0070c5e35120f6c7710e325174371836307a215ac3b8945d225a1ae41e784af22da12dc169875508c22714167838b0dce26f41a58d1903da2daa3aac9c50e663422373c545196e272c0ed86e68e8711848da855a8e47116422787228e6f194c2a147238cae328a38cc74d0d5e42121d3d133074e27549a4471780725762385c48b091a3c0a03bc4c7088a01da37ccfc31f7e124c76d46bd8b2e57b235bc0b326ad1a3689f898c8b8333b47ca45619c9e40aa29fc4b50d7914f63aa82708a770adc1454539868e170413980211339146e87296248a330254b7044ed8572560a16ed2d7193900a601482dc855f00a415744eb80524742032c02900c90176014805c88ff00a48e6403d805200f20fbc02903ed11d60148940882300a483a440f805253fa201c029221d0fce01496b687cb00a43a143e180524e9a1e1c0290f7d07fe01481fe877b00a43c643bb80521f1a1d7c029110d0eb6014888284b3120412c847e874f01bc9a443018e4e09ca123c4450429068e7bc8f748227359443d8f831e4103ce47489928173249439389bc80f70f8c232407180f6008402881d503b603ca035c76b2d41019e00386b680570a541dd4029805232842168d5300ce00ac6bb84951acd019e015807100d600ec1808425017237540338dae817335dc05c8d7080e300ac0148d77194a36440898d8a80d700ac0148d7700e232946c88d8b00d6044e0d184251afd01ae0388c810056362c0148ca500d635dc24c848b1b0e331c0898d8280e301ac0158d77074e01c424a848f0df2329c6458dbb02274fccb33807380de01b44e44071874e01ac01580711baa044c66b8dd919fe011c039411380563754022807380ce0f0a038cd7700e2011405c8c8f265a372a038c3a700d601c40898247008e01cc6ec8cd3265a31c2123cd7701721c6466d8c8f1b96507c6d141139aee376c1d78047017101c603583a700e245bc039cd771a0a33ec65a8c752c9e4fcca04886700e633843be824719e501c66bb80470172336c6478dcb27ea100c0388113075a01cc68d829505fe368ca1f8d93048d0ebe66c8dd91a050e9e6bb859700d600ac0148cb1195e31bc24a85192c9e0c04433886b008a011c3be8821192e0e9c1eb8fc11936091c1f9406b80d6045c01487b080d700ac01483af005235dc1de806b092a045c657406b807601ac6bb43c3884a36ba05cc59701710ef6014811719610ebe08b8ca4860335dc2cb8029196232bc05cd0cf2c9d019e2078835117100ae014842f194100a66bb83bd0b22019c01480412c9a0ebc391882110d6593c0158da9084636ea015c067005201046bb83bd0b220ebc40d877d0e4614ec29e8539005602e42118ccd1b56155462a8c530a5212bc3c240b9808201ae2c883af104221acb278d66805735dc1de802b00ce00a40208591075e20943ed886f104221acb27881b0efa01ac27680b90846367467f8301048e322c6738d1480d716443918d5a8053019c1de802b1aee0f840148421085601ac09e908307c901ae1f08029085610846d783c300d636aa1f2ccf51b5e3334b27871710dd0f0e01483e100ce0ef46bb83c31b5211d442588692c9e10ac6d743c3884200a61f08d7f00ce0ef46bb853f0786362c38f964f10d6224ca098d2507ca4354014841718990f96385841727a90f0e1e183e180ce35dc1de802b1aa610ac29f944f107621acb27884d08ea36ec1f0908319fd0f8629f944f107e1f6c3ce803f053a21bc8a693d119ae0bfc0dd8ebc80cf019c6b143c3884635fa123c53f0a7a53ea033c3c31ace00ac6bb83bd00ce4f342118591265a354c63e8d5b008259346498d5f07b612bc6ab406787860ef40158d772106091c344842b0a7e33fc8a687d3104e513c033424780560ef46bb85910786420c29f842b084233fc1238dae878735dc1de8591005614fc38f8495091612641e1806b1b06420c2108cf7048e36a21e1c4950e3e164429f8d872106108467d82471b5501ae1de8d770e3e140c2c8802b017e14fc03583e121060f9465a842107850f96841853f084259942b793b119e6091c6cb43e19af602e4219406b8e3e140c2c88d530842420c29f806b196a0f0e6668247853a43ea035d0830a7e14f44dd96650ada15bc8ef926f048e33d4681944f21f616ac41b8295053620a467283c3118201ac67042478a7e00fc14e90fb1b62091c687883d190a367c3e743bd805635dc29f853b0a7a0ef46c88dcb07c210ac6ea848b093236fc66d96650842) (q (ReplayFast.packedGroup 6 0x14ea321c0470e2d0c5e0538316840f193c1034633800625a20cac20b0329064e10781928b0715bc2c1452b88c218ca1f8d441032e1ccc25884d5098e0fc439685a3125106a611381a88423001c108446d9c1a2c1a22fc94918410e5e1cb91a483ef142c0fb4411836e2b22166c64308210b16162846c852f126c76042258e9e322209bc13714a106561008a428327080c84c40d1905e2a4a039cee7053101ae5618a7d17620ddc5e2401b80e601ac5a3801b17a2057c5ec845d08be11345608bd514f62ebc10f8c790c263502039c01b08ae2f42035c01b17a20b4c5ea82d1059229ec5af84571746038c560806b17b2006c5e8863f0ebe064c4d6406b8036057c5e8401b80e62d1c00d854900d6292c5ec8aff01a22f542308a7b0207248c9a881f5122e21ca068c06b17b2006c57f80730e7e2d1a039c01b0a9201ac5258bd915fe01cc5c982d317aa03441688a7a81a3067c3b092670aa248b405f8b75229e18a44388277110901ce1648b5f052a006c2a4806b149626ac4d382d114f621a41698bd480d7040c53d807301a22d1c382806b17aa26ac4d382c916be05d491685030fc1040e06882d1168d034600d8aff11260342069d24b25f103460358bd500362bfc10e80eb14f6031c916887310ee45dc8718107158207d497e8bba80e715240358ecd00362bfc10e8b93033e2eec2898ac10292480a035c2d308c229ec00d8aff168e031c10e8549089e2ebc97c90e310ee01ac4f4854c8037006c5ea81951471006e0818bd913ae006c06980d12d45006e0818bd90a6647b44eb876f0ece18fc11388ab168e0b5c2958bcb003606ac0d680732d4613a4112884d052d089615c82910e02150a039c52b179622ac16b8533168e075403982b503be2134b83401b9352079c0f280d7019e089415d88ef00360d92112c13d06a626a410a8585158224fc5e1410382062d7c1668a7b044622ac5a386130c7e152445485b3249e18945d7844b0f462e8a081c8ab168e184c92b88d5172622940d68879020629ec1128ac10a0608848c841038c4e040cb7e80bf0a064b2a455c1bb13560a54add8bd90ec20b4c5ea82d1059229ec5af86270c8a2f2c32fc5070cbe5bf2454c511177521362828bba832b11640ca475790ea21cc3da9177032207cc0e5422b8a263074115854c832b0d4c560884d0eae2bfc5d1846114f6087c0ca854d1127144c5dd484d88ba2f423abc46118f22e8c53d845d17a21d5cadd8bd880d7149c03547a39d9a2f449c7887721c6224c07d884d08aa0d4c0718b5f05923b3a0c9c893010e17443f688a90f461ed41a98893010e58349758193170a052c1ae8df89153087c8bd844d175d225e22a810501c60c641648b5c91272afc56085d11565222655f8a79010e2e82443d18f16cd1cfe10e85150c2616cc39f96ec910b2034153813d272e000c16c832491071dbcb7292ff0e5921be6ec80d48d6f015c67e42dd9bce382414e8e4480e71dbc8f691d303d2037416e82c68093012435b8073006121b602680268e6310bc398486982ea48b2433c62707c11dfe3bf8a8a90cb17fc301875089534ffc8ae44a7894e4d8c70580351d15046608c8db6803f005c00f89cb11f10f561e884cd07a911ae0b9846b2ac212a2430c4e3090918d6a9181348c6718d431995228cef19dc3e8405d86160172181c761060603ac4268a6286070c0c205c40b14c6118419b440b859a298a181c761010e4e3c94d840b10e221dc05f8ae7101a438c22a81f503f2290409e8303122a4e5459b427584ea3002426c195271d1f3e28a87ce909715dc2b7827118ed211e3ae88b50e49166e2cd94bc86f32d9ca7780d48687077c1c6838b06820d0c19d8379066e116422e8f391e250de615a8379074120f609e8503038e468241ac00322c100c600391e3016607540ed823f00620e8415b854686a331441a84831865220c21fcc3f9249120c651986e922b50536200804b029a44e2417cc4718822c5c9488c449057015400192d490230b2496d480f94761352400cf8f02c5199e07181710ccd1fbe26d8fec8e731ce40b18ee88f9f07cc0c38d0a8f971d1c3a6875326ca263a3e3c45919d51f1614f89068cef1a6437886770eba0eb4a1e47c1930a009a2b3c56708cd1bbe1da86ee8f7f132c49b47b1808e37ca021c045008653423c6cb050f0b058c06a477f844630a460a8c0515b241a407190e508a91d566098a891806309c6128ad701c643dc8cf8454805f1d5401788e28eab0fdc32b802f0dc210841e387350fda119a017c3f7005d13c6088892c88fb13c423e41398272552a385d1bd1635126638590b509323c7203dc2ff00f60c322a9c9e70aa51d2e6f78466813722f404d89de8e87000c9194723985606bc51f4719a28e1dfc13e46ef87f6009a373c823281d1b6e11393348d970bfcaa081631e0518be3448f028b6f0bfc6ff44638696118c08944d18b6e225a1b7c5b70b6a0dbc8cb44a7808200ec0238de0890f198c18595da88c74ebc2578021186e1b6c26843cb88c613521dcc1fd000e23ca1cfc1732a2d0dde0b9821f010e0ee2161c75f06ee22dc16186cb119a1d04a3743778ebe227c4659378862f4bc4013426f890651840f541a595fa2bcc52d8f4915f50536036806f1f0902f6ac5891c81733654a934075a2b20532038c45908c202641e58071085a) (ReplayFast.packedGroup 6 0x15c7ac872b1e9914ae26488888a33145c06381d08633115c4444173957e2ee45eb95bb15fa05240758a79043e13945e785130aa6080428c854d00363b342a7852b10ea21cc3da917705822e0ca898b91070a067c97e831905922d7407188dd02e62f0435d96892d3e44ec27594ed0c3e1804708454dab762bf45dc84e5179e144c0758a79157e087c1b1913d174222242a690e5112d14665eb95bb0a31154e5eb95bb15fa2ee42728bcf0a261dbc55f814907220d4c295801b06c254dc5c1452b86a62f5cadd8afd177213945e78513157e05240758a79043e268c4cf87650a9e34bc96f875702e205b40428889018e2e0c0e2835d104a22545b981630aba1a14426872b1e1901de10d935122f201da081c515020513965dc815f157e2f5c295801b09ca55fcb378b828a5706ecb9385198f1a2afa272cb73028e06ec36544cf8c4a1d9c9a344c185ea14ac80444738c0627b2238ce4f1a3e3c4a223d1db004d06c63ba8fbc826b085409a81b0880b4cb485f43ed8dd2006a1e7c2ff1be10f361e683cf0aee59421e5c12f26c10c9e0018327002a3fda1d0c3590c390b061ac8446851f1abcab44247848e1b1c73c818d1e5d091e781818d1cf908f631a8860839745842ad419186b6006a0bcc227035e10f400081e4822b1c248d740fb81f6149c07d8ae716862d249a8887510a204545998551166e2cf420884691b4d055e33293190561045659e8b4301d603ec08a8aa8822f108cb35411595ce2d249a8887322ee0874281814924122cdc175870f036e4c14b368dbd166a0bc41b181710a5a0204b458027099a108ca9e40fb8816140c5a18ae7168214d40ab8b45245a21dc871887110b621d442b819116862cf45a2922d10e645dc57381a1043a04540e5887110b6210443a885701f62aa40bc823d048a112c1238471022e1392123cae7018203145a28957167623ac1cb8d3e848b14b40fc8900847b2a9cb4584db013217b47364191967a03ec5548179167e064459c968b08aa07e4296419192b2363450e41798cea1cf41cf415795ce2d0c10e8b430a06153443b90e301f60b3c22784592d161ab208bc6fd2dca2cda08ac1491551043610e8761245e21c442d95b908e621dc8718873115a068437996b325360ddc22a80c501c2055c9a740778a2a16fc06396c08003045c06c810d00a211640008dd903b607542788cbd00ee0b3c1d0410d83c200040ed81d509e2043408a80d9085a34e421280cf000e014465e8191089610142ac809506ca4b540bc921120ad06466ec84f100a2119c03b83a10e6a025401841158002076c0ea84f1021a07849cc8071022a06440bbc5f308cd04560678001000e07540ed80510ab22c6c22285190eea1b8a086c0cf0002001c0ea81db00a2045436b810d0da616141f682470bad043608a8071000207849cc810d03aa076c0bb8467048a064606c84250e6a0cda0bbc0011bb2014465e8e29085a0f5c778800703c2122421289ea822b00040868dd9022a0d7465b812f01b203d208ad6c907ae00040f08d39021a10b46ec80cf03b60754003805106ca0bfc0ad918901b210946e184c110da419a086c657019e014414a842d1bb2076c0ea84f10002078409e83531e26043470d820d0bda0a3c68f8457058200c411e91bd23920084135821502d6425455b8115152e2a6c9cf8a98822b087c0c887b510ea154c5db410d90ca347c36e8051084a033c00081d503b600c411e8e73237a58ac04a867108920dca07ace29166503be11e8f2680ef3c4cb458e3e800301dc00080710795000600080772319000608b80d901ea01dc00084d307d60f5c0ea81db12a64d0406786d90dc21b7c0288cbd07ea112c1b185751bb246240f081d503b60144228863723fa3274154823b0d7e20f4498810c800307540ed895300ee03d42be91cb268215b42ba80cf1bb21b6437086df0d7e014465e81e106a6133c6169665066e0d8c11d883d055218dc8fe8931193a28640778e4918460004b4540f5885a01dc02880f507d6100437083d708ae32f408a40018b8202a42d68001023d045600381e100a210944368dd90476462435f81db066e58ac49882a916361c2c15d971d021b19f42e080a919925c1c61988b1183e20747ef878113b24eca07ac07723121b840288cbd000e07840ea81db074e134c216842510da113430a8363163624c490b8a192e3a202c0bb4077800e014403b80cf0b0901de03b805101ea4b54086962b09b5043606c81d500a203d40ed8215026203c422c833681eb014406c81d5022a076c4c4821500ee001c07a89ff09b60434477860a821b03d4b7384c681eb01dc888805101b2075408a81db012a00c44c4821500ee133407a810d059e4242086c0070ab2076c0288e5508a103d615d94ec80ef03640f081d503b601442648cbd01ea4b5458d93eb021a00c4b8e888b096a083c2988779084a27847b0807691175b9c72940f581b2033c00381d503b601442c28d3b042a045407a888a91530a7c194489385fa0a62442c30b01a9219e433887090f73ddc7ea486d93d63a42426c3f51e4910ee038845d087625a400187c788c21f1a41ec2bb0e4e286a213c4591d050b1621382c48a7302fc41e41cf8e8e14e205ac0b5039d09ae0bf826a905f082449247a3827a21ea112c74504491c5e08891928c9f000c436453b816a)))) (q (q (ReplayFast.packedGroup 6 0x4eec727452b818e17ba28cc47304290f2631283c88a2f0394312917524f1010e0218ec487931d8c32542a3a12a1224098811280f31ccc2cf83c90546167c03c95bb24fa0054adf42a3854601e6a2081972dca15bc03c43c9856a0f220dcc42f0e6501e62dc95bb0592180493e91c10372008403c838b26550a8e164835d238101ce1ae807284f30a8c33241058a2e15341b1855300ee1dd455b83770a5629c428c8b55059204140408279099a009a082c07714e2589443b90e30eea2adc1bb852b0a9a0d8c2a9851916aa0b2459e8105018e2bd228cc31701c65894b4d88770b8e438c37585188aa729c429580770aba2d5457a855301c60e243b38ab71316261c5d99625240a067c0ba8b8a8abb0b2459e852b15ea154e2a6836314e201dc94880c70aa6324413c913d1779154e29583770a061ccc634454d8a5615160b1807501a914ae53880770a2e14ac03b8ab7043e5aa459e95bb177a184c93693710a0605e45da452b85922d5429595bb177914ae4c58627052a1d9c0dd86450cbe2ed228bcbb706ef057c5de85172c560ddc22b827914e20b245aa822d156e087c071810916aa01dc3cf917d232a09dc29780d92ebe3e3c02a849c86ef11345d38077156e145c53884570f7e11341bb8613043e1d7c072937d114a1e9c28cc27902110dde5f38bf306ee2fc228bd72715ea2adc3c2814716d513aeba191e689cb1a7c1ac86cc8983088ca6b8a31148112d625a9142895b0884aa9449d854e0b5a248c31b0d4111d607495a6879b12bc1e6440f800215121edc5ad023d0f666ae80751e050f0604c968b154e389c3d943a194b629dc28a8a7c87272f6c5f48ac714fe2fbc0718221247241a2117c35d045d0dc61b1801e86ab0e2c10a434d8002058a086ca6716da2ab4575896316ee2dbc837810d16e100be1a9802f004d0c5e59486c914c10c0e763829d1d010a2e35285b1095909e65cc8a71010e2ada0a9d6a71d59053e3ba8430823b1ebc0a987db023a09e4996814e84f31f6c3d78153023a053c022849109361e541d289511c2a3dcc24184af1ede191c9f6414f893647847bd411d808a1ebc0a7800b001a054c24d879d0f2a04f41d2811d0f463b5499995a9213a1374145804d04f24404b71968f1bae4ff4413881b2db60f64463908e85170e9424d80451ce209e418b9073011909e614a82a525823afa08ec0450f5e053c0058153023a1e5499682790922126c7348045051602342cf83db2112195c2684279a65a01143d7814f001600340a982790f2a120c25795a909ba126c022830326664132181c3a5060639f483d808c86070e942c98e471f9240e41c988b08517124424d8045027a3f641458f31286239a2145c045074a120c25284af1bda023473d8e5f0b1a16ac1e0877d10365b6a13cc49702a5082e1058205138507462128448831f035400f807482032d0c5998b3d169258c459b40c396862aa45998b4906062ce200fc07700e201dc329807705a6063cb398a3906a60d341138771059e007c080922103a228340d7819902e612747b884611aa20a2c8b0808b014e19ec13c80c3176e29c455b8b5516f62ed45c5822302e21bf423a40c39372380c76980c320d509e65b28b4b16d609e44dc8e031da6030c37c428b83a2127470241d195522ccc59e814b03a104060809627027a0d4c1458e0503a3140c0e8434d94720d4c167967305a6089c230807103ce07a48538199027a589c7028b311686298c59a8aa90712038c111831982e2103a17bc2270db600048dc41d196862cd4a9b8aa8831f117403b417389820bda080d1672b1e28f4858407782e62afc5dc8101170605c403b8b7306aa52945e784e515fa14bc0b98abf177204045c1817100ee2dcc1aa94a5179e03ac53c821f029635cc00d86891a72479c99688891c8d061e0b98abf177204045c1817100ee2dcc1aa94a5179e139457e80eb14f2087c0a58d7302675aa400d4101820204cc1b087ec826703ac03b8abf17722dcc0a581730d123c0c6838a79043e006c3ae955117820404823852b1c8d04065e78abf02e601dc5b98bb90a2230d43c69673003501de0b98abf1772040403b801b0cfe04cc5e7934305d62e42099d66f020101de08080772cde2f3a03bc077168a05cc55f8bb901d629e47d8887322ee58ac28c8afc820301dc5a28173157e2ee40758a790202006c09983530fda58ac5e78afd1f6245e428c41338202006c0b98abf177258acb938afd29f22f3a080cb8302e603ac53c8abf043e2ee43ae867f0d9e0e8418c8bce80ef05cc55f8bb900ee2bf40808b83030e006c33f869f0d9e063c1ac8bcf179204cc3798846830f01dcb158afc82030bac0808b90826705cc5dc850b0afe2f22080c1d102e61bd41c28abf177201dc57e962b003619fc3ae80eb14f2087c291835d2cde1d1c1648bcf16ba3ec42888d4f01c621d4438887709d622dc40683bd21c61d040b59557069a061c0c482d9109e0404099837083a301dc57e81a70c8a2f220c7c17301d629e455f821f177235cc1ac94e9027a59f45e7407782e62ee428b8abf029206ec14a82ff01d629e410f89a3133e001c06a8949220a13945e78fb129f254cc03b887510e62e845c887b522ee0bac19981d12b861f3c5c18199033a066c0628bc9031e55fc98895592cda020c0e2801b122208fca3a8243104a) (ReplayFast.packedGroup 6 0x4324261425f8c262c9a12dc6a711623792112c6c70035085e5a1861317a5084e1f584b7279906ce2e8801a803f03ac0d983eb09a6136c25b8213003e0b5c23382271e72110c222843f1c0e146451d401f83660fac26d863f2c56007a109c1b307d6081eb5484da836706cc10287790aaa0fac96582070fda084c1b184cb27d60f4a109c1b307d61de410285552596081ca7287ed045208540d781ab01d613a4b64825b0922085c2398e05042653b442196cd0449096e1f596c908863b943298e7321ce005419b8e05197a089615483c0842f1fb41f58779096a150a109c229042a08143bc84e90e9e11cc163845d0939081e1f585550a6215dc2dd93b1232e3a440d7843f0b5d06ce0d9820580021fb20d9c5552199061e04384c082c30584883902709a90126088804882e716748fd4167871a0e2c7a582b706ba2c320a7c1bb02cd0456051931704f900f6185803c81df144434495251f61029e9e48f7f05e9025e1f383cc80f3052c3174059809625248a2402fa5e2029c01691210bd900b63ba802d01de0e441018205005e016416482cf00f205a48aa95f72bf20a6412d82c7134a16d203cc0ef00b20b2401796af19d60b3c924877507220814b5487ed005a0ca418688871666332416e82b908c501663ba80ef0722080c016805904b65a1435885b904e20054010807905a6172c04b407981de1dd41c8820300b2096c2dc8271004253b4b42802f040a085cb5787ed005a171c10982d712f2455403c8329061a0bec23381150efe554c30f897503a2097a08acc251f421d5202cc0ef005e4924b57919d01de0b4c01787ed2d5e119c6ee92490eea0e441028203040200b400385c7022a053c19483250faa167cafb824d24e610c42bd813b00b1053e2e3802d01de5abc01782d30fda04542338ddd0eea0e441028007029e167cafb95f90862134450584492ec2108c103414f805a03bcb5782d3061a16fa08ac2d30fda22a414f830d0b6100be1ff80ef2d5e178c0c382d702e61dd41c882010ce200b44828299227a1784b5487ed005e001c4df8c5f123e06cc08a814f044a09dc47842258cd6181c21491c507fa0a9a0c3c0ef05920ffc3e04173830e03bc2f196af005a00bc0b993c922821334241418781de178c2f085dd0eea0e4410096af005a00bc00387090702061c4e082851ddd061e2f1817387fe0452077c0eb01de112c0b9818705260a9c3a1801901de00b401783610dc20d8c16485e30366140c2e3822505f22934533807716d2344422b8b70852700bc01686e101de178c21781b2844b1dd42718114830f00bc0b980ef0bc6001c4328911005a1b8411288f5030d08961648172830f0d8c1b0838b036618b40c341b3822604120c3c1051daa5d0c0f5966d08f617120b9c0ef0bc60414017802d0dc20d841b180ef0bc6029c0b988f51daa044c0f581872cda19c40d69742830f2ccc05386e11e262194238417388ca07ac08aced5020903be1b183610dc200b40178775000e03ac07780a7022a11940f5838b1daa04145fa8172822b00bc370802d261e03ac1b1888701de029c9248be1020a332416e82cf10ca3252077c0eb0dc200b401782d3261e0412016c02f0eea06cc01686e106c20d8c0b189cb27d6000411380ef2c72195c0758105022a0dcc6ee8213030e0b2415382932cda477c4b641878cae1b8419b80f70c762e6c3a89369044a25b208ac02d06c6058c0d9800106c203bc4e5898511ea061c08a82a31c0a0b4622b8100854721941484187805a0d8c0b1836101de00044e581b305920a9c43282931ba219c2016c1b30eea5aa41c8816304022614191812f030e0ffc2ee85e1004e450462f802d1339061e0d996a902c60c8c09796af0cae04143f6802f0eea084c0c3914118be247c15182fd0d2a3e2c2088534830f195c1098ddd0fda5abcb5481b302c656fc0288323020a26143ba8391040a2524882802f0daa061c1688337069a5c6c1488e0506de4ec42b3969086df5a2c07d8e48869b58e481d82c685a3061c30c865704265aa40d981632b7e0144191812f0eea0e441018949059249f412d82fd04bf0dd415341878fda134c36a86572d5e119cb5481b302c60c8c3ba83910406085c4a4813d0b8e187c31d8ee52bca0cdc263825b0c62061c3d2955316b629dc5cf86671701045600381151ce63972103c73306dd06ce2cf96cf0cae585c14f87750722080cb5496af0fda01540178007220e041402c89bf18be10c424481278846181a02cc3ff09a2134c6ee8fdc805f00bc3708059085634e41fb80eb0842195c2338337078e1cd2086c2b91e9500be08680592d5e0ed43778027222e00bc1868329110e38aa086d19b00b30b441da825f0856043404591a300b20b4c88e83c7064a049c1649141137e47040d993c9040d0436169810c840f162c082410d878e10ac12f877505a216741fb842d0842081c2f482a703d216d4399810d0fda1d2c1c8410d9bba1b841b18d3908ce112410790d92c3a49c41ba8465021a2d9a12fc42b0bae0d8c1a6825e8baf445c3ba859d000e0b4c347843084bf0d8c12f886505920e2c7cc81628a4b1814292446387fe119c991842f085a074423181048b6316c40c345bf80ee171c3f685b087b3058c1ec45b19696299cb4d8b708aff189c1df455d95565a6c52a45539e263254727454d9e26)) (q (ReplayFast.packedGroup 6 0x58a02ec07f1c86012c3268fb7014600c47f88cd5064e3f5401f9021209e017482840938146164c23f8e2c80bb0354090849b00ba221498e8087129501fea3e80ca807300fc81080311fe2413c025905119963edc01c800300fe035414f9626807301fc06a804b017e00e203fd051209e012c01f9021092e469c410886b017e140c09e84330bce26647db8605017607a4005871f0e66147428f84dd0a9248c43598a190705012e7548425009610b481040458002478a018d043007e4084827803101aa011403f8ea90126412424b88b9104a1ebc05081bf1c86032e0059050814300c406a831120a1024e03f8ea9209e00c406a803f204201142119035014a024c45c881b104e4ff426e80a1019644bc82840cba09e01fc7548423206a00fc810803101aa011404988b91036209ca27843501d606347218401126652fa050c1230242104481e40938062035401f902109364142047c593104a20fc44a86a707ae0b5a03fc42f209201fc01f9021017e036c828407f8062035401f9021092e00fc810803101aa260c7ac403fa09e10b4215904920860fd47548421206a420c0e98f58806f2424233403186a6413c01b8039085a40847ac803113ca10bc8248a2328b500de82780891c860d4c0758dd91d52414401a803700fe0f5c01f83f507d6408481686a700c6206c412881f2b2e22343ce889101fe024c6a487191faa3edc204811c80ff41440448e4301d63764754803500aa413c1a98007007e023c81080a1205a28640318a6d0d4e03fc40d8825103e22343fc879d1122024cb138cab16721aac092856d0ade33540ad903d03263fa424291cb0c9a485c03f8433083a11f2049c0eb1bb23aa402a813d052a0a7c0658fb7207a490c04940a181d63764754904f06a600fc0479021072a414401b80891c8600d4050856f276240f42478661234e206c40f888d0ff222440928295053e3edc11a9413133241242aa8bb717fa4174a434125a0a200dc0758dd91d52413c6a487191faa3edc334811d8c9a3e4a065c48f234e207c448881b006e0a5414f8fb70146504c4cc87e9285e3c2caad40a1a0420d4c01f80891c8603ac6ec8ea9006a414402a904f000e095c12a82ff063a3f54331892720921554211829f1f6e0d443f98f930ab60184196807714d22e04b4d8124811f1684b32400b81aa0fe4810800b1eb253d47288425009710bc1fb400b80163fc482780d507f24084895881f112220943ce881b0ff2223424d8597008a013400488350006036c996903d052a1e1c02580bf011e028438d8715053e3edc06593e7236209f44cc94251faa0da407181c30c4e121c4e783e513010286895881f11224fa404fc4232069023e82780d52042126c82487330bce07a4a49400b81aa0fe4810912b103643b4412849b0b2e011418889911faa027c047904901b6071c827811d22e6249c38f800b0ac60a5c698835904ca3e4a047c08f013f0d4c9968830811f025404780d4812b03ac3fa408f87f24084004912b132240f440d8fd50efa19cc09d80eb1a6202644638f9307ae12a481640098012390c044d32d208500de2c8904e8013023c81080370926048c1cd912b103643b404a8ff10006413c044818b030a027c004808701060174a6f8fd51f6e0c9c14f930304a63e4c87982a90ade00644b08260813f036c81040099fe2413c001912b1036212423b88250f3a1ebc876849301d635ac0aa8819133203247ea8fb700120284052809f064e0ab481a83c31f261f1442b82a90516099a0aac1bb140102260919021012a3fc4001912b1036212423b84a5104a1e543d780370102124c1cd894b02a221ec1938f93046601843bd815501120f5c50c908101b6029421f903482ab03041fe8ea8812b0634897408fa09e023c01b849302461984188818d02aa1eb445788d308564122047c08b1fe1016e7ac878b0806501a025c3f90c2d01260258111074e023c8a2403f94660fb201ccea9027a3d648278e510072108481085db0846288c8244039a82a1f5c44887d90f361f4c4138595007e40d40e980a50bee51549e8944f2296186c9fe821b034218940e6937b21ed00c67ac82a10092390c01c80eb085a478c0189021209e076c0ea805b0e4e02547c98a190f163d642ca8ff10806092411f87d31faa43b43fc832d04c20b8c1548367277508fe7ac82950b2a573c0248e43007209243e990ed01d60a540598051047e478c0ed81d5012a1c9c8168f9322620aa41a44403ab9e3d6414a82ff0806103c7f8830f20a1100e7ac80d506264142018c05100610fde8279035209203ac1d280bf20a2288c06d871f07ee3d64412881f008e1f6c44883cd27d23edc14a840313ee0352201d1e30092000472185991fe1036e0758ea91bb20354022849b00a635ac895881b104a208441387af11320a94212904f206a17dc1fe80db08264ff421790490e3e008c49384e10abe189432e876308051046ad48fd481b7003404e914901b50ff6188887b226a3fc21fbd439225621bc7ac43cd8d1a22e21e3c007148a49ec07443c185922aa21dac49b286502de41780b704290dce37a854086df272c228436b9cb6564c1ef905a869b009c2308a3923b50c2e26a8fec85f705b40b7878885eb10bc93742d781d6513cb9f914a854711649e6429386d603520f7c65703dd09be194826e850b) (q (ReplayFast.packedGroup 6 0x10b421791071c6e3924a2d41559c1210b471b8e4706260ed20a8c135001638ac723842d1c6e0544704830f008e4aa43ec8823085e1af4720415181d6376406a8e451c56391c2168e370d7e10bc720814f8e3e0a5a0a0d44f1c7504ee2158e36826b38fc098c02d13a50496ad48e3c816f02dc24e40259c7210b401240b7856a284c1ae838b071a398c2de80b68247163c9f087591bcd03d631f837102c6063a065c65705a65b943b58461019603d40cb82992882048c0928329004e01346db892f1a6223b44ce412581ea5b9416782d323d2228c3b5819701960a643368733037211841c5800306ba01cc0d48e05241e548c22980fa824703d4a20951f2dca1dac0cb80cb053219b447e87332b521554091838b00e6083c864412381ea1ccc2aa876b11fa032c14c95a92882547c8e38203219103d616982cf2dca06e48f488a301ea275c1dc81cb1c0a1cec39c40f582461ccc07a8555265a3f9406582d32b76113c22c84db1e721da4232825321e615ac00a83d514320de2091c0f50e660a8cb7282cf05a647a445186ff0e6603d42aa81970ed623f47f280cb03721184add844f024626d41498b5517c2306c5438c0d183214ac584412387160b4c1678461000e0064010817b2a4643cc09a8e0505262f8207acfe501960b4c16796e503721dac0038733032e47a437f8701114613fc3e3836503da08e407a90f30032263c5268f1917c103d68f488a3037238144f98be081973f9416982cf0ed603d408e81970e66510425885552a3e432426a820302fe060410984e904da032a08ed5bb02c503d616982cf2dca06e43b58653023a058cb1386a1139642c407a411d85a60b3cb7281b92d3a47a41a688a322060d74702845d217503d61698e0501e9044638b80268197168c108409988ba02641a98a3905a6032c06dc0eb14da2bc45cf81031671032e169809906a603ac5d280cb1dae1ac432b86ed059e444c7ed40cb8d562ce41a982eb17121ccc32b80cb085e2812065c77706a623f416783b9187e30245cf8b17144a17ba04cc2d30222036c0758a390196026426d91230eee0b3c32981ed125641b4ad440999472026426c8e3f0eee148c195863f208a0b3c32b90430b1204741a189a11c9d047682185d31f21032e0658be88223036c1b08a3881b70b4c06d80eb023a29fc0888ae6823b0d840388a2f0eee0472088c0db06c201c43bb80eb02225a2c517811d859e194c4ba88a306ea24c2088c0db06c203ac04c86b100e2379416786530cae031c1c9844f1fb6180413a40db973e2bc416980da821f3b2ca6c40db81b603fe0758a6c81b7032c063821d01b62b7ca93887721c64acc1678ad081b7006ca6c887721c64acc1678b50819703ac53f8ac717da5a2c3b288548193043c15840a182c60de204fc3870631025e4e392bf2b4228ea044d065065101fe320805d8c1219da02dc11108e9012e0528396802300447aa40138e3e1ccc5914011802210b4744401180ba002c05f83f91c1203ac21083f508563d6c7a88f570b1217dc009949f0ade3d74399871f002230ec025848b1ea604c421e848480230f747a793b11ea6504424586611076004444c85cd0d15012e38f85f7014a2c6454a8c3b018e143487c88c880273d6c2108f510bee02941cc842b1eae0fd41fc8e09006a02fc06a81e91bea016c0258f530f2e1eac0919411091a03240a8883f010e020c4a2801280bb10847ae8f5b0b22445c06a859d07f60fe47048035017e3d4402d8399014a17dc7a9805d0bd605ccb4185a51e663bb4119948280bb3d7435f86e103e23d1a02dcf5b1ea23a24052805d289e4ff402d843509ba002c1fd961b0032121424080eb0cae05642f2405d80fe3a247a880a5027a3d6c01a883f106e209c41c87f11052223c02e81211e7e120c25284af1e9e4ee400583fb0b3a586c7ae80150b220224501826e81133d6c74491ab12f23cf415384610e3101fe03080631e660e8c7a7405d9ea20e643c18233046e15947998f3f0746120c7a784a5276a4ee41eb82510015016e2fb80a50732162401a944f27fa10d426e80972b523d3c79f80630b5608dc0908789072e1f342529062809717dc0528399006a209ca08944f27fa3d4c21a84dd012e56a47a78f3f00c608dc60b403fa4de403445181c0807317dc018c4231c75002e0448e43009602fc82780092b9e3d6401c9049007e4084a06805b0fb6567c2aa8423011e40d2004c039209200c47f880eb0006002482885370015002602e8f93046600c47f8800300724124827804b007e408402083951c86018403f959f0aaa108c81a80a50012023c3ce801327a206ec0b180d50282050c5b54009807e01fc50c959f07ae00c47f88003052a440c879825301aa414400a856b001228441e9407f80ba3e4c7218061046600c47f88003209e012c01f902100820e54353881b013e1dec08d807f052a3354b13930301aa0ae40908fd501270cfc0b3407f8096390c01f902100623fc482786a700ba3e4c04f83950466206c02080610ef6000c2c98d6b00fe38b40498141027e3edc14f8ac4813f012c01c9049014a027a03fc0311fe2012c06a807f01465b447db407f81aa015401f9021009600c47f8904f0d4e206c02e8f9300c208cc00180410b260e54716814f0ef501760188ff1000600e4824805d230e15ac08594d31e82) (ReplayFast.packedGroup 6 0xdc62ff85c486df031c3b38318829705d491740ef829603ba0e7c753039d0da62028e7c849b0934327427da49209f201dc03b0ad100a63518028838b02140e2421984321d5a115c21d04550d4629f8542869b000c8ee428b8afa0a2a0fbc75d03ed0026232906b00120f7c00943498cb21cda1a1c51b2d8d0cb61718abc826f135c09b937281a358fc34080d08347068c74e431991ae07d49ad40db81b62e9218bc18715a900460088f4c807f241c01f4313a9b221d4403876506b205c43c9857327390c461c480e3077503ae5928b2a80871ec43218042816f03ac05b404581d6011201bc0eb006d0c3e07583c6860b03ac1b74007800e13f2068c0eb01a10b8e075855c85af03ac443420b81d6082a158c0eb06ed04160758104855b03ac18b42a381d61272150c0eb074105de0758176847b03ac11e429781d6111a035c0eb00d50a2e003884a813703ac04d41a581d6069213ec0eb08b509d600390de84df001c567426d800e27fa133c0eb19d50996075845e803b001c00e426181d6401212bc0eb1fc1094607586fa8493001c7d5424181d6400a11fc0eb146908e607588bc846f03ac355423381d64c8a109c0eb1c6103a607580e88423001c4fa41f1800e1ad20f6c0eb1651076e0758ca883a703ac63141cb81d6310a0e3c0eb18fd070e00386e4838303ac51541bf81d628020d4c0eb2d15064e0038d8c831f001c369418b81d63e020bdc0070b0903e607580f882e703ac233416781d62a120acc0eb14e505560758a64829f03ac533414181d629a209dc0eb14b504d60758a8e826703ac535412581d62a3208fc0eb14dd039e0758a7e81af03ac52f40ad81d629c2052c0eb1539024e0758a9e811f03ac53b407f81d62952023c0eb14f900f60758aa2807303ac550403181d629d2015d0d11a250096a768c00804717f4226841e80273914006c00d1c6e004c6a38e3e8027003471b84211c76008c6f380131c82074c704401382760036723802b01aa008c6f3800d1c8a00c48d3881f11220094704800306a604d4005858d18f6004c8a38e19007a0a7c9818e2321e60ae400c8092802700340128e090046379c7228031234e206c4138003074a04d400580eb0c7e004c1eb8a192b3e06cc04781592101004e00680251c12391c01580d50062004c0118de7008204d400584871c460c9c1ed8e168057391c0118de7001a391401891a710422264412879d002600947048041105638f433087991c82108c0158e3a806300340128e0902e6035441580d6802738fc0118de7001a39148d3881b10920094704800306a604d400580311c82004c09e805502c6295c4158e470e66388c7c78e3d0e3e1b149d6855718b624fc5704013806239040118e4503d247cc0098e468063008c6f3800d1c8a469c412879d004a382402084231c7600ac06a80311c8d00ae00181630056440a018c0231bce003472291a71036209c2118e3b014a4ff426e882306a604d4005858d18f600e470c803d0062388c33081248073469c40d80410b1a0e5411a829b17fa41f42e4807e806300347228353004a382409a800b0b1a0e540118de718f609dc01e8e23064e385c11985ad00721f32006ce3f008e04cc00680ad0aaa039c018814e81cf047c0128e0900aa43a406bc1551c7902b600681331c56391c72080251c1204d4005858d0046379c36384950eda208444c80e71c46295c06a91f306222c22006c133008e00947048135001616340118de705fe02b418e80d51c8e126c06b91f322e600348c140d78aaa04d400584231c76035c4a640ad815a0094704824d0266388c0a081551c7a441c14c4155891e391a0a0c2ff1c56050472340318062035e0118de7014a035c722414f826a002c2c68023281e379a0a0c0231bce04d4005858d0d8e4eac37388ae8267391c715813500161b1c09940ad808e38ac0118de7026a002c05680d50a72390471f85551c8e1b1c24d8bf72d5203ac54080231bce14e4720813500162b9c0608423129a391406b8e3a824702949e881bb01af17dc40d881f104e224420a93e909ba5242056c0251c120154b2f8e451c5604d40058e470d8e011c0118de70082388c3318305124e3904013855500365aa407d40478046379c0238e1905363912023ce2b004a38240118de7026a002c2c683a5072a193470b855b046616b47228e3f008e02b421f808f1c76209c41c85f7103622048d3865b01ae38f49d8811f82e6035206bc6611c8d02b61f580eb006e119c21180ad0f8a52542ab82b7267a13cc507408f8046379c21a843f0281011e09a800b0b5a008c6f38041074a286408f86c71c8d0096011824105ba0e940118de7026a002c09187d90fb6208c3c5959f004a390421185551c8a023c71d40258046379c3b68e468047053c7048e4500460a8470c842f1c8210b471b8e47008e1c7c24a83cc8047008c0a78e09004a3bac0b340258046053c70480d702ce008c17f814f081e38ac0028a208047053c7048151026a002c003842f085a008c7208e3718e6055406a80250ba22dd477580cf0ab1008e0a78e451c1210bc212842d1c8238ec71b85f7008e008c72341738936391a0b3c0d50626391a0aad4071c11053e7228135001618cc71580eb1bb20354217842d1c8238dc72386c7029d05460a886331c120544075815501aa000402880451992))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc37b9150801b01dc0a78aad001a021c01d80b916d100ee04a819316e200ec96480a12c4a21dc87192f909aa035a01dc00d012a064c5ba80a10c220a545b884a52c4a4b2443888771082438c4508aad010e02e45b48d3f25f20f24a8d829d05364ee43be803b002259047d7864d1f1902e62258b66801b053c04a819316ea02845b892c90172035c996800c81af0a5405f8e4f1e32001cb2081690c9a13e2055c44b1af9028605085030e66025604a8b7681430254050819316ed02860508b71029e06e492740a196e2053cb7e86251dc502560508713012a053a050c44b0c2635f204acb71012a140c9364095812a02845b88767015607a409e926d16e20c5c60840ab812a03ac21a8b71017e10b421280ab0a0e2dba055c6130ece088c2d9924f213e4d6c64890770c42037c710872a812b03ac0508b710ece105c04a80bf267e2b4c94d8c0e812b14a40d7809503d102865758b7125222dda04ac4fb0e0e10ca037c66500c2028c01a80aa80db1c4c35f83d880d727144ce40238fda0d8c1b082b100da34e48f3932d09961b640118f1f00d605e404a846500de0b5c0a840958116068a037c46505ae47cc575406b82f2058a011c44d1a7208b43bc806b00de08144e58023006e015c7c7406f845a403c06e842d132a0d2a035cd39265a08b43bc815f02c601ac16b85a7148e0afc11e406b82c601ac03c8f2d154901b60af85210a5e13ac3bc806d00de113418886af005a1dca037c15f0a4214bc27584cb279901b60af85210a5e13ac92483630aaa10ac05080591cb101a60e48a3c80b300b4b644007800e4922026c6270f6d001e0038835080201349788a32809b1004003883525e20fb2003c095020a01344fd88c7080201a4698829f00b201b419289030422093c1058095054a020400387ed156e0c2c00d8b7b0626402a003c07704de07c447685750a4a1d1ca2087ed16aa344c1c88423040239bc0038b1d01ae3df448c406d823227ec6988059009a01a404a829f24d615bc03682f911da51043e583d880db24145b54069812a0a7c02c82a500d2013413180030ade27ec8a2838d071601bc036817d080229345b5417d9cce19441f1946b2dca5d0c220409580b21004034930e80b3295c1528069009a100469888c7012a016468e914521a64334001817d0fda5aa4689843d044e1d1c262830b132a12246914347a51a2c02052c077189a316ca4580a4868b000c5fd4337974a184c03b431192fa59d46e7405f8ece5b4c43b88a121c621c4406917d10fa068428482230712189c071831123aa4654b9a89192752520402f85ad014603142c482e101190c262678625080e5c641d6430383262f4a17ac44b17550bb6312857e836706cc03b40d1852a02d201fc03f01a10b4e01f8302816f00fc05b4037807e00da017c03f005d0ac601f82b0820b00fc08242a3807e0a8a03bc03f00ed05de01f8176847b00fc11e42cf807e2d120d2c03f03490b2e01f850e84fb00fc13e4241807e3b32106c03f154d06e601f8df882e700fc10640f5807e0e72075c03f02e5024e01f8092807b00fc01e40cb807e2cb2061c03f186102d601f833681333df429a9040807f116401f404f803609040ac403f8372013c01f800301ea117416990bb059e0b4c07a845d09b603aa027c35d007f19641698099059e00fc17a8e05009e0bb407a845d1c9e331426c838b0d7602d484d409988ba032c061404f889e177c027924908560bb404c865701ea333c72c404f889e177c17680990ca6196432b82f5007e0b2c19d8347068a0d24184804f086628642fe94dd283644a420f43098cda1ccc22e803f14120f3c1ba9163054e381483342cb889e177c17680990cae0bd407a845d05961194a3e84db06110b2e22782f5007e013c21982cb13ba381459942cb807e0b2a027c2f5007e013c16982d705ba2cca165c2cb1b9a0a9a1afc681063d0bd632b91a324920bb404c82f506be005422783d10ad60b4c129435fa1e60bb422780f508ba0d7c84085df09b60a7c719435f85da02648d1924905eb03d422e95fe85db03d41b281b9a492156a07ac35f06c603d2035c06b174903ae01f8e4f1e32000c981403f8be200fa039cc8300e500fe32b803e80e303ac163403f85a6116400981a908760b3c217845d085a01c422c855b03723c4c2a9854d007e15d417b8f7d01b6109c1b5407188b201c422e84da8357109417a418f8026042e92484011fd901f61ae913b05da5a7c0c086bb044e05740858215035606bc03e8e11031d07de3ae869d073e07dc255963510a619041be42fb8c4e038c1c482232a16217c9648ab92d360d0c438887d010602148be91950cca17e405182e1015702ac13f892085c30fcc1de944905f61f9213fc0e3033e066c0ab408d8bf2028c01a808d0d0e1e4444687d105c209fa0fcd6992a161d0436841158ba21d8c08a88a7117e58bcae241158f521eec22a81f926a5034e0698d3e81c314549168873115a45dc438880d10fa1d841c293a5272e067cb6086f5229e0304392866306da0c441de80e102290c0e0b984210e6907f618184991e5642bc24990c48327064c01681fc83270d8c1c988f52882345c1fa8393143a064c79180cb020a04741494393805a27143b495bb0e66058c924842b072600240504393a4920b5c0094383926219ea1bbc18911b9) (ReplayFast.packedGroup 6 0x3cc1168007004e45b42b6919b017e1ccc51b81b50f92050c05881a3014902c639980b31fdd026614a80b5057600148b6856f0ad625a40299165085e026405881c12de60a648858a1a81330a548b28969016a0aec15e916d0ad6193404c8300816701dc00d8613048e09440d28abd26ba2ad204cc93d053100fe212842301660a5404c80b50576466c00389dd026e033c1c6838b068a0c9c881800306822c94399815306c207a40068215001213dc225803f1749033e04c8295026e277451781190eea033a09bc295005d046614a89dd01e202640038295004e40a48cd89dd086e0e441018423023207a40598193026e036c7178e1f020904de04c811905320e0a08cc099052a277451780b5057a585c0a981191a2601ac4a480f28233026414a89dd2c2e054c517877500d50456177901a81e328bc067c06b02a502ce04c82950166033c12940b381320a5405990f3019f000c3f640b388460a543bc822d0ad600541398023016a0aec15e8d3908ae40a409b407380f601cc00640af8532003204cc29513ba1094702406b844a002a033c1910019016e3ba952100d50146024896902410126024840f001a4594028812f2195014665b80499dd60004b54815b016a07541028001044e01440788049042a009c26a80cf02f5001604c805b1dd6014411380012d5200ac10281e109aa02d40978005142a03c4059817b12b9016e02d916b00a625a42b582eb00ce03a40e981db038209cc1c080af0e9e037616380b480cf016c4b4829905e2077c3f682eb22d615bc2b6805301321b6cb158d130e8a02d499488e103b205fc26a405b81ba048404c811900b6115c1ff81ab085e02d411c842d07160e342d18f7d027e133408a970701660a240a282b9193e019c6ac8364827f120426a834b0209045608a8aa880b702d402d842f0db5016e09f81ab0132016c02c8119085a10bc22680db1efa3c4209fc14f076e026402d80e9023210b405f8a2d238623ec03b8151027e2c0409d8af30ebe184c764413f80ee04fc0b3825f008d059e03b821b18ae2ec44868ba882a301dc573840b1676086c62b414f8132016c08c842d017e050c0a781511671053e0a7815182a207bc50c41518fda03aa0a7c13f15e1050e31d80f703a104fe03b8b97174a12fc07f405b8802016a04cc099035a06dc08c95ad029d026604c8027027e089c278413f8222026609f8145028656b408c946b013104fe0ef8143027e08cc65c837a829f10bc0a8413f827e053c006955906ba050c0748239016a0e2c10a818302ce51ac1c0874d0e9e0b1c3f9951482cf050c11c80e9027e053c006835d071608540c1838d016a0a64ad68119021a12f447d809882a33df4820414f85fe11941b2833d06a9051615b80b4828710bc17b413f827e0d8c2078143044e34320a1c13f06c6103c4b4823906c600343ba802d08d904fe3ba8d1302210486186832900190466382876f0e61045657383a9001a0d7485d40f58d3a2392070cae502be2b8a06fd35110e645dc438880d0a2a15449cb92090ae6003206ec6db085e245206bd12322224dca055c02302be0f62006cb6b00ee0034011815f16ea053c06b87ed06a602ac70782d703725b2473d867f1872045456d40d7801a115c06b800d0046057c06e8c39066e0b5c1b440dd801a057c06b807700462dd42e880dd15b603d4a9890bf13a6431a06ec14f010e01dc006802302be35742ec836881af003403b802316ea053c56280ab17be1cec08a40b98d3a555a055c4570019025604a813f0c5102861c496252d3621d443882cd116e43ba006c00d16d500ee01d8808812b48b44399177044603840a2920880771a7c1c3922d10e622b443a88b7100e1ed4438876706b21e4c9b7953709ca540433181210b9e34f43f188990ffa1a4c17382cd274900360068b33059200ec5a5406d81b2089c9a2975f1f1e015402b82c921ea0a9a01dc03b16e201b42818505012a1f8438195bb161502565b8806d0a2200ec0068b0f17c6191460f406d80ee2dc4845887122fa053c8ca823512ce0bec556403b80762dd40c9806d16e2144c03b80ab123200ec10e91910c4e21dc450891d10e245f433285ad0e3a02840068513123208748c8887721c65cd406288a10ece4ea4438917d232a17e405182350c4e21d442881bb012a052427a40ab81422dc4289821d00ee464443991770376059c0df92088143053c1b38b710a2600ec03680770c4e08748c888771142438c438917d10ea21443b3800d232a038cb9a89190cca4ea448e82352362028c2fc80350b5a16243f5871d0f0217545ee80950286246c0ab40958a2618a424f839b04fd01b65a582c9012900ee0a78b7100ee144c050806d0076173c341961e81431724311948680db2dc410e80770a26464404a896712c621cc456800d06e62d941648175169500ee5b8821d00ee144c8c8806d12ce258c35f88771142438c438885b10820034050961f037202e4055861b111e1df44138ee3043a133c69f917b25f241fc9dc803b0ce902ae055807681732dc403b87670c4202e432440a18a2619e4363924f290e18848a8406d812a053c03b8b71043a01b41f480a0817317dc2678ee28143259c4b1876f16e201dc00688fd16de017c1648b4a80db2ddc0dd806c812b0034599407586561afc0b1835706ca01d4774403b8bea)) (q (ReplayFast.packedGroup 6 0x13340a48053003e2f440358ee9220a0a540248ff3145e3a6c0638883007101ae00f8295071a0e2c06a84e900924414702831f110619fc5e9405389921334010835328c2402a021c5130131007e038962b003e000c3f684db00e2007c00187ed008658ac17f822707ae014c03d80a903c6085426a831d096e12cc0688137000e008414a82a9233602bc009806b001618f417240af9fb23fd4010903f205e1fec7cb40a980e2007c0018d130e8e008414a8209035a1c341a7856d032a32ac057407b80a601c400f80031a261d24010829501b9014e0388043052a3e7c05a401f80860a5470281450012010c7028295016a0ae403d8043052a01c4200962b044e00840ae801f11ee4f3c113840100860a5403880a9003e00840ae88f71e82381405a82b905520e3416e962b05fe56ec25c82490a860a1c294919721ba15e402940a9808601c4200831f2c56089c01082951a261fb409080e90e8a13542a3815d28c209ac05a8e6511c205cc1128e5080f7033c0394071808601c470280d105720adc004800d044e0a5403d838d07c611949f580a92ce6133451d8473136102a602180711c0a034415b822700f600240868f4480f7010c0388e0501a20adc1138021052a39943f696a906ae426c26a4071808601460068227052a094cb13856d0ade033c7b891711cce01c40a94009852a002405a4045852a2ffa021c0d700a200340688045052a01241138043056e0ae403d404381a200242008045199200842e0842d01520a54024804307ae0aa41ff8f650756206ca31800a81af034400483d7008a0a540028049085a06ec17f962b01ae386c0b98299024208ec68f835d0152035417e93c902360a4c59040d785fe0a54024842d01a20114004840100860f5c15480211eca035c05485c119920eaca03881b21da34f47ac40d781a2011414a800500920adc15c807280a30a541c68050816700240108295173646dc73b40b1877e3ae204dc6130e51026603b928d00fd024e1fa843280a7035c7284045852a014c010804501361d3c212842f061e002422b842d0c6645bc00391d31efa02c404c40458c6645940298021052a089c12a8d130ada1d247b4842f03c900fe319803e8013029400480f10d7e5b2400540098042011419b815f01d62e6c05286bf2d920a545cf95bb00122acc5cc823715e2099c1a9822a808b01dc01080ff008a057c3b780eb173e2e6cb12827710e2203447e96e5173a4a045c44045808a024c00680a500ee1d8c35f8ba50d020b0c165844d172e4df444f86391139024e6fd80a4808b0a54022835304ce029435f96c9004200243f680b2808b01145d2904501fe029435f96c900ee00840048b9b01d61fb40018e0515662e5c05f8d9a808b029435f815f0fde000c11740178366002a004c0a50d7e136c022924905720adc14a87ed071a0e2c001919b220643cc006825307c6002400b856d0522033c1bc4045856e029435f80930716011408684d6808b0114728924905ba0aa4079410d80420a5484d836481e70bfc06b40f18ba201da06bc0d71a7a43b43e988630f1e004206bc0211d1e3cca022c2b70126011415c8295000a01ca049c0a50d7e008414a87ed09b2518404980490241024e05286bf1cca39440d98eb2807300e43098092816301dc14a8613042e0d1c02340a5803602c414a80a5000e035c02c80032336440c00690f304a62714852800881af029484180b1014a001c00d802d2b3e1dd40118a5c815f241405740a5a492006c05880d7085a0a540168049000a0294276853b00e5035e05882dd003603c4702802d1ca20f7c06b80230eea18ac3ba8023052a0d841b186d9016a043400682d308ca007c0b140f19c9e006c078829500920414217811281e310b472740e98646432c00640d780223a8414e9022819f001448a40b18162008c00d40b18036033cadd8295016a58ac15480d700b2492405840d7852a02d415483370042001c8cd81692046002c009878f1f29033e00d8193052a036a059cb9b01d502c601081930016004c19b8f5b1f2a07ec3ee8d3c813300847d290c1202241dc26f8e748043008404c80b11c0900860108295045a1de4274864d01321fb4193800302a60034038c88500e23f5c14d8fa880e3221474b403f852a001c01340218162026401f82951c0a001c8cd80b5086604dc15d80212206352465580270ad601c413994f31f0901c64e2901a80430a5405880991c0a02d415e80210aee15bc129825500062b3400a824d0eea04541394021813200fc14a80b11c0a466c2198503026e001c0388003004e28bc0598021019e035c4e280f101d22c02078ca0d1a2636b409c8747219103a603b826115f62bbc3098e9481af381400380d7002603540c68077157a4a4403f40d79c0a001c0098cbf01a9033e21981930a4e462cb3180d6804301c405980b1013238144498295003200845138254816702c404c8e05052a000c01f919b086651ac48a8f070a6901c614a80b10132381405a82bb057a04dc01f919b0866094c5fd90f3138a15ac1348017003203c47f3838d071601c4a69821511b613bc86e971d20f102c614a82b50169029666480a907be002a04cc099052a02d40248005057a0aec039c121071a0e2c0394099885e0a5405a82bd01320e3c002896922ca0a640e78543044e076c8b780e90c66) (q (ReplayFast.packedGroup 6 0x10acb1581dd03ae14bc26a800f07221d1c015844b0a525a4400d84a5037600e485d82c9054e30aca4a83eb050a010404e817a808300dc015803907ae053400a82ff1e12129c6a580410175003e00a962b0a5e00ac01c800306ba003c16490ba801f14bc299838d002a000c1a984d5094a14a40dd8037005600e41eb814d0a060bfc09e80b70546112ca4a80630afa17fc301835108563c242538d4b012e01dc00d8b53017634841d5804110360294007877d22ba33c47b58f6d0b92017205dc077002208c412587d30efa3e6c33f8b55156e2edc17d80ac812f2e1c561953717a5018e294838d03ba00dc0158015000602dc225823d0546525421580150636000c252852f02ba06ec01c83d7029a0bfc78484a70b460fac13a8d4b013a010403180cd0f2e1e6c3be87d904963d7c7b193b71c15018e2538e991d5e3ac47458de900c604a412140419a420eac716881b014a32cc746403787fe00ae015855509a601640d884da8057155426d8363002900665cc801b01fe2acc5bc867f08dd005600a855500320fac00a81630032134c25b8f41088a03aa00ac16300da005200cc163002a0b24020802b0002089c4e5803700320a8c04b84cd2ce64fac05d81ad1362112c07c40bba57e0dc4407409780560d94020800113960e3401b82a327d613540c09373012e2c7c145853d23be1c3c95f4097802a1914ad4404188ae0062015c01908ae00dc08e8019005601040b18d130eb60054b5480770036025c0338c9900fe1e945558abd065a2ac4111950b0d86219a04bc0152d520f5c14a800d2a82285a020c3f50033058c00c842d0e0e4d84096812b28a614bc11481e6803300dc00a80190082000415384330c0a02ec884404180825aa4b644041a492006401b800d12e2030cb548ed68033492400c80591431006600c87ed040d006600c81d703ba56ec020855528a63ce40f54041a7d6083c19e83651362132c6844019ab76010400c80970aaa134c0c08d08812f00dc0f0801501d20a9c0eb81dd1e820adc29784db28a6025c7f4866f06fd010696a80d6806f015496a80370082035e0b2812b0aaa514a020c037234648d4003804114323b5c4e28eb481871ccc7f78697174901068d1916500aa00dc02080c3089a4b54219841904da134a061c0eb0aae2002020c0150e6600dc979856f00aa4b540618ba51fde0e2c1b282c900822fe426b4041a2ca39aca3a403780aa058c015822708960c12015c2c90029007680a8fff1d3e401c020825a802b005422b816327d600ac881840f002a00e420083d70262003409e95bb071a0fd41f58f65094e168c00e8f29006e419c2c081dd03ae108c06b80b5056a0b147a19167232e09ca06bc3ab103643b4167878b1eb23824776949d0872087c05283db212e1afc3b1859b27e1029679d8f3700823a1a01bc52902f100760b189cb005604c4097833f006e0cecb3984d51c223cd4739801c8057058c00a803907ae275c770859b014a00ac52b83cb0e76285a068c03907ae404c74f8fad202a16240518e2d07ea3ffa052c16313ae005401c82d0802b005492486bf014a06a40094037a0763c9a00ac4db009204c411680d1220600542aa803700ae200201bd24902be003450c8ba5006e0d7c0524037a492057cb1f8433089a101c1678ded01ce3a145f2820d0a2d00563bc822d009203742a380d726c200542268037141e13dc35c40dd8aaa03b206bc22d16350346098800904f90106412879d0082048a00bc3d72d92005a065d2490025030e1eb92490026006c03b83d7001206a4061800d015e057c16480d1010e0554065804681a3006c03b815f15862aac065c6812159030eb3880ae81732d241648b60816701dc2058b4316922cf433f961e815f006c07883d701660b240578077065a021c04790eb02a902ce92496c9001206a485b40afad92492485b40a9870e1aa41d7408b8292022a04ac67f03ed022e10f860d2cf101ee0cf875f0a2a154404a404b84460d0c02581f880d74434b12403d85064c4413a4039807201ac2a484d5007a064c03585490072007c03d81170a6901ee01e8105052a001401c801f121601ec1b18163001a022c24182590b6d022e0fe808b069501ee01e8039121600b43ba8295003e56f452380b50eea0e44100802d11d20dfc1c08105052a0a240e180430242466c1a5404382c6295c04485a2807b00f40c9807a807b01ac2a48039003e0a5426a95ef020a02d4059803d2a32144443988ad00ee184c2b89725024a4a44588403d807a010c580403d819600f40618513018e338a021c7670a2647dc946804310e604d40a4953480d701dc054806b08ae006c0f68075060502a635f807b88ae00e426a4075811e031c4a382f480d700e400f83d700d6008cb38801b00462bd40af8295016a0aa403b8aa515ee02ac5808b2f017259bc33f8613116622ec57687ff100a22849c6937d077d01ae00f8afa8073007c264803915f60f5c00f84cd099200e4552844b055a034403b8af32a1621dc8718871108221d440182a9094a0084b92801b02762bd497c8d3f053a546c16f8809001a5a7c5764039899200e455e807f018e01dc1a180e50fcd00e626481ed099a007c01c806b003601c45bd831300e901c60a485130a9e21d43da82c100ee0dbc0a0406b80425a7c029c3b3001900e62648bb70992) (ReplayFast.packedGroup 6 0x16c0af802b00c2064c00d800700660c4c57a803f15da007417582c901222b9c010969e800f018401581930036057c0038fed0ede00cc8e3918b00821fbc1018513029236247748219001e441439780bf23da1f84ad789ef0125001e030815f005601dc01980af0082001c0048b9d01fe25ec4bf8b3900be00d2020c077130e262c056800305f62cf401ac2c90039001e02d802b02be00cc03080770ece013c1648007007200d42058385033e0102003c02702220a5c0038e4f01f61582027c02b00ee1d9c00e838900e60bac0128b8d0082013a039c02b00360d6403b81c700c725bc4b582fa80c3016c0af802b00ee2bec0018b430326090400d8bb7029201847e3803305920bac5e39603003a2e3c3138859177e0096012969e80c33fb4774800f0e65016eadd854480a7002459c403f80ee04ec49c893505f500d60af80fb2d622cda015c07f007e014c01a805b00a600d416495bb1552014c03b803f157a00ac561861304f5016e552802f0781014e03b807f007e2af40158913121e0024554805b03262b0c0298aa526a2037c558805d859205d400e405380122aa402d8193007e58ac164801d00a601b201fc03f00460b2401a805b802e2aca01fcaa908ae0022017c0090072018401f829500c2002401c8005005e00b470d8470805f01840048039005e01740bb83b700ba000c00480c7043601dc02d80d302062ec2030c009018e00e4752405d88960022017c08100120f5c0638021043601dc02e83ef005e4934309894701623a4a017c02f00062f4a02ec29503761c5a02dc07517a501160dd8c68805f02040638003037601dc6348c9080070a540dd96e50006001c0cb802f009238144fd8882805f001c14a8073028a1c5c70240038012000c01c82950ede1cb438096e508e1000e004805b052a00bc399850303265b943898039000628cc04c80e0800700e40018633008a3c6202dc00900720a54694800322060ea40064035806a02d202bc7670c4e5bf448c922d1c26183c438887922fa02a413c405598d2052a01ac29508ae0f5c00e807f01c601dc55e890f1226189c01580350326006c171962510be0d0c03594b50b121724438917d101a4754030808c806b01dc22b8abd00560074561807f1226243c14a8055006a2a949a880df02ea2ac201ac077157a00ac00e8627158601fc489890f01c60a541c481bb2c56191400d8abb18d60b8c42f881500d652d441685890b9200d49e086c300ba1e5a02ac29500a601dc03f8abd1226243c55b806d19f221a427a4053801a2b0c03b807f157a244c4878503245a21a44398ab1115a1bd43dc8ab680871a24077872910ba1ee425186f10d4e103440d83150ff20ba2020d62510e645dc28992fd048a03f41bb403d9fda0054774403b8d9e00ea01bc2a5053e459c48a40338a4e0b52015c223044201fa00ec01d16b6115c00e8b5b0046005c5a8401d96aa2aac01b8ae900a6055401b8ae90a2601dc3b381490632091407e8223245e21dc87188750f6a022c5a888710a9200ac5a6835d05d62d3c1c280df033e2d841de92050ede05ac0c48b571fda0074774402b82aa00dc574851300ee09143b38149063203f4111922f10ee438c43a87b501162d44403885710fa21c41c3817105820fcc9c5801b033e2d640c9802b0066301a01bcb55006e56ec5b04037816a2aac7d8851110ea21c43da885710b600dc00d86cf169a19145ac803d01ea0d745ab9687180100f600d86cf169a055411180770ece0034aa8807916ae00546dc4037955658acb39800d10ba2d32015c15515d2087c06f8b4f26a221d4403885710e22d540a4802b16b2014c019d66d05b206dc016877507ae01dc3b3815506c60bac98282f10dd62df45a691c516ae0e1c354928b06720c241df402b80ee1d9cb77400f885e003a00ec015032644eca30831d01120fc2007c02b08ae003c01c80fb002a00cc00e8055053e093c1f59107099a44140b082750e9a1d4c093401d805600cc266800f003a115c01c80fb07ae00541538041006e015c1f383b11ffa441c01e40418056007422b800f007203ec01982c91292441400a88110aea15f41389461106500de15382772e360a043d28711003601dc80581c706b201ac5a640338056007422b800f007203ec01b801509aa0104074812f0086016c32a8032808300ac22b8015007203ec89e8535006e01541278ffd220e23a4280841b00671dd40e1401d8aaa003c1c68015220a000c0158039003a5b943968701102203ea00ec015001e0d8c26a84a5071a0d744a4910507160c6c0018353006e00ac01c83d70a060bfc09e85351f3a160c00e80b705464f8c95f959d089608fc1a882650d6e352c0198f09012e006c05d8d210756206c052877d22ba3d3a00ec2c901f5003e2978533002a0574015803907ae0534b1584d5001e112c0208a572276018c5a494c504aa466c2c38423167a007433f801a80c700ac01b81bb002a58ac26a8a57227607741c8875b0a0604f4164829f00ee006c5a98063012e034433f8b55156e2edc4c380ad13160bea031c0152c56006c03b850305fe04f46919185201619fc215854b017a52cc7ec8f0910ea21c42e486c30c1221441f086910941010600a852f2c56135400785292d22018c2998503027a01048c2809680c758aca3093730b8601f2020c01502ba)))) (q (q (ReplayFast.packedGroup 6 0x7e1ae80248033038c1c288cf118a07fc8be83e102de199434d8699237d005e03b875f0e42233c466881711422c0c9be84692b5e2eaa00ac01b0592062c03b80d90c8a003c48a8bc7027a02546b98bbf1b722e02007c22701b24d140078914800b00040098009000601dc0028b43042e00e400a8017003619fc85f4017802a004c00280770006085c0088afb000258ac006868920a5001600080050a22005659e8001001201dc01c8ede800b0004008802b0026062c00483d700ee001409d840b044e007c0108613016a0aa400a800d2e4a3a547d1811f077e04cc07b908d019e0bac4ae8547078a428a00ac077013602b2002c011005600240098001002a2b9c0018005002e0064b15810080332cd400d83130669005e0158001002a004457396730036005c1ae8c350019005e008802b0012004c0c58001002a2b9cb39801b000a2cdc37a822700ee48b443988ad0006344c05a87470e92005c0c0946122762cf408080b327360a3415d893d0cfe04e46aa95af26e6190459d83b7155d005e00984d5000200ac004801500222b9c0028b370dea0e1403b922d10e221043af80192ce6005c00d8b3f0d3a0c841d64019800200ac004801500222b9c0028b370dea01dc9168875100e215c43c875f07ae2cd401183532a6e04f400c8b3f251602a4176938c80475aa401394c50215006659a801115ce00ac00c801b06260d9200cd62b0eea029c357800d069a0c1a002c22700ee48b44388841035a001406781e7027a003c109802706a6529c59f80172a6e2cd200bc077239e581c1db8d3f167500569368076800300440158013031600240018bd31602005400c8017008e01dc916887721c621f400092f900450006023800122f6008e2258bb080032d2400f8047010203f401383f3071a2e1c2918000803300ac001801317a600445808015002e011c03b922d10e245f443e89af1366062c00c8b95070a0b2400e862701c6361448c91950cca384c051808505c1005e03b8047135e26cc00b8019172a069c3228bcc80330a544348034802f06640f981f500ee011c3b38b4926b6240400f80bf01022834013813d06a64e7200ac01100062c041138503002e2e541c28015033207940f380d90091005e1139345000a4b2a00ac00300222c040098bd30056062c00480150032005c00d40198006140c0098bd300222c04b548179179a14145de4017801a01dc02389af13660d6c15582fb021e2e1c00e80b901020b2400f8001004d005603b80470ece26bcb15801b29b221c443b884121c6112c5d880e522f634fc9319205077a02140c4816d00950046009800300222f4c0238077005e26bc4d9802b05f602e2008c0770056004c0088015015a052400181bb0542062c047875f23ee21cc8bb920902660b2400e862710e245f419995c303ea03240184015811e01dc39f840a802306ec009800907ae000c0158077005e00445a180fb20e2255c4ad807b002a01dc9168873115a21d442888030f6a0f5c59b801700360064006832f028e010c08240198eea0d8c01686eb167a2cfc4858ffa802f01dcad8803b001a0bac59a401180ee1d7c015801303160024001801705920074022801100322f1c03b818b13361bcc01180e30c4e0e244cb802f0ebe0f5c83080c1018a010401987bd113623140e6864b275246a489280650b521824360865d10fd00ce0718627071245f442d83bd232a139c0b685fb02ad008e071862707121d7c01181090f3e1e848be880d07c20ef445682b302de00ca00cc0e31336062c03b8019171e31b40118041a48a05245db402381c6189c1c4875f0106008c3fb8813119e0abc1598033a24a0cc2011c7c303fe0614904401980ee51ac00387f70f860ccc5db401181c6004c4cb899b037600ac0c5800907ae01dc0d0819b033a067c5e38b8f2cda51ac00387f722fa1e9c44d810702124ea406281bd010607143bd80d5104a1f4ca3a86a7282a004200bc3d700ee037c01a8015a6a221dc45090e310e245f428a875f0c4e013448c973501c646549d482b30b1216b48d887eb0fbe1e04a2485d506b21a7c050401388ae00260048023002e004c00180ab173259bc23c4009802649240048003005601dc00a80db16862b9c07d840b03521d9c94d91f1030d0056015818b0026000c00c8015015d00660048077173e03fc5d28af112f625fc9a880df00ba2e2200ac02b002a021c06540158eea00ac0c58013000601dc023808f02761d7ca6b80df10ea04cc42b82c9003a016431384ad003200cc020800d0752072c00a8e0c80830bac0a08171020a14b41ee928b03620562019c02b0006011cab8800d05d605040b88c1d020900661a983632ae20032009c003005601dc00c8013008e023c07f875f29ae21d43da80af2c5659cc006814110ba0412009c0190056492400180590026002c04382cb2c5659cc68440198006008c00b8ba50a5e34e403b802300361d8c02980d9201e04f400a966f0031001e13b8281232a0072000c0b5044e007c00081df00a100060068f131c9e0adc5868001060d000eadd800706a6016c015815f031600cc1b1835d00360104027808f178e2edc5c08003034205245a1809f01c600d2027c18b06c6006c1ae835300ee5364189887512de25ac5bf8b7b02821ed40a480712b66017c01a8b3480832bec1898aec800f) (ReplayFast.packedGroup 4 0x401580130316000c03b801b002e0034033836504ae0b240c7803d2c4a00740c28ab9162621c41c4862701c601ac1de860912de25ac8be806f0685005e003802b0036001401a80770626003e03181408017001c002801100560b2400e800b003601cc01f822701b219149a2800f122a140c7f6813d06ca34bc17994af02d62df48ef92ba80170014164801d000e0a5403b80010ebe004401580130316000c005962b027624d449c805480170014164801d000e0a5403b80010ebe004401580130316000c005813b126a24e40a585031cc23df2005c00d0012005c266800a802f5aa41a980010056001c5be8015a94a0412005c02d0eea596a003c00500ee00043af80110056004c0048003011e2bec11380152c561dd416496a9005a59cc006801d06a62e041c4862702e200a400581ad006e0bdc28180d90c8a003c48a82a7178e2edc09e821300d2001c34495fd06fe1fdc1db874f108a34fc23584bb17560a3c5df400b80ee00743138b81001a1afc4cb899b0ebe0f5c5c78c6d0e460b6c99d800b177e13340538fd71f0e1824307825d10fd0056002801100262bec0008009000600ac5db801b002a2e3c63682c90cfe265c4cd808f00ee1d7c0c5801d0c4e038c3228bc70a1602540d38bbf07ca2e0435d8181002e182430780192351)) (q (ReplayFast.packedGroup 2 0x26003802b00220024002400b86c25aa4004c03f0069000e0038005000200440158013031600241eb800300ee002c00b86bf0eea003c164962b06c600b400e813b15de1bac37a8c6900ae2bda007c017000e00140008011005600d4006803f2d520d4c00781710029003e0078076802f002c0038005052a) (q (ReplayFast.packedGroup 1 0x6c004800f003a189c322800d05d60d7400f830b002a5364aa988710d860f82006c01b001a01b42818c34802b01dc099897712e60bea007c2c90009) (ReplayFast.packedGroup 0 0x3b802b0026062c00880010ebe001400380030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32929 : (runProg 6 (evenMask 217) (s32929,get4 s32929 0) p32929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h44 h76 h84 h88 h94 h96 h102 h104 h106 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s32929 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3561,Z7654,(R u1 Z3 1)⟩,⟨(R u79 Z742 79),Z4500,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1862 104),Z5417,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2743 113),Z6744,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z141,Z3767,Z7773,Z141⟩,⟨Z1051,(R Z4792 u106 106),Z1051,Z1051⟩,⟨(R Z2131 u106 106),Z5991,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2978,Z6895,Z2978,Z2978⟩⟩,⟨⟨(R Z374 u24 24),Z4028,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1290,(R (R Z5072 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2347,Z6220,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R (R (R Z7126 u30 30) u94 94) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4216 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5243 u20 20) u84 84),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2537 113),Z6540,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z7291 u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3637,(R (R Z7694 u30 30) u94 94),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),Z4640,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5577,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2808 63),(R Z6791 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3829,(R Z7814 u122 122),(R u1 Z199 1)⟩,⟨(R u88 Z1105 88),Z4900,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2159 u44 44),(R (R Z6059 u30 30) u94 94),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3030 63),(R (R Z6982 u30 30) u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4084 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1335 u94 94),(R Z5176 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u102 Z2376 102),Z6304,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3198,(R Z7163 u44 44),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4242 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5274 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2577 113),Z6591,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3393,(R Z7389 u44 44),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R (R (R Z7723 u30 30) u44 44) u94 94),(R u1 Z42 1)⟩,⟨Z864,Z4704,Z864,Z864⟩,⟨(R u104 Z2006 104),Z5784,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2860,(R (R Z6835 u30 30) u94 94),Z2860,Z2860⟩⟩,⟨⟨Z249,Z3866,(R Z7849 u118 118),Z249⟩,⟨Z1167,(R (R (R Z4935 u20 20) u76 76) u84 84),Z1167,Z1167⟩,⟨Z2237,(R (R Z6125 u30 30) u94 94),Z2237,Z2237⟩,⟨Z3073,(R Z7033 u122 122),Z3073,Z3073⟩⟩,⟨⟨Z465,Z4140,Z465,Z465⟩,⟨Z1375,(R (R Z5203 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6452 u30 30) u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),Z7217,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z680,Z4300,Z680,Z680⟩,⟨Z1789,(R (R Z5300 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2635 113),(R Z6668 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,Z7450,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R Z7740 u122 122),(R u1 Z91 1)⟩,⟨(R Z938 u20 20),Z4764,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5853,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2920 49),Z6860,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z3907 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1254,(R (R Z5041 u76 76) u106 106),Z1254,Z1254⟩,⟨Z2303,Z6171,Z2303,Z2303⟩,⟨Z3117,Z7101,Z3117,Z3117⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4196 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u96 Z1427 96),(R (R Z5221 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2514 49),(R (R Z6512 u30 30) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),(R Z7252 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z715,Z4420,Z715,Z715⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5333 u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2687,Z6714,Z2687,Z2687⟩,⟨Z3501,(R Z7618 u44 44),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3578,(R Z7677 u122 122),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),Z4560,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,Z5471,Z1885,Z1885⟩,⟨Z2755,(R (R Z6753 u30 30) u94 94),Z2755,Z2755⟩⟩,⟨⟨Z163,Z3774,(R Z7786 u122 122),Z163⟩,⟨Z1064,Z4822,Z1064,Z1064⟩,⟨Z2141,(R Z6012 u44 44),Z2141,Z2141⟩,⟨Z2984,(R (R Z6906 u30 30) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4044,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1297,(R Z5108 u106 106),Z1297,Z1297⟩,⟨Z2352,(R Z6232 u122 122),Z2352,Z2352⟩,⟨(R u127 Z3163 127),Z7133,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z573,(R (R (R Z4226 u20 20) u84 84) u106 106),Z573,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5248 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6552 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R (R Z7332 u30 30) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R (R (R Z7700 u30 30) u44 44) u94 94),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),(R Z4656 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1959 102),Z5585,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2824 63),(R Z6817 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3842,(R Z7834 u44 44),(R u1 Z207 1)⟩,⟨Z1129,(R (R (R Z4921 u20 20) u76 76) u84 84),Z1129,Z1129⟩,⟨(R Z2211 u44 44),Z6079,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z6989 u30 30) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4100 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5188,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u102 Z2383 102),Z6328,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3203 u30 30),Z7167,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4246 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1734 u38 38),(R (R Z5287 u20 20) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2596 49),Z6607,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3399,(R (R Z7412 u30 30) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R (R Z7727 u30 30) u94 94),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),Z4720,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2029,(R Z5819 u106 106),Z2029,Z2029⟩,⟨(R (R Z2883 u24 24) u40 40),Z6842,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3875,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R Z4944 u76 76),(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z2273,Z6132,Z2273,Z2273⟩,⟨(R Z3092 u44 44),(R Z7048 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z472,Z4160,Z472,Z472⟩,⟨(R Z1388 u95 95),(R (R Z5207 u20 20) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2454,Z6472,Z2454,Z2454⟩,⟨(R u127 Z3250 127),(R Z7233 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4344 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1800,(R (R Z5304 u20 20) u84 84),Z1800,Z1800⟩,⟨Z2652,(R Z6679 u44 44),Z2652,Z2652⟩,⟨Z3462,(R Z7573 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3745,Z7756,(R u1 Z102 1)⟩,⟨Z960,(R (R Z4771 u20 20) u84 84),Z960,Z960⟩,⟨Z2083,Z5871,Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R Z6873 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3976 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1261,(R (R Z5058 u20 20) u84 84),Z1261,Z1261⟩,⟨Z2321,Z6184,Z2321,Z2321⟩,⟨(R Z3121 u122 122),(R (R Z7107 u30 30) u94 94),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4200 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1464,(R (R Z5227 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u49 Z2524 49),(R (R Z6520 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R Z7260 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4444 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1847,Z5378,Z1847,Z1847⟩,⟨(R Z2696 u84 84),Z6721,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3517,(R Z7631 u122 122),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R Z7683 u118 118),(R u1 Z15 1)⟩,⟨(R u79 Z753 79),Z4576,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1893 u38 38),Z5546,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2766,Z6761,Z2766,Z2766⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3813,Z7791,(R (R Z188 u76 76) u84 84)⟩,⟨Z1074,Z4864,Z1074,Z1074⟩,⟨Z2145,(R Z6024 u118 118),Z2145,Z2145⟩,⟨Z2989,(R Z6927 u44 44),Z2989,Z2989⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1304,Z5130,Z1304,Z1304⟩,⟨Z2360,Z6272,Z2360,Z2360⟩,⟨Z3175,Z7139,Z3175,Z3175⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4232 u20 20) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5255 u20 20) u84 84),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u49 Z2546 49),(R Z6563 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R (R (R Z7348 u30 30) u44 44) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3652,(R (R (R Z7707 u30 30) u44 44) u94 94),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4672 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1968 102),Z5706,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2837 127),Z6823,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,(R Z7839 u122 122),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z4925 u20 20) u76 76) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2218,(R Z6095 u118 118),Z2218,Z2218⟩,⟨(R u127 Z3051 127),Z6995,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4116 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z5193 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2390,(R Z6348 u122 122),Z2390,Z2390⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7171 u122 122),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4250 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1750 102),(R (R Z5291 u20 20) u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2610 49),Z6619,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R (R Z7436 u30 30) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R (R (R Z7731 u30 30) u94 94) u122 122),(R u65 Z66 65)⟩,⟨(R Z911 u84 84),Z4732,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5828,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u88 Z2892 88),(R Z6846 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z287,Z3879,Z287,Z287⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z4956 u76 76),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R Z2289 u106 106),Z6148,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3096 u44 44),(R (R Z7057 u30 30) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z481,Z4176,Z481,Z481⟩,⟨(R Z1393 u95 95),(R (R Z5212 u20 20) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2478 u40 40),(R Z6492 u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3255 127),(R (R Z7240 u30 30) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4360,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1814,(R (R Z5308 u20 20) u84 84),Z1814,Z1814⟩,⟨Z2664,(R (R Z6688 u44 44) u122 122),Z2664,Z2664⟩,⟨Z3467,(R (R (R Z7583 u30 30) u44 44) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R (R Z7761 u44 44) u118 118),(R u65 Z117 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4777 u20 20) u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2090,Z5959,Z2090,Z2090⟩,⟨(R u113 Z2956 113),(R (R Z6877 u44 44) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3984 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1267,(R (R Z5063 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2338,Z6197,Z2338,Z2338⟩,⟨(R u63 Z3125 63),(R Z7117 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4204 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1473,(R (R Z5231 u20 20) u84 84),Z1473,Z1473⟩,⟨(R u113 Z2528 113),(R (R (R Z6527 u30 30) u94 94) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),Z7279,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4460,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1852,(R Z5390 u106 106),Z1852,Z1852⟩,⟨Z2700,(R Z6729 u118 118),Z2700,Z2700⟩,⟨Z3525,(R (R Z7640 u30 30) u94 94),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R (R Z7689 u30 30) u94 94),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R Z4624 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1901 102),(R Z5567 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2777 u38 38),(R (R Z6782 u30 30) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3823,(R (R Z7796 u118 118) u122 122),(R (R Z192 u76 76) u84 84)⟩,⟨Z1083,(R Z4885 u106 106),Z1083,Z1083⟩,⟨Z2155,Z6036,Z2155,Z2155⟩,⟨(R u63 Z3019 63),Z6961,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4064 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1316,Z5156,Z1316,Z1316⟩,⟨(R Z2369 u38 38),Z6284,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3185,Z7159,Z3185,Z3185⟩⟩,⟨⟨Z618,(R (R Z4238 u20 20) u84 84),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6583 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,Z7356,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R (R (R Z7711 u30 30) u94 94) u122 122),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4688,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1990,(R Z5772 u106 106),Z1990,Z1990⟩,⟨(R u127 Z2850 127),(R (R Z6830 u30 30) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R (R Z7845 u44 44) u122 122),(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2225,Z6108,Z2225,Z2225⟩,⟨(R u127 Z3062 127),(R Z7007 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4123 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1367,(R (R Z5198 u20 20) u84 84),Z1367,Z1367⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6412,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7183 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,Z4276,Z669,Z669⟩,⟨Z1770,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2624 113),(R Z6656 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,(R (R (R Z7442 u30 30) u94 94) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R Z7736 u44 44),(R u65 Z71 65)⟩,⟨Z915,(R (R Z4744 u76 76) u106 106),Z915,Z915⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5848 u106 106),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6851 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u102 Z293 102),Z3883,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1235,(R Z4976 u76 76),Z1235,Z1235⟩,⟨(R Z2293 u76 76),Z6159,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3107,(R (R Z7071 u30 30) u94 94),Z3107,Z3107⟩⟩,⟨⟨Z485,(R (R Z4190 u20 20) u84 84),Z485,Z485⟩,⟨Z1404,(R (R Z5217 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2503,(R (R Z6500 u30 30) u94 94),Z2503,Z2503⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7245 u30 30) u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z706,Z4400,Z706,Z706⟩,⟨Z1821,(R (R Z5312 u20 20) u84 84),Z1821,Z1821⟩,⟨(R Z2673 u20 20),(R Z6700 u122 122),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3495,(R (R (R Z7587 u30 30) u94 94) u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R Z7765 u122 122),(R u65 Z128 65)⟩,⟨Z1025,(R (R Z4781 u20 20) u84 84),Z1025,Z1025⟩,⟨Z2108,Z5984,Z2108,Z2108⟩,⟨Z2968,(R Z6881 u118 118),Z2968,Z2968⟩⟩,⟨⟨Z349,Z4004,Z349,Z349⟩,⟨Z1285,(R (R Z5068 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2342,Z6212,Z2342,Z2342⟩,⟨(R u63 Z3137 63),(R (R Z7122 u30 30) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4208 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R (R Z5237 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u113 Z2532 113),(R (R (R Z6532 u30 30) u94 94) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7285 u44 44) u118 118),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4484,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1857 104),(R Z5402 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2707 49),Z6738,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,Z7646,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R Z7655 u44 44),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),Z4504,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1863 104),Z5427,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2744 113),(R Z6747 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z146,Z3769,(R Z7782 u44 44),Z146⟩,⟨Z1057,Z4795,Z1057,Z1057⟩,⟨(R Z2133 u106 106),Z5992,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2979,(R Z6896 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R Z375 u40 40),Z4032,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1291,Z5074,Z1291,Z1291⟩,⟨Z2348,Z6223,Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R (R (R Z7127 u30 30) u94 94) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4222 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1499 u95 95),(R (R Z5244 u20 20) u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2538 113),Z6547,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,(R (R Z7292 u118 118) u122 122),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,(R (R (R Z7695 u30 30) u94 94) u118 118),(R u65 Z26 65)⟩,⟨(R u15 Z767 15),Z4644,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5580,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2811 63),(R (R Z6807 u30 30) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R Z7816 u122 122),(R u1 Z200 1)⟩,⟨Z1108,Z4902,Z1108,Z1108⟩,⟨(R Z2162 u44 44),(R (R Z6060 u30 30) u94 94),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3031 63),(R (R Z6984 u30 30) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5177 u106 106),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2377,(R (R Z6308 u30 30) u94 94),Z2377,Z2377⟩,⟨(R Z3199 u30 30),(R Z7164 u44 44),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4243 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5275 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2593 u118 118) u122 122),(R Z6595 u118 118),(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩,⟨Z3394,(R (R Z7390 u44 44) u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R (R (R Z7724 u30 30) u44 44) u94 94),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),Z4708,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z2009 104),Z5785,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2870,(R (R Z6836 u30 30) u94 94),Z2870,Z2870⟩⟩,⟨⟨Z255,Z3868,(R Z7850 u122 122),Z255⟩,⟨Z1171,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1171,Z1171⟩,⟨Z2238,(R (R Z6127 u30 30) u94 94),Z2238,Z2238⟩,⟨Z3080,(R (R Z7042 u30 30) u94 94),Z3080,Z3080⟩⟩,⟨⟨Z466,Z4144,Z466,Z466⟩,⟨Z1376,(R (R Z5204 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6456,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7222 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z682,Z4304,Z682,Z682⟩,⟨Z1791,(R (R Z5301 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R Z6672 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R Z7452 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,Z7742,(R u1 Z92 1)⟩,⟨(R Z940 u20 20),(R (R Z4768 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2073 104),Z5865,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2921 49),(R Z6869 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3950,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1257,(R Z5052 u76 76),Z1257,Z1257⟩,⟨Z2313,Z6172,Z2313,Z2313⟩,⟨(R Z3118 u122 122),(R Z7102 u44 44),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4197 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u96 Z1433 96),(R (R Z5222 u20 20) u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u49 Z2515 49),(R (R (R Z6515 u30 30) u44 44) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z7254,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4424,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5339,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2690,Z6716,Z2690,Z2690⟩,⟨Z3503,(R Z7622 u122 122),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R Z7679 u44 44),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R Z4564 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,Z5486,Z1886,Z1886⟩,⟨Z2757,Z6754,Z2757,Z2757⟩⟩,⟨⟨(R Z164 u20 20),Z3793,(R Z7788 u44 44),(R Z164 u20 20)⟩,⟨Z1070,Z4823,Z1070,Z1070⟩,⟨Z2142,Z6015,Z2142,Z2142⟩,⟨Z2986,Z6907,Z2986,Z2986⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4048,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1298,Z5110,Z1298,Z1298⟩,⟨Z2354,(R (R Z6252 u30 30) u94 94),Z2354,Z2354⟩,⟨(R u127 Z3164 127),Z7134,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z576,(R (R (R Z4227 u20 20) u84 84) u106 106),Z576,Z576⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2543 49),Z6555,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R Z7338 u44 44),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R (R Z7701 u30 30) u94 94),(R u65 Z30 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4660 u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5610 u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2826 63),(R (R Z6818 u30 30) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3845,(R (R Z7836 u44 44) u122 122),(R u1 Z211 1)⟩,⟨Z1141,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1141,Z1141⟩,⟨(R Z2212 u44 44),(R Z6083 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),(R (R (R Z6990 u30 30) u94 94) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4104 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5189,Z1341,Z1341⟩,⟨Z2384,(R Z6332 u44 44),Z2384,Z2384⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7168 u118 118),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4247 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1735 u38 38),(R (R Z5288 u20 20) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2597 49),(R Z6611 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R (R Z7423 u30 30) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R (R (R Z7728 u30 30) u94 94) u118 118),(R u65 Z63 65)⟩,⟨Z889,Z4722,Z889,Z889⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5821 u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6843 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u38 38),Z3876,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1212 88),(R (R Z4945 u76 76) u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2274,Z6136,Z2274,Z2274⟩,⟨Z3093,Z7049,Z3093,Z3093⟩⟩,⟨⟨Z475,(R Z4164 u106 106),Z475,Z475⟩,⟨(R Z1389 u95 95),(R (R Z5208 u20 20) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6473 u44 44),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),(R Z7237 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,Z4348,Z693,Z693⟩,⟨Z1811,(R (R Z5305 u20 20) u84 84),Z1811,Z1811⟩,⟨Z2653,(R (R Z6683 u44 44) u118 118),Z2653,Z2653⟩,⟨Z3463,(R (R Z7578 u30 30) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R Z7758 u122 122),(R u1 Z104 1)⟩,⟨Z961,(R (R Z4772 u20 20) u84 84),Z961,Z961⟩,⟨Z2084,Z5872,Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R Z6874 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3978,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1262,(R (R Z5059 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2326,Z6188,Z2326,Z2326⟩,⟨Z3122,Z7108,Z3122,Z3122⟩⟩,⟨⟨Z512,(R (R Z4201 u20 20) u84 84),Z512,Z512⟩,⟨Z1465,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2525 113),(R (R Z6521 u30 30) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),Z7262,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4448,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u104 Z1849 104),Z5379,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2697 u84 84),Z6722,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3519,(R (R Z7633 u30 30) u94 94),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z7686 u122 122),(R u1 Z18 1)⟩,⟨(R u79 Z755 79),Z4580,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),Z5547,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2768,(R Z6762 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R Z189 u76 76),Z3814,(R Z7793 u122 122),(R Z189 u76 76)⟩,⟨Z1075,Z4866,Z1075,Z1075⟩,⟨Z2146,Z6031,Z2146,Z2146⟩,⟨Z2990,(R Z6930 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4055 u20 20) u76 76) u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1308,Z5152,Z1308,Z1308⟩,⟨Z2361,(R Z6276 u44 44),Z2361,Z2361⟩,⟨Z3177,Z7141,Z3177,Z3177⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4234 u20 20) u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1659,(R (R Z5256 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u49 Z2547 49),(R Z6564 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R (R Z7350 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3654,(R (R Z7708 u30 30) u94 94),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4676,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5766,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2840 127),(R Z6824 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R Z7841 u122 122),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z4927 u20 20) u76 76) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2219,(R Z6100 u122 122),Z2219,Z2219⟩,⟨(R u127 Z3056 127),(R Z6996 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4120 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R (R Z5194 u20 20) u84 84),Z1357,Z1357⟩,⟨(R u102 Z2394 102),(R (R Z6405 u30 30) u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R Z7177 u30 30) u94 94),(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4251 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1751 102),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2621 113),(R Z6623 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3433,(R (R (R Z7439 u30 30) u44 44) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R (R (R (R Z7732 u30 30) u94 94) u118 118) u122 122),(R u65 Z67 65)⟩,⟨(R Z912 u84 84),(R Z4733 u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u104 Z2064 104),(R Z5839 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6847 u122 122),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u102 Z288 102),Z3880,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R (R Z4972 u76 76) u106 106),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6151 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3097 u44 44),Z7058,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z482,Z4184,Z482,Z482⟩,⟨Z1394,(R (R Z5214 u20 20) u84 84),Z1394,Z1394⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6495 u30 30) u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),(R (R Z7242 u30 30) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4364,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1815,(R (R Z5309 u20 20) u84 84),Z1815,Z1815⟩,⟨(R Z2670 u20 20),Z6691,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3488,(R (R Z7584 u30 30) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R (R Z7762 u44 44) u122 122),(R u65 Z118 65)⟩,⟨(R Z967 u84 84),(R (R Z4778 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2096,Z5960,Z2096,Z2096⟩,⟨(R u113 Z2958 113),Z6878,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3988,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1268,(R (R Z5065 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2339,Z6199,Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R (R Z7118 u30 30) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4205 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R (R Z5232 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R (R (R Z6528 u30 30) u94 94) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),(R Z7282 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4464,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1853,(R Z5397 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2701 49),Z6731,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3536,(R (R (R Z7641 u30 30) u94 94) u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R (R Z7691 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z4628,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1905 102),(R Z5568 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2778 u38 38),Z6783,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3826,(R Z7809 u44 44),(R (R Z193 u76 76) u84 84)⟩,⟨Z1086,(R Z4887 u106 106),Z1086,Z1086⟩,⟨Z2156,Z6039,Z2156,Z2156⟩,⟨(R u63 Z3023 63),(R (R Z6971 u30 30) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z406,(R Z4067 u76 76),Z406,Z406⟩,⟨Z1317,(R Z5173 u106 106),Z1317,Z1317⟩,⟨(R Z2370 u38 38),(R Z6287 u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3188,Z7160,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4239 u20 20) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5271 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6584 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,(R Z7361 u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R (R (R Z7718 u30 30) u44 44) u94 94),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4692,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5773 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2852 127),(R (R Z6831 u30 30) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R (R Z7846 u44 44) u118 118),(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,Z6112,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z7023,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4124 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R (R Z5200 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6432 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7186 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,Z4284,Z671,Z671⟩,⟨Z1786,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1786,Z1786⟩,⟨(R u113 Z2632 113),Z6659,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3439,(R (R (R Z7443 u30 30) u94 94) u122 122),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7737,Z88⟩,⟨Z917,(R (R Z4751 u20 20) u84 84),Z917,Z917⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5849 u106 106),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2912,Z6852,Z2912,Z2912⟩⟩,⟨⟨Z294,Z3884,Z294,Z294⟩,⟨Z1236,(R Z4978 u76 76),Z1236,Z1236⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6163 u118 118),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3114,Z7072,Z3114,Z3114⟩⟩,⟨⟨Z491,(R (R Z4191 u20 20) u84 84),Z491,Z491⟩,⟨Z1410,(R (R Z5218 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u49 Z2509 49),(R (R Z6503 u30 30) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R (R (R Z7246 u30 30) u94 94) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z708,Z4404,Z708,Z708⟩,⟨Z1822,Z5317,Z1822,Z1822⟩,⟨Z2678,(R Z6703 u118 118),Z2678,Z2678⟩,⟨Z3496,(R Z7596 u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R Z7766 u118 118),(R u65 Z129 65)⟩,⟨Z1038,(R (R Z4782 u20 20) u84 84),Z1038,Z1038⟩,⟨Z2121,(R (R Z5985 u30 30) u94 94),Z2121,Z2121⟩,⟨Z2969,(R Z6882 u122 122),Z2969,Z2969⟩⟩,⟨⟨Z353,Z4012,Z353,Z353⟩,⟨Z1286,(R (R Z5069 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2343,(R Z6215 u44 44),Z2343,Z2343⟩,⟨(R u63 Z3139 63),(R (R (R Z7123 u30 30) u44 44) u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4213 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R (R Z5240 u20 20) u84 84) u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2533 113),Z6535,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R (R Z7286 u44 44) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z736 15),(R Z4488 u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1858,Z5408,Z1858,Z1858⟩,⟨(R u49 Z2719 49),Z6739,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,(R Z7647 u44 44),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,Z7657,(R u1 Z6 1)⟩,⟨(R u79 Z744 79),Z4508,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1868,Z5428,Z1868,Z1868⟩,⟨(R u113 Z2745 113),Z6749,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z152,Z3771,Z7783,Z152⟩,⟨Z1058,Z4814,Z1058,Z1058⟩,⟨(R Z2134 u106 106),Z5999,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2981,Z6897,Z2981,Z2981⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4036,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1292,(R Z5081 u106 106),Z1292,Z1292⟩,⟨Z2349,(R Z6227 u118 118),Z2349,Z2349⟩,⟨(R u127 Z3154 127),Z7131,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,(R (R Z4224 u20 20) u84 84),Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5245 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z6548,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,(R (R Z7296 u30 30) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R (R (R Z7696 u30 30) u94 94) u122 122),(R u65 Z27 65)⟩,⟨(R u79 Z786 79),Z4648,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5581,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2814 63),(R Z6813 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3831,(R (R Z7817 u118 118) u122 122),(R u1 Z201 1)⟩,⟨(R u88 Z1114 88),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2189,Z6063,Z2189,Z2189⟩,⟨(R u63 Z3035 63),(R (R (R Z6987 u30 30) u44 44) u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4096 u76 76) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5183,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2378,Z6311,Z2378,Z2378⟩,⟨(R Z3200 u30 30),(R (R Z7165 u44 44) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4244 u20 20) u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1712,(R (R Z5276 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2594,(R Z6596 u118 118),Z2594,Z2594⟩,⟨Z3395,(R Z7393 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R (R (R (R Z7725 u30 30) u44 44) u94 94) u118 118),(R u1 Z44 1)⟩,⟨(R Z886 u20 20),Z4712,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u104 Z2010 104),Z5786,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2880 u40 40),(R (R (R Z6837 u30 30) u94 94) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z258,Z3873,(R (R Z7851 u118 118) u122 122),Z258⟩,⟨Z1174,(R Z4938 u76 76),Z1174,Z1174⟩,⟨Z2240,(R (R Z6128 u30 30) u94 94),Z2240,Z2240⟩,⟨Z3082,Z7043,Z3082,Z3082⟩⟩,⟨⟨Z470,Z4149,Z470,Z470⟩,⟨Z1381,(R (R Z5205 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6460,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z7224,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z684,Z4320,Z684,Z684⟩,⟨Z1796,(R (R Z5302 u20 20) u84 84),Z1796,Z1796⟩,⟨Z2645,(R Z6675 u44 44),Z2645,Z2645⟩,⟨Z3458,Z7458,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R Z7754 u44 44),(R u1 Z100 1)⟩,⟨(R Z941 u20 20),(R (R Z4769 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2074 104),Z5868,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2927 49),Z6870,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3954,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1259,(R Z5056 u76 76),Z1259,Z1259⟩,⟨Z2318,Z6175,Z2318,Z2318⟩,⟨(R Z3119 u122 122),Z7104,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4198 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5223 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2517 49),(R (R (R Z6516 u30 30) u44 44) u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3270 63),(R Z7255 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4432,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 Z1845 104),Z5374,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2694,Z6719,Z2694,Z2694⟩,⟨Z3505,(R Z7624 u44 44),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R (R Z7680 u44 44) u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z4568,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1887,(R Z5525 u106 106),Z1887,Z1887⟩,⟨Z2762,Z6755,Z2762,Z2762⟩⟩,⟨⟨(R Z165 u20 20),Z3794,(R (R Z7789 u44 44) u118 118),(R Z165 u20 20)⟩,⟨Z1071,Z4841,Z1071,Z1071⟩,⟨Z2143,Z6019,Z2143,Z2143⟩,⟨Z2987,Z6908,Z2987,Z2987⟩⟩,⟨⟨(R u88 Z382 88),(R Z4052 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1302,Z5112,Z1302,Z1302⟩,⟨Z2355,Z6256,Z2355,Z2355⟩,⟨(R u127 Z3165 127),(R Z7135 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,(R (R (R Z4228 u20 20) u84 84) u106 106),Z579,Z579⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5253 u20 20) u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2544 49),Z6556,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R (R Z7343 u30 30) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R (R Z7702 u30 30) u94 94),(R u65 Z31 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4664 u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5665 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2829,Z6819,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z213 1),Z3847,Z7837,(R u1 Z213 1)⟩,⟨Z1142,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1142,Z1142⟩,⟨(R Z2214 u44 44),(R Z6084 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),(R (R (R Z6991 u30 30) u94 94) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4108 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,Z5191,Z1343,Z1343⟩,⟨(R u102 Z2388 102),Z6336,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),(R Z7169 u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4248 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1736,(R (R Z5289 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u49 Z2598 49),(R Z6612 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R Z7433 u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3703,(R (R (R Z7729 u30 30) u94 94) u122 122),(R u65 Z64 65)⟩,⟨Z907,Z4724,Z907,Z907⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5822 u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6844,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u38 38),Z3877,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4948 u76 76),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2276,Z6139,Z2276,Z2276⟩,⟨(R Z3094 u44 44),Z7050,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z478,Z4168,Z478,Z478⟩,⟨(R Z1390 u95 95),(R (R Z5209 u20 20) u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6475 u44 44),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z7238 u30 30) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4352,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1812,(R (R Z5306 u20 20) u84 84),Z1812,Z1812⟩,⟨Z2655,(R (R Z6684 u44 44) u118 118),Z2655,Z2655⟩,⟨Z3464,(R (R Z7579 u30 30) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3749,(R Z7759 u44 44),(R u65 Z115 65)⟩,⟨(R Z964 u84 84),(R (R Z4774 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2086,(R Z5934 u44 44),Z2086,Z2086⟩,⟨(R u113 Z2953 113),(R Z6875 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3980,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1264,(R (R Z5060 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2327,(R (R Z6192 u30 30) u94 94),Z2327,Z2327⟩,⟨(R Z3123 u122 122),Z7112,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4202 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1470 u30 30),(R (R Z5229 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2526 113),(R (R Z6524 u30 30) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R Z7263 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4452,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1850 104),Z5380,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2698 u84 84),(R Z6726 u44 44),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3521,(R (R (R Z7638 u30 30) u44 44) u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R (R Z7687 u118 118) u122 122),(R u65 Z19 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4584,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1896 u38 38),Z5548,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6763 u122 122),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z190 u84 84),Z3817,(R Z7794 u118 118),(R Z190 u84 84)⟩,⟨Z1076,Z4867,Z1076,Z1076⟩,⟨Z2153,Z6032,Z2153,Z2153⟩,⟨Z2991,(R (R Z6935 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4056 u20 20) u76 76) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1313 u30 30),Z5153,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2364,Z6279,Z2364,Z2364⟩,⟨Z3182,(R Z7147 u44 44),Z3182,Z3182⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4236 u20 20) u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5257 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6568 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,(R (R (R Z7351 u30 30) u94 94) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R (R Z7709 u30 30) u94 94),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4680,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R Z5768 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6826,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R (R Z7842 u118 118) u122 122),(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2223,Z6103,Z2223,Z2223⟩,⟨(R u127 Z3057 127),Z6998,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4121 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R (R Z5195 u20 20) u84 84),Z1364,Z1364⟩,⟨(R Z2397 u106 106),(R (R Z6407 u30 30) u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R (R (R Z3229 u94 94) u118 118) u122 122),Z7179,(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z3229 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4252 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1762 u106 106),(R (R (R Z5293 u20 20) u84 84) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2622 113),(R Z6624 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,(R (R Z7440 u30 30) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,Z7733,(R u65 Z69 65)⟩,⟨(R Z913 u84 84),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z2065 104),(R Z5843 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2903 88),Z6848,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u102 Z289 102),Z3881,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4974 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6152 u44 44),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3105,Z7062,Z3105,Z3105⟩⟩,⟨⟨Z483,Z4188,Z483,Z483⟩,⟨Z1397,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1397,Z1397⟩,⟨(R u104 Z2491 104),(R (R Z6496 u30 30) u94 94),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3258 127),(R (R (R Z7243 u30 30) u44 44) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z702,Z4372,Z702,Z702⟩,⟨Z1817,(R (R Z5310 u20 20) u84 84),Z1817,Z1817⟩,⟨(R Z2671 u20 20),(R Z6695 u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3489,(R (R Z7585 u30 30) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,Z7763,(R u65 Z126 65)⟩,⟨Z969,(R (R Z4779 u20 20) u84 84),Z969,Z969⟩,⟨Z2104,Z5963,Z2104,Z2104⟩,⟨(R Z2961 u122 122),(R Z6879 u118 118),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z343 79),Z3992,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1282,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1282,Z1282⟩,⟨Z2340,Z6203,Z2340,Z2340⟩,⟨(R u63 Z3128 63),(R (R Z7119 u30 30) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4206 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1491,(R (R Z5233 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R (R (R Z6529 u30 30) u94 94) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7283 u44 44),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4468,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1855 104),(R Z5399 u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2705 49),Z6735,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3540,(R (R (R Z7642 u30 30) u94 94) u122 122),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R (R (R Z7692 u30 30) u44 44) u94 94),(R u65 Z23 65)⟩,⟨(R u15 Z762 15),Z4632,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1906 102),(R Z5569 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2779 u38 38),Z6784,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z194,Z3827,(R (R Z7811 u44 44) u122 122),Z194⟩,⟨Z1095,(R Z4888 u106 106),Z1095,Z1095⟩,⟨(R Z2157 u44 44),Z6040,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6977 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4072 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,(R Z5174 u106 106),Z1322,Z1322⟩,⟨(R Z2373 u38 38),(R Z6288 u118 118),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3191,(R Z7161 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4240 u20 20) u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5272 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6587,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,(R Z7387 u122 122),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R (R Z7720 u30 30) u94 94),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4696,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u40 40),Z5779,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2855,(R (R Z6833 u30 30) u94 94),Z2855,Z2855⟩⟩,⟨⟨Z244,Z3863,(R (R Z7847 u44 44) u122 122),Z244⟩,⟨(R u88 Z1162 88),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2231,Z6120,Z2231,Z2231⟩,⟨Z3068,(R Z7026 u122 122),Z3068,Z3068⟩⟩,⟨⟨Z459,Z4132,Z459,Z459⟩,⟨Z1370,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6444 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7191 u30 30) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z676,(R Z4288 u106 106),Z676,Z676⟩,⟨Z1787,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2633 113),Z6660,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,Z7444,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,Z7738,(R u1 Z89 1)⟩,⟨Z935,Z4754,Z935,Z935⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5850 u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2914 49),(R Z6854 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1239,(R (R Z5014 u76 76) u106 106),Z1239,Z1239⟩,⟨Z2295,(R Z6164 u118 118),Z2295,Z2295⟩,⟨Z3115,(R (R Z7096 u30 30) u94 94),Z3115,Z3115⟩⟩,⟨⟨Z502,(R (R Z4192 u20 20) u84 84),Z502,Z502⟩,⟨(R u96 Z1421 96),(R (R Z5219 u20 20) u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2510 49),(R (R Z6504 u30 30) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7247 u30 30) u94 94) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,Z4408,Z710,Z710⟩,⟨Z1828,Z5319,Z1828,Z1828⟩,⟨Z2681,(R Z6705 u122 122),Z2681,Z2681⟩,⟨Z3498,(R Z7600 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R Z7767 u122 122),(R u65 Z130 65)⟩,⟨Z1046,(R (R Z4783 u20 20) u84 84),Z1046,Z1046⟩,⟨Z2122,(R (R Z5987 u30 30) u94 94),Z2122,Z2122⟩,⟨Z2971,(R (R Z6883 u118 118) u122 122),Z2971,Z2971⟩⟩,⟨⟨Z354,Z4020,Z354,Z354⟩,⟨Z1287,(R (R Z5070 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2344,(R Z6216 u44 44),Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R (R Z7124 u30 30) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4214 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5241 u20 20) u84 84),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2534 113),Z6536,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R Z7289 u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z737 15),Z4492,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1860,Z5411,Z1860,Z1860⟩,⟨(R u113 Z2738 113),Z6742,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,Z7649,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R Z7666 u122 122),(R u1 Z7 1)⟩,⟨(R u79 Z746 79),Z4512,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z5453,Z1871,Z1871⟩,⟨(R Z2750 u118 118),Z6751,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z159,Z3773,Z7784,Z159⟩,⟨Z1063,(R Z4819 u106 106),Z1063,Z1063⟩,⟨Z2135,(R Z6011 u44 44),Z2135,Z2135⟩,⟨Z2982,Z6901,Z2982,Z2982⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4040,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1296,Z5083,Z1296,Z1296⟩,⟨Z2351,(R Z6228 u118 118),Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R Z7132 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z568,(R (R (R Z4225 u20 20) u84 84) u106 106),Z568,Z568⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5246 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z6551 u44 44),Z2541,Z2541⟩,⟨Z3324,(R (R Z7321 u30 30) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R (R Z7697 u30 30) u94 94),(R u65 Z28 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4652 u106 106),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1957 102),Z5583,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),Z6815,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3832,(R Z7833 u44 44),(R u1 Z206 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4905 u76 76),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2205,Z6067,Z2205,Z2205⟩,⟨(R u63 Z3036 63),(R (R Z6988 u30 30) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4098 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5186,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u102 Z2382 102),Z6312,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3201 u30 30),(R (R Z7166 u44 44) u122 122),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4245 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1733 u38 38),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2595 49),(R Z6600 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3397,(R Z7394 u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,(R (R (R (R Z7726 u30 30) u44 44) u94 94) u122 122),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z4716,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z2013 104),Z5788,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6838 u30 30) u94 94) u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z261,Z3874,(R (R Z7852 u118 118) u122 122),Z261⟩,⟨(R Z1181 u95 95),(R Z4942 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2241,Z6131,Z2241,Z2241⟩,⟨Z3086,Z7047,Z3086,Z3086⟩⟩,⟨⟨Z471,Z4152,Z471,Z471⟩,⟨Z1382,(R (R Z5206 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6464,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7227 u30 30) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,Z4340,Z689,Z689⟩,⟨Z1799,(R (R Z5303 u20 20) u84 84),Z1799,Z1799⟩,⟨Z2647,(R Z6676 u44 44),Z2647,Z2647⟩,⟨Z3460,(R (R Z7567 u30 30) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3742,Z7755,(R u1 Z101 1)⟩,⟨Z943,(R (R Z4770 u20 20) u84 84),Z943,Z943⟩,⟨(R u104 Z2081 104),Z5870,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u49 Z2930 49),Z6871,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3966,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1260,(R (R Z5057 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2319,Z6176,Z2319,Z2319⟩,⟨(R Z3120 u122 122),(R Z7106 u122 122),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4199 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1447,(R (R Z5225 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R (R Z6519 u30 30) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z7256 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4440,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1846,(R Z5375 u106 106),Z1846,Z1846⟩,⟨(R Z2695 u84 84),(R (R Z6720 u30 30) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3506,(R (R Z7626 u44 44) u122 122),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R (R Z7681 u44 44) u122 122),(R u1 Z13 1)⟩,⟨(R u79 Z751 79),Z4572,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),(R Z5544 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2764,(R Z6759 u44 44),Z2764,Z2764⟩⟩,⟨⟨Z174,Z3810,(R (R Z7790 u44 44) u122 122),Z174⟩,⟨Z1072,Z4848,Z1072,Z1072⟩,⟨Z2144,(R Z6023 u118 118),Z2144,Z2144⟩,⟨Z2988,(R (R Z6921 u30 30) u94 94),Z2988,Z2988⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R Z4053 u20 20) u76 76) u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1303,Z5114,Z1303,Z1303⟩,⟨Z2358,Z6263,Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R Z7136 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4230 u20 20) u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 (R u88 Z1652 88) 96),(R (R Z5254 u20 20) u84 84),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u49 Z2545 49),Z6559,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,(R (R Z7345 u30 30) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R (R (R Z7704 u30 30) u94 94) u122 122),(R u65 Z32 65)⟩,⟨Z811,(R Z4668 u106 106),Z811,Z811⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5670,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2834 127),Z6820,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R Z7838 u118 118),(R u65 Z221 65)⟩,⟨Z1148,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1148,Z1148⟩,⟨Z2217,Z6087,Z2217,Z2217⟩,⟨(R u127 Z3050 127),Z6992,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4112 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,Z5192,Z1355,Z1355⟩,⟨(R u102 Z2389 102),(R Z6344 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7170 u118 118),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4249 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1737 u38 38),(R (R Z5290 u20 20) u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2609 49),Z6615,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3420,(R (R Z7434 u30 30) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R (R (R Z7730 u30 30) u94 94) u118 118),(R u65 Z65 65)⟩,⟨Z908,Z4728,Z908,Z908⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5824,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u104 Z2891 104),Z6845,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u102 Z282 102),Z3878,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z4949 u76 76),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2285,Z6140,Z2285,Z2285⟩,⟨(R Z3095 u44 44),(R Z7052 u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z480,Z4172,Z480,Z480⟩,⟨(R Z1392 u95 95),(R (R Z5210 u20 20) u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2477 u44 44),(R Z6476 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z7239 u30 30) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4356,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1813,(R (R Z5307 u20 20) u84 84),Z1813,Z1813⟩,⟨Z2658,(R (R Z6685 u44 44) u122 122),Z2658,Z2658⟩,⟨Z3465,(R (R Z7580 u30 30) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R Z7760 u44 44),(R u65 Z116 65)⟩,⟨(R Z965 u84 84),(R (R Z4776 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2089,Z5955,Z2089,Z2089⟩,⟨(R u113 Z2955 113),(R (R Z6876 u44 44) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3982 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1265,(R (R Z5061 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2331,Z6196,Z2331,Z2331⟩,⟨Z3124,(R Z7113 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4203 u20 20) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1471 u30 30),(R (R Z5230 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2527 113),(R (R (R Z6525 u30 30) u94 94) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7264 u122 122),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4456,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1851 104),Z5381,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2699 u84 84),Z6728,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3524,(R (R Z7639 u30 30) u94 94),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R Z7688 u30 30) u94 94),(R u65 Z20 65)⟩,⟨Z758,Z4588,Z758,Z758⟩,⟨(R u102 Z1899 102),Z5550,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2776 u38 38),(R (R Z6768 u30 30) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3820,(R Z7795 u122 122),(R (R Z191 u76 76) u84 84)⟩,⟨Z1082,(R Z4883 u106 106),Z1082,Z1082⟩,⟨Z2154,Z6035,Z2154,Z2154⟩,⟨Z3018,(R (R Z6960 u30 30) u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4060 u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1314 u30 30),Z5155,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2367,Z6280,Z2367,Z2367⟩,⟨Z3183,(R Z7158 u44 44),Z3183,Z3183⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4237 u20 20) u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5269 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6571,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,(R (R (R Z7352 u30 30) u94 94) u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R (R (R Z7710 u30 30) u94 94) u118 118),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4684,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,(R Z5769 u106 106),Z1989,Z1989⟩,⟨(R u127 Z2847 127),(R (R Z6829 u30 30) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,(R Z7843 u44 44),(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2224,Z6104,Z2224,Z2224⟩,⟨(R u127 Z3061 127),Z7006,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4122 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R (R Z5196 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2401,(R (R Z6408 u30 30) u94 94),Z2401,Z2401⟩,⟨(R u63 Z3232 63),Z7180,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4274,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R Z6628 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3436,(R (R Z7441 u30 30) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,Z7735,(R u65 Z70 65)⟩,⟨(R Z914 u84 84),(R Z4737 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5846 u106 106),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6850,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u102 Z291 102),Z3882,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z4975 u76 76),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6155,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3106,(R Z7067 u122 122),Z3106,Z3106⟩⟩,⟨⟨Z484,(R (R Z4189 u20 20) u84 84),Z484,Z484⟩,⟨Z1398,(R (R Z5216 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u104 Z2498 104),(R (R Z6499 u30 30) u94 94),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3260 127),(R (R Z7244 u30 30) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z704,(R Z4396 u106 106),Z704,Z704⟩,⟨Z1818,(R (R Z5311 u20 20) u84 84),Z1818,Z1818⟩,⟨(R Z2672 u20 20),(R Z6697 u122 122),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3491,(R (R (R Z7586 u30 30) u94 94) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R Z7764 u118 118),(R u65 Z127 65)⟩,⟨Z1023,(R (R Z4780 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2107,Z5964,Z2107,Z2107⟩,⟨Z2966,(R Z6880 u122 122),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z346 79),Z4000,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1283,(R (R Z5067 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2341,Z6211,Z2341,Z2341⟩,⟨(R u63 Z3136 63),(R (R Z7120 u30 30) u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4207 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R (R Z5234 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u113 Z2531 113),(R (R (R Z6531 u30 30) u94 94) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7284 u44 44),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4476,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u104 Z1856 104),(R Z5401 u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2706 49),(R (R Z6737 u30 30) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,Z7643,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R (R Z7693 u30 30) u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),Z4636,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,(R Z5571 u106 106),Z1923,Z1923⟩,⟨Z2806,Z6790,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z195 1),Z3828,(R Z7813 u118 118),(R u1 Z195 1)⟩,⟨(R u88 Z1103 88),Z4898,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R Z2158 u44 44),Z6056,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6981 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4076 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1328,(R Z5175 u106 106),Z1328,Z1328⟩,⟨(R Z2374 u38 38),(R Z6292 u122 122),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3194,(R Z7162 u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4241 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5273 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2571 113),Z6588,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3392,(R Z7388 u44 44),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R (R (R Z7722 u30 30) u94 94) u122 122),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4700,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2004 104),Z5781,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2859,(R (R (R Z6834 u30 30) u44 44) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z247,Z3864,(R (R (R Z7848 u44 44) u118 118) u122 122),Z247⟩,⟨(R u88 Z1165 88),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2236,Z6124,Z2236,Z2236⟩,⟨Z3071,(R (R Z7030 u44 44) u122 122),Z3071,Z3071⟩⟩,⟨⟨Z460,Z4136,Z460,Z460⟩,⟨Z1371,(R (R Z5202 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6448 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7216 u30 30) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z678,Z4298,Z678,Z678⟩,⟨Z1788,(R (R Z5299 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u113 Z2634 113),(R Z6667 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z7447,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R Z7739 u118 118),(R u1 Z90 1)⟩,⟨Z937,(R Z4761 u106 106),Z937,Z937⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5852 u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2917 49),(R Z6855 u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3886,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1248,(R Z5019 u76 76),Z1248,Z1248⟩,⟨Z2300,(R Z6168 u122 122),Z2300,Z2300⟩,⟨Z3116,Z7097,Z3116,Z3116⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4194 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1424,(R (R Z5220 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u49 Z2511 49),(R (R Z6511 u30 30) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),Z7248,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z712,Z4410,Z712,Z712⟩,⟨Z1834,Z5330,Z1834,Z1834⟩,⟨Z2684,Z6713,Z2684,Z2684⟩,⟨Z3500,Z7602,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3765,(R (R Z7768 u118 118) u122 122),Z139⟩,⟨Z1048,Z4789,Z1048,Z1048⟩,⟨(R Z2130 u106 106),(R (R Z5988 u30 30) u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2977,(R (R Z6890 u30 30) u94 94),Z2977,Z2977⟩⟩,⟨⟨Z364,(R Z4024 u106 106),Z364,Z364⟩,⟨Z1288,(R (R Z5071 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2345,Z6219,Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R (R Z7125 u30 30) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4215 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5242 u20 20) u84 84),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2535 113),Z6539,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,(R Z7290 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z741 15),Z4496,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1861 104),Z5414,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2739 113),(R Z6743 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,(R Z7651 u122 122),Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32929 ok32929)
