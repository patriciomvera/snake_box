import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 57349) (lf 57349)) (node (lf 1315079680977813508) (lf 900825486912454720) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 990904631520952460) (lf 107764085456946) (lf 990904631520952460) (lf 990904631520952460)) (lf 1657395039200706664)) (node (node (lf 7453250302387237781643) (lf 7084252365015470014480) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089971177462849682) (lf 11946156082) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 66526426882121) (lf 8117513256112264724548) (lf 66526426882121) (lf 66526426882121)) (lf 16846119099)) (node (node (lf 1220629) (lf 1008892084881096732) (lf 1220629) (lf 1220629)) (node (lf 68723839311925) (lf 15838576648) (lf 68723839311925) (lf 68723839311925)) (lf 123160135155868) (lf 3457297)) (node (node (lf 33537050976269) (lf 136352864600136) (lf 33537050976269) (lf 33537050976269)) (node (lf 7896134315035445444742) (lf 129752305074196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66527500755017) (lf 3162443))) (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 9150503904843137646664) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 945859281344233528) (lf 1728595) (lf 1728595)) (lf 16309182643)) (node (node (lf 702640716170477700) (lf 6862999522521609830416) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915996995733) (lf 1826920) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711950553) (lf 120959835799626) (lf 16711950553) (lf 16711950553)) (lf 974959)) (node (node (lf 12147925125) (lf 119858445107246) (lf 12147925125) (lf 12147925125)) (node (lf 516143) (lf 801717703244398604) (lf 516143) (lf 516143)) (lf 12987084341976450695200) (lf 3178789)) (node (node (lf 121508719763613) (lf 123159664394326) (lf 121508719763613) (lf 121508719763613)) (node (lf 12101532535098123517960) (lf 103361072824356) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 15906726059) (lf 3293523))) (node (node (node (lf 107762072780933) (lf 11677491246) (lf 107762072780933) (lf 107762072780933)) (node (lf 1433771) (lf 8265123241897275113548) (lf 1433771) (lf 1433771)) (node (lf 48933972369477) (lf 15838576696) (lf 48933972369477) (lf 48933972369477)) (lf 16712130791)) (node (node (lf 11745239183) (lf 10469670940) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023605) (lf 118753161674760) (lf 66524816023605) (lf 66524816023605)) (lf 8191345281055680184474) (lf 8658034801)) (node (node (lf 14563860629) (lf 105565330604086) (lf 14563860629) (lf 14563860629)) (node (lf 680003) (lf 118756651761676) (lf 680003) (lf 680003)) (lf 942115) (lf 3326259)) (node (node (lf 778267) (lf 864786794288775214) (lf 778267) (lf 778267)) (node (lf 113813212455051) (lf 15838576676) (lf 113813212455051) (lf 113813212455051)) (lf 13429788193594314358860) (lf 3490139))) (node (node (node (lf 1188989885118226436) (lf 16107724912) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1974417) (lf 103360468844552) (lf 1974417) (lf 1974417)) (node (lf 119311441748167) (lf 118759872987196) (lf 119311441748167) (lf 119311441748167)) (lf 13872496543862660726840)) (node (node (lf 10805715085) (lf 7896107269240841109532) (lf 10805715085) (lf 10805715085)) (node (lf 103916399583387) (lf 972880879511109640) (lf 103916399583387) (lf 103916399583387)) (lf 68725987057749) (lf 3219847)) (node (node (lf 85232590957988797898440714) (lf 112163071557696) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1026930679425286276) (lf 9932570644) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7315693637) (lf 3473729)) (node (node (lf 4362346525) (lf 8265060178308352278580) (lf 4362346525) (lf 4362346525)) (node (lf 59929625468997) (lf 120957688315946) (lf 59929625468997) (lf 59929625468997)) (lf 16175194343) (lf 3342691)))) (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 10773348927598900822020) (lf 981890277923520576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1062970472097415308) (lf 108863597101106) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1990771)) (node (node (lf 15944059559941) (lf 100065222246416) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538930286643) (lf 13153894463) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769417) (lf 8707836088069808390212) (lf 66526963769417) (lf 66526963769417)) (lf 70926889492541)) (node (node (lf 46732801187861) (lf 8265123215508996046876) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557187765) (lf 666609713080860684) (lf 106115557187765) (lf 106115557187765)) (lf 794719) (lf 3277077)) (node (node (lf 85837127663781805736280084) (lf 117661435084876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 8707854076080038838292) (lf 1646665) (lf 1646665)) (lf 13282160193960349040712) (lf 3342667))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 129205167022219) (lf 1008916274136907848) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020456222141603906) (lf 1062952873400696888) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 136355684057268)) (node (node (lf 918820095354028164) (lf 8265006115321614434320) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103366241173652) (lf 882782497342062600) (lf 103366241173652) (lf 103366241173652)) (node (lf 51133398278219) (lf 120960372670546) (lf 51133398278219) (lf 51133398278219)) (lf 2105583)) (node (node (lf 5838659603) (lf 11677958190) (lf 5838659603) (lf 5838659603)) (node (lf 1564847) (lf 909804095509299212) (lf 1564847) (lf 1564847)) (lf 1153045214564942040) (lf 3309861)) (node (node (lf 121508719730829) (lf 123159932829786) (lf 121508719730829) (lf 121508719730829)) (node (lf 13490503876) (lf 945863679390810148) (lf 13490503876) (lf 13490503876)) (lf 16846250155) (lf 3424597))) (node (node (node (lf 4764803079) (lf 13087752250) (lf 4764803079) (lf 4764803079)) (node (lf 1958063) (lf 8265123242996786741326) (lf 1958063) (lf 1958063)) (node (lf 46734814781461) (lf 7305793462074738245692) (lf 46734814781461) (lf 46734814781461)) (lf 16577880247)) (node (node (lf 11745222791) (lf 131951865233436) (lf 11745222791) (lf 11745222791)) (node (lf 1405189058732695606) (lf 882798990016725000) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 1810525) (lf 8657969217)) (node (node (lf 118757994446996) (lf 131953610063926) (lf 118757994446996) (lf 118757994446996)) (node (lf 1728707) (lf 8707809035685718540300) (lf 1728707) (lf 1728707)) (lf 1990885) (lf 3211577)) (node (node (lf 1319063) (lf 7084387492795500675124) (lf 1319063) (lf 1319063)) (node (lf 129206509461643) (lf 1062964968028782628) (lf 129206509461643) (lf 129206509461643)) (lf 131957302051044) (lf 3277149))) (node (node (node (lf 5033271307) (lf 1597564) (lf 5033271307) (lf 5033271307)) (node (lf 63225878470707) (lf 6980100104) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441649815) (lf 972880880585080892) (lf 119311441649815) (lf 119311441649815)) (lf 17249018073)) (node (node (lf 3422724115) (lf 900805695703154716) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 891820483057057800) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 68725987057693) (lf 3318163)) (node (node (lf 14698127515) (lf 119859653066816) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 7453367392674450538516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 15906676933) (lf 3178821)) (node (node (lf 6510092321) (lf 1008905280899776564) (lf 6510092321) (lf 6510092321)) (node (lf 12249052438445024641036) (lf 891810587452309554) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16040943791) (lf 3309929)))) (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 1499271) (lf 9150548936441364922432) (lf 1499271) (lf 1499271)) (node (lf 12322920488879339913230) (lf 118759201898546) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2023667)) (node (node (lf 9887797112474035109892) (lf 113259361976336) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 33538661834773) (lf 13288333382) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709622509769) (lf 118760544075846) (lf 123709622509769) (lf 123709622509769)) (lf 14020102025499227422780)) (node (node (lf 10182981059645083369476) (lf 100067235512366) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105565801365684) (lf 81373255860236) (lf 105565801365684) (lf 105565801365684)) (lf 1843423) (lf 3391773)) (node (node (lf 103914386186389) (lf 131955220676686) (lf 103914386186389) (lf 103914386186389)) (node (lf 57730333745223) (lf 11945787428) (lf 57730333745223) (lf 57730333745223)) (lf 1925227) (lf 3440975))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 128655344099466) (lf 9150548940839411433544) (lf 128655344099466) (lf 128655344099466)) (node (lf 120410953375891) (lf 1062957271447273528) (lf 120410953375891) (lf 120410953375891)) (lf 16644866228)) (node (node (lf 1140973575) (lf 95667980976156) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 882786895388639240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 14496366680) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023615)) (node (node (lf 1237127) (lf 109963242962996) (lf 1237127) (lf 1237127)) (node (lf 11806492703664705601568) (lf 103363488743436) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1153045214564909216) (lf 3309867)) (node (node (lf 8117414157133615939724) (lf 136354475212896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663051) (lf 1062957271447273508) (lf 1663051) (lf 1663051)) (lf 68727060930667) (lf 3490135))) (node (node (node (lf 13355901063) (lf 13826023502) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 119855089664084) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 882808888037507132) (lf 51132995510293) (lf 51132995510293)) (lf 9150697582724241866934)) (node (node (lf 1187857) (lf 810733700471226396) (lf 1187857) (lf 1187857)) (node (lf 67624059232299) (lf 11945787400) (lf 67624059232299) (lf 67624059232299)) (lf 53332555816989) (lf 17249018049)) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 972858889278357524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892547) (lf 3440955)) (node (node (lf 1269903) (lf 7896071253637961613364) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 6936777505910978658346) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131957302001868) (lf 3408225))) (node (node (node (lf 10403029131) (lf 1117002671837872200) (lf 10403029131) (lf 10403029131)) (node (lf 102816619602099) (lf 103360468844580) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061472918) (lf 7969885260326791331908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8389615723)) (node (node (lf 10403094675) (lf 8265060165114212745244) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 1062957271447273480) (lf 1548349) (lf 1548349)) (lf 68725718491165) (lf 3293449)) (node (node (lf 14698111115) (lf 12885917760) (lf 14698111115) (lf 14698111115)) (node (lf 118211393167559) (lf 882786897804951572) (lf 118211393167559) (lf 118211393167559)) (lf 7986815079) (lf 3293509)) (node (node (lf 15100813469) (lf 7896107285733515526202) (lf 15100813469) (lf 15100813469)) (node (lf 130306960629963) (lf 97863514652722) (lf 130306960629963) (lf 130306960629963)) (lf 8855513644349823500462) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 918844280784126024) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 882808885621522488) (lf 999912930287337614) (lf 999912930287337614)) (lf 16577880275)) (node (node (lf 86321394720901) (lf 123154966773776) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638464533) (lf 14496292952) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384969) (lf 972886378143219782) (lf 14564384969) (lf 14564384969)) (lf 1056879)) (node (node (lf 12147925139) (lf 112161863598126) (lf 12147925139) (lf 12147925139)) (node (lf 105565801316508) (lf 909804095509135372) (lf 105565801316508) (lf 105565801316508)) (lf 1843297) (lf 3359007)) (node (node (lf 121508719730843) (lf 15033172052) (lf 121508719730843) (lf 121508719730843)) (node (lf 48933166948361) (lf 120952453529636) (lf 48933166948361) (lf 48933166948361)) (lf 7181262891) (lf 3162451))) (node (node (node (lf 4630814725) (lf 10469269532) (lf 4630814725) (lf 4630814725)) (node (lf 1360147564766552106) (lf 981896874993287244) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 1089988771729391762) (lf 1062960569982206008) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8121147447)) (node (node (lf 3154239495) (lf 105563585773596) (lf 3154239495) (lf 3154239495)) (node (lf 1107989974220161174) (lf 108856349065224) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733373595) (lf 15838576744) (lf 121510733373595) (lf 121510733373595)) (lf 8658067577)) (node (node (lf 14429642899) (lf 123157382692916) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231151776) (lf 108861046964236) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 876647) (lf 3506479)) (node (node (lf 270351) (lf 16644014200) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 14093533220) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 13429788193594314408036) (lf 3293529))) (node (node (node (lf 1188959098322862084) (lf 14631329882) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1974447) (lf 9150666042126304673878) (lf 1974447) (lf 1974447)) (node (lf 65426781003847) (lf 891816087292264508) (lf 65426781003847) (lf 65426781003847)) (lf 66527500640313)) (node (node (lf 1224996691971784716) (lf 8265006121918684200988) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 94905178124558541550600218) (lf 129749620293640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 68725718605901) (lf 1157561459784024256)) (node (node (lf 6107144219) (lf 131953878499386) (lf 6107144219) (lf 6107144219)) (node (lf 112713432342661) (lf 93468420816916) (lf 112713432342661) (lf 112713432342661)) (lf 1089999768121016514) (lf 3350935)) (node (node (lf 1564823) (lf 7527172400960118521908) (lf 1564823) (lf 1564823)) (node (lf 42336231399437) (lf 108863060230186) (lf 42336231399437) (lf 42336231399437)) (lf 7584211023) (lf 3514795))) (node (node (node (lf 13624270987) (lf 1008923977362178134) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 1826852) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106603593) (lf 118760409858116) (lf 48934106603593) (lf 48934106603593)) (lf 16846315739)) (node (node (lf 14161207443) (lf 8043708243428550230044) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504349) (lf 14093533192) (lf 33539064504349) (lf 33539064504349)) (lf 123709890977949) (lf 3293453)) (node (node (lf 15944730714125) (lf 117661166649416) (lf 15944730714125) (lf 15944730714125)) (node (lf 118210990497927) (lf 8707773011286746021908) (lf 118210990497927) (lf 118210990497927)) (lf 16577781959) (lf 3227975)) (node (node (lf 15101075617) (lf 7896107289032050409536) (lf 15101075617) (lf 15101075617)) (node (lf 121509793800333) (lf 7969840214434912895026) (lf 121509793800333) (lf 121509793800333)) (lf 13577380161132323242088) (lf 3375473))))) (node (node (node (node (node (lf 90117) (lf 3539313) (lf 90117) (lf 90117)) (node (lf 1315106070263537698) (lf 8265069192104676802624) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1062962225558880396) (lf 7969876243231931924530) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175194349)) (node (node (lf 1155085) (lf 8264843985735028801552) (lf 1155085) (lf 1155085)) (node (lf 1089973376486105234) (lf 778296) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 53332287332425) (lf 945863680867319876) (lf 53332287332425) (lf 53332287332425)) (lf 1130536563082215610)) (node (node (lf 29139004465171) (lf 85770229153820) (lf 29139004465171) (lf 29139004465171)) (node (lf 68723839311901) (lf 118754235842568) (lf 68723839311901) (lf 68723839311901)) (lf 1008927827197264028) (lf 3490065)) (node (node (lf 51129237020685) (lf 13422788680) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486430125394151096454) (lf 8117513229723985657876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500738633) (lf 3195211))) (node (node (node (lf 873778601320824964) (lf 3506557) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 102816082649227) (lf 8265069196502723313736) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 972880879511109688) (lf 50033618231379) (lf 50033618231379)) (lf 16712097973)) (node (node (lf 7526974222789667537028) (lf 7084360451406527102992) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685058227) (lf 15838576735) (lf 12685058227) (lf 12685058227)) (node (lf 16711885001) (lf 13556842570) (lf 16711885001) (lf 16711885001)) (lf 115457138689183988937637950)) (node (node (lf 99516339626117) (lf 123156980039726) (lf 99516339626117) (lf 99516339626117)) (node (lf 1581247) (lf 97865930522636) (lf 1581247) (lf 1581247)) (lf 12987084341976450662432) (lf 3195173)) (node (node (lf 103914386137229) (lf 131955757547606) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502125765) (lf 1062952873400696868) (lf 119310502125765) (lf 119310502125765)) (lf 16040943819) (lf 3342675))) (node (node (node (lf 1105927) (lf 13087653934) (lf 1105927) (lf 1105927)) (node (lf 11745452175) (lf 981896877275037772) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369429) (lf 115455700910136) (lf 48933972369429) (lf 48933972369429)) (lf 16712130775)) (node (node (lf 13892722831) (lf 117658213859356) (lf 13892722831) (lf 13892722831)) (node (lf 1405158271937331252) (lf 120952453365768) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 9224371956933029675162) (lf 8658034785)) (node (node (lf 14563942549) (lf 109963377180726) (lf 14563942549) (lf 14563942549)) (node (lf 1614019) (lf 120955675049996) (lf 1614019) (lf 1614019)) (lf 106994141370981130044981282) (lf 3375413)) (node (node (lf 188431) (lf 8265042160611307880494) (lf 188431) (lf 188431)) (node (lf 129207314784459) (lf 972892974139195428) (lf 129207314784459) (lf 129207314784459)) (lf 132507057873101) (lf 3539291))) (node (node (node (lf 1138699) (lf 16644595832) (lf 1138699) (lf 1138699)) (node (lf 131954281660560) (lf 1564680) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415315) (lf 120958896275516) (lf 135804250415315) (lf 135804250415315)) (lf 113643749955258445145505848)) (node (node (lf 87970662170764) (lf 8043681221830785957916) (lf 87970662170764) (lf 87970662170764)) (node (lf 138001394393259) (lf 990895278289027080) (lf 138001394393259) (lf 138001394393259)) (lf 53332555767837) (lf 3227907)) (node (node (lf 10537361555) (lf 113262583201856) (lf 10537361555) (lf 10537361555)) (node (lf 1026932878448541828) (lf 81370840236052) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7315693605) (lf 3506497)) (node (node (lf 6509830173) (lf 918833288352202804) (lf 6509830173) (lf 6509830173)) (node (lf 51132458639373) (lf 11409358890) (lf 51132458639373) (lf 51132458639373)) (lf 16175194319) (lf 3178857)))) (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 1499311) (lf 1116998268757901376) (lf 1499311) (lf 1499311)) (node (lf 1695823) (lf 891810589734125618) (lf 1695823) (lf 1695823)) (lf 8255332403)) (node (node (lf 42333143965709) (lf 102264245534736) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579237) (lf 13154115652) (lf 31339638579237) (lf 31339638579237)) (node (lf 103972048137830297584173128) (lf 1062957271447568452) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 68726792364093)) (node (node (lf 10182836931262867980292) (lf 981870488995971100) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115557187741) (lf 6936642381429482881036) (lf 106115557187741) (lf 106115557187741)) (lf 778331) (lf 3293461)) (node (node (lf 85837127663781805736280076) (lf 123158993305676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166964805) (lf 1062930883168501780) (lf 48933166964805) (lf 48933166964805)) (lf 13282196222757368004680) (lf 3391821))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 102266259726474) (lf 1117002666804412488) (lf 102266259726474) (lf 102266259726474)) (node (lf 102157552558725185994768402) (lf 909834881834975288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16644980916)) (node (node (lf 918820095555379332) (lf 7527172381168909221904) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1499191) (lf 9395339272) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 14093713490) (lf 50033349713947) (lf 50033349713947)) (lf 2056439)) (node (node (lf 5838659591) (lf 100067638165556) (lf 5838659591) (lf 5838659591)) (node (lf 1581121) (lf 9395699724) (lf 1581121) (lf 1581121)) (lf 1013431976714764448) (lf 3326245)) (node (node (lf 6936696433977169445004) (lf 131956025983066) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118760746303684) (lf 972885277557686308) (lf 118760746303684) (lf 118760746303684)) (lf 15772246187) (lf 3408215))) (node (node (node (lf 1171591) (lf 13087801408) (lf 1171591) (lf 1171591)) (node (lf 16040452239) (lf 1008923970718318676) (lf 16040452239) (lf 16040452239)) (node (lf 51133264076869) (lf 107764756545596) (lf 51133264076869) (lf 51133264076869)) (lf 16577781975)) (node (node (lf 13892706439) (lf 136349911810076) (lf 13892706439) (lf 13892706439)) (node (lf 1405189058732695604) (lf 11408850952) (lf 1405189058732695604) (lf 1405189058732695604)) (lf 53332555817045) (lf 8657838145)) (node (node (lf 14496743572) (lf 136351656640566) (lf 14496743572) (lf 14496743572)) (node (lf 1613893) (lf 882786895388770324) (lf 1613893) (lf 1613893)) (lf 1876163) (lf 3277113)) (node (node (lf 1319055) (lf 7379562419573154644020) (lf 1319055) (lf 1319055)) (node (lf 8634058124478226456770) (lf 118754235842596) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1080994218402152652) (lf 3342685))) (node (node (node (lf 2885804043) (lf 109964249694280) (lf 2885804043) (lf 2885804043)) (node (lf 92484965266054652776169490) (lf 9395757068) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116164807) (lf 990895279094595644) (lf 135804116164807) (lf 135804116164807)) (lf 140754200477912)) (node (node (lf 5570207763) (lf 918820091528314908) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 13153894408) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 68725718556749) (lf 3178761)) (node (node (lf 12550627475) (lf 123158187999296) (lf 12550627475) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 107762072190996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1876165) (lf 3195205)) (node (node (lf 1319069) (lf 7379562420672666271798) (lf 1319069) (lf 1319069)) (node (lf 121509793849541) (lf 11945836594) (lf 121509793849541) (lf 121509793849541)) (lf 16040911055) (lf 3342697)))) (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (node (lf 1892535) (lf 963875881695756352) (lf 1892535) (lf 1892535)) (node (lf 131405532717255) (lf 120958225186866) (lf 131405532717255) (lf 131405532717255)) (lf 2056435)) (node (node (lf 86321394720907) (lf 9664364560) (lf 86321394720907) (lf 86321394720907)) (node (lf 29140480991253) (lf 14966898758) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930391) (lf 120959567364166) (lf 136904298930391) (lf 136904298930391)) (lf 114852675792889672121417788)) (node (node (lf 83418980840616371454885892) (lf 102266258800686) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 864795044787683484) (lf 8707529812508821061644) (lf 864795044787683484) (lf 864795044787683484)) (lf 1827035) (lf 3473693)) (node (node (lf 121506572230805) (lf 13825441870) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166964745) (lf 990889780730806308) (lf 48933166964745) (lf 48933166964745)) (lf 8255283307) (lf 3457359))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 1053944579064422538) (lf 8265123239698251857992) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605092909203) (lf 13288128568) (lf 133605092909203) (lf 133605092909203)) (lf 2023543)) (node (node (lf 3154255887) (lf 98966515908636) (lf 3154255887) (lf 3154255887)) (node (lf 11437512784544570728470) (lf 9932275720) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 121510733439179) (lf 129756868477016) (lf 121510733439179) (lf 121510733439179)) (lf 1958111)) (node (node (lf 1499287) (lf 112162266251316) (lf 1499287) (lf 1499287)) (node (lf 11806492703664705568800) (lf 107761535320076) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 843877) (lf 3359023)) (node (node (lf 8117414155484147122316) (lf 15033401440) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291233317385855918146) (lf 13288128548) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 68727060930661) (lf 3178841))) (node (node (node (lf 1630343) (lf 688163) (lf 1630343) (lf 1630343)) (node (lf 16040452239) (lf 123153624596564) (lf 16040452239) (lf 16040452239)) (node (lf 12544200349672429731860) (lf 8707746011679214305340) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2039929)) (node (node (lf 9346855575561) (lf 7379562406379015110684) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439015923739) (lf 97863514603528) (lf 32439015923739) (lf 32439015923739)) (lf 51133398294605) (lf 17248952545)) (node (node (lf 1946378259) (lf 12482936890) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115941660810297348) (lf 990873288056274964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1990891) (lf 3506491)) (node (node (lf 1564827) (lf 8043645206227906461748) (lf 1564827) (lf 1564827)) (node (lf 1679437) (lf 103365502009386) (lf 1679437) (lf 1679437)) (lf 1957999) (lf 3440993))) (node (node (node (lf 11476770955) (lf 117660831105108) (lf 11476770955) (lf 11476770955)) (node (lf 100617462112403) (lf 516132) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 8707755023276515573828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615707)) (node (node (lf 12013707411) (lf 918820094212669468) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026805) (lf 13288128520) (lf 35738222026805) (lf 35738222026805)) (lf 105180088500219139439820828) (lf 3326217)) (node (node (lf 14698373275) (lf 112163608428616) (lf 14698373275) (lf 14698373275)) (node (lf 127007486189767) (lf 8707745989688981749780) (lf 127007486189767) (lf 127007486189767)) (lf 7047274567) (lf 3342661)) (node (node (lf 1319057) (lf 7527172407557188288576) (lf 1319057) (lf 1319057)) (node (lf 121509793849485) (lf 1062947375842525234) (lf 121509793849485) (lf 121509793849485)) (lf 1974385) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 32438747488267) (lf 7896125307828606435400) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998050958) (lf 891816085010481208) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16577880243)) (node (node (lf 112709673787525) (lf 131951059927056) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538661720085) (lf 14764728412) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711885015) (lf 1062958370959196230) (lf 16711885015) (lf 16711885015)) (lf 1056863)) (node (node (lf 99516339626131) (lf 113261375242286) (lf 99516339626131) (lf 99516339626131)) (node (lf 532543) (lf 9395535884) (lf 532543) (lf 532543)) (lf 12987084341976450695256) (lf 3473695)) (node (node (lf 88521223348365) (lf 16107044948) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259970569) (lf 6979780644) (lf 57729259970569) (lf 57729259970569)) (lf 16040960235) (lf 3195219))) (node (node (node (lf 10000375941) (lf 10469531676) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 1008918473160163404) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 14496235576) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 7986896983)) (node (node (lf 5301985295) (lf 109961632350236) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558581) (lf 111055640756232) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855819) (lf 990907373722501202) (lf 138003407855819) (lf 138003407855819)) (lf 8658067569)) (node (node (lf 12282159239) (lf 131953475846196) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 8707754992490189996044) (lf 565315) (lf 565315)) (lf 942183) (lf 3522863)) (node (node (lf 778273) (lf 7084360467899201519662) (lf 778273) (lf 778273)) (node (lf 99740291233317385788735498) (lf 14496235556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13429734148749317144652) (lf 3359067))) (node (node (node (lf 9740205138888510980100) (lf 15033983072) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174817455) (lf 1008926171620704346) (lf 16174817455) (lf 16174817455)) (node (lf 103367511432038939215151174) (lf 8707755018878469062716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13872528070710259417176)) (node (node (lf 1224996691971784712) (lf 864776898684125212) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 103916399648939) (lf 882808885621522440) (lf 103916399648939) (lf 103916399648939)) (lf 51133398229021) (lf 3162371)) (node (node (lf 3959644179) (lf 136351925076026) (lf 3959644179) (lf 3959644179)) (node (lf 1026932878649893058) (lf 7305712375291212873748) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7315726437) (lf 3375425)) (node (node (lf 1564815) (lf 7896107282434980642868) (lf 1564815) (lf 1564815)) (node (lf 59929625469003) (lf 111062083518506) (lf 59929625469003) (lf 59929625469003)) (lf 7584210991) (lf 3539297))) (node (node (node (lf 11476885643) (lf 1117010368419266646) (lf 11476885643) (lf 11476885643)) (node (lf 133602945163411) (lf 882798991828877354) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526426882133) (lf 120959433146436) (lf 66526426882133) (lf 66526426882133)) (lf 16846315707)) (node (node (lf 12013756563) (lf 8265069172313467502620) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 14496235528) (lf 68723570860085) (lf 68723570860085)) (lf 121510733389981) (lf 3326221)) (node (node (lf 33537051025429) (lf 119860189937736) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023109831) (lf 118757188632596) (lf 127008023109831) (lf 127008023109831)) (lf 2023655) (lf 3260743)) (node (node (lf 303139) (lf 8043681241621995257920) (lf 303139) (lf 303139)) (node (lf 130305886822541) (lf 8117414167024857743410) (lf 130305886822541) (lf 130305886822541)) (lf 1657386792662171752) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 1315106069256880132) (lf 927847084676726848) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1062970472097464460) (lf 882803390479368242) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17248952557)) (node (node (lf 15944059559947) (lf 95667175669776) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089973376620322962) (lf 12617244732) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66526963769429) (lf 8707809066472044118084) (lf 66526963769429) (lf 66526963769429)) (lf 68727732019293)) (node (node (lf 46731190509587) (lf 8043744272225569259548) (lf 46731190509587) (lf 46731190509587)) (node (lf 68723570810909) (lf 1062968266563715080) (lf 68723570810909) (lf 68723570810909)) (lf 121510666272924) (lf 3522833)) (node (node (lf 51131384569877) (lf 113263388508236) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466154191170060422) (lf 945837292588253204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66528037642313) (lf 3244363))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 963880277192114248) (lf 129205167055019) (lf 129205167055019)) (node (lf 47834460741651) (lf 990895278289027128) (lf 47834460741651) (lf 47834460741651)) (lf 16711983285)) (node (node (lf 918813498284261508) (lf 810727106085814288) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170901) (lf 666609712007053320) (lf 12148170901) (lf 12148170901)) (node (lf 1117015867454570696) (lf 129755928952906) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2105595)) (node (node (lf 810733704834072708) (lf 131953073193006) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564859) (lf 846753699786588172) (lf 1564859) (lf 1564859)) (lf 141302345474265) (lf 3227941)) (node (node (lf 121506572181645) (lf 136353804124246) (lf 121506572181645) (lf 121506572181645)) (node (lf 118760746303684) (lf 909834881834975268) (lf 118760746303684) (lf 118760746303684)) (lf 16040943787) (lf 3375445))) (node (node (node (lf 1006706695) (lf 13087703092) (lf 1006706695) (lf 1006706695)) (node (lf 16040452267) (lf 1008918475039309900) (lf 16040452267) (lf 16040452267)) (node (lf 51132995625029) (lf 1062964968028782648) (lf 51132995625029) (lf 51132995625029)) (lf 16712130743)) (node (node (lf 11745222795) (lf 119857237147676) (lf 11745222795) (lf 11745222795)) (node (lf 11511308769138242404404) (lf 6979616776) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 9224371956933029609626) (lf 8658034753)) (node (node (lf 10738647188) (lf 12214501430) (lf 10738647188) (lf 10738647188)) (node (lf 1630403) (lf 9396092940) (lf 1630403) (lf 1630403)) (lf 1892581) (lf 3359031)) (node (node (lf 86441664369572614215221262) (lf 981880382318870574) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410282221707) (lf 990907372917112868) (lf 120410282221707) (lf 120410282221707)) (lf 132507057823949) (lf 3178845))) (node (node (node (lf 1812045835) (lf 1015843) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 778248) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 12617318460) (lf 119311441748119) (lf 119311441748119)) (lf 13872528070709319761976)) (node (node (lf 1204243) (lf 8265042150715703230492) (lf 1204243) (lf 1204243)) (node (lf 138001260109995) (lf 103361072824328) (lf 138001260109995) (lf 138001260109995)) (lf 68725987057741) (lf 3285391)) (node (node (lf 10537361547) (lf 12885590080) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 1062930883168108564) (lf 1630279) (lf 1630279)) (lf 6778560549) (lf 3522881)) (node (node (lf 4362346513) (lf 1008905279020630068) (lf 4362346513) (lf 4362346513)) (node (lf 59928551661581) (lf 129753781469226) (lf 59928551661581) (lf 59928551661581)) (lf 16175194287) (lf 3211625)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 1433735) (lf 105561438453824) (lf 1433735) (lf 1433735)) (node (lf 61028197556295) (lf 111062620389426) (lf 61028197556295) (lf 61028197556295)) (lf 7718199347)) (node (node (lf 9887580933094851559428) (lf 105562780467216) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339638579221) (lf 945863680263340100) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691792317210438565960) (lf 111063962566726) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 14020102025499227553884)) (node (node (lf 10182981046450943836164) (lf 1008892086760243228) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399665309) (lf 7231790286609372577804) (lf 103916399665309) (lf 103916399665309)) (lf 778327) (lf 3326229)) (node (node (lf 85837127663781805736230924) (lf 131955086458956) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259987013) (lf 11408850980) (lf 57729259987013) (lf 57729259987013)) (lf 13282196226605860044872) (lf 3359055))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 128655344124075) (lf 109959484964936) (lf 128655344124075) (lf 128655344124075)) (node (lf 102158438020455122562727954) (lf 13153894456) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 136355684057268)) (node (node (lf 1171471) (lf 7896107262643771342864) (lf 1171471) (lf 1171471)) (node (lf 65424767508531) (lf 81366276538376) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357961290) (lf 129756465823826) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2056431)) (node (node (lf 5838921751) (lf 102266661453876) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601592) (lf 76972793724940) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 9445746397716005191840) (lf 3162411)) (node (node (lf 8117288054694580748428) (lf 14630748250) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14497161414) (lf 990899676335603748) (lf 14497161414) (lf 14497161414)) (lf 9224444023324234301610) (lf 3424599))) (node (node (node (lf 13355835527) (lf 13422362691) (lf 13355835527) (lf 13355835527)) (node (lf 11745452175) (lf 1008926169741606996) (lf 11745452175) (lf 11745452175)) (node (lf 51133264076821) (lf 7748515319844572790844) (lf 51133264076821) (lf 51133264076821)) (lf 16577781943)) (node (node (lf 13892968591) (lf 10469998620) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 882803388063301640) (lf 1531963) (lf 1531963)) (lf 53332555817037) (lf 17249018097)) (node (node (lf 14496825494) (lf 12214829110) (lf 14496825494) (lf 14496825494)) (node (lf 46734412161093) (lf 9932406804) (lf 46734412161093) (lf 46734412161093)) (lf 1925351) (lf 3359035)) (node (node (lf 1564833) (lf 7600923348458071916596) (lf 1564833) (lf 1564833)) (node (lf 8634004080183119200394) (lf 1062968266563715108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131957302051020) (lf 3318163))) (node (node (node (lf 5033517067) (lf 963880284506996808) (lf 5033517067) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 9396019212) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191327264458147414166) (lf 1062952873401057340) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056315)) (node (node (lf 5570453523) (lf 7896125283639350624284) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150619963546) (lf 972885277557686280) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 51132995575837) (lf 3211529)) (node (node (lf 14698111123) (lf 131954281152576) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 7748515297854340235284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1892455) (lf 3227973)) (node (node (lf 10805813393) (lf 8265006136212335362102) (lf 10805813393) (lf 10805813393)) (node (lf 130305886871749) (lf 945853783786061874) (lf 130305886871749) (lf 130305886871749)) (lf 16040911023) (lf 3178861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1892487) (lf 981890280205271104) (lf 1892487) (lf 1892487)) (node (lf 131405532717199) (lf 11946229810) (lf 131405532717199) (lf 131405532717199)) (lf 1990867)) (node (node (lf 112709673787531) (lf 117657408552976) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538930286629) (lf 13556768842) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101272279) (lf 13288407110) (lf 15101272279) (lf 15101272279)) (lf 14020102025498287898684)) (node (node (lf 10182981059645553156100) (lf 105564793733166) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 105565801365660) (lf 846753699786424332) (lf 105565801365660) (lf 105565801365660)) (lf 1827031) (lf 3490077)) (node (node (lf 103914386186381) (lf 14362001492) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259986953) (lf 103358120001572) (lf 57729259986953) (lf 57729259986953)) (lf 7315742795) (lf 3490127))) (node (node (node (lf 2483200005) (lf 9664225296) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 9150593976835685220424) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 1062958370958917688) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8121147507)) (node (node (lf 5301739535) (lf 100066027552796) (lf 5301739535) (lf 5301739535)) (node (lf 12282388631) (lf 1062930883167813640) (lf 12282388631) (lf 12282388631)) (node (lf 138003542139091) (lf 14764802140) (lf 138003542139091) (lf 138003542139091)) (lf 1958079)) (node (node (lf 1761431) (lf 12080283700) (lf 1761431) (lf 1761431)) (node (lf 12953559201) (lf 882782499758440460) (lf 12953559201) (lf 12953559201)) (lf 876645) (lf 3408175)) (node (node (lf 8117414157133615890572) (lf 136355548954736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99739700883462732043010058) (lf 13556596772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 68727060930637) (lf 3211609))) (node (node (node (lf 40133315338247) (lf 1597524) (lf 40133315338247) (lf 40133315338247)) (node (lf 1581231) (lf 8265123247394833252438) (lf 1581231) (lf 1581231)) (node (lf 12544200349672429617172) (lf 108864268189756) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 66528440295481)) (node (node (lf 18143082815497) (lf 864776895999770652) (lf 18143082815497) (lf 18143082815497)) (node (lf 67623924883483) (lf 103358120001544) (lf 67623924883483) (lf 67623924883483)) (lf 68725718605909) (lf 17248952513)) (node (node (lf 1946378251) (lf 117660227125306) (lf 1946378251) (lf 1946378251)) (node (lf 97926681115943859833552900) (lf 81370840072212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925315) (lf 3522875)) (node (node (lf 1826971) (lf 8265006135112823734324) (lf 1826971) (lf 1826971)) (node (lf 51132458688581) (lf 107763548586026) (lf 51132458688581) (lf 51132458688581)) (lf 7584211051) (lf 3473761))) (node (node (node (lf 13624254603) (lf 123158389325908) (lf 13624254603) (lf 13624254603)) (node (lf 133602945179827) (lf 1564708) (lf 133602945179827) (lf 133602945179827)) (node (lf 1777753) (lf 111063828348996) (lf 1777753) (lf 1777753)) (lf 8389615675)) (node (node (lf 14161191059) (lf 927827290783072284) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026781) (lf 972886377069330440) (lf 35738222026781) (lf 35738222026781)) (lf 105181121531399715726917660) (lf 3178765)) (node (node (lf 8043618171440365453450) (lf 113263120072776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113812943986823) (lf 108861583835156) (lf 113812943986823) (lf 113812943986823)) (lf 16040911047) (lf 3162439)) (node (node (lf 1581217) (lf 7600959383852160712768) (lf 1581217) (lf 1581217)) (node (lf 130305886871693) (lf 7305757427780161077298) (lf 130305886871693) (lf 130305886871693)) (lf 62129856946281) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 10994736881380318601250) (lf 8043699260418551283784) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998018190) (lf 909830483788398648) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846315731)) (node (node (lf 112710479126669) (lf 136349106503696) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363464596172608782372) (lf 1564776) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 136904298930377) (lf 115462277578826) (lf 136904298930377) (lf 136904298930377)) (lf 1007727)) (node (node (lf 10537312389) (lf 11677630510) (lf 10537312389) (lf 10537312389)) (node (lf 516155) (lf 1062926485121433612) (lf 516155) (lf 516155)) (lf 12986944728738600517664) (lf 3490079)) (node (node (lf 103914654638221) (lf 16643981396) (lf 103914654638221) (lf 103914654638221)) (node (lf 57730333745161) (lf 12616957988) (lf 57730333745161) (lf 57730333745161)) (lf 16846266603) (lf 3227987))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (node (lf 1360147564766552078) (lf 112158508220492) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 8929206034056095482002) (lf 14764703800) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 7986667575)) (node (node (lf 9731956875) (lf 112160655638556) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136309) (lf 294920) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855771) (lf 1062964968028962898) (lf 138003407855771) (lf 138003407855771)) (lf 8658067553)) (node (node (lf 14429642887) (lf 136351522422836) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 111060070252556) (lf 581699) (lf 581699)) (lf 942187) (lf 3162419)) (node (node (lf 221207) (lf 7379562416274619760686) (lf 221207) (lf 221207)) (node (lf 120410416455883) (lf 14764703780) (lf 120410416455883) (lf 120410416455883)) (lf 13429788193594314408012) (lf 3391835))) (node (node (node (lf 1188989884648439812) (lf 16107044899) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1581201) (lf 1080987064193646688) (lf 1581201) (lf 1581201)) (node (lf 103367511432038939215151126) (lf 111063291478076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13872528070710259417144)) (node (node (lf 1224996691971768328) (lf 7600959364060951412764) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 103916399648923) (lf 891816085010481160) (lf 103916399648923) (lf 103916399648923)) (lf 68725718605853) (lf 3187075)) (node (node (lf 6107127827) (lf 12483264570) (lf 6107127827) (lf 6107127827)) (node (lf 918844288368394372) (lf 97866467393556) (lf 918844288368394372) (lf 918844288368394372)) (lf 7047258181) (lf 3408193)) (node (node (lf 8191210140627507527822) (lf 900818889842688052) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458688525) (lf 8117477213021594533930) (lf 51132458688525) (lf 51132458688525)) (lf 7449731119) (lf 3162467))) (node (node (node (lf 13624369291) (lf 1117015865977405536) (lf 13624369291) (lf 13624369291)) (node (lf 837769598330101906) (lf 11409285162) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 53332287348809) (lf 13154189380) (lf 53332287348809) (lf 53332287348809)) (lf 16846250203)) (node (node (lf 14161240211) (lf 963856087936303132) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 14764703752) (lf 68723570860061) (lf 68723570860061)) (lf 123709890863261) (lf 3375377)) (node (node (lf 33537051025421) (lf 123158724870216) (lf 33537051025421) (lf 33537051025421)) (node (lf 118211393151111) (lf 120956211920916) (lf 118211393151111) (lf 118211393151111)) (lf 1892551) (lf 3342663)) (node (node (lf 352291) (lf 8265042170506912530496) (lf 352291) (lf 352291)) (node (lf 130306960629901) (lf 8707709977384637136946) (lf 130306960629901) (lf 130306960629901)) (lf 1657395039200723052) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 10773348927598900822020) (lf 963875879145603136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8707854107422429315212) (lf 8707746006181656166450) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140753663541484)) (node (node (lf 42332338626571) (lf 98965710602256) (lf 42332338626571) (lf 42332338626571)) (node (lf 1482805) (lf 909834883244310596) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 972885278631592004) (lf 66526426865737) (lf 66526426865737)) (lf 68727732019261)) (node (node (lf 46731190509573) (lf 8265105201110486532124) (lf 46731190509573) (lf 46731190509573)) (node (lf 11658900736126696767540) (lf 129749620686856) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 123160135041180) (lf 3195157)) (node (node (lf 51131384569869) (lf 13690896460) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 8117540251321749930004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13282196226605860044900) (lf 3293515))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 129204361715851) (lf 981894675970031688) (lf 129204361715851) (lf 129204361715851)) (node (lf 63227757748243) (lf 103361072824376) (lf 63227757748243) (lf 63227757748243)) (lf 16644980964)) (node (node (lf 918820095555379338) (lf 7896026197850478526480) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685058197) (lf 76968229961736) (lf 12685058197) (lf 12685058197)) (node (lf 1794139) (lf 118761349382226) (lf 1794139) (lf 1794139)) (lf 2105591)) (node (node (lf 1237015) (lf 136351119769646) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 882782497342423052) (lf 1564855) (lf 1564855)) (lf 123709890961569) (lf 3260709)) (node (node (lf 121508719730837) (lf 14362312790) (lf 121508719730837) (lf 121508719730837)) (node (lf 118760746303684) (lf 13153894436) (lf 118760746303684) (lf 118760746303684)) (lf 16846250187) (lf 3391829))) (node (node (node (lf 1543577607) (lf 13087719478) (lf 1543577607) (lf 1543577607)) (node (lf 1433743) (lf 981897974504915022) (lf 1433743) (lf 1433743)) (node (lf 51132995624981) (lf 129749620686904) (lf 51132995624981) (lf 51132995624981)) (lf 16577880279)) (node (node (lf 13892706443) (lf 123155772080156) (lf 13892706443) (lf 13892706443)) (node (lf 1405189058262908980) (lf 129749620129800) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 9224371956382669815962) (lf 8657969249)) (node (node (lf 118757994446996) (lf 123157516910646) (lf 118757994446996) (lf 118757994446996)) (node (lf 1663171) (lf 129751768203276) (lf 1663171) (lf 1663171)) (lf 1925349) (lf 3424567)) (node (node (lf 1319067) (lf 7084369478396991160372) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 115455700910116) (lf 120410416439435) (lf 120410416439435)) (lf 1080994218402152652) (lf 3244381))) (node (node (node (lf 2885787659) (lf 1015875) (lf 2885787659) (lf 2885787659)) (node (lf 32439284441139) (lf 1826824) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415303) (lf 129754989428796) (lf 135804250415303) (lf 135804250415303)) (lf 16712130777)) (node (node (lf 1543675923) (lf 9150485866255372320796) (lf 1543675923) (lf 1543675923)) (node (lf 7010609527555859234970) (lf 1062952873400696840) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 53332555702301) (lf 3293443)) (node (node (lf 12550643867) (lf 117660629778496) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 103364025614356) (lf 47834058006599) (lf 47834058006599)) (lf 1941733) (lf 3547567)) (node (node (lf 6509830161) (lf 98964368687156) (lf 6509830161) (lf 6509830161)) (node (lf 59929625468941) (lf 882803388063350834) (lf 59929625468941) (lf 59929625468941)) (lf 16040943823) (lf 3228009)))) (node (node (node (node (lf 548871) (lf 3473785) (lf 548871) (lf 548871)) (node (lf 1892527) (lf 8265105220901695832128) (lf 1892527) (lf 1892527)) (node (lf 12322920488879339945998) (lf 115460666966066) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13651140118578511626290)) (node (node (lf 9887797105876965343236) (lf 109960827043856) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538661834789) (lf 13289119814) (lf 33538661834789) (lf 33538661834789)) (node (lf 12691900407449987498056) (lf 115462009143366) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 14020102025499227553852)) (node (node (lf 10182981059645553156114) (lf 98967723868206) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 106115557138589) (lf 7453151215494289850380) (lf 106115557138589) (lf 106115557138589)) (lf 778319) (lf 3244315)) (node (node (lf 86322065875085) (lf 13691224140) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 1062942977795899428) (lf 40136939708425) (lf 40136939708425)) (lf 13282196226605860028488) (lf 3408207))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 128654538793098) (lf 8265105225299742343240) (lf 128654538793098) (lf 128654538793098)) (node (lf 102158438020456222074355730) (lf 107759119401016) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16242213044)) (node (node (lf 1140973579) (lf 9150485859658302554128) (lf 1140973579) (lf 1140973579)) (node (lf 11437512784544570728498) (lf 801722100888010760) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 104576584825608357357961242) (lf 120960775323736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023663)) (node (node (lf 1237139) (lf 105565196386356) (lf 1237139) (lf 1237139)) (node (lf 96718788228421268288241696) (lf 1062926485121597452) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1153045214564941984) (lf 3244331)) (node (node (lf 8117414157133615939732) (lf 131956428636256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14497161412) (lf 107759119400996) (lf 14497161412) (lf 14497161412)) (lf 1941613) (lf 3473751))) (node (node (node (lf 1237127) (lf 13423370312) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 1080983764853276756) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 7969876248729490063420) (lf 48933972254741) (lf 48933972254741)) (lf 16577650871)) (node (node (lf 7600842263877932630150) (lf 7379508363183486566428) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 891810587452260360) (lf 33539064487979) (lf 33539064487979)) (lf 68725987057755) (lf 17249018081)) (node (node (lf 14496825492) (lf 105565599039546) (lf 14496825492) (lf 14496825492)) (node (lf 97926090784102505085681668) (lf 945837291111481364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1990887) (lf 3391803)) (node (node (lf 1269911) (lf 864790090139303988) (lf 1269911) (lf 1269911)) (node (lf 8634058123378647646346) (lf 129749620686884) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 130307833233612) (lf 3375457))) (node (node (node (lf 9597722763) (lf 1008916280780783688) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319405306755432466) (lf 9932890132) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571222) (lf 108864805060676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8389615731)) (node (node (lf 10134659219) (lf 8043699236229295472668) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 107759119400968) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 68725718556701) (lf 3227913)) (node (node (lf 12550627467) (lf 136352327729216) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 8117450179329202356244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449944167) (lf 3260741)) (node (node (lf 12953329821) (lf 864791192335286326) (lf 12953329821) (lf 12953329821)) (node (lf 112713566560397) (lf 990889780730855474) (lf 112713566560397) (lf 112713566560397)) (lf 16040714415) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 126456052433030) (lf 1080969472007602240) (lf 126456052433030) (lf 126456052433030)) (node (lf 1071978770998051014) (lf 129754318340146) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1990835)) (node (node (lf 112710479093899) (lf 119856431841296) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538930286613) (lf 14093639762) (lf 33538930286613) (lf 33538930286613)) (node (lf 136903762043081) (lf 129755660517446) (lf 136903762043081) (lf 136903762043081)) (lf 1056887)) (node (node (lf 10537312403) (lf 109962840309806) (lf 10537312403) (lf 10537312403)) (node (lf 103916332548252) (lf 882782497342259212) (lf 103916332548252) (lf 103916332548252)) (lf 1827023) (lf 3522845)) (node (node (lf 121506572230797) (lf 14630469716) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745221) (lf 458788) (lf 57730333745221) (lf 57730333745221)) (lf 7315742763) (lf 3539279))) (node (node (node (lf 4630683653) (lf 13087408144) (lf 4630683653) (lf 4630683653)) (node (lf 1360121175480811534) (lf 1008916276016054344) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 981902380672499858) (lf 13556596792) (lf 981902380672499858) (lf 981902380672499858)) (lf 8121147479)) (node (node (lf 3154239499) (lf 102265050841116) (lf 3154239499) (lf 3154239499)) (node (lf 16577388723) (lf 107756703219720) (lf 16577388723) (lf 16577388723)) (node (lf 138003542139083) (lf 129757136912476) (lf 138003542139083) (lf 138003542139083)) (lf 9445859000902036996286)) (node (node (lf 12282159251) (lf 119858847760436) (lf 12282159251) (lf 12282159251)) (node (lf 17248559293) (lf 8707745985290935238668) (lf 17248559293) (lf 17248559293)) (lf 942181) (lf 3457327)) (node (node (lf 270359) (lf 16107143280) (lf 270359) (lf 270359)) (node (lf 99740291179273090748661770) (lf 1062960569982205988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 110016824881924623630630988) (lf 3277145))) (node (node (node (lf 40133315338245) (lf 14362894422) (lf 40133315338245) (lf 40133315338245)) (node (lf 1433745) (lf 1008923972597448790) (lf 1433745) (lf 1433745)) (node (lf 1761367) (lf 8117459208518689669180) (lf 1761367) (lf 1761367)) (lf 70926621024313)) (node (node (lf 1224988445433233416) (lf 8043645193033766928412) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 94905178124558541550665754) (lf 458760) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 51133398294557) (lf 17248821441)) (node (node (lf 3959660571) (lf 123157785346106) (lf 3959660571) (lf 3959660571)) (node (lf 125907840344261) (lf 1062930883167944724) (lf 125907840344261) (lf 125907840344261)) (lf 1990851) (lf 3277117)) (node (node (lf 1237135) (lf 8855301945472603127860) (lf 1237135) (lf 1237135)) (node (lf 59928551710789) (lf 8707746001783609655338) (lf 59928551710789) (lf 59928551710789)) (lf 7584211047) (lf 3490145))) (node (node (node (lf 11476787339) (lf 136352529055828) (lf 11476787339) (lf 11476787339)) (node (lf 133603213615283) (lf 778276) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332287348821) (lf 115461874925636) (lf 53332287348821) (lf 53332287348821)) (lf 8255135803)) (node (node (lf 12013723795) (lf 7896134290838605381660) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 13556596744) (lf 68723839311931) (lf 68723839311931)) (lf 123709890977997) (lf 3244301)) (node (node (lf 1286173) (lf 13422461000) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 111060607123476) (lf 127008023060679) (lf 127008023060679)) (lf 1958119) (lf 3211591)) (node (node (lf 1843361) (lf 900825484228100160) (lf 1843361) (lf 1843361)) (node (lf 130306960629957) (lf 103366038880306) (lf 130306960629957) (lf 130306960629957)) (lf 70926084186217) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 8265060189303468556360) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 12616958008) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846315699)) (node (node (lf 112710479093893) (lf 9664692240) (lf 112710479093893) (lf 112710479093893)) (node (lf 11363464596172608782356) (lf 852063) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 15101272265) (lf 118760812511306) (lf 15101272265) (lf 15101272265)) (lf 1007711)) (node (node (lf 12147990677) (lf 117659421818926) (lf 12147990677) (lf 12147990677)) (node (lf 516151) (lf 93467883945996) (lf 516151) (lf 516151)) (lf 106390194929471084095537184) (lf 3522847)) (node (node (lf 121506840682637) (lf 1015892) (lf 121506840682637) (lf 121506840682637)) (node (lf 12101532535098123534344) (lf 990895278289027108) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 15906726091) (lf 3277139))) (node (node (node (lf 13221666949) (lf 11677319203) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 8265105227498765598796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076883) (lf 852024) (lf 51133264076883) (lf 51133264076883)) (lf 16712130803)) (node (node (lf 9731956871) (lf 113260167282716) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023607) (lf 115454224138248) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 1062968266563846232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067521)) (node (node (lf 14429905047) (lf 12080611380) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 115458116829196) (lf 614467) (lf 614467)) (lf 942147) (lf 3227955)) (node (node (lf 221199) (lf 8265006131814288850990) (lf 221199) (lf 221199)) (node (lf 129206509478091) (lf 852004) (lf 129206509478091) (lf 129206509478091)) (lf 13429788191944845590604) (lf 3440987))) (node (node (node (lf 1188989885118226438) (lf 16107044931) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1974465) (lf 1117024657305698416) (lf 1974465) (lf 1974465)) (node (lf 103367511432038939215052822) (lf 115461338054716) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 13872528070710259286072)) (node (node (lf 9731956877) (lf 900805693018800156) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393267) (lf 12616957960) (lf 138001394393267) (lf 138001394393267)) (lf 53332555767885) (lf 3195139)) (node (node (lf 6107389979) (lf 109964048269376) (lf 6107389979) (lf 6107389979)) (node (lf 8412634141899923931268) (lf 801722104512135188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047258149) (lf 3440961)) (node (node (lf 2214830097) (lf 918833285667848244) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710733) (lf 118758665027626) (lf 59928551710733) (lf 59928551710733)) (lf 16175194347) (lf 3309923))) (node (node (node (lf 13624500363) (lf 85771570872336) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620331187) (lf 882803389875388466) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 66526963769431) (lf 129755526299716) (lf 66526963769431) (lf 66526963769431)) (lf 16846250171)) (node (node (lf 14161436819) (lf 981870486714220572) (lf 14161436819) (lf 14161436819)) (node (lf 35738221977629) (lf 851976) (lf 35738221977629) (lf 35738221977629)) (lf 123160135155916) (lf 3408145)) (node (node (lf 33537319477269) (lf 131954818023496) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466157489772093634) (lf 9932963860) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 66528037642343) (lf 3424585)) (node (node (lf 417827) (lf 9150485886046581620800) (lf 417827) (lf 417827)) (node (lf 1062970472097464516) (lf 7305793456577180106802) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1657395039200723048) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p24126 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8c19c452d8a2214b2263c513098d130e28984c28983144c26044c58a261312295c5110a5514a628885288a5f144429740c9868a03226cec4991b39364e1a48d9299d714546754d03864e340a6e1c03f19bd35966b283528c53153c31447b18fb21ec23a3c80d0e8d37061218dbf80ee08ba129c6b704a60772064c0530afa0e1a062c0c9018a008a1a9c33b06a536f6193864502660ae26ddc5090d96147a6dccdab0c0d10e61a484389b3b04d46ce4db782ae06226dac6c30a1a36bc21187bb0f7a20a440e87cf0f56357c0db845c9b671b0c24284e31b4636c60f187db03121c5e3b387169b3707a46cd4daf82be19dc21184ae9b5b07cc0a24d8d9b1a2ea45a584471759148e28485229b5717842ef85589b53078c2718da78a121b0c6af865b1b4b1f4c405c80d1015368e28481e309c6147a6d0c2410459367e19d8037022235941a944398c4210e26cec5150c960ddc238443981fe10e26cdc5090d96147c69283308dc300ec3704ced807a33b2175c32505d536660e381cf02890d8e1f583629b2f36440f581cf035d365607a843a9b27144c28a84348af715ec2bb86b684db07fc1364d9183d605126c7c34901ea10e26c6cbc5169e11145a94bc588a211245e24d8b869210e26c4c5730092162c02e8d878fd21bc63e686f099ef07cc0a6473399ee1cca6c2c0b304790bb619282ec9b07059c0d84d818b5601fc1184d7f8d721a426bec55d0b1532662f685e90ab10d3e19d834e990f07f403382208a631b4c2984c719932321c1ca8c7099330e6c1c78c989af70e6c2ae83529af31aac352866a9aef1aec3484d75826a11ba6b9c3250c26185c1774d71806635aa0a3c1cf028d35be19286130c2e0ba26b6c1fd00da08826b5c56106a91cb61f285610b2e0cec0fe80670066088439683548ee31f343b84d69838e073c0a64d678e120442385c7cd0e1535963b9870d8eb21c32341c54d0a9e1a0a6b1c5470a921a0a6b0c1090311357e242851e9abb0c8c36b81f90671356e286878d0f2620a43ff86fd0f5e03640db845e9ab31b5c2974d578bb6355619080b30f9e20a4399823c8477176c19080b30475354e35f832e9aa3142436385209a9f0d442da85889a9b158c2cb81fd00ce343c10f8d4b99e21c826a3c6d71a8d3526036821e8e7b205439e4d478a2207e4298414f8186038a0a5c14b0392053a158c31f0561348e18d8d229a8b00b41a8427b804604ec13d82b8886310c45234d438eb63506414873283b707340ed80e29a7f1f44388c81d0e2134f60fa8d3b826a0532055ccf70f19029e0538019015534e603a83cc9a6334dc63f8d3118e934de69b83d907ae2d1a69bcca507ca2cf269acb0107ae2bda699c1bf01b134c61ef83d71665106e28b80cd083534be03a83ce9a5b2bac58083e5155534ae6958c7f07c62d1a695c3e107ce2cca694cb43196e0f9463d4d278a1207a469185211a4b1d8c3ebc7d90fad348e0f483329a4304cc0fa814c9a3f19dc0af82d6836b144c19286810d6d06ce0d981c70369081e2af82069a3b081402dc05b1a371c8c376c8170dd9346601d81a30249345e024805c9a2b05dc25385049a271fc43924d118dba1da2687c1fb00620822686c5950b75342e2cb85ba9a1307ac0a44d078142063c0cd81dc9a031db43f8c8070fe11cb6680872c8dd31dc43748d058e520812681c64f027e0ae23c0c7811a0320543b44cff8306024267dc781102a1c82676c3f906c533ae327813f08dd33660f181c50a3e1c6441487ce8e131c9c3fb87088dc301cc05045c18a2214c22dec3470dc114d62e085350b791dde2ca83db0b7d1b862d5807f079903c629c858881df01cc012c241045d002607880ef03b9001e0038cdd19b200ac6738343004a0d8c01585691781001e0598057016a0344056802b005233745a68ceb19b20d0c01580250012000c67f83d307de2ed453c8a750b2a0edc3c186e10eee33b45d98053000e063c0cd809719f5106e2f7841a99ff009466f441f8a2e17bc20f435d86860d72668c2a519a133f6099814499f70774077802299f3145c20d4cf790521fe267ac8150f011dd61a183628dbb1b743ba4cf38eea20543f14ce787f62f02003c02b004a001c6734cdf8686337a678c8150e5933be67487828f3f04d40ee46e58dca1e7a676c009000215cc1b647e58dc21f92675c02b177d33a6370877699cf02840398b8c99cb1e14403879c86c30d0c1b04cd9805a00ac5d3400780560094004800700063364055859907a6087c1db87870e61338e3c088150fd9338635d85fe99bf15ac1b14cdd8056009c58d4cdb81e604923c3c6e90f0d1cfe39f872f900e1cba66cc0a100ea2ed266bc0f502491c063ea85d18ffe1c0209ec139027a008a2e6c5d10a8e173209dc13b026e008a66ac131025e008a669c0b301b518c63a6882910310cc618d83308c5718c42a4862a849b09341154cd181e6333e30b8280999b07ac61cc133029930ae6668c3907ca30aa666c3df07b230c2665c1cb03a206c257ac38d07360e5c57a420583f60812664c54f04f2085a663ccc719920a2414a8b9099932fdc1458b9c998f2fac5cb828f183d330e025804f03b92e0e01e8cc2961300ec0924aad8882112c5c14aa5998a2a94013802b16112a966628aad00622a92662c029005e00d45534cc387de0d8a660c1e9065d) (q (ReplayFast.packedGroup 6 0x8c273ec4e11cf9103e2078e7f8f261f5213ec0f304f939f66bb8d711ad939ee09a84709cf337f428f4d7b8d7a35ea73bc3c502e2131273ac3bd1ce9386e70d87909ceb1a9435484c503a233e2739c717031539c601d80a09b8f13a46e34e6f826a3512736c1d109891bee37d877282a7005439841038206054a735c7e50ed539a60f88e1e9ccf127c2954e37864a38da732cd710a3d398e3698dca9cc3127c6a34e5f8a8e154c3164e5d83d606ba72dc7ad0fa539661ba841c9caf1ab43034e55838e0ce2729c7bd0fa139460f884fd1c3d393e21184ac9c9b0cc40c58e4b8e2a1d8a724c0b501b1391e70683529c8b04d423942d982ae0b62721c16302ca008a16cc2fd05b1390630a8d8e856b0ad414047198ba21c6271fc56b0c5938f637d87f49c77191c35b4e398bba103a71bc67b05d6186e30d86b69c6b177411f4e3383de360a718c58b1c5f1f943914e2d8ec61f5c2914e2b80660242714c67f05d9389e36d8721041137c61818df09c4b02cc06c4e2389d2388635e85209c0f0c0c70342d98cea0b6270fc6d30a5d38762b583608f3f14543cf4df5823a37d270dc7ad08bd386624a8d3a9c2f07a46eb4dc99b9217f270ac1f70a5d384e3f287ee9c2300f41ae4e0f8412383639587729c17075c0a24e0981761042703c1e109d2375a702c681098d054e0a981889c07141c2624e0186ce37fe31e812d08bd37f63e887f70d2137ee09982b89bab17646ea4df98166377a6fbc03b0145377e1988ddf01b11c5e38b88248e27062c38980d89beb045c0114d7b9af614826f9cd33031537c635f83309bdf07c427e852e9bdb05a42624deb8bb2103a6f4c57d0709379e0e880e2896319cc2584de59a2616fa6f1c3bd083537860b98681098918061b884188bf7180434c85fa9bbf1c0c3b14ddd8d960cc26edcd3f031537663eb87389baf1b2c1988d250a41375605a840e9ba701d40544dd1831634fc2904dcf8bb237361b384109b9707dc24f85c09b9336a42914db586ce17fc0558410895f05643398423095d36be2908da98fae2002389c5d10e25369e372876e9b1319cc2574d8583ae05326bdc6931ae31fdc3e84d6b9ada357e38080da9ab3102420183bd0a01354e03b807f19f1353e00a871a900703642fe87058e0a200a6a4c5e30c0d35161b884709a5702d406d4d298d7a13a428f47558eaa1f6a693c0ff0c420a0a68ec017003e0492683c55b1a9d094e194825299b300ec683427b864e09ea669c50919b1330631b8db4906712146d34831872a3622417c02b1a3920b62428da890571b0c6af48298636349a413cd2b1a5120762858dae90370f946b84817805a35ea1b1c34706c520561908d84901b14446ac48078636354a3ffc33b1ad51f6619d8d448f9b16646a4420783f6081a135c1ff04d508060fd820086670c6c199421d83fa0872110c1fd0441087e0fe821e87770cfc1dd47c183ca334a290c5090a410da619e836886df0cf41b742b3863e0aca11ec321047908de1908236876f0cfc1db42af863e0aba11fc321047d08e61908238840707ec101420983f60822137c1ff04dd1d9e18d8cc0865f0c6c197432d86360cb21a8c33b06a10d5619d835486d70cf41b5436d867a0db2214c341085110be1a0842e88570d0421544b18a1612c2207c50f081d12b628584ac8e1f1d9c38747658ece1d923aac7670ea91cee3b3873a8e0b1d9c38241c58fb2071238ac7d90e291e563ec87948eb31f643e047038fb21c0a395c7590e551bee3ac86fa8de71d6437947418eb21d0200ac7cd00291ee63e687b88df31f3437c47a18f9a1e823fec7ff0ff91e4e3ff87928e6f1ffc39b460f901a183a3d4c80d0f511eb640687ac8eff20343bf47f7903a206a3dec81d0f791e9e40e87a68f1720743c5474f903a1d3a38fc8290e3d1b9e41486e68f7720a43dd478d90521e323a6c8290e991d1641487448f931fdc3e447b78fee1eda3abc7f70ead1d2e3fb874a82c3201c0b047c7900e1f1a3c2c8070f091bde40386f68f6b205c3da4749902e1d222a1c8150a851b6e40a86da8f3320543cc46a3905e1a8a402c8330d451f8641586a28fbf20c435147dd905a1a8a38fc8270d45183e402860e8a871f742a1471d8fc2150a38dc7df0a85071638e81c48e331c6c0e2470f8e3e0712373c719038905863878160802b1b9c00a46e38dc6005236fc6df00291b6e36d80149b8f078c28485210fa2207440d86750d21371601f877485af0c7416b42d9863a0b62257c50b095d116e286845a88bb143422e445f8a1a117a208c50f08210ed619f83b487730cfc1dc43b3867e0eca216c3410859147e284851e8a37142428d451d8a121472556c44f155936ee0f48dba8a6314442984ced868633b26bac5151ae936561a48d949adb079c6a84d238d96348a69cc5991ad934be1a38d2e9a1f158c6874d1f863a347a5c1c3471a71144e1a38b8286bf0d0c1af44bf8a2612fa1adc34306b50f461a383d087970d1c1e544198a2e106220bc517082d107628b841c886b0d2421a42ef864a0bba174c32505d10b9e19282e6849b01dc126443d869210f221bc349086d0e161a2838488e7145423944718a2a11c2237c51508dd0ae619382b8870f0d141c34383868a0e0a1bfc34506fd0e061a28380879b0d1c1e643cf868e0f3a21dc349087511b628a846c8673) (ReplayFast.packedGroup 6 0x403630b86269c1f00e4707500b80e608c27dbc1ef06713d8e2ec8fb68a3b11dc40e8e530a393bf62b58efc952703ac7b14113806a044a53cc1a30dc1299e5498a67072a29e40158f2d1f4923fe47f8900a0131ba41a950078ace3f8a802c2990411400e0148d169527145c28a80c9152540061c484a49e071c247814fff8abe0a6476e800d1d6d3ff60d18e70822303ac22181109eab00ec2b58f548e0f1bb43834ecf806a03ac7674ffb80e608ba7fcc0c907513ea622283d51f513be62b4803d1df13fde01e83609e4f07f42ad8f269feb0a041774f6f81da18347b74ff3830e0242735ce6b1af93fc62b38fbe9fdf0e6c3ec4fed82ee14027f5c5a104613fa630b82a51ef53f9e0f486cb066634946dd46fb8df60d427f2c0f305053f8e2d085c89fc3090410b4fdf854e3f76251862a9fb7138c4d44fd9806208127ebc4a908593f561678d389fa7185c07982a505053c1e01e85691e0d36966d286629fa3069c18c4fcf8b2a0f6c25483b29e8f15147a34fcd87f6370a6e2c3f70ad237127e5c3d906a93f2603f85ab07a13f1e30b82829f8b00740504fc385b60c427e0c3e306a93efe30b862e9f7b0f740c188ec9f77078c6d485209f7312343da876a8ddf1bdc3774fb78d8e35b46d4cda90bfd3c8679080609b2718546c9490381ea10da34ac6bd0d2923fe48184cf11fd3ed6340817305d937a60298de890571424270882b1f67369432f4fb18d9a19aa7d7ce6b0b113eb674e8d8a9bcf071c6f34d058df23412086c70b02193eae35786069f5312a451c4fa78b42173a7d2c55f04093e8e2d583ce9f4301a41ef808e9f3f13fc0b485069f3b13fc2838169098d3e6e16d82829f2701a42ca8f929f3315cc1ca804906d93e5e2ca83b69f2b15cc1ca858a9f270f7c1db4d4b8b2e08146a58c8688db04d42364f9187ca0d42750c64f1d413e3e1d7837e9f1b00c40158aa89f1703b4147826f1efe08226f9c2a51be53e2630a8f87896636527c2c5651f0700e41044f818d8a0cbc7b8865e9eff1cf43904ed59be21b9c3ad4e4d83c239326b3c0e91acd044e76a8112885b03b42164f7d8aca00e4102442d8c1a10b27bdc5670c5d3de6074810a9eef00441374f758b3e173a7b9c2f7125d3dc63b288129e1f0fcc7874f6f84de1d0438e4f6d8d8a197c409876506653dae181895c9ed31dcc386810c8fff0f843ff4f678a8e3d962a986269ec712a42164f618ee61c34088494d857e25326cfc39b1b3d3d7e00d802101493d5e00e80a49e7b006c01080a29e5f034402c4a9d8a923cf2547cd130b7529d62dd8f2f0fe9298e7ab8a75153a157c10287290de22a3c5318f5d872a345a7adc6590b153d6670682069eaf29d40158a629eab0eb41b04f5380d20eda77bc2cf1ded3d462b9858899df33bc1db4f4f8e623d3637c8eea9e9718546c54f158d163c527a4c6150ab13d1e2a685ce9e2f08b478b822a9e8b1f942c34f4381da1b6a7a0c5670c4e154c2e34f3f8a8a15342e34f3d8aa6173a79dc5670c4d3ce625984349da700e476982089d6f00d475b4f378ca618aa769c7230fca3b4a79ac4491b3d3cce79182049e63019c0474f2f8e560812547cf1b151d3cb60248f229e570e54794c0490dd60172119c5ab00fe08ca793c5970a853c962af8e31040d3c8e68d805c9e43346c1024f1f8a1e02ec0e24f1d8f421ca200ac0150e513c6e19383291e3315f402982169dbb00d414c8edc9e2f153400e82169e2b158c1048d130eed383e70783549c97392c0c44f1380d23c4639486f901210da62b983689e1f12cc6974f0d80da16641dc4f0b80d20242676c56b19d93c2617e894e9e0f0fec3ba4f058c2a189a781c03502213c0607f862105093bfe2cf85c69dfb00f43ba4efb8fe216e2772cee5011d3be61fd835e9def000c00282210e7e09ba77ac7f90bfd08e62ed82390e762012779c1d9039a0512778c32506523b7a777c61704fd3bb671e80909dd7019c0484ee9859e3b9e2cb8c869dcb1bdc3924ee3834a2c22770c6150c5d3b7e039822a9dbb044438482069db715a41fb835a9db30e542b9804906dd3b5e01a8ece9dab1c241044ed3871a15cc6be4ed188c2363a767cd6704113b3638581109d9702440bb83129d9318546ca4ec78bb617f2762c301100d3b0e18e86750e3d377e364861f83ca377a219c43308e5186e30f861a9d8319d43494ebf806a080275ec6370902196a75dc5db0bfd38e605d8e389d73133c33986bd03c6388c1828dfc881f079c05a840f0a4506c604e81ed03613ade02e8eb59a360822759c1730d02130a73cc6bd1cf13ac605e80bf00453abe0ab867505ad20360fc880c9c93079c7244ead83ce148a755c72b0e393aa62b283529d4f35c434a42738276008c13982b89d4b137426b8a529bb7376c28f4ea39d4626b426888cc9d47133c27488c49d4304fc2394e9f8c6e197a74ec0fd01f2077274dc4e509ce13344854e9989ca139c26f89029d2f059c18681aa9d2b19cc26a8d769d270c940b381dc9d2313e42974e598196178c72c4e8f82ce0bb2664c1ed013a02fc07143c382d20f0c26242b599920ad2746c5ef019a10723a7c74f0eb93a2e0398e898b4208ba6eec1e91bb937ce30b862c9b8307446e082ec8e2b077c38187151be53a160458e849d0f02d4742c1df1c463a0e38080d88e331c6406c4e818b52))) (q (ReplayFast.packedGroup 6 0x43be0a2814b026a1292876ce9d086d43ae83c85851b5143a62c285fea1cf1b241994e2d8aca1ba2691ce2d1a4537263638dc8a1cb07a436585231a4a377209dc095013604ea871c1c903ae038a870c63708b5437e1a28343074d1d56711875505b12bd63618af4a1bb073c0eb808119a90ac615881bd05ad37460f38dd0a1b712142708e78a1b335c46bf4dd18116139c6e84f7189f237b260ecc1918520f5c60e4ec58d7207941608ec51d3f3dc474f48d7899e235a86bc7f70d1939be24c8e6ea1ab03fc21d50d3823e3642868c50107fd42ce13890b305d50cbe31c82bf065d40b635e902ca19f07c42e048a78c6e229a866ce2f0405432e1c68f50a1930f645b950b98b6a35ea197c6c5065d20be024882e9923158c75b46b3809e1aca634cafb19220e546584273842209ca627cc4f072e0e7456d4c4f98a20e645724ae198d2313c1cd8ae09f5313442718a26942b2bec63c839b1961282e2ba837e91b7236c2688a14940f158c59749f7993e31e46538fa9195d1ad65038a0b090211ec4fb46b38d6a1ab435986a92171431e2d183cca18b01c403781dca18700f405050c1802e00640674c718c6e0d9c638845ea17f169411750bd87520ebc24c8386a17701ec0ee4a11893239ea505c9ff08f2282a503ca1113f2121c50350b98af6085a856ccd5215a008a0c6c1e3031942de31b90a4a16b047c6cb40a9831e02a2859c1cf0571334e268815919a519865d28660a1630c3413b904e9f1f3e3c1d250af86ce148c73f8e089dc703cc77150ad82320512403c1e10606201c7b8905aa157153c2a985f0a08b0ba482282ea8e2f13bc38b4f6f83fe3dba17cc15705f23582854c59b0b91429e2d28ffaa14b3b0c33a82fd2147206434850a18a1a12bc339909f8f7a1f82809c5eb2025427613b82eaa137232418189b6a1330c1445c5075857641d284bc6a90d5e128c3355095869218842ac485b90b61562828c2bf20a109d613a8dfa8d2f1a5c4d8847d13491a5e24484811341199630a862c8cc3199434b8660a12705a40d65091819e0772440c1e31101423e0848452931f137c270898e8ddb02ec09686eca11b19cc0ac87178d221c5c0c446ed86ce18f4376508b81d6044a844c303118d421e3618522a10b022c45d50838042007c0674e6597c60e6c5ea418d860a063234ace650d2942063618ea6a0ff04b422e4ea789d2388c1828ea69b6336c4290507d95562d141cd8b329c371af4270851e8ddb386c20846df8dda1b7a83dc4c5097e05b46c550798d8e148a83bc6c70a3541d617f905498e3070c20846e398e21b8a839cabd174e0e6c5df4eb59d6a0162838c5731e4941a601c83549e4341a45804c2b933e13944c34b2f80563c82594c235042d2c9e6158b2f164e0f5c594506f82e605ac21d4493892619aa836c177063141ae5808cb9072a325a374c0390dd13bee77d8724a0d331fc1c78c96a0cf30b456b838f186541961c98c94a0c303ec830475d8f7a1d72374c6e9207d33ee67d83b8831b13a47118d3f0319371e35e8dc69f370a8c7cd4ad9988e2b641cd8c30976f0fe41ae4b1d97622c741ec8bb69b4b1b0c6d24fb397762e9c1cc8abc960705cc177432f96060cba409cabd10262e9a581cf710cc52bd67d98522905718e441546e396062bd4576416182c21b8a831c05108d20e12830c2dd0505416e35c865e9f8b005c7e2494ba0b6252c15d896ea0bf0f5c3ec4abb87ae2aea82ac1e920a9417624a8e7a90270e3c5d942b380522ada0dbc80910261d143b282b3036e0cba82dc2bd05822502499c93f0b6a24ca82cc36708bd415e0d480a69b7736ec6928766a0ab1b2c7168766a0a700840504da58912369429150518c72198a827c16705d52e9640587fa85e72e9418082f312b92e964a782fb12e12c6658c8ba507be2c5a58cc3e507ae2c62826c0730149412e07b82809f5f3ebc1a8504980220242823c8090cbd411603d822e9f5b093c1164f6f86823dba7c5c60d1f15367e2ae8d9e9b27364c7d6427b8aae09ea28ec4cb0a393fce0338ff290571ae44154ed38aba3b4a75bc2991d6d0ad602782b49bf307946fc4cc188fe33026e3c2fb1b8d406680d9018a02f03ec80b501183ce4042707c5651c1d401601a9004a087159c2e44fcb80663f2a549c44715253f060198fc09e3f0c8478f4ea589a23a92820c1f5028938960f28e249baf079c6eb44af89ae12ba81fc565207d3e360158fa48c8f00e47c644338c8e10ca757c2fd1d5d3a460f88e90878713ec1e14df183c237c2711c1e31c4538660fb8e1890370cec40d48178676205a3e6c1fd0f991d9e3658766a07f00e41a8503d86220c640b382ee9fdf15747f7503b807a0fbc6e9503980ce40de2cb821ea06b0e642278352a06712cc1e7503180120492817c3c1018e10627c1c55d1f0520ae242882a856318e4158502d8a4239fc208502b82d2130a814c1f10a55409e0288380a04b073c0e481aca047168c1e85021809a07720f6c1ed017e077280fd01f2042406c1ca8c7ca0434064575501fa03e4064574501fa03631ba80ecacb15562c046a68abca0370e6c1c78c94a0332bfc1c68af2a02f07540e990158c360a0a28bc5170186077214fc267053d404e2f385589ceb13dc1de8e750a5e071c0e584c50d5a33e2808c0b31d0635b2414c6cb1051403e05a85d90821) (q (ReplayFast.packedGroup 6 0x13a451d42b19c7a3baa157c1fd00ce1b6a14fc6bd0d290a762b48efe84cf15941cc86e882b7157c7c68e2f1f29043615e82670c7219d435c82b10e86202440c829f053a416c32e86910d1e11342ad82af0ea23abc16b815b006a08140868728855f099c15e86390e8e0aba158c7450e9a0ac273cc4e903c639e2692c1611a4a439a8b6c7bd0f5517b619485ed0d6d376e0f18dda8a530c3c6ae41718ad614ac29481c70d9e3c1426186a50a5105b60b8816c9a1304d46845167a2ce181a8b5d1570d1d45a60f581ac8edb1db42794e739ce61a428b3c6cd0c4d45962b58626a2c70e8c8a951618ace171a6b3cebf006a359a403c2bf100d457e30986152055456e0b9867d0872456a8aec17322b71a04175515983ea0ce28abc8250eca0cc28aac3f11ee9351632184971a89454e2b5835aa2a315ac2ac5145868e159c8a24c838d521a9c641416d82da008a298c1f70a6117060fb85c09cdb105c20c86af03ae11ca702c41708321ab4736467d82e6381233cc6790cfa15628a7c5e319f1030e061841ca29b00fc1b0514b88c212cc8198553086945263e484f2a28f1b3c29451458b3e15628a1c033076a1e041a851418c061ada1ddc50f0a1601b42cc83baa27f143c285850d0a1229541b88a48a27b178c89dc6cd0c0d44e639486f1000144de3958a2aa26b142c28484fb09fa28ca4c9c9931cea26b23dac7b5091944ce03a803b014944c61fa912f80ea02921dac50f0a160ed2896c01f1b150dae36e836aa25714342848443091a44943cc87b2a25301bc03a8cf88767143c285859507650da6287850d06d10ed603483b49b4f369c8925127830613ca892c50b0a1a03ac2155123876a33d43e251218da614a288fc6d31a914476024836aa23300fc2b483ed0ee94456306842ea1d7183413650e98cb20e742c74fa38b2a0ee23bec77d1ecb1cac7c64ebb8936017a72dd0791cb6117a6a9c5e31aa63a22384c0bb0e113ab619386450d6d3a7e03f8fa29ca3014c7284e8183ee14aa297c6d30bc614bc0e5841c9987330c10b4e518afa0e0a171c2e31d01186630e86190d6d18c635c867505b218c43484e398c26184435b4dfd83ca1b1474f83329b9b1af427086751bfa146a691c1e91a4536d6320863f0ab11c1636487c10e0a3aea66cc6d121d532ee2ec85fc99070dc46a281d7083905863638eac80cb01940b04c718d823ab43e987d510161ff432d80618d4217fa02fc64308e10006030800100bd2e961868e8e90c71b3c24e85288d33167c1e845798af21ada30fc405080214b62b483608a23120430f44078d9e12842964165823a045c19480c503ba05946fa4163880e095427e81f12052101c0b18e510d322e9419481f10a22045c0a0811d018a07740b28862974b06cc0d6902502ce434c18846618b0a198439c4b858a8a0d824b1c5db0e71101e0b184fd1ca207c44b184071992379c07181ad017a37d24b1c4fd1ca22034131489183ca0cc2423c5850bb62e9475e47338bb608f439987398d8243a2384c5dd1c721ce411e4407868e0d0c2aa854b0b92101a0b1c4fd101a058a30fc5d90d8216142ff87fb10021eb4638432f806a0824384810a82c71444728809f012e027481484a1093e098c66c8329092a11d404184fd03e2187c19781af02d2058c21b8847012e027c431c20d0045211e1a18861109e2154431885910ae16142118b8519761144641432f88ea0bc40ca81dd025e04cc098911511223354425883710c6211c0f28585065d22464308cd48c3f02b40e880cd035e0bc4448889b12da264430f897e9123258c446888f113a225444886c90b0a17646da49639bbe25bc4b3895f12c618dc88c4cd9865205041238cd898e31e546384a598ace3d942e44699868e0d0c2aa854b0b920ffa30fc0b503ca187c06c86990d8a1bf452c878d1b99446e30a8434a2330d9c88c502989fa40a288ccd5b1b9d445e31b848120b144564278022a227185c1424f738a8a15342e44ba5974a17fa496c92d1ee624fa1aec03f06b944462d383caa21f16742e450eb861e3eda858c6c121d52a867f281448e731e5439c4a6794ce2a8281ac1f709423b3e36785c0822b15942248ece821f0454002810e802b00541004fbb8d8e3eea50bc6c70d7a285a7d6c02920690ad607b82b49983132c6604bcf8aca2f3a704c5dd1c11341e2d28fac946b00ac1034a2b8ac63f6213ac64904e910ce33d90b0827304e421943c38cfa0f0a19dc33b1a0d08e61908238944b28945158a3508ee28c2886cc4116560f946164a2f87c62caa515ca25090a28ba512ca29145611fc512510b871631bc1c88c7c87170e2c1cb8c948edb1f1c3b6510987aa2cf226dc4db09ce2932883c03700722d326d7ccab191e0e5457c4c4f8d8e36bc2fe405b8abe0e54024805a95c3313c5705105859e3e2a881ccd51b59391e7c285650072391a79ac0eb1e6938367c28e0d207d2f3e2b0855d179d44062af85630aca322a87fcbc107ae2ed2517c47b145d391672284a4a1e30bd487850fd985a2b5c1cd8c3e9ccb399456550fb95be31941cd8c4a849f093c85f50f9854e052a02dc02b00b6082286accd50299188631090d4956300d455850f78ac608227acc55f1d6d314e5738c6d1746314c0168f591fdd20a615f8828a1e743cc4af50f589a228e2879c8bb05ea2542878c1571c99) (ReplayFast.packedGroup 6 0xd0c011455986861562733c1f71ccd3af62c28ebc9907320c6e545f98bf21a8432d4ebb854e466a753c4e10d2107560e981d48667079419948618d7e218242dc30310b50be60f182f89cab014c8be4e4987b2450a692c1e91a49386e23e8694886b187421a4ddd893e30e267bc55f2009285e0988cf6853b0fb414e46cb8d96285a171c07305c50f262f383c8818b0d0c0624db183c636c26dcc4dd211921be23e886e9a871af47534d338c2a364a13dc64904f5136e27684da9a471b1482844079bba350c11e41f183e213f42034c818b62150a628c60d1dee3e2a572c1c906712b6e09a8eba915311d40a6487b97222e5c1468b4c90d30794873486185ee224240ed16d1039172e13085ca90b713748e04859868607cc08e8df51d62024c07148578d561a9c1848e5505d521562f790c690a311846f4484f85d60b9c2d48ffa90970d0c3668db89093199c33486b6908b069403a8df6908728dc47284dd146520f601b80eb1ed20d4a371d10b0dc520de26b8fda8aaf2cc4631818316cd15560f181e103be22a22a8c5070981152e2a58adb072a31422a5c38f071a2b921a4c6cb1a450d1e31e887a8687212c427884319020d0c2ab854b0aaa15441a3834910c2215442d8869230a13840f4885720ee366c3e787d505e2211417b83030f761744424883d0cfa059c0f5811f10b246840d5842309fe020c04e8d891a6620da425c84f10860d0c2ab854b0aaa1544130883710aa216c43481e509c2386c6cd87d505e2211417b83030ba2212441e816703d6047c0d591af01063924428484390960974421883685f3138c17c484fa06a3202421cc81236646ac1a185570a9615542a8884f1086218425085db10b635540b047498e921c8a86bc6d10d9a098a76ac31b02b23b5228fc6bd0a3d3ede1858fb6a16f0b046fe50af84e237ea6d4c5851b51427e2118db788ba06f46c4451b8d86146a32fc639057e197a6afc2f11ab933ce2d786069903155c2a5862696db143485b46df8dbe017243ec637213e207243dc42320fd21e66798f9490ef022c59948478d82211a3b3c30105821d9a422c301108921d60f38d5e90e7176c858486f8bba42ba436c2fd1b6d05760ae8d8890d7435c3e8473f88863202236c43f16d90e961819170868b183439f414783d6051c0d5434390d611d41a1834508da0e94436886e88db11b423e8477238521c61b38e0890db21f443a486b88ea437c236886b08f2120443b486b90d611ec81a887088db11d423691c710f221cc23a90df10da121c81a887aa38f21cc23a848321be21b28e2c6cf1b95470e8e1886a90ef40d443b51c388ea437a725ce4b1121470633986bf0d2116660348599044111b61a2834908d91d3e3a78eae83ab075435b51bf854e0c6239fc0ed059e09bc39f8d38a37b059c17351bb81d60cba8dcc50d0a1610ba713c1fb006201a47134eab83f6158c2ca8eab0411334e35e8cd294eb00ac2b18a74a36f16541eb85ba909f0d0c1a286e3109d39ae2b98e6a909f437c427505f8ac2417a8dac5610b7634043ec51b384be212a8d8c1e701b13a0e0f38e830a411a4e26486929ca713a40f186bd08ee12bc729851ea35f0d141a3841ea35b0f5c65051ab84aa212a6f5c5d91b9132ee0848716815702d41ec83e51bd602ac65d50b1891242c28d4c6db0252109422e51a783ee101a8d2c2fd1d8121f61a48483090e11e443e918510f1468e5be84491951107e2f18416819b033420f51a183d6047c0d7519f84b208ba851c673095e1ae43dd90a2a33b38441ae81ac963b07ac7494b1996322c72849c1eb212512c627788f082bf057c258519b826a126c0a45199a30a349c6de44bb8d6e12ec8bc4c4396c630bc2248c42a32f12546a344d183c613446d84d7b89d2078c6bd518b88160eda7a4c34506ee3d248c551958b36167435b5091a18a4242804c5652011433e259850097870f5c61b4bab8d9e433a5a8cbab178611245a851938532113c72351918c2a10ea880c6af0d5219aa1e4c0c707912ebe8808bcf1762156c5d75009807240228c7c6d11efd01fe03f8402a31b002c10f46998d322d128c5c64308dd023e034808ea31340341545187806e0d427bbc2cf1eee08821e4c3c919f13bfe1f88efea30b04d4321849b08dd460e05a847d1b9e39fc0b0508783ce421a6b2cd65021d39ae1cd8e6b1fdd460625986209e9f3d3c773517f83ea33f2213c04906821b7436d84271db145f62be8d03042d4216842888ea2f7169c25b83ce8b5701fc2d5822ea2f3186421d4d4f80ce353a8bbc56b0c5d45d630a9173896610ea774c4a3029530e60fb8c3899c7338c7d1418b82ae0bf40c54e3b8da245623b0c5470aa618ba331c38906b51456774828f19e21c8468741b98a2a38ea06ec61b0509035e06b81b901b90186360875f0ec2202c3fe80610cc51e9e28f84550f4e1f428b8c6bf02b21374726509d8cf642728b7c4c9101943ae2a2854f0c5d043617d810ca1771b447db505b845601dc85d4f7f8c8a19aa6d4c5db0d8e36a40b04435896a10d25b2cb65089230c2717c0ed21d520260768f7f21d51d462af82028d3331f41f28cb88803100434c84088e8f0f945e047458a8a0e120ecc645057107360ec81cd02991d0e017818101211bb62b18a8f14551ba61a588268d2b1774376465d8b2e16fa16bc8eb147a)))) (q (q (ReplayFast.packedGroup 6 0x48d64c590e512c148ce2a287749b7736ec6ed88b8a4633bec1044093828a024c871522f92be43944be458d92be25f44bc858d12ed177e2ef85e120ed48b67598439160515ee531857aa4571214914c47f1329489e4bb899d09122662912c95f20aa25f21d2c8c7074a26a2911c19501c148862ba91fca3f3260c4af88bb074a25ea755c33f1d553dd625b84fe98570fb47ba498f931e30aa7d4c4d51351386e1ca8abc86ef0ddc1bc91f8942705b42604a059f522b724f7c5672435237e27488de9383280450289ef1426386c4e0503d850240f290fc319215e0c5209dc13b21c5487600e8386a43738e43134fa98152379a517ca2f18793ad619281dc921700ec818484380563ad2267c843099e3ea447444cb8996242a028c051026a0e1a7d5c6a71f55101e05d8406a4330a1c31552178a8a153c31350c9a192414290accd5004600240a452138b521ada8f1ca6723c6077250fca1f1c2e27ca908c4c91c2d483e0f9864f1b5948362ce85cea4173d1c10b5209a18a3ff2324c6491bf514b601f852ca19300ec0a54a5d8d861ae452e5013813602548094f6985de19ec864451b8fae146a327c1211ed102a601d80a884e7193c13952038d56480a170c2e120b5235e27488d6a40f159c902d1510b91480e2d6864896071a0458152018da245b230cc6191b1547fe1e08cf8a3fb299c1c248078042033a16fc639100d0ae635582df057147ee5338380960b2c14644839b197d192e0dc864b0ab12bd631c82bd15e9432633f8558971707d48184ab597162dcc1cd8ab496f318646c94b0fa1922de2586cb0d16260f5c58750cf8a0e433c201464d95ae30fc1ca8c328c9319343248558a3f319e4262c16d0989169e2d386b68bd316842ac42e185c20772219c5e9193210cc1184faf83d606aa624c0331f5d2b760a0814303b9152e2a58add189147de67c8e51203d47d62de8d30909f01cc427822aa3e701c405051f1805a3eba30dca630c360adc8a88558832f067c0cb81dca3df128c32851ed8a7616228f5c40b0b7947a614c8ed698b3159c2e74add98b20e6c56e51e78ae63eba8f2c03d07f602928f1c46907013ebe2ae8faea3c3431405251df9f6247762b38db49c87390c0ee51db81e6008a070c0e101be0772770c56b1dc124ae4a5892b125e0afc49e4f039e063afa798c88d11120afc44e4f118cf212fa682cf110401023e0188d050062023a67dc59519f512f679882af0de9075625e81d4a3b3329c6088bdf18c20d1464f51d7987a307c3458c40a3ab2f045de868b1739474e33c84c4878b05b41e28080a3a305bc01151cfa39e0a641458b5ca39f2d841498bea944b2ef40c18b1a8d2f1a5c51244cf89d2133c471416b82d6008a758ceb101c5382e0e58e0aa39b0c9c09981dc9eff12843678f7ea3973ed431051c9826a07ac0b2814495cb09c41848ae4a38f13bc6bf51c386123572834c56520d146ce12085aa809f013c02581dca35f0e6c72351ab80920e542bc51a1a062466e0c781dca32b178c67c841b1b7d01ee03d81dc9cf319d417e8e78a2fb07bc0b3830b035545e64bf89730b6a260a8b8c5671ef61d843088613215a17228b6c643092e19aa72bc5630405299e5338e568aeb299c2ba50ad94ce42b2424ca67109142465339090a2a3299c8ca44bb94ce12ea8a1ca6722f12c765338b1ca0b7299c82d40dd94ce03722f6ca670bd943b653390eca02b299c80a416594ce0592862ca672189186653386189c73299c71c4cc394ce330a756ca671d5940c6533903083db299c0f6461b94ce186a749ca671d253a765338e9c9c6f299c71b425394ce094a2bdca670af5002653380088d6f299c35b41dd94ce077274dca671cae0e0a475ce9b11d53e6e30b8f9a9dcb00c47725141801a0cba791cf231469442e39191038fca3d4287ac60d04dd13460ac84d0a1c300ac79250df8202051286ec3e51c59436e220839920113596010823098a30b3c6284a43806e359249bc9371272133c49f43558aba00dc1aa4a418abe0cba4cbc99f099e265a4d6c4e1099626b251ec25f062123be4778a41148a135451d48ef91de13842658a42947323ac5228a4109ba23c2477ca3d099e28e2475c8eb09c643d2475c8ef099623aa7abc0171ead38d605a8e34a1ab13bc348509f90461d6440f87ad213d41fe31e907e95cb215c85982b90d4a2b92856c605228142362e185c50ab141de31286230ab121e643c8ed8a0430a1414082a31f693b1e1f99056970f1aec2da8ec696df2e1c5568b6e9bdf1b5c6f74e5780a2408238ac08b0e2935ae0b986811d6610e41754d2389463ec2507ce430359280e3528e5693db07ac6cc81aa939b032c011409983ce436a049c093013233524e3c1e71ad51fce01c8f231f091e863d087f28d2b26ec4e589cd138e1a544e849bf940626fc4f68695141d06de3628d23057e18e40db40a980e202a242cc295040500560fd80148b1f045c42c458d88ee4392299c58f0a6616322bcc02900b915d62ba8578903b20741a344ada1c245b425643438686454233cc3430cf105b61a1816c9c870d0c7214db5868636d20b2c34302c941461a190d4a0270d0c881413b868604ea7edc34321b909ce1a182729ed30d0c8564ef78686404a758c3431d6137d61a18df499330d0c64c4dab868636aa66ac34319a904f61a1813c8047) (q (ReplayFast.packedGroup 6 0x9de47f84cb0d6105ae13b816a8bab17542eb8542a53726cc4d484dd118d4a6678c83aca52f47ec1ba91fea52b13a44cc4a39839e075c51c4ae380b62b8a84ad1cb0b424252682c0311a0949166258e0d1739155e2ab9244a52722e446388c91a4a21fa948c08b1125037606e86b6a51f082c131425184a236fa125c24b04c5192e353864aa51b079c451525fa4be2e52440c1e711014a2e2b483aea5133c641d45287872a324a38ac7150ec548ee67c84190bd60e12830cef719f1323e83081ac8aaf48ec2ab446395f22ee4647815b19550756232846303a947fe063841ca3f7008c06391fe8a2f145c8fd4acf871a2b3a942cb6b16fe0e6c559524180ee0134067523b830a061c5884b5da4820a6c1478b5c99d71a7462748079a3a40c4403812491d737a46758f1889b723ac91d84daa507118421c506f88c203220d5c1d1039606aa50aca1520de0e5c1ce8aeaa0df31f41cc8afe85230a445a64c7198ca2b7c5ce815b18a9297e2c28c7094bb297435e86c714bd273683786b6818f031c4e65281809610727b6c6391ed949fe473847b11c141be2bd85f09473020409e461d99460e6c57b44db91d6136c51c42e79f6a188417482e70c3a41ba91dca3909a613b4484490d82d21302358c90d09aa242216bd23b05ad0d165ea8c0118ea0d1463b464b8d561abc358864a9d6b3ad414051cba3963c0293ec271215e1aac1744d65833647821a8c3510b750b96923858c81bb16a41728d6501b9492633c84c68ddf1bbc0005109a212007400f9248948b226404588c6896323cc2588a44985330a461250a39e96131a648c96b13620afc4a34877869a21da4f9c049192127664f98a191156288450d90a313b149ee18a82a1160549e64a2899d057e2592929ccd51b213f9e2718fe680f701dc03d4e379c6e494a689c5351a26395a829c01b20a549de04f809719a949d60a09273a18a39c290ecb030b5619f2842d08512e5124e3218492941b0e148fe801d02e928264af895105ee260a1e4c3c92439235646a8a0909ba2832938c075218d49be6568449170149b659f8449162112ee23184ba819733e42e480cb07090d264b88349136545ae35f916a8bbf177c89d4df7a2ba13fa467c1a51bed0bfe17f88ce9a033bc4909900a86a334041a8526b84b216aa888ce8f1f6a4442934ce0d179211245ab4b6596ca3112933cc2d1c1a2e5a051d0c501452a3e2b18a8f041130a660c83e11851499658185029df73bec1024bc3978630b2931cc191c5a2e523a4c2cb0e920822930c1a5014d497e8048c18a4bb0a9c315525b83ea1b5419c52598ad63c1292bc287063107560ea81dca4ab068c05352539c521562928d14d080549260ba8a6696df0c047bd4aad80e6093a517c6431f6123a62ed8dc88e7f28bc61645c99dee105a0b5c2e905d6088c0b544cb906e138426542ff85fe280418288d288db2ab42e4844d08d91726556873f16dd0c062a985c885ff0c0417f88e8a21344241c2524197ee0a4c5b34c4d888e3132863c6071a92431a1b9d24106e64922480cc7b1c1a2ef226dc4db1201493e6548be119420d146095203933e259418188c0a2e71b1c35d8a52a2131a0c2ba437387c644220d0c373077e15620ccc1a1033207720b6c16d098d2da633c84c2832b06740ca81dc96c71abc90146298a8a18a258cc6cf0c552c3658c829916192c3e5b18b9b05262fc2586cb0d161e0f7c1f28b689c63157c71882049d3b40cc2a9917283ab075474e4ccf999e185c75ac0fb01ee3ad413f524d974e1d1c58d50aba15638e22d3c5a30b4d492e2598436a4932ccc1ee8c74a1ab43542d55247a456257a922cc63168606045be51b58b52212286ace8d0b793a7e27184e111d108ce74f915d046517262a485c8a16f3bdc20e43938726345a847c4ef211d428e23d90b6a13f0c1486a4ed589aa427a41ec44910793a9e35e8ea69b0b072c6c2454183c23b52278c3e50a8105960f5816489cf139c27850218ac6197232fc6c50cbd3fd630b90209d7b1b0475e4ea98cf63fd25dbc03d176d29763608a5c9a53078c6944c8380723aa2422c3f3108910ee2488c82879f12cc1f58547079e00842a4843a9c97077c7254f499e92017a713c33f1c4d3b562858ed499770c1465d45418b2e46d2213c541084d373626b90a285f70bec6e6463185fa18c2921c4eb121948ee47984f1120147d691d896e9ec30f4c8fa4bc3978631021a7c0371ec20d3a920cca116860f6463d4ff584ee0ba271ecfa11c7a343274cc02102de3fd24eec119029113c627684f114a5272e9208ae291e7146474c88f2919f233c4e5830313b949066358b9f02b6315a74ece9d228523ce16b84e109c623ca435c6bd10d6148291ecafd18f60e6c65a42c192be26041608930a47326044af82bf128548a6862864ea44b257c91e92248c97192c35b492d927e48e449742f385e624b284cd229213225c20d8c1b112d548fe4be834912bd12d625a84fea47b22ec17f8930a44f489c91e897d090e26c291ec483090a260291dc8cb060626e27b5c2f51ed548e618188b2a1130d244d841b1a11226ca091c2f712ad046e08d8123004502760d8809d1bcd48ae4c18303117548a618082ff11990cb6362832c934b48a44d289b108f626824d2d22b08ee2692914c99d2452266291bc1210232008a669c0bb19a5) (ReplayFast.packedGroup 6 0x362c6c780f90291145e0158f3289db050408e811703d613b400e807702ca28ca276c231045e031458e44659e324a0410b437b86f611c2115c22f045616a482744078bb619821e2cad1182a0e6c600435f8d423692194c74506bd0c9e7b08a1e85bf0e5459c41f3918e439445c41eda11225ba0e6c8c909da266a054d09b12d9026e2328d92812b3c244b8409394c602540f98093023a045c2c78eb1199204c405481ec812702540f98092812b026c0e6809484af04bc4ee41db8a020f142834095813607cc0a690e305be076c04a8e1083b7026c16f81f3029a438c6c2814b12160a1c12b825d142e00ec0998d3b1ad2098450a8327242a025403a923b204e330c79f826101a245e492381db17450c9e04d81f3029a438c6c2814b054e242a16fc1f30136053412b813325310b062b18de5145509ee2ba838484ef43fc5d34273982630f4144924e829f0e041bf80171709037e2cb918c818749e47a040bd829e138c27088cc813702f406f809b1de2030c56e8a0504ae3b7c7458ffb0b5605cc2a382730942128c7fb90d084e702f404d82571ece3fea0edcae718da016c62d41519bca080a061c25d02a2128c25080bd01be11d412b80c282a3095c0a8409b8136076c13984a1093e09740a080bd0076037c23a81f314c6002486280230422250c4af898111760b7c4c142738136127c24a89f50136127c05f81db84ae026c250815183e603060a2813119fa150451185450c4d026e05e809b1e0e037c0f9825714c603041d4928902a2014c09992291215030e0f98cfd028a04d4061417588a2313204dc0bd0182026c0ba83a901be07cc0a8803b0282431400481b780a6008a0bac329064e4a220a8c1f319fa095c944414f936613bc463409b818202f481d84990946037c0f9825714c606dc0a08a0515ba43141ab83f917160464907821501360bc47208f1102ea3aa4313409b817a095c0db814114c607cc06f8b8b218a483c10a8287140a0fe4060835704ba053c1d1903b09320984068809b02a2390478881da82a3315c6358ae3173d026e53180bd01be095c0db8add140a0fe4060835703e60504862810104ba00f481d84990946020c23a831902320a840118b63042a026c93d8902813705441308f110d96026a0edc2771d4a20dc4e28a4f148e293446a85db080d026e04d8a5d1d46294a0dbc03d03e6288c8099232829f40ec4f440c1817a07cc060814f064e04cc67e8dbd0422431401d91da829f0974060849b029e06dc14380d11bd2076c9238b9d18ca2b7c02d8c5483b711d405e80df04ba095c060849b018602fc4fa40c3a026384406189f5248d06de060814f093602f423a82a705e2095c12e80df018707cc0a281271de636646f48a230d66030c809854d0a9e2e0c7088d9318a215444de414f817a037c0f981b7064e053a0dbc25d0632126c12b80bd01be07cc53181b702822e2a0dbc1f31446404c2a78e111d6a27d46638930829f04cc5c58cfc818307cc8778141017a097406f8a631716281414383d30182053c05f92472489053e0f990ef028202f453190c501be2e2c327805301c702fc80f40c183e643bc0a080bd14c6431413080df1716038401d84a504e609741788151020211d493d81b6817b02f4250814e817f15ac8a640bd83e6438c6d680e3017a02fc06082610c9e2dba0a7c1f301c602fc05e90e31b5a193c31540c18582128c24c81f301c6030405f80bd21c636b40a781db1bce3fe4327803f0c52330c13d8e3e8583097416081f321c6126c28b80e3018202fc05e8dad03b6379c4fd901f05c927ee01f914d23b615146de8cc2858311d44fd90e31b5a0d740f980e3017e02f40a7825d0c9e394480f82c093f712940f980e3018202fc05e90e31b5a053c0ed8de70c9e27ec31485490ad63a6c661840908063e1c7504abb946e43945004a338282002456e91d120b5288e5318cfd1b32330a2a9c553079927ee2528df30c5a340c2a048d785463da2365d279192243944fd896e836f06dc87286cb11ae36c445c49fb9b6622e20dbc94712d626c40db897d125b26bc2c289b0903b25444bb894312f220744bd44738c9611ca1d2d0991259026e4b583a51365025604a809b19a927d66f4901e93872aec56349c1899e272a160c2c1244921ee8e7887a937b02ec87289eb138227d44de89fb11a60c7c66940bb93fa288c4e188e5146602ec51b45179bce076c28b46ab8d561a949034b6396c637ea2a0c54f042d02ee05d854080c316140304b5d9d464a6a148cb5d17220a445ce48a78c72229a46dc6bd0a45235e46b88da94a736ec4b58e4d118d17261b885c889b3294c26c8a4c9acb029c01d8d64a0ab047c2834f4192ca41544cc428da39e2d341468b90810335a46c2808097df49941894a399472017a5a7cc2517320a3c5f7457b8af6085a4f4c3a30831279e2208b4e8d1b1ae434649e3a51a27524f0c61b0c91277e4ef89e513d213ac4f049df93ce277c27089e293cf137c27289e697f72e7c5fd828b1849296e2af90cd0b1529467a091610cd2199c8a8415b99262bf45de815b1969133626684e514a1134e26f84d309d6296a7a4c5bd222111b623a846c9c670c2c7194a5d8a322972249c6cf092509462d2825098a30e248fb471383be1c4a219c433217d2e2e01d91a091ff0a3c62846b1892e3d22265c3231715))) (q (q (ReplayFast.packedGroup 6 0x7c7af8a0e85070aec7af82828577323c0d942b5841a098a11fc24704c508de0638adc83e700c47898fd882bf4a444c340cd82e62c0c15a81dc80cb019422789e680cb2ea42218b4a80af230403288c703e6230403288c7019a232473188bb0da608fc2438057117a14c470a88cd092a132427b88c3118a18dc0af40579182019446380cd1192398c45d834d07a6015c8a98aea82bf19cc76a8cf30d1903364608057012621fc15d88b9046e232c0af80cd11750aee20788c100ca231c0f982bb0b0a057c45d42bb8d82230403288c70dae0aec45e80570bfe1fec3bf82e71b9622ea173c34d090e0e8215dc8c100ca231c15d88b91cc222ec191823711961b042c282e686470aec45c88c100ca231c34e85d90bb622fc4588e751d1a106c81a8d47101a465c46283650762232c23a84c91186108c25642e79182019446382bb1172398445d8057012621fc2ff87fb10021dfc3ac8795046e232c243839f06ca0c8c45f80b51b9e0b9c461432391820194463823f101a465c20b88cd09921d3a173c77f10160e7c32d83650c66417215dc15f1176024c43f88c100ca231c02b9035119603362438585019a1c1415f82e71161015e4608065118e17ac02b88c91182057c45d8237119616144668ebd101e1ff415d88bd0b6a17ea15dcebd101e1ff44b188b110221ec424382bb05cf082c45a42bb80ca231c1a38e01118a39d445f4237918201942f3415f918201944638e191186377445a815f238a232a0afc065118e11ec730809310fe057c45c40cd80c221a202bc8c100ca231c731809310fe22ec02a8057119a230403288c71c32230403288c7019a07ce81a88ca819b230403288c71cc622ec46184790a1a097c45c86bf012621fc18d883b107218dc76288b3019a22fc05a836704b222c470485dd0f221e5c3c98d5b0f5a202c39d86a308b6196c71a86710cde10942c085831a9d03364608065118e398c45d88c308f207dc049887f047e033445a815f857e37f2066ccfd023204846f491fe80cb024c43f81e70a32019423a848508ee120c46588c31176190c56d81351a8a0d9445f80b5119a02f481685d91f622322032c09310fe079c284883b1072033446488cd0d7a236c3e987cf0faa1f6c3d685d10eca057c45a81f3116202cc12f88b90f820ccc7128861057e232c36688c100ca230c112c643093619aa032c027063e04b483f8dff068e1b9c212804900c907ce066848082bf024c43f81e7119a236c3ed87650a32057c11288cb0c8a12240f9422582be22e4049887f03ce233446d87db0eca1f3c6a080cd119214643b388b3044a096445880b310c222dc93e8219046d089617881f282bf1b2c066c0cd116a024c43f81e720f2024c43f8d57041622c2066c0cd1196024c43f81e720f21f4c405809310fe355c458865f04aa22e2066c09310fe079c83c87db0eca1f3c3dd878d0fa61eb436385f30a32179445a80cd11724a4c44882bb05e222cc4668861116e355c458815f118604d4321849b15b646141b282e7201e089445f837b20ed057e46080bd119a024c43f907f068e1084462867d1d660ec42838dd50df622fa066c09310fe079c83c87cf0fb61d942f288b50fa21fdc3e987ad119a0c8c32188c320fe10840af88b70cea03320afc0930d6622f471d82f10f1a21fc0af8673118a19f41d883bd1baa22fa191c8cd1c760bc43688323012621fc0f390790fa21fdc11f86b70cda057e75388c0819b024c46686b3117a38ec0fa831f0f761b1c28488b7062e3aec461863d1bfe1c7c1b285db0bb222c445f80cd07620ef44628ea302bd1796363823f026636f432285e503ea38ec3688ead05720c5c1508cfc8bcb024c43f88b91122122645c809310fe23341d28861215e22da240c2591191103e2ed86a0847f08fc465840f117617942448481118e17ae70c88c28bcb17ac46485e51162178c45f826110fe103c45d85d30d86231c70c88c310e21e5c39d88148d8717ac46485e51162098443f823f1196174c36145eb847e232c20788bb0ba61abc39c88010fae1e54049887f11aa144480788c306ca39ec82e847502c2231a11fc23f0bcf40d4463423f8a3208fc05e88c0847f024c43f81e7081e22ec2e987451192354462787cf0faa35043fe910108ea126c46088c3230622fc2f785eb0bce22c483b88cd0166404411f8b871166271c17d80571e9d1d16466809310fe178c45f80b50bca22c40f3840f1176174c35e902d10de0d9456d88c2881f1aa42078dcb118d103e4818745117e024c43f80b503ce20dc20780d88e8b102c48188d50e89240e84b88ca91ab22fc2f788b10166240c46a88c6920717bc45885e311921aa46e587331175235645f85ef1162178c46485d30d5e079c85888bb1cde230c23f86c39aaa421a207c8d503ce20dc69580b50d86174c843840f0f9e1e3420883650092421c3e987ad00d2009c357883b1072284446188c10c6e240c04891a90de9240e84387cf1a82079c2e984df07be313c46485e5102a22c246ac485118120de05a85d30d5e1bf42e8878d0faa1044843836508fe2844461474f8df6230a3a2c09310fd1bee1d883bd118a19cc72746cb84be2322359c87f09ca1af40f385210faa1ff45c386a184aa22c2330c5970441193e01986fb1c55163e3a78df08aeb31fc63a83db18f515461f091ac81f3) (ReplayFast.packedGroup 6 0xae40ee82531d5a22dc84b825f0cae02fc3b089cd082a100a126c2751b7a0b6c1268d07062236f436881f5202e473245dc2751b7a194c30b88bb0946128424d8de9117a22fc0278507245a136c0ad48bf83ea04cc5508dbc917b09d41888645009e487a45dc2750c8a463c90f861b809e0c4213ac1331b7a09d40fa8e3b0542051213ac2131b7a22d436682750c4a36ac30d8606917302f44e548b78396051245ac093251d025602b8f6b012908de5318117023a064c11b435fa16216141af48b394c607ac721468f9ae21a3a0d0c1a120c1154646b831487ab154465283d5196d22c61f7912e8f9b08d43e648819f323bd2417c38f105d0c961928f1890fb21f443fc093210921f65858b1505322c9203dca6300f5057e0af805690e3298c528486f810a1b6a1e7c3eb079d218630a8ed090ab159c8ef8dab109120ee2308f4a90730e742bc481188c2204241bc3df1a1920469258021229501b6167806d0cc1203e599818118951fee130888e8f830cf42b98f2689db13b45a6802915791ec62ed823c8f2b15cc1c8858a8ecf32541b98b4507a6370c5bf83e722c632d46588cdf003645d45df8cab0ac603ac22191e9187d0f3e1e787750032006c74e437386e6328c1eb876718f91e461518fc68eff158c75b8c3e8ecf33b465183db19691d3e04980a68e8b024c82b437386e62d12183c341060d10de2b1843683a707440e9448994c61222350ca630d411ce62b091b68e5f157486544df94c63592266c4df09991c16049904c8df700ec05086f78336298c8cd461983d2024c44040cb9dee032a25dc4bb0c310d462b083508d970f9493746c387ca49b2340ca6324e5195e53192088c4306fc6e845bd863e1ae431c86a280f701ec11745ad807e335a2d1cbbf1c362eca2c6c28721d502f602b80bd252a267a2a4c569185513b60158035156513761ce8af6896b12d45df855d174d12d62af856518f912c625882d688cf35e488085ac88cb129c7d140ab8cae02aa21bc3df00d228ac67d859507be07cc26e82c088331964418440187be38f216fcaab05be2d121e8cc8d072a2bda1b9c3df19450c9e2248e0e864b186c68141b98ace014c2be838508ce0e0c78d866922a215643098617037217bc72a409b8c2a026a183c1ff1e850bbe655839b15f10aee678918c84a326b47d489b284970e7429d85371eb5091635d86c9060d088e1cc8e0c80ef129c310406580ca2d42027c04f00ee052a062cd0d00d23bb203bc07703d6059c027811d20a2047c6668d791ae63a6203bc1eb064a059c027811d20a2047c03b8223239a43ac661404f82ce0c94250849b018a091408b811d15ba031c02781a71bee3d2421c8400809f03142508093094609140b3832515ba0d740a0847503d635946658e3305e2013c6fa807906e648d2122c0c509361284251832503d6024c122825104960aec27f86810cfa48741e3885510910aee0f5861719fa0c9406284a1049607ac12282bb09fe1a0404984a30936094433e90d5174a3ad420a88488577126c2518de88497024c0f584a30942126c062824504a2059c0d681af1d660c2c6f4809303d6126c251824b1a5e15342d18cfd08c9092e7ab923b082e107c125425182ce0c9421c8251057610dc6c58681160637b42a791fd21a9094621c8325096a13fc25982ef083609448fe8a670a9a36fc91d4251882e094420c424587a2091424d8439018a12842518167064a07ac8f190ed1b264574581854f0a922a74178830b21aa0d6c8e9901f099206a419343d1818a1284251849b02ce07ac7058e93239a04bc1e881af1e92100633e84fe87a30c940b391e305e20c2c18683d109fe1a0433e85bd207a15241ad858c87a30c340b3919d203e333c43d8930848b075c6c840c582ce03140f583d11d2649dc74b91cd09da1b0c12284008d8703140f583d11d2649dc8be81671f5e3a5c33482f1064a126c25084a31c721d84875834323fa163680f858c89db03140f583d11d2649dc74b90eb144510063568ccf05dd08fe049823e87a3382c062c4a302ce0c9408b811d15ba0314063840109f606942768401034a128c24d811d02ce0c9456e8117018a031c1e881eb237a013c6fa8079017e3fa420144ed828207ac7e484ed00f63a242a392508803128c24d811d02ce0c9456e8117018a024c06383d1028207ac6c1804b21210f460d181a70c3e01e42d5922d07a210042a3914c85c3024c44941d3839e074c17046b3996a2bf45de91af18f50c6e1e98cde83b70c7c18d894080ff076c03f85068cef0c7426b86770a1621f2350c1a509111a361fe859a8cb7343c39486f90e4233d4018859500d20ee404884a71fd9166e62c8a9d0b36196c79d43a18ac600c414a83a10e4a082232ec09324c1196e2b3920d109111966f48e8d08c9028e04981430282028a319c56b1fed180672a8de88bff0a6408a45eba27233da2f3c18100ad17961cc8e468b0711340c2810e8913050c24445818abe3e341ca910a8a3b157c1ca80490a2d12b6049811720a5122604992748903024c131445b87ee1732212cd871a2d103e51586ed0e4614e47a243a180ce1cbc37b87f11dce024417e865c873f156c2c48e131a150dee33a82fd1af508ee6ec823a8667031c30041138536044a139c27318c50c8e4ea89c913c6274c28e89d085cf158c77d42bb8036)) (q (ReplayFast.packedGroup 6 0x4e62478a6d151629bc09c83331536060c1ac915314da2a6c0c183590a1e142c28683dd087623e447b849102e110ee5368a9b0306142c286843b1f7a23b44828a9507ce05c455191630a5e0a721eec1830ad6143c286850911e223ec48383dd07ce2a54551859f0c9639ba1acc56b0a1e142c286850909fa0d642e488fb1212241c1de83771c09172654d856b0a1e14344318f05152e111c47a843b11f913f6287850b0a1223744728e7511c50cce19983d307d60fdc54a8aa3076a1e243958a0486671ed40a5413994de1dec09c8cdf0f6a006c54c912b152e34247a541398ad6143c285850d0a1244d41f584fb09fa0d645248a55227e0ccc09c85c88ef71dec143817714da29bc0178a9b03660a8c1868a77150203a43be87b90f8a27443c4870d02151f165368aa3080a343c6c087291e9a29f23dcc50f0a1a14244c5898512e610ec4c4477d87ba0f9c54a854915451dee0bb8a6d14de1dec54c8a650f722a6c3e2916314ee2a4454f877d13dd1f161e989fb0f8a1f2c67a872b13a22a8c502ca2b14ed27ee285850909e6111c4fd47b98f6a44d41f584fb07463b8427e850f0a1614342848a491cda29523daca6514de458c53b8a9f1522157c0248eb715051dee537912b13f5123e536877b1516370c05f83d30746299454f8a99004e283c54d8a77091e1ed40bb8a051eca1f2a247c50d0a120a1c1038a830e5219643dc848e8f6b143428485ad141a2a5c3cd843f0f69283e6e183d3007e15ac6e2836315462a541d987890e563e3453b477b952214345458dc307a62a7c1b4877b0ef21f243c289d1076a2a8c54a855b07d62a6c27a8a85054e18ac329887914c9283601f850b0a1a16b40da8125152e2a040729114940b142c28484f3087e27ee7708a9689eb142c28481870d1613d24f7c36913ba29a24f4c60d01da46e24f3c3970aba0d4a4f1c78507652776287850d22390eee03a80730775275604988ce919b1f243b788cc93a72a144e5c1a3091124ce034850f0a160f7489189ca8c8b24cc32249d187a60fb41da8a94877729ec1dd8a86939b0e3454f49cb8a1614241ee9126938b1dbc0c191488f030f641da87811f950f8e5368a9b07c62a2a499cd1106d123368348a768fe70e341b446458ac23e421ebc3d70765154e2878f93226e1e22294c0b31ada1f3c27ccd410f610f2e499893a835f0dcc65c41ad9b3206b20b1c167061606ba066c9d1139a272c4e2849502c6024c06684f902d23a44849880d0d4a3dc426180751ebe098c6c58e8d0aa503364e2849503d627444e583cb019a382c32243cb82c61732066c163079627142508f671a5e18ac4e58287093e27344e8915313a605dc5d7917912ee033446692691a6a1fcc0248c968797058c4e284a1139a274404989d50c563d9c29483cb1d1a098a4eac163138a125424f89cd13a2454c4e98d311432286c50e842322f232b24e9d153203d27464e581eb04b2274436986070bc2288a4e8c16303d63d1c4e58259144527364e2849f092a37a24e5c9c50942271e08f862a938b052c08f8b190b8127060f58d3a846308c41d545a98b521e7a4dec2931acd26b62b18de50409261e12482629263083c131490b802e48ea481c05703c2077c44648d7946a00ac79648d599c614d2466cb57107a2f2242aca6310a9026e531809a8147298c051468d94c61a322cdca630b3509ee531827a9197298c4f741d594c60752403ca63100d12ee53184ba9193298c88448c794c628320cbca63032d231653191e08333298c0cc48c394c64812355ca630d55065653181948b4f298c2d348c194c642aa45fca63243522f653192209177298c8f148b994c6488a45bca6315b9038653180e09167298c8b8487d94c6299a424ca6321591e7e53188488d6f298c8a8465794c6450a322ca6321d917b653190148b4b298c862458f94c638e22a5ca63198510ce531903087e7298c3cf434394c634ca004ca6300110b8e53186b683bb298c0ee42dd8486430215cca6316f109e6369827589ee3852129c39d20c90936531818f0236066c5334231875a3fda117c22f041e41da108cc1918462e5456a90db184106d61528cda829314041f9816c81bb01cc0da821101ba3d9c01240dd94c601cc31280dd03d649dc027811f086605248da823081bb09d404986e1029619a43338a6301ba169490940dd94c618943118073045e41dc64c85ed01ba0b8c154421180e61d8401241b58126029c0da862b0ec2013c80541b580e6024c05381eb219206d402786690cce18942198d00836b024c0398f57014e37d40f592170482288a066cb73176246ec642407f89d2078c7118d3f031501ee145829916bd007e6de807b04ea3f1c00d801f1fa6185c1268e3b05e6466413281330c8a01fc6918de921d61d841a188b71166152c4a8805712be163c4c1407f849a38ec45a407b9b7a09e413a862f00f609d41268e3b009e0e947bf86450126194c94786cd1a463ec40da849b0a0237a445c407b94c6093471d910109463dfc13a804f0ad60e9424d8de90a9624c4356854704a604cc32982491b82084403f814300f6033428089c080ff0e942a586ad1b320bb485f90a7003201fc204887c84a709d46de82791ef509361268a6304ea45c2126cdbd117a09347e9917e849b298c45e81f50da2093445d8275026636f4322809305ba) (ReplayFast.packedGroup 6 0x18b21f6ccad178231045c085ff18fd0f8e380816087bb4a14839829b21f50f660758a40800b00142de43d7800a42921ddc0051d8508e60028238876b001438c43b3800a1f720e2c00503890e3600286e686e30014387436b800a1a8a1b4c00510090d6600287e086ab00143ef4343800a1c7a0d6c4a911a903f60f581ac8197024c44c40bb817628dc47284ef145102ee74f88df1459027e2b38261013e3ec46bc91df0c7e1904321859f0b86029c7af80bb087a03f4783876106860ebc06543439f1e28544bb89f7023e11b207ec09f1f62190c31f826123be170c7af8d790b3e029c05d843d17563e7205dc1692145027e2b386cd0cce1a3435b85cf07ea03f484688550936027c05d80970686243472092528687013c34140bb813e159c36686670d6e173c1fa80fd211a3c1c13082150d1a09641aa857d2512407c24d90531e96284c1e9862f050e12842678900813f098436685af0ace1a3433386b71e0e173c1fa80fd211a096412f8e8b06aa15f4944841f203e126c00d803b013e430492380bb068637847fa804d055218ba1a1c4a10ace1b3433386b70b9e03f4846868d04b23c1c1aa92890afa407c04f83d3099e3dec1438900817711d409381cf0392387c1a184c10176133c30c829f1b3628021aac213211903f633380f58c262122026c195062900160028a9114ca013407e8a9914ee2a7c541835515160d641b48a9701ea111453791af052a274a1b4c04d15320d545458861107629bc07284511db90d6654f8a65009a2a641aa8a8b073629dc2af8a8301fa0d6454b846110c220ec21c8a6f01ca21ec2f58e0d065e03441e981771e790d6607a8a6f06b20a2c7c28f1d13d10d8614c80eb088e3b5a1aac0fd007a088e1d18e1c83830e6c2ae829708a2061452141398b3e44c41fa85ca81eb11246d38816809b2a7c02680f5089e00dc2868509072e3ee44f340f59516013407e850d0a1233b42b5803d153611341b08389091a1ecc3ba8f070a2633d41e98aa307662a52026ca6f009a03f407a819b03ee2a2c07e8ced017a2a6a07ac04d01fa00ec23a80f519aa22a207ac0fd00de01d403891cd07e6334472080f519da0eec546813914fd03d6285850d0a1213042958a54809b11d40e08a6f009a07dc30a8d3b1b1d013607e809301ea01341aa81c903362c240fa8287054e137c28483d3036229841118a70809b03f407a803b000a01bc011804d15210d5607e809306aa073c03886fa86ab18541f98d8e83832a7c53b83970a1a142454b844119061dbc3db848b0cb22a0a002c355000a03f45458a970382151c2b38aa3153e29dc1c687f30ef21b743c2876907ae40fc54a83e11e1e2a6a0e0c355151627340e086dd0fc6001454b835515162a7c2b98d7d0ca63c120e0c35503822a2a1aac35506c315ac7fb80fc86ab03f401e856b07122a7c1b48f0719be144c3bc8aa307a6278c54a400581fa001401e8e1d06aa29941c4878319d22772002c00515150d5607e8ced153615ac2878f070a262a8c7e78a94800b0014222844906c20d544f4436194de0d6607e8a8115360a947714005800a1da436e81c0800b142c2868355085610a40028537139a0d4a1aac79b19d207063f98a9e83770e6c06d4187948a262a09ccce513d103f609c80fd06c22a7a07ec0fd154629b409c83e51c5a29da07ec18701fa2a5a0c3c18706b22a7a07ec0fd030e06ec5428a6f1fd22a0409c850b0a1a03b4306842f0f461cac54f8a8305123e0c53b41bb94de1a7c0e081bb0d36143428482f106e249740d39185206a295c48387171495061e07e8a6f02720d2c285850d07c60d54551836b030e2a14153837114ee2a5c83487690f3210a43048f7a830f0dac54d813906960f8c536850b0a12061c46684f286e318541b8436b86aa2a8c54d80fd14de04e42228a970c2a0dac1b8c2a71ef50dae5428a9b14da061c09c8445152e112c54c80fd14de18547688a9106960f8c4e68a77027229b4287850d0aca40fc327876900160daa1aaca9b027203f453783550896111454c8a970c2a3b4454883d9153d0d5609c834b0b5e102454d83e301fa29bc536850910361dbc3e484f5150a0a9c1aa8a970c2a363c51d862b092a451a1aac13914da206c3b487990a161434215842d01ca2a043c88f9b059a1cb453e40fd94da04e4019850b0a120ed455183e501fa2a6c22889c50ffd03f609c83b5154615841aa8a970c2a29b4287850b153e0f6454880fd1532113c1cb8781152a45d479c84b308620dc451340fd876a2a8c54f83d915220d5454b8a6d02720f942b0861506961434284883b08c203f479c8435152a100c7248a3f0712149429388bc87b329b409c8033071a19121daca9f06aa2a5c09c834b14da142c284855d06b20f8c54d845103061db47e04359827215745368359152a39241b0c39b14c90d661f8859f206600848ba435594da04e422491250f3a1b943c287c70ede206c551835906aa0f6454a859f18b10d561aa8a9e86b3142c28483d3076a2a541f89127153504e6536813907122a2c05f856b087629bc54f836114ca0f7453b801b072a2a64548883b152e0fb454d8edb07d60d6455143ed888e060c1e9850b0a1224cc2798a950f960fb43958a2b154510ee545856b0cc604e21eeca65073a2a7a1acca950aa629da199d0a90f3e29620b8c79f1e75))))) (q (q (q (ReplayFast.packedGroup 6 0x46c406d89490112021469090010dbd063671187db0eca37c44b687d50ba21f443fb87110fa61ea43d686bd0206268c4cd847709de024c44d81df003e38ec4a482f10c4237fc084909f1ac2350c0c684550ce206fc0448351071e036a0ddc1031346266c4d78e53135611dc31b845f08ba39e41b2842112b23acc33e83eb077a264488b83a912fd02d64cd8103134606ec05a896d1be21d7c3b187ad0eb212bc4d584f71cea469c7338991136a445c4bf40b59cc225fc81a89b51abe266c08189a308f206ec049889b0c6e37344d58e751322416405a83670f561ebc3fb8793238e1a7420841bb83ee266c049889b0206268c09381bd025a252400f89b5037625b436b8d5d05e2373413a89aa83771ae4277830321be392a0d0c1a1216d040e0818e19135d040e4db810309c2266a081c99b136e1a0402b8103053e26d424281ba853f1a04900896d0152385a0ddc4991a521f6c3b28df11a7a25b2081c68100ae1af4049889b03ce04d422b897f0906148c3e787d50fb61d342e887651be225b40fa8103127618843328e3b129226d431c882d028a095408089250f4e02cc0dd41038d7a079c29187d10fee1c443e987a9060a427c2f68109211e040c14f84d10cde19c43d3842f0ac20f52340c0c7026a3642332cd0304ca09c475789588c4324ec73c830912b107be4db85190a0e3e7c0f384c90d7a14843e887f703de26d471d804f05e2256433a8ea683df031c0f384c90d7a14843ea85d103de24ec1878faf010646c40598255124907be24280c703de2bd42f8ccfd129117b6182832289ff18fc4c644b19782383463f42d791e60b5c258442b9b6a19aa1e4c98312f226044bb8dcd12f50cc60638e5c86471af43108e84839f024c0e381cf0d023662052c093014909f6063814a846f33f412c92888327031c7744191818e03f208fc54d079104767fa84fe822f33d41ed8fa2818f047c31580c7023e07ac71d8255003e43ac08e40c7938e045c105804f023e0c4413e8cc7018d05963b091df16dd04760c8854a822f271c063804f023e03340f582f3003e0c4413e90eb0a96064c0b4825117f5031e063811f127d031e08e814102ca0cc408e84750cca047c04980c721ca273c45189bb13ae138429440c7846e0cc44e3811d093619940278117023e03340f580930d9a17b46de90eb08ea152c8728169018d08de19889c7023a126c251814108ea19940278117023e1d847e990eb1e9636f40b282370bc610aa11bc6ad08ea047c06680930be2439411b89cf20560c8a198c11f138e013c179411d8cca271c027811f012635e43b0811d05e60cc433a89c91bae2282198d1010d7a1a4419889cf114639f44eb91df22750cc6412876503d20cc208ec11d023e03340f584c9126e277c73b90508cf735a42a54665819a047c49c450986960ea21efc3df0a11012e049804a8cb7158c685413182620512320c6410cd510c601c8430857315ac33241d3838e074a0ebc3df0cb505ae33d816a83ab075415c409b83ae026a051c03b014503d630880f48c8b1614322475d913a0af4444475b893e052a272c4e521710a0e7f282828e771d746f8472d893a14ba38fc1f521dd1c662a685a724911c3e12a82168e031c0425191528e03370c0a546a38c0a180c12c8569241a1dd400b843d119515d62ba8b74836706cc35146fba01230ec2278b6089f30a6414a8b66845b1684822822c89cf02cc364889109f21d6a16bc4e724860b5a063c323139d01f62b2882e806700cc3238ab7004e2c5a011c0c7004601f467c46e78ad6185c6d546e58d9a18aa35bc6670cd2230a0eec1e5048501f603e81dc8d47155c02b43878706125c1c3461b8c36150a34fc4a71e191a6e4b682611119103e36286c112d9090e35f91572381066e2b1840e831f1b84039818f0336476c011884f0486002234ac5731c611a0e8c4862a86531a0c34a8d5d1c7634f434b81f5029a04c43418d3d0296361400483390d520ca234ac14b007e2852347c01d20a10ca650a8c69065247ec813468384aa496c6ae8e3b0126223c4be897f122e489c3164679983e196463246638cb241c2327c2a31f7d17be2f79128876b011402383b48c9704cc82546458c8a192c61382991741192e14b829b173519165b08b67052a2d5231fc08b00ad0ade15b857a8c6b18642aa88d88c5b355c0b0461b8c6a19bc35c8343208d0ace01b80350565172e06680568b9300bc082886e8b7b3b9451545a595fa4a1c65a40e181c23cf22bac39516fd154e45c819d1189044e07581128a6f00d414d8f148a5f0ebc29885cd07ee3a02128c251132e2662295c03d1161144e7b4804c8a1f00ac580450d8936362a285cb1116d60f945c042b18562342a284c56303e50da639d836889fb33bc7cc44f58746052a279c2871165137e24c91ee899f296430186051195058e0f781628453186c18c4033806600b401c8aa682df02541d2816f213a15641148e28896f0b8c25b8d628923236c35e868e891f11fc0b0448d86ca0eb2245c4c321d619e2236c617054a45da222c9af21ca25b221ecead0af510ee21d8399072e2c1a21dcc8b073a2bc221ac3e1177910c60158ab0885b07ac877442ba1ca1a52214ce0b229d0f563d085ba841b0f542ba4165841a0592025c1410286169424486fb009637d220fc28b1012395a1fac6170546) (q (ReplayFast.packedGroup 6 0x18c010826100fd008692a88cf18961a2c63d40158026165c5d3856316d600d45758c2d0532082439087290e4a33c438586f10fe23b9c110821d1a72002c00880b700b247a408581df01b21bf437f8d410f161ec42dd85b909d60fa2009cc2d174e00841668fd316d631f430b80151666158c14c8cf70e4e1c943a587f101a2004c0bb82fd05ea40841e982c305560a1407b80fb01c1004e01082cd1fa62e9c2b180ff18fa2e9c01082cd1fa62dac14c8597006a04441bf85f50bee158c00a8b3301a20b4467b87270e961c841328a8918ee3c04155832f058e004c32a857f0766183c7934111974e158c00a8b33004203441668fd316d631f467b87270e960a6417b80ff18ee108478040ff96d62e9c14c91ba81a30b347e98b6b18fa2e9c67b87270e960a6430b8c4b0f220a8c00d80f701fe24fc188827f062e22e42a98c770cea0cac1558177110e37bc84582c5013224e2010c01516662e9c2b18c0100422dac01a829304121ca43858c7d185a3de44de817701a2158c10487250fe21c9c3a582d3059e165c54790210d7617d42778e4d088a0f5a068c3d30e9d02360158aea8043005459982cf18960b340d182a7062d00561668597174e00c40338c2d14561c84394872719e21be43a5821f046a108c00a82a71fa63004145802106563cdc1e540219fa60a9c0338031010616bc10c8ecb054e0f4c413925d034e40d45f7401588462e9c2cb8067185a28ac3908cf1043e08d439486f90e1600c404182cd0b5e2dac14c842f04d20054775808d07a634c4068842b18021e441518eef1a4e008409b831318ee45ec0cc8111210631e431584150f3d10ae5d382991ef1005613484230b5e2e9c0338c7d185a28ac39486f916d610bc14c85970e4233c410f82350de233d439e803101060b340bb8313054630040748453180208d45d38c2d0b5e107c1368c770a7e18248678015008610ac6818493242e085a215d11b1e7210aa229c2ab1e3231bc8d58aea87972e9c162841105563c62134cba7059a00c463e8c2d14561ca437c842316d60a6403383cb0656165c3908cf1043e08d4393874b062e0a8c6008453055609a478c87c118dd114e5b58c2d174e0a6416144458caa0ab416243cb82ee0c3c77583d3147a0f2a211c083059a312c1678c011fa6108a217cba70062020c63d882719fd10ae63a8d310d3d054e03381532071108e5b581e10bcd108615582c2882331bc63e901f0d290d7e6ea8e7f1ad901860f6923f06be25ac873806103d90cce35585670665040e1d1810287ab0e5446b43c98b42477c7f141a58352069415443c39e0a189c308846e80e301cc038806f0a250ed65e1807522190e3e87992448703031c18c41e983ca07a444c437f8ac648c21bdc7f919c10ace1598b4a86df2af45d9900316990d9e81a807f06ce013c8b98893133e254c4cc867503ce095448e85db04fa007c4a2831f08ea126c46d89950f9e18f41a1436780ae267c81a899900fe095448e84e90bb6224c6aa8d6c815b02b4741413d89f60f0c358813d1af239da191c0c71b210a7e06385ac82071184081427583f607fc5c84243893e14ba0f7c1e50d92200a0f0c0c713d907765a68b7516fe147455941cd89822d720e1c95b13720dec4d841bd8da210aa087c72b1f0a00dc386810b001a043c22786f3037a070c02e8ac083870d2c7d941bd8e563e1401b870d02160394006810f089206f4379834b0386204c41d8abf07362f1a0e1c03700ba2b145618abf0aba45d47a5883b08ae2ae42b9836f0dba1da43f191870b120f4c4e185f310e106fe0df8acf15a506fe1c7839b181506f6228810e837719542b88f24831b15e41da8b2e82c7031c370415994563e3465c412ba06a05648b7812a82b3260c0c69035012613540ac86b524fe0c0c0b181dd1159058e39d84ae82b319cc0ac88d311ce238431b8ed5245635fa0acc09302b212bc0b187c313fe22bc3b286bf060622420c6c49520ba1a9c2e04163895e1efc3d683470f7620643d484231b9a216c22982f105fe43cc4f5810104e20aa20acc9f903c20c0c121412b8126351c8cb8475130619cc09588ad13e228c447081df23861ae40ac8cbb13b504ae339816302b2239c31b8ed50255058e21186731b121eec40c812b894e35741788d7f0792239a092c7511f0a3afc5b8410386fe0e042a7912c816b126421c40a981e6031c09240859a7e21b203fc9b700fe015c06689af0206268c4cd8477010a25b422281eb018e138417b8959009e26d441485f0810b040c4d1899b00fe015c06689af08ee0214187830b1276256417d89b6810b040c4d1899b00fe015c06689af08ee024c44d8e3b136a18dc84387d30f9e1eb43dd8085131a02a427d89ab136e108c23b84e11b6d02a671d89b5019a26bc063899b0206268c0b1833112b205a466089aa810b024c44d80cd135e031c4cd83d303de365a03fc99b0126226c08189a302ee02144c684ff015226bc05a89b703de394c191807f13560bc46b589588153024c44d8085131a05dc0e680a90dae372c4bf80850126226c4c68177014e266c8a98876815326dc0bb896d01521c546f84085810a26da05ac103134626bc23b817701521112042c3d30126226c0ef81031346217c42e80b5135e388c3e987d50fb61eb42e887651be225b40c689b50376070c09681290256) (ReplayFast.packedGroup 6 0x15ac7648e411e0a13ec8ae9201012905760888027020203ec2ad8139007e15ac1b18dc307a637140a3846d091a0e240ae8b9102e2068c06a8164834701a42ca85bb018a1fb418282fd0e7a33d40768fa31772129c7644171804e1bbc7d04165972201a40138dc307a605c478586f519ea05947d184a709563b245dc417197221a243438dc307a615ac18282fd060605c43c4874101da2ee47648e411e0a4574900894e81db03b487a41718bea29cc03485950ab63e8c7c984a7201e3b243c98bb906d615c47b7416581a629cc034802719ea3e8c7c984a7201e3b243cb8bb906e2011c183415d80d2165401383d30ab613240ac81f30dda16f4390830505fa0c0c0be8cf51f463e4c807878f0f7a36247c58c1117d619643a4414796622e7462e8a2b03e6165403487210dda16f467a86bb01aa36e47d1413987f21972088cdc307a600fc2b5836308da33b407d855b15be2b445558af7157a00c414781f303ae0bf427b8f8b1d922be207dcdc51972370c1e9803f0ad60d8c2368ced18ca328c5a28c15177e158c018828f03e6075c17e84f71f163b2465540f780260364035803f01ee03ec2b58ced06c604446518b4502722efa088c013007e15ac1b18ced00d6036407d80f7074604446468b39176604e624f81d68223004c03580d901ee00fc2b5836319da03ec1c4857302222aac57b8abd14b600c409c4111802633b466e801301b200fc2b5836301f604441ea8bb4822315cc009806b01b203dc676856b01f60e240888b1b20e204e675581378ca61824313411181b203ec1ea8a73172e004c236806b01b203dc2ad85950272370c1e9811108ea13241c48101026d04e62b9833d0caa3e5443c87e308ae116431d8e41181e07fc2a141378b2a01a427e840d004e1a24343834306b21e943de84550272214c2ca8573067a156c09b85428273009c794413780920cf467a86db084e05747d1411181f60e8c56f8c6518aa03fe1ea8b9c81f70a1c7ee40f79b8a00fc63380f7050e02a460b8289188103de1d18dc5192e2c0465c83d51781036605f801280d7004c03580be81a3168c16f81d707a2328a035cfdf01a2004c06c8cb30ad60a9c3278c1101b20a7c65383ad15f630ec6588bbb00560a2c10387210e7a38bc1558f19046a09040358bdf1a9a2d02079c053075903861c480be81b311d401f82a7018e361426591be81a30a9c0b2862a811b156c5e0406b895a3462033c56b0c9d005636a824f0c0d004e00a8c7f174e019c5998a2b0e4233d40098c75080634c42ca843700d20f7c1dc8d1518f5004e00991b317a9019e00980dd17a90086196875f1016197a00ecaad1ff644ec7b3401598fa30b400a865918f200840098bd50b42410c30186050b1e05c200ac08d004200545d38c2d00262f54033806b127a00742088241045a09c478c408d811a2e9a00ecc2d00ce01ac5d3801317aa024c25a801d200a08245b58a79006500760098bd500ce0054616806b127a0c2463e84b50e461f9406885f3003a15b42c340d180262f54049824104c501ae0098bd5174e0a541458c4b05b63002033c01317aa16846d0401d8b4217cc8cf82590a6600746a983890706407a010c6ad0d4a232c00acc7d174e004c5ea84b50ca6008400a86ab0c26159c2f9809f0bd200cc2b685870fd61cac27982088043180c2b390a8802b004c5ea85a10126005486b91dd05c50056009824117a9004e0098c7f002a312c01082a7116500860098c7f002a312c2b380210c9e3002010cc2d18fa2e9c5b58cf70e4e1d2c14c80210ca60b1c5b58265002631fc6168c7d174e33dc39187e50e521bc43908cf10042194c25a80672086167c22987cd18e9019e2f986030c0a14cc2c3858f0712407c2b6914500b3394420d86008043004c63f8c2d174e0054625856707ea30041458c7d096a3c1463b860d01da49745b58cf70e421ca439e86f11c5e09bc16691bb02ee0c5452c825b08a500560098c7f185a2e9c14a8c7d096a1d44390872319e21f9400a8b330042321c29c80590be6180c30285870b1e194c79d4059802631fc5d3801516660084616829518fa1d443908cf1190e16442cc8c7500661ca437c85670b8e3bfc1e98ff318f5008600a8b33174e019c0098c7f185a0a5463e87510e521be416682cf18023f4c5b5874307a60bc440780570b36051a00acc7d002631fc2b38ba715d60054887859d0c2617cc2ac85810afa31ba00ac013174e31fc6168295010601641788c7d0ea21c8c3f28aeb004231ec394870b0ace086428e8c6f002a2dac01d8861027212241a28e8f1fa501665d38aeb005630b463e87510e461f9439486f10e4212d40fd8c79075e285432c824b21d2213428b80010e92175402281ee804312d463e8c2d07fa1a342e68c790be643a200acba7005612d414a8361030a160c63b810b18f2039441d401395d600540098597174e158c015805916660814390872919e21bc4110800b00c600846258f2f1ff900865d380130056158c61682050e4233c469c80210b2e08742ed822100d6018c39387570e7a1b7400a8059166600ec5448295048a034460080f30e1208f40db8d41110231ba068c295044201ac008821d1eee09ac156860b016f0da411e4059974e00ac00985631a9500865d3802b002a004c2cb8563040a0b9c53a872107a633c477382211666))) (q (q (ReplayFast.packedGroup 6 0x173c2a4811f229e47940d58dc51995072e0db80c8837306dc06481b501ea3d1c301852f028a181494583af04be3e9c9068549229e074471b8e03012a140c26d8c62836f06d451780f5153a3cea0dacde90ace06d20a2c259028a37a40db88ea828b05141d741b788d6097c4e0921f04b23c6207ac0f504b2181430185c30b8a0ea4944857d13c103d62e185c501ea36d469141b58afa180c30282590649056e296814d81fa05347748a58829b03f40a2c145094603d20a2c6a30273170c8ef80f481fb05143018605119640d40a681450c06181409c88cb1db638742c7915303721e7c336854905e23be412f8603082e423400d847504c216bc12c821302b606d455d85a51b32143407e81cc836b45ac24889fd15b626fa0adc55501fa015a0a6c1450c0a180c2c791530b86477c79d4139828a0aa43018605027105162b486ab215229643cf814a8273163c7bd4051817e00240a1803f03d607d40e380d1234e15ac0da8051053e122c09c8d79237e0baa09ccb5d06260bcc63140518012072c2b58dc30c46068408c8143007e03441d68d79036e032473b8d95230900260a28ee9028a128c01f80091b8634ec82883ad07820322004c15b001200fc0a28193094644042b58dc308664a5c1538e3b027241dc049814d20a201441188081044e098a09cc145094607fc6de8d9d02720eb20adc145094636120a2c1ff01a2387400b8019003600fc01e8145204a36f40a58e0b1b32085424d8f4b02b637a420e415b8296126c06891a70ca6053c43d846302b6077405d844701d63c0c2d142158936034435786a90d5a09ec2b591531e96130c10a90231186101210ac6ad0d523a342bd41ff88da052c24d8439094603448d38e1d0ad6185c319864f028a33f400d90250c960a141438eb316ba2df465a8bbd1952155c1ec40d181a2128c880856b03fe00fc2368dc506c60eb46c28cf90946032472a8241026a119c35841ff9dd2034606880bf0295034624d80d1017e382c8a98e1d07d6242a068cedb09422edc1a580d901a207fc0f740d1976e0d2c76d80d9154a126c0a7865301a22f045d9855b10622af2068c55f0936053c5db834b0ca6036455280d1186620c456b40d1976e0d2c06c8aa50abe126c0a7865301a22ce40f9c831155503462508bb706960364552855f0936053c76d865303fe03440f941ff87d6454a0f9cc9710622c02068caa503ba0a6406881d720e232320f7cb45197230fc5bf8ca3177e0a640eb41d98b562f8a0e2c1570389069e31c835483470e6c009417187a6454a0b2c3eb194905765a3834b1a5a34c441383d3006e04045e7838906a63eb43618b4110220ea20accbe507ca2c7a0a3cceb10d5048e09189b281ff1b24207896e81f737142b4803f1b86446407d83a301ea22cc329872d0cce19a48b686231c82230c8468215142609440ad40a981fe371405480fa8277024c73840ff95be2e74015813b18ca319c1c480ff1c6219e4630856b1be60e8c66383d518a903fe56f802b01fd03c62ad80f105cd04ee6328adf173a00ac3298c67071238c407fc539135a01b61e98dc280870364035801300860e8c0368adf18ca315407f865318e103fe315828701fd02a663283a318aa15cc56f838901ea319401f8653173a438414380a9198d01b6021806d09460362036c04300da0364035801307460e2409d80f58ad2189c07a8a588277475c8ea8295027632e458088d7192d04ee14a868b01ef32d457e83d51925010e03680d900d6004c07d80f7013a1a2c65791d70086196465a4043a3ae1a2c8ea8afd0ac62164393874b0e521bc43908cf1052a1a2c1c4802b0a2e345c16582c70016010c64982f7055615f4330821704822f8204ec0fb01ee47540a38dc3007e475c6bc9101075a03cc89d815902ba4a3c09d809d036a07620aec57d15be00ac2b186530712334410b8cc7046a09043a48bd300fe281c28b8d4d008a377a0acc2550da2463c2bd414798c6318456f80fb01ee15ac1c4900d1e0a485c3158bf718be0a1c21f91d723aa158c01582090e421ca439e86f11c5e01741558043042e095493c40fb8a9215a401f8dc308da3f3407d813d8c261844424830081f714bc79d8d7901f612fc1e4825104e504e6079857d0192106c10b40fb9d9239048ae8e7706ee3fac51c40f7807e319c659856b1b862f0407b82a501f6189c42581391d9239048ae813d1c76025209cccb71966319c656843f018e480c088c25d06cd03ee2b58cb71966153c30a8cad087e031c07d8d47240503de2b5862f01ee185c1478c1681f72d746b48b6881ef15ac65b829f0c5618bc6568863087e279449b84e922be2342036c0d900d6004c0368dc5007e03dc652856b06c503de6e28bc118ce03ec07b8be5022204e45a341118abe37147ec872119e211b47ea8c1681ef03ec6e28bc10abe319c07b8b470062370c23683d3182e07cc17e8f8b02ca32b207bc3f900e62752036c01300d6036407b80fb007e04042ad8111027215ac6e1846d06c60f4c0a38159167a2c6c591802b1f1a0a3c3908cf10e7a01b458f8165167e18347178eab055605c20acc10101f6156c0888139007e15ac1b18dc307a637140a3846d04ea0e240ae8bb5181a056414785150e421c8c5ed873d0fca059464e83410c1a38bc1558171190216220b8c56d01e63f820b2c46d1b86) (ReplayFast.packedGroup 6 0x17cc6208b61008603c20c6c1010066009c0c687e90fd61c2c378872b00ba0004006808b1f4a042c5cb8287051a15ac7df418d87a6027c04685f30a663d44329818d172e2ecc32c91631775063604680330a2e2cbc0459219228103c60198a2b0e461f9439287f10e421b742b1803101e214d42dc8aff07a61d9c1b985390b2e01241b691eb17c505fe62a8c650b022b7a0acc34b04b217cc019815907ca1bb486e85950b2e18742d58e6482b3056404f8cb917022c041cd817f031a0a64620418d97020d2c0198e471c1a1b2c22783d31a6e209c4088cb282b315941a58259013e17cc019818d21ba32e4620817f03a20ebc4308cad1fb238b439087231a6e33c43f285ab0b1214cc0ac85390ca6321c92e82cd18ce3f4c47f8c1682ff05fc01941d1813e097c728913d0175063604f8389203e39443008d49054a1b920bfc565013e17cc7ec90dd0e4632e48818c9682f7027c2f98b811a162d620aed049065d02362af808c829b2f048028b8081db16542cb81d91945019e5e08d0d0b562ed2019caab00ce027c0768b4104b200ca072c3b7081642f2033c0e5029a00ce033834b20fa2d145558b1b0aca00cc28e82051c5a145c59c8721001633c4595815d10a2180459f85ff16223f4c7f482cd168e34dc33091b3163d057658d8067069641f45558565168a147459c8b2b1e320aac01982050e4233c428b800b1c5a0f4c0ae8b1110c22cfc2cd8b471a6e107c5918fd3059a19842d58b1e829b05340338aab168203941a583af01da05ec5888fe90c0103960a680e51682019c58d834b16562aac1cc9193162205fc225844116862cfc7c4841b075e39420bfcb2b00ce2d0458d8aab0732464c58885e505162c8c1058cd082f7019c2278b1b168a0e5c80440ed80ce0e6458d834b201238b486d844f1a6e209c59f8f8916210396072865300ce2c6c2b2834b006603b459c81f3168903b607282351556019c58d856506962d1483e824100a615f458f8387083603b45a385971f1a145c15d872081db167c82140e581ca2cac12a8067069641f4120820b163e48e40ae8b111296019c1a58b1b0aca00cc10487210e7a21846688b3f164603b4167925d166105760338b1b0aca0a648028e0d0e520f4c3b8859b02b90396033834b04aa039480f812b165505365a28b391636147455540e58a12019e58d80fb16222d140a6806701ca05ea033cb1b01f62c44149829b1646019c598417b82f62d1c59980fb162233140aa8b41040e074439087290886113467a86f11c3a454c59f8b431556006c1e983eb073a15e48c88b3d001611920bdc0fb162205545a08b331db62cac5a18299089a03940e8414d96362d142af8b330ad603ec5888cc502aa2d041c4817b013e05340498b2b0cb20a643a48f2501ca0cac2b681d108864a3c3279095167d05ee1c4817a80cf019c599417b968e2c6c5a2817b0abe2ccc2b580fb162233140aa8b410c9e2c8c074829303a2081c221844d0e421c8c59f873d0fca3c14329858b0a662cac29d85f70e9209bc878832e82f72c6c5a2855f01f62c446628155168229ac598829b04061ca43788aab03fe45040bf817b031903ee0aa8b41166601ac06c804301f62cc41c48b471b8611b41e98b231636158c14782030e4a1fc42df8539168a077452d415582aa01ac599846d01b20e8c5a28b3915562cc45918b2b05120f5458d415596222d145558b1b0abe055459c82df00923adc595415582aa2caa0e6c3eb00b105565888b330446006c41d8b3f01d6458c1e983a304262d1c5a28b1b0abe2aac662829919ee0d8476e81550e421ca45a1800b19ea1bc40e68b3d1ca216548c5421396222d1458d855f16662aac2b5814d1656193c14c80e507aa0cbc59c855707463b6a0aacb2b166607442b58cc5040e1c943f887270e961c842af81fb1d6e2904421838905be38741ad801b07a620ec59f8341088e1b6c5a180af02aa0fac1fb8b3d168e16543898d0d135a161418182ca81cb331400680eb01ca2cfc55581ff168211845a282df1eb22caa0ffcaab168a081c68d883883bb196459541d19dae157c5a240e581ca03ac7a58b3e839b0f3c1f58b3f22a6110c1c48aab1682345c8b18b388397090478b41b9813e17320dbc675238d04fe09580bb090104ae1059238817704ac91c80bb027e1a5c917413f82660c8c923412b8ff604ac12c89168257027c88f8e51019a02ec130895f12f2015c4ba89810bba1b144bb813f04f225ec33b812a827f257c0669085248e37e205dce1912be48e409c92470176385c4be4139827e0c8a08fc567013e401c7b9855081fb077c0f288d2813f027c1c4811f203e3b6c08f8389203e406406c813901f906d61298af307222bfa09ccef9027106ae1c4901901b215d455941398ad203d632781b2813f027c0d580f507ee0fec302825f027211d40c88e15248e48ba09cc09f027206ae351809f8026047c2f9809f07a613cc7068abd177e00b40d5409f823e0ea413081b5013e029c06680c7085906d608f83a904b2004c13085f3006606d484280c703d633f4098920a836b2ce45558b45084a1cba0d5ce0d23ce2eca0a2cf7d04021d440188b34823f06d407a811f028a3d1c1d18053217905160da860501ea05142b3920c828b159c12c85e31cb210f445f411f836a072c0dc81b701ea0514130928b075e)) (q (ReplayFast.packedGroup 6 0x1c9439187710fe21f9439c872f005a0f4c7af83e100e2320c227844900d2323464f883b193901a60018013002a3df4130809f011a00e42f980350e4a1fc439c801d005a0f8403883d31ebe1c8c3f285330ca63d9c0538075079a447c034407187a6029c0bb8f5f0026187480f923d073628541a68ec710762b7c0898af880d304040098069071248f40cf90ee80d305dc7be87290ee2320c224862b050e01a457b8af922ea2bf2034d1410a2d00b67be87250fe200b201cc0030026007400a80350be63df439287f1007200b4009809f04c20f4c1f0820d22662df201cc003002617cc01a80151efa1c8c3f287290ee200e400e826100d20f4c0539261033e2d642cb82e7250a0cec2b68a2280d3004c00a8f7d0e4a1fc401a85f3005b38b432d8e648007098404f8a03007a14ac676802d0ad600542f9825f00061b4c8908e691c3e181c31983a3218607242f086e700e205bc0bf402d898a37b47e24003869633b4130852b007a005401a809f011a17cc001804309da081439287f10059019e686865b17b500b666f825107a6343465040038ad633b4130852b002a00d404f85f3005a344c00182870c2a212c15c402d807a0c6a001c5350fea1cac7d28f8d00062bdc57e81ad15f10076016809f003900b600a8035013e02342f9803302b2004c7ec87250e461fc43f28837005a03c42c480430a7216ec2d58b77031a2bda016c5ab005900de0da8c68805b00540ac838901b217cc04f808d006a00cc7ec87250fe220dc39486f9002600c45018b7715ee00dc2c08c8d22c60f4c0168c5d053606040ae403789ba327a016c1d3013e09842f9916307a610143768591232a023a00ac09f1406098400a8259157a00b401b801300d6019c1c485a3073a2eec8b18073080a01a40e98429011f053c081924108d2131c45d81990a4e1402034c03500e62ed42ca8015006601a419f8abd00ce0e745dd809f0b4600dc009916307a600b40358b4d05e2009c12c808d0be62e346868401018a07f43f6805501aa05e42e48cf119ea0abc48e8d3907720edc07380e91e3e1d4c68f4073802a019c2d1803700262af41ce8bbb22c60f4c016806b169a00cc0138259006a027c04685f307d616ac51282b11719019e016803700d62d340098015157a063412c8035013e02342f980730b120e7c3f38b8d0fe2019a039c037005a01ac5cb80130ae62ecc27a81d0806f005455e8033006a027c04685f306961d1c1cd87d909e21da43b58b8d19ea1f947a8858923662e5c5d985390ada2ed40e8805300d20392016c01500662af40138035013e17cc01b8747005900de5ce8015006600dc5a68181013e2af40138035011a17cc00980730b460e745dd916307a60ac40628b8d24d62ed2039c013173a00540198037169a060404f8abd004e00d404685f3031a0ac40628b8d23662ed201bc09f002a00dc036924c806f027c01a808d0be600dc00980d900860e2429a87ef0fca3d442998bb307462eec32c8b96806f00540198abd004e00d42f9802d87360d4429c8c48802b053400a8b4d172e027c13085f3157a00dc7fe806b24aa01d41a5808f005a479c1ff8bb30d420ebc0e84037802a2d3401b83d3011e370c0094037829a00545a68abd006a027c04685f3006e01cc29a85bb008614e48f840738be61fbc3f28f370a6500de5ce814d002a2d3401a809f011a17cc14382a5172200dc5c685971a161fb43f78cf10e7a1f948f68f76806f098403986e104b208aa00acb97013e00540098037016a0f4c13b86d524e100566768014816b0534080809f172e0054130834b006e0f4c13b80a700ea431c0cf86cd046e02ea01bc34b0be6053408084ed013e0234130918723ce1dcc3b58bb30fca074429983af0ca618ac1438f35021e084c5dc4015829a027c0468bbd002a004c2288037177203ac5cb8abd0382367c5ce883d050e097c8364037829a2ef400a801308a200dc04f808d06a61dac3f287730de6040405a85e3172e027c04685f3157a43a41b7906f177502d60a68bbd002a004c228809f1f56181c89d86d5172e02ec1d780b51bf649e200ac09f0ad6005430a8dab22cd00565de803504c214ac5da83db0b2a00f4080814d013e02342f98bb9088e05942db91d5002a1f8c7a88bb30446052a00ac4a9013e33d43cc8f0d07723f5c5c68063172200541518fc282cb1fb43f787990fca47b4549414d871218cc839408f869600d404f826104ee211421a4035813e2f0404f803503fe2c0201ac09f1602027c62082070abe0e2406c814d0e521be45c082990432004c83581f30066458c1e9803502ba060c65b83eb194a023c02a816501d603a40ee416587a605740c18cb71c4e05920ffc219040e004c04f85f30b02325c1d180d903fe2e0210cc09f1966081c009855f1f5617cc580839d04be31047d890e901761fac3958a35029a0a540358215808602a2103c09f0be6081c10a8cb3072e196410c8532842b027c10a839b1601085610a809f192e0d2c5e0901f011a17cc7a882198fd61cac7be4215813e2f040ac8207042a012c5c04215813e2c045e0815906960234130810105323adc1f69141042720ec0bb9052840f027c62041ff813e02345e081ff192e012475b8c4083ff11d404f83a304be39440e8911f247d07ce1c4839b0c66004a0eeccad2506305a0ecc34b013e) (ReplayFast.packedGroup 6 0xd72049c3a7206a1b8c4b0813f012503262e086a90d9e03241188375029608dc6c28cf8846f0f1c91b862a846308c41c285c10d9e485a118c1f7002e1a3a116cee900a20eba115c0030901044612f8110836f0bf40db40ff8be603fa06ec0dd11dd079624c8d3c8133079404c42278486017a051c0c70145027e04f845a844b027c7f141c985463fc204dc1c90135088604f8f72843b351c02f41498292141a106c05f1ab105be178816e840b151c38c41c38d32004c1cd8d2c832f49dc0cb41bf8b5241da0d3c52f00bd046e18f81a68103078c0ef80ca80bf07fc08d81351166046c0dc809f00be06fc1bc814b246e070c10283fb053a0202102c3af00bd070e04f928b1fc506fe1d6805f823606fc02f84710d4e1abc46541bf823606fc2b383c2837f046c32188b30c4619ac36880531ca215f410282170343451420d411b823622ca0b8c309066e0cd4464415b87c646c208dc09f060207fc0ad811b0ace189c8c782552531056e0df811b0372159c31386d119b214040ff81bd1af2463c2cf82550af6005c0bd861e8237027c240811b02e2194c14381b907a637a407a8013203e38345d98bbf1cd62af207ac1b90a5a0fec2b483f701ea056a08dc1710236128c106411b8386027c0cf8247060206fc1c4828703720f4c0d0841b0ad20f041f8811b16ba24020e1cee902e3027c36c83011ee6159c461820b0ca103b60b880ec837f06fc04f8301038616742cf907a8387027c82141bf8386087445940ed8c3203b40df41c3837213ec02b809f06020fc42d78225038607fc0a58d8f0441089604f865314b108866b48d79098d08760dc84fb07e205cc8ad8309023d086604f85670d6e18aa10accfd1255084e81a862a841b03241d6420790ea0582102c09f116907fe04f833280430afc01041fd829601441d541ad82ee06b20f9c32101660dc20f7c62b206a141a0f4c1e903de2e6414b8b9e83df0a6c14c8c2483d32d4c27c8b6081db079407641dda20e10c415941d9982e32b45e08be5220a319a053c01323461aca049c093014d0076049801c83a7024c49841d1812607a20e2c0930eb907060499254837f024c31a41b58126240a0d8c093130d061e0498186835f024c16e415f8126057a0d6c0932185067e04982b48337024c14141998126229a0c7c093100d063604990528303024c4ec417f81263cc20bdc0931f8905e604991f282e3024c2aa416581263d7a050c0930141033e04980ce82c7024c41a415d812622920acc093113d053e0498886829b024c446412381262272089c0931111043e049888a8207024c44240fd8126223a07bc093112d03c6049889481db024c44140e7863a0712072d1530946454c24f80e50ad6189c3099217201a3d9c7828cdf0032005c8b18f9d079a3a34324821681cb458c8a987010c560394143849f05ae03dc5de40e59b863bf481290d30c55037626984cd09b101fe001807e818b0d2c10a409d99da02fc04e80a8817719643ca40b7837e30145ff8395159902d631b847b1f01029e51088ab1436286423d8dfc8133079c07e80cd13f9023e86c8e2080e71b441124071864e2be2034c5b10c35019e7ba879e807319fc18a4035818e365a016c09302c5007601d818e802b25ac4b7882b12c9000e12c809f000632e400a801d01da000c5df809f197217cc53a8afe803b027c0018cb906e6027c0018cb904c20f9c1f08b450a56004a00ac003187e32d45df825f002a0a1c14a829918ca3f445bf401584be000c5df809f1972158c50182610be6395c390872519e21fc400e8ca30b562f8c2cb85b9005a319400a888d06060bdc02b8e8f11150056001825f013e32e45df8e570e4233c42b187250fe2007465185ab17c617cc2cb85b9005a319400a86bd03ce14843ea85d1006a0bdc7738e25043900d600a825f013e000c65c8bbf1cae1c8467885630e4a1fc400e8ca30b562f8c2f9865b0b2e16e401686bd122a02cc7428e8300ae020c0f0402d800632d404f8cb9002a09842f982f11d8e385c019869b125e3b9c2ef867512de02644b2401584be000c12c8cb5187e027c00a86d3223e181c2f08e63206a14c424a81f70176282c80f834b01b2288a00ec09f000632e42f983b1035e343200ac9231366098444c896b00062efc04f8a03002a00cc0ac801300860344648813303de36441f58186802b1afc0418df905e206c409180dd1d1d000e12c8015006a17cc00181590026007406c8043071203c200ec015000600cc0ac809f011a3f6439187e5002617cc01683d3003a2acc2c08b7522c62dec1ce90e903b100760018033006a00b41f383d30be6027c046801502b23f6439287f1106e1c8c3f2872119e2004c018803905ce00747739039063a19d40338af715fa0f3c57c834101d60abc05c915307121624299856f0ae21ae405b4067805a019c1c48003005a00540ac81710025019e00a800302b20634009401d87a600540018159002600742f98acb0b022f648b18bdf073a063201cc003006600540ac809f011a3f6439187e5002617cc29c8589071205c2016c015000600cc0ac809f011a00747ec87230fca1c943f887290df2004c01880350be61bb40cd817b1a16019c29c8653159616242c0839d17b22f7c8b183eb17c2060c90c815c800700e40018013003a005401a809f011a09842f98f7d0e52)))) (q (q (ReplayFast.packedGroup 6 0x128400f897d0502250c83a854f0e1e257a0a0c119007e023403b8cd1003e18aa090c0c700ae03f40ef897700fe00fc0258475093612844bc897d0d8e148c3e987d10f5a1c441a382f912f625445818173041a06bc45b407780ee419a08ccfdd1c3a050c0638433048e063c064804b023e0832064c0c703de031c0258fdd019200cc0af887f06ba015c019923d09c6061a071c0cf01c604560099073250a045417740e387ba033e070856b0d05008e1c481f5067209546ae83290d5218ac0d080c700de050408c8121094a038c05f802280f301fc4dc89b302b236a4494402380be07d401180cf0a0e06b420183f310fa01e2067c185019e48f20d6c05f0a02141c25c840280470df401140e38712038c0d0c3891aba1c7a0c5c9b103ce048a0c2c05f081105ee88980f482f308ec0b0417181ba22fa0b6cfb50b56456a0b3c04708bd057636f80470092396a0a8c0291601053e21d8b048293068c65c413d815a45f209bd1c30119047e250862a822f163c31180dc821715142a681bd0c5103d61548291011903ae1a5806a81430674667406f818e12b458482a70076031c050807500de12246a3817902f638ec0fa83f306723904352814902da2d744d28cae815b03ac05683090616007c0fa8255039e43ac2a540ef84aa1502075c0ad016f0c2431540ad815a09540b38fb70d4a0bb47fd90bb1ecd02b671d80ad0d4a4562056c25502f602dc7fd80ad1cbe1a9c15b8856816f073c17640ad82f63fec2a68e5f2166085a04fc0830159023604f8f37011902266b687d10fee1c443e7874d03ce1b1c0c591a510da1d54757808901d240e47668730815f16d42d880eb0d8e1c7438d86f30f0e02dc7438e83015e3e5a05bcd6d0faa17443e7878d03ce02247a98f63201e3d74695409f926a03d4487814f021624e405b82f11bae027a05bc0f5121e027c49c810b00fe053c6b687db0eca03bc02b832b10d2045c05b893c822f194c06381eb0429042e085893881eb24e407a810b89c224fa07ac14f00fe14a449c40ef81de24e4271807f029e078c6ab8d5081df243c12a892f1272078c03f84e31aa21f6c3b2817701de0e946eb40ef925e37c40ae40eb8afe175c7dd40b7809e0bcc908803481532f347168c88813f0954497408da06a24f203bc0b7102500f67168012805b031c8b44029844e00f402f8029205206e2014c567116600b402f90352312017c01e85c10d4e159c01490351e0a35d435288b303ee095c016822522aa03d400984f3054a032417491d9242e0f4c27b88c7071601da014c029007b00b401e8f070ad23b6c8a681b2807b017c0168d5d04320a1c01e81b9203e0f4c9339245027e07c4923407780be35741c785671ade189a01ec221005a017c6ae822b027a0684728402d80be16bc178802d043a2034264809f03720fc46f784f7007a22cc1848077092a05c203bd01f00fe260c4a886bb1d8220843fe85fd0ba6176420b8974807b00b402f849f043900b60ff84cf00be06e481488b31d9e071c08f40299d02017a008c01100522e5c0158ad680533c1c77e8633002200a41a584ed00d6010c05483ef07a600b455e8af7052a158c2ca8150805b3c1c77e803d04460044014834b09da010c1f783d307f200ac5de8bb5177e2ecc046802d0fda1dda014c50f1781004677e83ef07f23c1c0d68011005201dc5808afd15662bdc29b8ade80ef00a400881ad0c660e2401e82231dfa0fbc1e983f91e0e01dc5c08cb9192e319c14d83d480ef03ac077807723ae2df44f98c9281d72d9c62a89f3183d01de34580ee805300440d68633071200f41118efd07de3c1c0148ca516ee2bdc61b89f3191900a60d6856b0c9e00f443d801103f618cc1c482231e0e0cfc0148b0115fe2bcc2b1859521ee15cc838872b026e1c72014c56b0c9e00440d68633071200f41118efd07f23c1c43d8077001a3c8c01440779e0e01dc64b8c93192a2dd4619856321ee3ffc75b832f0e42135c005811680ef3c1c02483d5005332e43bf8b7e802306b43198389007a088c2b58efd07de2d345da8abd17660cfc02480110c9e09d45c880e910f600a408586de80232efc77e8ce707de2ed42ca803d04462ecc55e83f9177a2d34319838907a62e740c28b97052e46ac01486eb002203a40758cf507722e4403b8bb8835b18cc01e822306963bf41f783d307f23c1c021806b015203bc5da8abd177e2ecc795802d977a1b7467a8ed908ae39045dc84a91e1a00b45c640ef81de32e45808c9718820a541ea40ef935a16442ca859701de2f6a085c063035900a6014810b0e0e345a0dfc24f045e15340df4259829604848284253846a08aa0e9cbb1180e3e2c64240038006074a0fec00303f908b6001822c8013000c00441b1800606c2128c003116908fe001823e833f000c0cf4245800624b20b4c0031181037600186d880a3000c02840db8162036a067c4c905ae03740b4833080f301e406742438b1e459211ec74f032a11a46f44237985e2e6c62390dd165903b613e80ec8463370c20280d10c5506060c1802f1dd502de14580b68193024c70c80cd206a032461c88b31a8e3a041ae8a1524720bfc0c0910d0e8a307a049c0930193028c1ae8e19019a00cc4fa887e81273a040fb812120a240d40668c3906ba38646a38a150a0a48e404981b90769024e0648093075a) (q (ReplayFast.packedGroup 6 0x1d2c03b8007001e03d408082950cb243a45fa8b2f09ce3c6415582c88203003c5f48be71caa436c7208bec80ef003c1c4860100ed038e04c800f15ae0a6455740db98ca0a541478bf081af019c00780f500a218aa056c00f18760a541458bf880cf0e04033409985160a4c5b04069801e2d6c14c8be880cf003c8e7808c808b003c570839b073a0a3c6014027959600cc559818115f9003e022861722ee003a00ac07f002a009c4a0401580fe009c00a8970808b0a940a5800f0ad6185c15282a3008a0904107820b0ab23664714817b00363874774900c808b11d41518100801f0414033820b001e3344056400f854a04141208067041604248e5828704aa076c03f8249041e08d40fd81250c2e1c84071814b1b3211d404c8ee90eb6126479d8baf008a2b5c6218b650a2e17d40f6800f00d20d22022cbaf029611d4092872119e2076c03f817f1922079c83c87d30faa1f6c3d685d1021e035c28b8045008e056c1b8808302fa078402b40d781ae020c0f080db0c7e3832087c1250e521bc40ee8adf16ce31940ba8e170a2e345c0dd816712cd026623a80fd1286257c04c810f02563db44c0410f88ea19a431290770cce126c25089831c6e08144be84e11039038e03380e282130a94084410da44e0182084c10500fe082c12a806701c6052c23a89771dd2127c4cc82e112ca49e469240e3a03e052c1c488511bd246140714107845600bc1944105820e3c64033822b020a0eac1944107820a3484115410184563574080410580ce040e1158d5d08ea040603f822b000e38ec017802301ef03f4316897c815b023427c8ad716c20a6c60c8c650736497c93186fb089211441e981b90a3a30840f48c1d1022306a053c0132036214408a40a187da004c1f080a680cf028403382a10c55028603382a1019233448c7825080cf052c30b82a30026019c07b8e2d01420f4c19a80ad0e8a066c3a7406782020e2400982a3039238b43158497093a0f4c1d48d31104e3fe420980668203004c151808d039203dc716900900fe260c88685b509d60a645868b131712460436540a185460c6411f8251014103de151808d21fa0a6494240db95522bc481c8ac880f701ec58740b99a0a00ca05bc33702d2189a058cc890cb2322a057c013203e3832047c07f02fe32448728a5f12dd021612a800480ab0954003402f800a08aa016c14d019605fc7f382e0804f074469289b11eda251a002c0b100fe39840028027136602bc02b89b103ca268431b86bb000e176c4d2802d011a057c4a382bd011e04244cc402d83ca26840038321061226640b690a11351009e00281e5000e009c016847504fa015c2748529024611fc078402d800e18b405681e5016e0b8407881e102da015c72980f6804f07944d389b902b211fc3164005800e176c0f28e6107120c8400286c7005a25744d388651372219c0ac863708fe02cc0f3848f02b605e410387cf0436009c1a1815d05aa04a41c6402d800e398400286c70bb60794190802d12aa043c4ad847f091e079c31b87cf11d20d0c3428528805b001c02a81e5005e015c06383231b320214264898f24ee00b2042c9a50cea1b1c2ed808503ce062c089851b0235021636385db0a3e1f3c6a083bb102a0664091402f8cea1b1c0f184e905fa055c272802f029604046d8402f82ae0bf427481e3064211d46948ddb0f9e1f443ed874d0e223abc16c8189020203a40179041024e0e340f980b902c612f202ac1f5026633f46908323020211d402b80bd1a52078c04240058bb6079400281330646015c05e89b31362255c4d086bb16d900164ab89b30196251c05986750bb626c400287370f61001e003822b00aa470c10940078456248c00380b1122e01cc48f847d003e244403f8141025a18f472d836503ea002480f40b1803e128c78c81fc800f001c49140af818e04f2044c6751aed01564898055206a01cc48f892300fe24a4081808900ae33640c9808d122e11f417d891c8113371c274808908ee39e202ac913000e248c03f81411252210441f8103124e357c06686bb0cea015c0ab8e61123a245c24381b709de1c5c41180af0c6239cc08381050e06054c02a80da815f245c41087fd103e202c2c285f8800f001c494409f861e0232047cc3b01922d82003c103124e08ac047807f021a079c35e80af013e05846e48deb0fa61f443ea869d0f5a1fdc2e887fd0bf616140a180832362035c058800700ba0c8c37581350dba244448f8f991bfd050e0f0819105e21a4a086c47504f9027e05780c7027a1af42da891912262444086808d061e42d40f084c9013e065a057c0c722fd023e02b822b011e023449384e903ce1af403f8d6d0fa21f5c3fb80af12260c2457289110c7224744198143028e17d4343811a828701fc74a8833124216147da89170b5607948ad40af89d21af433a82fd0d21023e0a1807f124e371c48981e709d20c14047869d2162245c0f2866f210216cc75c82870a32017c0568919108220fc490891f015e11fc1af8af5123624441de917f0462100a0afd17f019234820a1c07f09d2079c2da81468283040c0f381df0b96248a090c051019d01a62bf806882332f5c7168b8e819303247ee8de9093618aa064c1190282050c0648fdd011a3cdc4c08dbd0242250a0a1cfdd0282031c68e80570232006c315808d08ea) (ReplayFast.packedGroup 6 0x1141e9834b00020a1c013815507d62bdc0eb8150800300a4006801700160f4c0158003008a000401983af001e0162019c03b00ea09346e94001801a005c001800b005600040a78033075e0f4c022800f1bd2180468182552472124c82a88268067000c00b800d0016000439f8c3118762c9c86d8f89188900ae0008017001a00ac0228287175e00f410487290de200fc6598419192d005e001800b07a6028c0158045001a2ebc00b800300160f4c000800f054e218469881d9048208ca00bc00300160f4c051800d00161a640058045050e000c000800d00562ebc10487210072012401980170dba01fc64b807d1da602ac7cc4049808a0a1c000800d00562ebc10480330e521bc468b8b3a80731b74015800f19162cdc639804900b63b6404384571c8200e200bc02b008a0a1c0068baf04121ca43788001046e005c61a40338006003400580010712003c790806b0385003600583d31b86000a005c03300960004001802b008a0a1c0078baf04121c84393872319e21cf43a587e500c601dc0a78e0d015230c46038c8b0a2e02c4125800b001a38c4163826f0a720aac1668f19039608d410f811880ef014c5d78045050e003c4e58c5310c2007403583891c1a046460382cf03a501ae2be860120c6091c37b848880c700ac02282870066012c5d782090e521bc40008f211c1a345c639404b80060114008804b0afa370c153856b013a01bc036809702dd012e0088f54806700cc0008045050e12c40008033029100e66038307190900ce000800300560114143800f04021c84391873d0fca00e405f82a7071200cc0628c17197232cc2af85170cb2092c3a4800b001a01dc05c403f997e0e4c64d403d8056011414382010e521bc40008c471eba30d201cc02b008a0a1c10087290de2000c01f8001017e088c1c48d17192d00ce6208001809600041e9802b008a0a1c87b87290ee21c8467880030072417c1f08033007601bc382865d014a08ac0318075046a40dc5ee4033809600ca000c03d00020ebc035407785ea09ba035c04b00d6000a036c24d027501ae02282871c1a0362025c03d0002285201ec0030096000401e81c3006700e486e8032807b000401e806b0002040c12081a318ca003c1e28e650a2a00ca035c003054e0112034ce0d002500e60098001800600046e183d3008a0d2c015828721ee1c943f88043204201a2000c0390002000c01f834b0056011414390f70e4a1fc400780d9075a03cc2be807f0bee01ac02180c51b8615ac1e99021135a14e42c8859314b641dc2ac806d049209540b5817120520252036c07f000e395411c8637134d000600080110696000c015800f01d631946e183d301f6010c60a851500d326b45f185952366328a02ec241000d011e03f80070bb602cc40a87331a820dec4dc4001800601b401c802b008a0a1c87b801106961c943f8800301b203ec02183a30a6a26b42fb85f50a7214f42c98a5b0e521be437887210e7a00ac0228287001e000428e805d01aa034c604800b001a011c136826f0122039c08d403981c2000e001814a8037119c83b401780563d72001c01b0056011414382010e521dc4001803900ee0d2c00b8e4708a201a403d869880d3020c034407b803600e40228287002e391c224802b04021ca43b8800300ee0f4c2b2834b0dd234c488685eb1d6e45040bb808b0a0a12cc5a440178696005a03bc34b207e3fbc1c48ad91e422ad442885ff197900e6009801b01ca0044001800f0056011414382010e521bc43858cb9182e05548d58f79192e060c1d181cd196d006e5c080038056000c00d83e507c200e4034c3d3008a0a1c00782010e521c2c07a80330e9e1d140bb8f79182500e6001801b07c20d2c00780f507a6142c3a28b7c8037000c1a5802b008a0a1c10087290ee240fc00bc389008a0a1c05340038026003c07a8003066a0024007800301ea095419a80c08007005c00d87011dd2003c23a80f505e201144af81b1000643943cf907712fa07c401c401b802e006c033c56b093e00860d881708037003c23a80f505e209444a1895f0042260200bc00f0712387400b91530ad6158c0158045050e0804393874b00360fac02c864d00ce0cac3a482c30ca60aac077862680cf003c1c4915307d60164068856b1e0a189c3088e450a4a06c4121401b8712003c07a804500360954406830f017a18042d2401b80220e248a984051c3a006c2b1804500d2019c33486670b4e41dc2bb857d097601dc326406780220e248a9840500d215ac2b1807b1bd23944209806680f7193492c80779b5e0d842d240698712454c2b58045035615f46f48e51077e104c83b80679c3205c2022c08d001e019c06d808d00ce01dc064804504aa0cd40344067808a0954007806701ea03240834067808a095419a806700d3042c0af867a80cf023406480e30132003c002851d0c0201a2022c08d001e011403380da80ef003c03d404581ae0234007855f00ce03d406488b302023e3402280770e4208d41208cf1015a0a54145851717fa037c5e840ad815a003c07a8105051e498c1088c291f123072082c101001e03d45f38bf304ce43741f083d3164219745a7410195be0a5456b4077815a003c07a802b1f1a1ca43788f5d00ee0a3c1458c1b04223954720407780563e3439486f10abe1c8c3f28f5d0e4e))) (q (q (ReplayFast.packedGroup 5 0xfa021c4a1093611d491782e5009e2822020c4ef011100fe6f48000807b048400d403b846a011a01cc235020d001611a8004806708d403c402f846a00ba018c287019100ae143811e80530964046402781260232012c2350cf5000600085a2804308d4511401d80020192003d1c9000d006e00090728033188c0464017841e001a009c001172900460008bca801f0a9c046400d801a0a1c11480010456082c4a58b96801b003404682a71dd10036000808d05e20e24153800d08ea08ac128823f0362090424f80dd0486003c008819d035207546c680c28023000406e8243011a0a8c15383150e9e063458183d30a022d745a98b93175a03a41a786571789003e0d8822b093e0374121808d022e083c12882a70082003c18683230322137c31384b71fb5003e04682a307120c54581850116ba209c480400da1f20232005c06100fd000e5ce800180520004006800b075e00040018045001e1d3c0d280350002004400181651076003c022874f034a002c23a800d050e0bc40e0830f093e028491a40118016000400683a880170004001800b04fa1d3a005c0010006003c005860100d6091c11e80f480170004001800f0016028c07a400b8016000402280030e9e0c3c11f830d009a026c0e08745001a0a1c050400b8002002c006cefd000500060068001008a0a1c1e9838900d1000600683d300060114007801100021804728801701ea17bc036400180022b5c0228287175e1b8c1018e0d0e462bbc5768ae90fca02ea008c00d07a6000c041800f002215f43008e5100d621448318255048e03d40ca8de323f200040228287002601c49424011801a0f4c005400d80060114007801107f20fbc00680530afa01641ab801901ea007400d806f1cce008200cc0030022005e87c8044801b000c00880170295000e0148019000601141438001001e0034300401980020114143802f001b08d4120901c8007000402282870006003432381450dc61ca43b880191a5a40fa00cc6e300022b5c022828715da2ba43318aee801b0034001801786960eb406c400d8296000e00180011a5a002e0228287015d000e07283d3069600040228003054e02fc56f838900022b5c0a8815507422b2c02e800115ae0114143815115fe05540218d13058217dc0188593037608e2001caa500060e24022828704021c8400780f50ad6000457f8af3067a15cc838865300ce095405b902f0015000e0228287154a0804390856b0002387400c8aff15e60cf42b98003206a002e0a88f670c4e00943048f271595000e0228e1d00320a1c55282010e521be400581bf0005002e2b59259094a3d9c09a84728007) (ReplayFast.packedGroup 4 0x407e4007800601540028003001a015400792270022002c003400f800600346bc91010da2044400c82e30c8607d40048e3b01f2003c00e400d8006003402a800508ea01fc2ed8007001600cc0118ce1013e00ec400805701961f5c0409078801b000c02a800503ea11d4004849b13ea001a005c07f048a16143168122800f03dc03f40038016001c0668002800f017c003801504fa00340058251045a252c84c8012802b001c076807f0016094400a894b0219005613e80570296014450a802c8007495c84c8002800f017c00a8006801700d406681f704a6006c00581a7001a00a400b83af000615ac0b7400b807a006c01a80cd1c3237a401b800a807b40d401ac1b1007a0374121801b075e00d201ec01b045a00d600d827d00ae052c007803d005b257c4be8e071305006e00d849f00be0056006802f00ba094424f849909460054063832303c200d407a812f24ee047200ac07f01fe11d40da8057005a005464892791b461f4c3e887db0f5a1fdc3b2803f128225bc4b38971068e06dc4b48fb5129d00fe02b847521ca37c44a691f48037010c0038495019a00fc005c1b5027e257c4c0897712f2491c05a40078086094c23a80450036033c00082f104a2067c6f48007036a023c005401b8086006c022c475027e48fa021c0430936)) (q (ReplayFast.packedGroup 3 0x7d4039800913e9001e00180850006001c02a803900060004018847500aa002c003807f0c5a26c4322897c8017000c71d800780060214003922700060154059800700fe18b44d8873312f9001e0018007066e190419a801f004a0152003c01f00060004018858d066a01540988b288003000c0038d470006015400381f9206a127c0008027242e0082000c003000e125424f805500fe176c6ae809f00ae04dc81a80011372260c4ae899f134e1b042888677132500060018007092a127c02a8d5d013e015c1788137206a37a4000807f0bb6205439a8d410fee1fe4005895b00822672005c07f12c625440db89768003) (ReplayFast.packedGroup 2 0x600146a38001005600160018055005e000c00380090246001402a80cb00fe03f44398847010203c44e08056800b000c02a8005000600040038009024611d402a80cb00fe03f44398407108e02040e280f10272015a004c00300aa0014001800701fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24126 : (runProg 6 (evenMask 217) (s24126,get4 s24126 0) p24126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h22 h40 h68 h76 h82 h84 h86 h88 h92 h104 h106 h116 h122 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R (R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92) u116 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u19 := (R u83 Z917 83)
  have good : Claims4 f s24126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5716 u126 126),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1972 u104 104),(R (R Z7590 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2885 u24 24) u40 40)⟩,⟨⟨Z244,Z4757,Z244,Z244⟩,⟨(R Z1285 u81 81),(R (R Z6423 u40 40) u104 104),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2250,Z7755,Z2250,Z2250⟩,(R u127 Z3166 127)⟩,⟨⟨Z459,(R Z5174 u106 106),Z459,Z459⟩,⟨Z1513,(R (R (R Z6867 u40 40) u68 68) u104 104),Z1513,Z1513⟩,(R (R Z2397 u106 106) u126 126),Z3395⟩,⟨⟨Z688,(R (R Z5380 u22 22) u86 86),Z688,Z688⟩,⟨Z1813,(R (R Z7156 u40 40) u104 104),Z1813,Z1813⟩,Z2655,Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1048 u22 22),Z5759,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2083,(R Z7637 u92 92),Z2083,Z2083⟩,(R u113 Z2958 113)⟩,⟨⟨(R Z294 u86 86),Z4814,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1320,(R (R (R Z6644 u40 40) u104 104) u116 116),Z1320,Z1320⟩,⟨(R u76 Z2287 76),(R (R Z7799 u40 40) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u76 Z499 76),(R (R Z5322 u22 22) u86 86),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6959 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2478 u40 40),Z3488⟩,⟨⟨Z713,(R (R Z5404 u22 22) u86 86),Z713,Z713⟩,⟨(R Z1844 u40 40),(R (R Z7245 u82 82) u116 116),(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u113 Z2733 113),Z3704⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4255 u22 22) u86 86),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R u83 Z1156 83) 88),Z5807,(R u88 (R u83 Z1156 83) 88),(R u88 (R u83 Z1156 83) 88)⟩,⟨Z2138,(R (R (R Z7671 u40 40) u92 92) u104 104),Z2138,Z2138⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1407,(R (R Z6759 u68 68) u82 82),Z1407,Z1407⟩,Z2343,(R u63 Z3269 63)⟩,⟨⟨(R u76 Z595 76),(R (R Z5341 u22 22) u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7017 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2522 49),Z3561⟩,⟨⟨(R u15 Z734 15),(R Z5463 u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1901,(R (R (R Z7276 u40 40) u82 82) u104 104),Z1901,Z1901⟩,(R Z2779 u22 22),Z3739⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4304 u22 22) u86 86),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5987 u68 68),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2217,(R (R Z7713 u40 40) u104 104),Z2217,Z2217⟩,(R Z3095 u58 58)⟩,⟨⟨(R u88 Z393 88),Z5151,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1481,(R Z6834 u68 68),Z1481,Z1481⟩,Z2360,Z3320⟩,⟨⟨Z643,(R (R Z5364 u22 22) u86 86),Z643,Z643⟩,⟨(R Z1762 u106 106),(R (R (R Z7111 u40 40) u92 92) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u49 Z2547 49),Z3617⟩,⟨⟨(R u15 Z761 15),Z5555,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1941,(R (R Z7470 u40 40) u104 104),Z1941,Z1941⟩,(R u127 Z2837 127),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z889 u22 22),(R Z5733 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1976 u104 104),(R (R Z7598 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2912⟩,⟨⟨Z258,(R (R Z4786 u22 22) u86 86),Z258,Z258⟩,⟨Z1289,(R (R Z6541 u40 40) u104 104),Z1289,Z1289⟩,⟨Z2259,Z7761,Z2259,Z2259⟩,Z3192⟩,⟨⟨Z478,Z5183,Z478,Z478⟩,⟨Z1527,(R Z6884 u82 82),Z1527,Z1527⟩,(R u63 (R u15 Z2411 15) 63),Z3417⟩,⟨⟨Z694,(R (R Z5384 u22 22) u86 86),Z694,Z694⟩,⟨Z1818,Z7168,Z1818,Z1818⟩,(R Z2670 u20 20),Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1069,(R Z5770 u106 106),Z1069,Z1069⟩,⟨Z2104,(R Z7641 u92 92),Z2104,Z2104⟩,(R (R u122 Z3013 122) u126 126)⟩,⟨⟨(R Z298 u86 86),Z4855,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z6721 u68 68),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2300,(R (R Z7819 u40 40) u104 104),Z2300,Z2300⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z525 15),(R (R (R Z5326 u22 22) u86 86) u126 126),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6974 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2501 u104 104),Z3495⟩,⟨⟨Z717,(R (R Z5408 u22 22) u86 86),Z717,Z717⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z7251 u82 82),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,(R u113 Z2744 113),Z3710⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4268 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u83 Z1162 83) 88),Z5828,(R u88 (R u83 Z1162 83) 88),(R u88 (R u83 Z1162 83) 88)⟩,⟨Z2145,Z7688,Z2145,Z2145⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z5085 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z6783 u68 68),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,Z2348,(R u63 Z3273 63)⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z5349 u22 22) u86 86),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7025,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2527 113),Z3582⟩,⟨⟨(R u79 Z743 79),Z5521,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1913,(R Z7281 u82 82),Z1913,Z1913⟩,(R (R Z2801 u86 86) u126 126),Z3746⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4312 u22 22) u86 86) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1248,(R (R Z6019 u68 68) u116 116),Z1248,Z1248⟩,⟨Z2224,(R Z7724 u116 116),Z2224,Z2224⟩,(R u122 Z3109 122)⟩,⟨⟨(R u1 Z414 1),(R Z5156 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,(R Z6839 u68 68),Z1495,Z1495⟩,Z2364,Z3326⟩,⟨⟨(R u79 Z648 79),(R (R Z5368 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1786,Z7129,Z1786,Z1786⟩,(R u113 Z2573 113),Z3632⟩,⟨⟨(R u15 Z768 15),(R Z5583 u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1946 u40 40),(R Z7569 u92 92),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u127 Z2847 127),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 (R u83 Z951 83) 84),Z5741,(R u84 (R u83 Z951 83) 84),(R u84 (R u83 Z951 83) 84)⟩,⟨(R Z2002 u40 40),(R (R Z7613 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u122 (R u113 Z2940 113) 122)⟩,⟨⟨(R Z272 u22 22),(R (R Z4791 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1294,(R (R Z6575 u40 40) u104 104),Z1294,Z1294⟩,⟨Z2273,(R (R Z7777 u40 40) u104 104),Z2273,Z2273⟩,(R Z3200 u58 58)⟩,⟨⟨(R Z483 u12 12),(R (R Z5314 u22 22) u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z6894 u40 40) u104 104),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,(R u127 (R u79 Z2437 79) 127),Z3452⟩,⟨⟨Z703,(R (R Z5394 u22 22) u86 86),Z703,Z703⟩,⟨Z1826,(R (R (R Z7220 u40 40) u82 82) u104 104),Z1826,Z1826⟩,Z2700,Z3683⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5777,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2122,(R Z7650 u92 92),Z2122,Z2122⟩,(R (R u122 (R Z3017 u106 106) 122) u126 126)⟩,⟨⟨(R u15 Z305 15),(R (R Z5073 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1364,(R Z6738 u68 68),Z1364,Z1364⟩,⟨Z2319,(R (R (R Z7824 u40 40) u104 104) u116 116),Z2319,Z2319⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5330 u22 22) u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1630 u24 24),(R (R Z6985 u40 40) u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z2505 u104 104),Z3524⟩,⟨⟨Z721,(R (R Z5413 u22 22) u86 86),Z721,Z721⟩,⟨Z1871,(R Z7255 u82 82),Z1871,Z1871⟩,Z2755,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4284 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1171,(R (R Z5846 u106 106) u126 126),Z1171,Z1171⟩,⟨Z2154,(R Z7694 u116 116),Z2154,Z2154⟩,Z3068⟩,⟨⟨Z353,(R Z5108 u106 106),Z353,Z353⟩,⟨Z1456,(R (R (R Z6811 u40 40) u68 68) u104 104),Z1456,Z1456⟩,Z2352,(R u127 Z3297 127)⟩,⟨⟨Z618,(R (R Z5353 u22 22) u86 86),Z618,Z618⟩,⟨Z1735,(R Z7048 u82 82),Z1735,Z1735⟩,(R u113 Z2532 113),Z3593⟩,⟨⟨(R u79 Z748 79),Z5536,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,Z7412,Z1923,Z1923⟩,(R (R Z2805 u86 86) u126 126),Z3759⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4584,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1262,(R Z6191 u82 82),Z1262,Z1262⟩,⟨Z2240,Z7736,Z2240,Z2240⟩,(R u63 Z3126 63)⟩,⟨⟨(R u65 Z437 65),Z5161,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,(R Z6846 u68 68),Z1500,Z1500⟩,Z2368,Z3357⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5372 u22 22) u86 86) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1796,(R Z7134 u116 116),Z1796,Z1796⟩,(R u49 Z2596 49),Z3639⟩,⟨⟨(R u79 Z788 79),Z5666,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1958,(R (R Z7575 u92 92) u116 116),Z1958,Z1958⟩,Z2855,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5754 u106 106),Z1023,Z1023⟩,⟨(R Z2025 u104 104),(R Z7633 u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u113 Z2952 113)⟩,⟨⟨Z284,(R (R Z4795 u22 22) u86 86),Z284,Z284⟩,⟨Z1302,(R (R Z6635 u40 40) u104 104),Z1302,Z1302⟩,⟨(R u76 Z2277 76),(R Z7788 u116 116),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u76 Z488 76),(R (R Z5318 u22 22) u86 86),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z6909 u82 82),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,Z2454,Z3460⟩,⟨⟨Z707,(R (R (R Z5399 u22 22) u86 86) u106 106),Z707,Z707⟩,⟨Z1833,(R (R Z7234 u82 82) u92 92),Z1833,Z1833⟩,(R u49 Z2719 49),Z3697⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4125 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1151 u19 19) u24 24),(R Z5797 u106 106),(R (R Z1151 u19 19) u24 24),(R (R Z1151 u19 19) u24 24)⟩,⟨(R Z2133 u106 106),(R Z7665 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u15 Z317 15),(R (R Z5077 u22 22) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1390 u92 92),(R (R Z6755 u68 68) u82 82),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2330,(R (R (R Z7830 u40 40) u104 104) u116 116),Z2330,Z2330⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5336 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1655 u92 92),(R (R Z7002 u40 40) u104 104),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u49 Z2514 49),Z3542⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5417 u22 22) u86 86) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,(R (R (R Z7272 u40 40) u82 82) u104 104),Z1896,Z1896⟩,(R Z2775 u22 22),Z3730⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4296 u22 22) u86 86),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5860,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2203,(R Z7702 u116 116),Z2203,Z2203⟩,Z3091⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5144,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1471,(R (R Z6827 u68 68) u92 92),Z1471,Z1471⟩,Z2356,(R Z3316 u126 126)⟩,⟨⟨(R u15 Z622 15),(R (R Z5360 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1751,(R (R Z7075 u40 40) u104 104),Z1751,Z1751⟩,(R u113 (R Z2540 u81 81) 113),Z3613⟩,⟨⟨(R u79 Z752 79),Z5542,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1931,(R (R Z7454 u40 40) u104 104),Z1931,Z1931⟩,(R u63 Z2814 63),Z3763⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1274,Z1274⟩,⟨Z2244,(R (R Z7749 u40 40) u104 104),Z2244,Z2244⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z447 65),Z5167,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1506,(R (R (R Z6863 u40 40) u68 68) u104 104),Z1506,Z1506⟩,Z2378,Z3378⟩,⟨⟨Z676,(R (R Z5376 u22 22) u86 86),Z676,Z676⟩,⟨Z1800,Z7150,Z1800,Z1800⟩,(R u113 Z2634 113),Z3645⟩,⟨⟨(R u79 Z794 79),Z5711,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1968,Z7583,Z1968,Z1968⟩,(R Z2880 u40 40),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z5728,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1973 u104 104),Z7592,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u88 Z2889 88)⟩,⟨⟨Z247,Z4764,Z247,Z247⟩,⟨(R Z1286 u81 81),(R (R (R Z6467 u40 40) u92 92) u104 104),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2253,(R Z7756 u116 116),Z2253,Z2253⟩,(R Z3175 u126 126)⟩,⟨⟨Z465,(R (R Z5177 u106 106) u126 126),Z465,Z465⟩,⟨Z1516,(R (R Z6875 u68 68) u116 116),Z1516,Z1516⟩,(R Z2398 u126 126),Z3397⟩,⟨⟨Z689,(R (R (R Z5381 u22 22) u86 86) u126 126),Z689,Z689⟩,⟨Z1814,Z7159,Z1814,Z1814⟩,Z2661,Z3663⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3878,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1063,Z5764,Z1063,Z1063⟩,⟨Z2084,(R Z7638 u92 92),Z2084,Z2084⟩,(R u122 Z2995 122)⟩,⟨⟨Z295,Z4815,Z295,Z295⟩,⟨(R u122 Z1321 122),(R (R Z6647 u40 40) u104 104),(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨(R u76 Z2288 76),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u63 Z3247 63)⟩,⟨⟨Z502,(R (R Z5323 u22 22) u86 86),Z502,Z502⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6964 u40 40) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2479 u40 40),Z3489⟩,⟨⟨Z714,(R (R Z5405 u22 22) u86 86),Z714,Z714⟩,⟨Z1846,(R Z7246 u82 82),Z1846,Z1846⟩,(R u113 Z2738 113),Z3706⟩⟩,⟨⟨⟨Z88,(R (R Z4256 u22 22) u86 86),Z88,Z88⟩,⟨(R u88 Z1158 88),(R Z5810 u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2140,(R (R Z7675 u92 92) u116 116),Z2140,Z2140⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z335 79),(R (R Z5082 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z6760 u68 68) u82 82),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,Z2344,(R u63 Z3270 63)⟩,⟨⟨(R u76 Z604 76),(R (R Z5342 u22 22) u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7018 u40 40) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2524 49),Z3563⟩,⟨⟨(R u15 Z735 15),Z5469,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1905,(R Z7278 u82 82),Z1905,Z1905⟩,Z2782,Z3741⟩⟩,⟨⟨⟨Z194,(R (R Z4308 u22 22) u86 86),Z194,Z194⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2218,(R (R Z7714 u40 40) u104 104),Z2218,Z2218⟩,Z3096⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z5152,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1482,(R Z6835 u68 68),Z1482,Z1482⟩,Z2361,Z3321⟩,⟨⟨(R u79 Z645 79),(R (R Z5365 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1763 u106 106),(R (R Z7115 u92 92) u116 116),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u49 Z2548 49),Z3618⟩,⟨⟨(R u15 Z762 15),(R Z5558 u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1942,(R (R (R Z7471 u40 40) u104 104) u116 116),Z1942,Z1942⟩,(R u127 Z2840 127),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 (R u83 Z948 83) 84),(R Z5736 u106 106),(R u84 (R u83 Z948 83) 84),(R u84 (R u83 Z948 83) 84)⟩,⟨Z1977,(R Z7602 u116 116),Z1977,Z1977⟩,(R u49 Z2930 49)⟩,⟨⟨Z262,(R (R Z4787 u22 22) u86 86),Z262,Z262⟩,⟨Z1290,(R (R Z6543 u40 40) u104 104),Z1290,Z1290⟩,⟨Z2263,(R Z7766 u116 116),Z2263,Z2263⟩,Z3197⟩,⟨⟨(R Z480 u12 12),(R Z5186 u126 126),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1529,Z6890,Z1529,Z1529⟩,(R u63 (R u15 Z2417 15) 63),Z3418⟩,⟨⟨Z695,(R (R Z5386 u22 22) u86 86),Z695,Z695⟩,⟨Z1820,(R Z7170 u116 116),Z1820,Z1820⟩,(R Z2671 u20 20),Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5772 u106 106),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2105,(R Z7644 u92 92),Z2105,Z2105⟩,(R (R u122 (R Z3014 u106 106) 122) u126 126)⟩,⟨⟨(R Z299 u86 86),Z4859,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1341,(R (R (R Z6724 u40 40) u68 68) u104 104),Z1341,Z1341⟩,⟨Z2313,(R (R (R Z7820 u40 40) u104 104) u116 116),Z2313,Z2313⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z530 15),(R (R Z5327 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1606,(R (R (R Z6975 u40 40) u92 92) u104 104),Z1606,Z1606⟩,(R Z2502 u104 104),Z3496⟩,⟨⟨Z718,(R (R Z5409 u22 22) u86 86),Z718,Z718⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z7252 u82 82),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,(R u113 Z2745 113),Z3718⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R Z4272 u22 22) u86 86),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u88 Z1165 88),(R Z5839 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2147,(R (R Z7690 u40 40) u104 104),Z2147,Z2147⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5086 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R (R Z6786 u40 40) u68 68) u104 104),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,Z2349,(R u63 Z3274 63)⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R Z5350 u22 22) u86 86),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1712,(R Z7043 u82 82),Z1712,Z1712⟩,(R u113 Z2528 113),Z3585⟩,⟨⟨(R u79 Z744 79),Z5532,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1918,(R (R Z7284 u82 82) u116 116),Z1918,Z1918⟩,(R Z2802 u86 86),Z3749⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4564 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1256,(R (R Z6073 u40 40) u104 104),Z1256,Z1256⟩,⟨Z2229,(R Z7727 u116 116),Z2229,Z2229⟩,(R (R Z3122 u92 92) u116 116)⟩,⟨⟨(R u1 Z415 1),(R Z5158 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1496,(R (R (R Z6841 u40 40) u68 68) u104 104),Z1496,Z1496⟩,Z2365,Z3351⟩,⟨⟨(R u79 Z656 79),(R (R Z5369 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1787,(R (R Z7130 u40 40) u104 104),Z1787,Z1787⟩,(R u122 (R u113 Z2575 113) 122),Z3633⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5598,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1955,(R (R (R Z7571 u40 40) u92 92) u104 104),Z1955,Z1955⟩,(R u127 Z2849 127),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 (R u83 Z952 83) 84),(R Z5742 u126 126),(R u84 (R u83 Z952 83) 84),(R u84 (R u83 Z952 83) 84)⟩,⟨Z2015,(R (R Z7614 u40 40) u104 104),Z2015,Z2015⟩,(R u122 (R u113 Z2943 113) 122)⟩,⟨⟨Z275,(R (R (R Z4792 u22 22) u86 86) u106 106),Z275,Z275⟩,⟨Z1296,(R (R Z6576 u40 40) u104 104),Z1296,Z1296⟩,⟨Z2274,(R (R Z7778 u40 40) u104 104),Z2274,Z2274⟩,Z3201⟩,⟨⟨Z484,(R (R Z5315 u22 22) u86 86),Z484,Z484⟩,⟨(R Z1549 u126 126),Z6899,(R Z1549 u126 126),(R Z1549 u126 126)⟩,(R u127 (R u79 Z2443 79) 127),Z3455⟩,⟨⟨Z704,(R (R (R Z5396 u22 22) u86 86) u126 126),Z704,Z704⟩,⟨Z1827,(R Z7223 u82 82),Z1827,Z1827⟩,(R u49 Z2705 49),Z3684⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u81 81),Z5779,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2125,(R (R (R Z7653 u40 40) u92 92) u104 104),Z2125,Z2125⟩,Z3018⟩,⟨⟨(R u15 Z308 15),(R (R Z5074 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1366 u19 19),(R (R (R Z6741 u40 40) u68 68) u104 104),(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨Z2326,(R (R Z7825 u40 40) u104 104),Z2326,Z2326⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5331 u22 22) u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1631 u24 24),(R (R Z6994 u40 40) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u49 Z2509 49),Z3536⟩,⟨⟨Z722,(R (R (R Z5414 u22 22) u86 86) u126 126),Z722,Z722⟩,⟨Z1892,(R (R (R Z7258 u40 40) u82 82) u104 104),Z1892,Z1892⟩,Z2764,Z3725⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R (R (R Z4285 u22 22) u86 86) u106 106),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1174 83),(R (R Z5849 u106 106) u126 126),(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨(R Z2159 u58 58),Z7695,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3071⟩,⟨⟨Z354,Z5138,Z354,Z354⟩,⟨Z1464,(R (R Z6815 u68 68) u116 116),Z1464,Z1464⟩,Z2353,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1736,(R Z7049 u82 82),Z1736,Z1736⟩,(R u113 Z2534 113),Z3595⟩,⟨⟨(R u79 Z749 79),Z5537,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1924,(R (R Z7437 u40 40) u104 104),Z1924,Z1924⟩,Z2806,Z3760⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4652 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1264,(R (R (R Z6205 u40 40) u82 82) u104 104),Z1264,Z1264⟩,⟨Z2241,Z7739,Z2241,Z2241⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z440 65),(R Z5164 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1501,(R (R (R Z6849 u40 40) u68 68) u104 104),Z1501,Z1501⟩,Z2370,Z3359⟩,⟨⟨(R u79 Z660 79),(R (R Z5373 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1797,Z7135,Z1797,Z1797⟩,(R u49 Z2597 49),Z3641⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5708,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1959,(R Z7576 u92 92),Z1959,Z1959⟩,Z2859,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,Z5755,Z1037,Z1037⟩,⟨(R Z2027 u104 104),(R Z7634 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u113 Z2953 113)⟩,⟨⟨Z286,(R (R Z4796 u22 22) u86 86),Z286,Z286⟩,⟨Z1305,(R (R Z6639 u40 40) u104 104),Z1305,Z1305⟩,⟨(R u76 Z2278 76),(R Z7794 u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u63 Z3235 63)⟩,⟨⟨Z491,(R (R Z5319 u22 22) u86 86),Z491,Z491⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2475 u40 40),Z3464⟩,⟨⟨Z708,(R (R (R Z5400 u22 22) u86 86) u106 106),Z708,Z708⟩,⟨Z1834,(R (R (R Z7235 u82 82) u92 92) u116 116),Z1834,Z1834⟩,(R u113 Z2727 113),Z3699⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4127 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1153 u24 24),(R Z5798 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2134 u106 106),(R (R (R Z7668 u40 40) u92 92) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3030 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z5078 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1395,(R (R Z6756 u68 68) u82 82),Z1395,Z1395⟩,⟨Z2338,(R Z7837 u116 116),Z2338,Z2338⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5337 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7007,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2515 49),Z3543⟩,⟨⟨(R u15 Z730 15),Z5420,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1897,(R (R (R Z7273 u40 40) u82 82) u104 104),Z1897,Z1897⟩,(R Z2776 u22 22),Z3733⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4300 u22 22) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1217 88),(R Z5865 u126 126),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2210,Z7703,Z2210,Z2210⟩,(R Z3092 u58 58)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5147 u126 126),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1478,(R Z6829 u68 68),Z1478,Z1478⟩,Z2357,Z3317⟩,⟨⟨(R u15 Z630 15),(R (R Z5361 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1759 u106 106),Z7098,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u49 Z2542 49),Z3614⟩,⟨⟨(R u79 Z754 79),Z5545,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1932,(R (R Z7461 u40 40) u104 104),Z1932,Z1932⟩,(R u63 Z2815 63),Z3764⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4688,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1277,Z6311,Z1277,Z1277⟩,⟨Z2245,(R (R Z7750 u40 40) u104 104),Z2245,Z2245⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z449 65),Z5168,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1507,(R (R (R Z6864 u40 40) u68 68) u104 104),Z1507,Z1507⟩,Z2383,Z3380⟩,⟨⟨Z677,(R (R Z5377 u22 22) u86 86),Z677,Z677⟩,⟨Z1808,(R (R Z7153 u40 40) u104 104),Z1808,Z1808⟩,(R u113 (R u83 Z2635 83) 113),Z3647⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5712,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1969,Z7584,Z1969,Z1969⟩,(R (R Z2882 u24 24) u40 40),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5731 u126 126),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1974 u104 104),(R Z7594 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u88 Z2900 88)⟩,⟨⟨Z249,(R (R Z4784 u22 22) u86 86),Z249,Z249⟩,⟨(R Z1287 u81 81),(R (R Z6507 u40 40) u104 104),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2254,Z7757,Z2254,Z2254⟩,Z3185⟩,⟨⟨Z466,Z5178,Z466,Z466⟩,⟨Z1519,(R Z6876 u68 68),Z1519,Z1519⟩,(R (R Z2399 u106 106) u126 126),Z3399⟩,⟨⟨Z690,(R (R Z5382 u22 22) u86 86),Z690,Z690⟩,⟨Z1815,(R Z7160 u116 116),Z1815,Z1815⟩,Z2664,Z3665⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z1064,(R Z5768 u106 106),Z1064,Z1064⟩,⟨Z2087,(R Z7639 u92 92),Z2087,Z2087⟩,(R u122 Z3006 122)⟩,⟨⟨(R Z296 u86 86),(R Z4825 u126 126),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u122 Z1324 122),(R Z6713 u68 68),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R Z2289 u106 106),(R (R Z7801 u40 40) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z510 u106 106),(R (R Z5324 u22 22) u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6971 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2492,Z3491⟩,⟨⟨Z715,(R (R Z5406 u22 22) u86 86),Z715,Z715⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z7249 u82 82),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u113 Z2739 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4260 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1159 88),(R Z5813 u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2141,(R Z7676 u92 92),Z2141,Z2141⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5083 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1416 u20 20),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z1416 u20 20),(R Z1416 u20 20)⟩,Z2345,(R u63 Z3271 63)⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R (R Z5345 u22 22) u86 86) u106 106),(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2525 113),Z3572⟩,⟨⟨(R u15 Z741 15),(R Z5489 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1906,(R Z7279 u82 82),Z1906,Z1906⟩,Z2791,Z3742⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z4309 u22 22) u86 86) u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1235,(R (R (R Z6003 u40 40) u68 68) u104 104),Z1235,Z1235⟩,⟨Z2219,(R (R (R Z7715 u40 40) u104 104) u116 116),Z2219,Z2219⟩,(R Z3097 u58 58)⟩,⟨⟨Z406,Z5153,Z406,Z406⟩,⟨Z1491,(R (R Z6836 u68 68) u116 116),Z1491,Z1491⟩,Z2362,Z3324⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R Z7116 u92 92),Z1765,Z1765⟩,(R u49 Z2551 49),Z3619⟩,⟨⟨(R u15 Z766 15),(R Z5568 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1943,(R (R Z7472 u40 40) u104 104),Z1943,Z1943⟩,(R u127 Z2841 127),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 (R u83 Z949 83) 84),(R (R Z5737 u106 106) u126 126),(R u84 (R u83 Z949 83) 84),(R u84 (R u83 Z949 83) 84)⟩,⟨Z1989,(R (R Z7605 u40 40) u104 104),Z1989,Z1989⟩,(R u49 Z2932 49)⟩,⟨⟨(R Z268 u22 22),(R (R Z4788 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1291,Z6547,Z1291,Z1291⟩,⟨(R Z2264 u12 12),(R (R Z7769 u40 40) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R Z3198 u58 58)⟩,⟨⟨(R Z481 u12 12),(R Z5189 u126 126),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1532,Z6891,Z1532,Z1532⟩,(R u63 (R u15 Z2420 15) 63),Z3420⟩,⟨⟨Z697,(R (R Z5387 u22 22) u86 86),Z697,Z697⟩,⟨Z1821,(R (R (R Z7195 u40 40) u82 82) u104 104),Z1821,Z1821⟩,(R Z2672 u20 20),Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5773 u106 106) u126 126),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2108,(R (R (R Z7645 u40 40) u92 92) u104 104),Z2108,Z2108⟩,(R u122 (R Z3015 u106 106) 122)⟩,⟨⟨Z300,Z4862,Z300,Z300⟩,⟨Z1345,(R (R Z6731 u68 68) u82 82),Z1345,Z1345⟩,⟨Z2316,(R (R Z7821 u40 40) u104 104),Z2316,Z2316⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5328 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1628 u24 24),(R (R Z6979 u92 92) u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2503,Z3517⟩,⟨⟨Z719,(R (R (R Z5411 u22 22) u86 86) u126 126),Z719,Z719⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z7253 u82 82),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,Z2750,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4275 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u83 Z1167 83),(R Z5843 u106 106),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨Z2149,Z7691,Z2149,Z2149⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5087 u22 22) u86 86) u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,(R Z6808 u68 68),Z1447,Z1447⟩,Z2350,(R u127 Z3295 127)⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R (R Z5351 u22 22) u86 86) u126 126),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1723,(R (R (R Z7046 u40 40) u82 82) u104 104),Z1723,Z1723⟩,(R u113 Z2530 113),Z3589⟩,⟨⟨(R u79 Z745 79),Z5534,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1920,(R Z7285 u82 82),Z1920,Z1920⟩,(R (R Z2803 u86 86) u126 126),Z3756⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4568,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1259,(R (R Z6075 u40 40) u104 104),Z1259,Z1259⟩,⟨Z2237,(R Z7730 u116 116),Z2237,Z2237⟩,Z3124⟩,⟨⟨(R u1 Z426 1),Z5159,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1497,(R Z6843 u68 68),Z1497,Z1497⟩,Z2366,Z3352⟩,⟨⟨(R u79 Z657 79),(R (R Z5370 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1788,Z7131,Z1788,Z1788⟩,Z2594,Z3635⟩,⟨⟨(R u79 Z786 79),Z5604,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1956,(R Z7572 u92 92),Z1956,Z1956⟩,(R u127 Z2850 127),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R u83 Z953 83) 84),(R Z5746 u126 126),(R u84 (R u83 Z953 83) 84),(R u84 (R u83 Z953 83) 84)⟩,⟨Z2019,(R (R (R Z7615 u40 40) u104 104) u116 116),Z2019,Z2019⟩,(R u122 (R u113 Z2946 113) 122)⟩,⟨⟨Z277,(R (R Z4793 u22 22) u86 86),Z277,Z277⟩,⟨Z1299,(R (R Z6603 u40 40) u104 104),Z1299,Z1299⟩,⟨(R u76 Z2275 76),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R Z3203 u58 58)⟩,⟨⟨(R Z485 u12 12),(R (R Z5316 u22 22) u86 86),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z6906 u82 82),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,(R u127 (R u79 Z2446 79) 127),Z3456⟩,⟨⟨Z705,(R (R (R Z5397 u22 22) u86 86) u106 106),Z705,Z705⟩,⟨Z1828,(R (R Z7227 u82 82) u92 92),Z1828,Z1828⟩,(R u49 Z2706 49),Z3686⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3987 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,Z5784,Z1129,Z1129⟩,⟨(R Z2130 u106 106),(R Z7658 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3019 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z5075 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u83 Z1381 83),(R Z6746 u68 68),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2327,(R (R (R Z7827 u40 40) u104 104) u116 116),Z2327,Z2327⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z5333 u22 22) u86 86) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u88 Z1646 88),(R Z6998 u116 116),(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u49 Z2510 49),Z3538⟩,⟨⟨Z723,(R (R Z5415 u22 22) u86 86),Z723,Z723⟩,⟨Z1893,(R (R (R Z7265 u40 40) u82 82) u104 104),Z1893,Z1893⟩,Z2767,Z3726⟩⟩,⟨⟨⟨Z148,(R (R (R Z4288 u22 22) u86 86) u106 106),Z148,Z148⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5853,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2162 u58 58),(R (R Z7698 u40 40) u104 104),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3080⟩,⟨⟨Z364,(R Z5141 u106 106),Z364,Z364⟩,⟨Z1467,(R (R Z6818 u68 68) u92 92),Z1467,Z1467⟩,Z2354,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z620 15),(R (R Z5357 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1737,(R (R Z7050 u82 82) u116 116),Z1737,Z1737⟩,(R u113 Z2535 113),Z3596⟩,⟨⟨(R u79 Z750 79),Z5538,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1929,(R (R Z7446 u40 40) u104 104),Z1929,Z1929⟩,(R u63 Z2808 63),Z3761⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4660 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1265,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1265,Z1265⟩,⟨Z2242,(R (R Z7741 u40 40) u104 104),Z2242,Z2242⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z441 65),(R Z5165 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,(R Z6851 u68 68),Z1503,Z1503⟩,Z2372,Z3372⟩,⟨⟨Z669,(R (R Z5374 u22 22) u86 86),Z669,Z669⟩,⟨Z1798,(R (R Z7138 u40 40) u104 104),Z1798,Z1798⟩,(R u113 Z2632 113),Z3642⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5709,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1960,Z7579,Z1960,Z1960⟩,Z2860,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1045 u22 22),Z5756,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2028 u104 104),(R Z7635 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u113 Z2955 113)⟩,⟨⟨Z288,(R (R Z4797 u22 22) u86 86),Z288,Z288⟩,⟨(R Z1310 u58 58),(R (R (R Z6642 u40 40) u104 104) u116 116),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2285,(R (R Z7797 u40 40) u104 104),Z2285,Z2285⟩,(R u63 Z3238 63)⟩,⟨⟨(R u76 Z496 76),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6915 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2476 u40 40),Z3465⟩,⟨⟨Z711,(R (R (R Z5401 u22 22) u86 86) u106 106),Z711,Z711⟩,⟨Z1838,(R (R (R Z7241 u40 40) u82 82) u104 104),Z1838,Z1838⟩,(R u113 Z2731 113),Z3701⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4128 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1154 u19 19) u24 24),(R (R Z5801 u106 106) u126 126),(R (R Z1154 u19 19) u24 24),(R (R Z1154 u19 19) u24 24)⟩,⟨Z2135,(R (R (R Z7669 u40 40) u92 92) u104 104),Z2135,Z2135⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z5079 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1398,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z1398,Z1398⟩,⟨Z2340,(R Z7840 u116 116),Z2340,Z2340⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z5338 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7009 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2518 49),Z3553⟩,⟨⟨(R u15 Z731 15),Z5454,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1899,(R (R (R Z7274 u40 40) u82 82) u104 104),Z1899,Z1899⟩,(R Z2777 u22 22),Z3735⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4301 u22 22) u86 86),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5870 u126 126),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2212,(R (R Z7705 u40 40) u104 104),Z2212,Z2212⟩,(R Z3093 u58 58)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5149,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1479,(R Z6830 u68 68),Z1479,Z1479⟩,Z2358,Z3318⟩,⟨⟨(R u15 Z631 15),(R (R (R Z5362 u22 22) u86 86) u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1760 u106 106),(R (R Z7100 u40 40) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u49 Z2544 49),Z3615⟩,⟨⟨(R u79 Z757 79),(R Z5550 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1933,Z7464,Z1933,Z1933⟩,(R u63 Z2826 63),Z3765⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4716,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1282 u81 81),(R (R Z6323 u40 40) u104 104),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2247,(R (R (R Z7751 u40 40) u104 104) u116 116),Z2247,Z2247⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z450 65),(R Z5172 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,(R (R (R Z6865 u40 40) u68 68) u104 104),Z1510,Z1510⟩,Z2389,Z3392⟩,⟨⟨Z679,(R (R Z5378 u22 22) u86 86),Z679,Z679⟩,⟨Z1809,(R (R Z7154 u40 40) u104 104),Z1809,Z1809⟩,(R u113 (R u83 Z2636 83) 113),Z3651⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5713,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1970,Z7586,Z1970,Z1970⟩,(R (R Z2883 u24 24) u40 40),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z888 u20 20),(R Z5732 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1975,Z7595,Z1975,Z1975⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨Z251,(R (R Z4785 u22 22) u86 86),Z251,Z251⟩,⟨Z1288,Z6539,Z1288,Z1288⟩,⟨Z2256,(R Z7760 u116 116),Z2256,Z2256⟩,Z3186⟩,⟨⟨Z477,Z5179,Z477,Z477⟩,⟨(R Z1522 u22 22),(R (R Z6881 u68 68) u116 116),(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R (R Z2400 u106 106) u126 126),Z3413⟩,⟨⟨Z691,(R (R (R Z5383 u22 22) u86 86) u106 106),Z691,Z691⟩,⟨Z1817,Z7163,Z1817,Z1817⟩,(R Z2669 u20 20),Z3668⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,(R Z5769 u106 106),Z1065,Z1065⟩,⟨Z2099,(R (R Z7640 u92 92) u116 116),Z2099,Z2099⟩,(R (R u122 (R Z3012 u106 106) 122) u126 126)⟩,⟨⟨(R Z297 u86 86),Z4832,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u122 Z1333 122),(R (R Z6714 u68 68) u82 82),(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨Z2295,(R (R Z7818 u40 40) u104 104),Z2295,Z2295⟩,(R u127 Z3249 127)⟩,⟨⟨Z512,(R (R Z5325 u22 22) u86 86),Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6972 u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2493,Z3493⟩,⟨⟨Z716,(R (R (R Z5407 u22 22) u86 86) u126 126),Z716,Z716⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R (R Z7250 u40 40) u82 82) u104 104),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,(R u113 Z2743 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4264 u22 22) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u83 Z1161 83) 88),(R Z5818 u106 106),(R u88 (R u83 Z1161 83) 88),(R u88 (R u83 Z1161 83) 88)⟩,⟨Z2143,(R (R Z7685 u92 92) u116 116),Z2143,Z2143⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5084 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z6762 u68 68) u82 82),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,Z2347,(R u63 Z3272 63)⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R (R Z5348 u22 22) u86 86),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7020 u40 40) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2526 113),Z3575⟩,⟨⟨(R u79 Z742 79),Z5510,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,(R (R Z7280 u82 82) u116 116),Z1912,Z1912⟩,(R Z2800 u126 126),Z3745⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4311 u22 22) u86 86) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1236,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1236,Z1236⟩,⟨Z2223,(R (R Z7716 u40 40) u104 104),Z2223,Z2223⟩,(R u122 Z3100 122)⟩,⟨⟨(R u1 Z408 1),Z5155,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1494,(R Z6837 u68 68),Z1494,Z1494⟩,Z2363,Z3325⟩,⟨⟨(R u79 Z647 79),(R (R Z5367 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R (R Z7121 u40 40) u104 104),Z1770,Z1770⟩,(R u122 (R u113 Z2572 113) 122),Z3620⟩,⟨⟨(R u15 Z767 15),(R (R Z5571 u106 106) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1944,(R Z7568 u92 92),Z1944,Z1944⟩,(R u127 Z2846 127),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3862,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 (R u83 Z950 83) 84),Z5739,(R u84 (R u83 Z950 83) 84),(R u84 (R u83 Z950 83) 84)⟩,⟨(R Z2001 u40 40),(R (R Z7612 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z2935 u58 58)⟩,⟨⟨(R Z270 u22 22),(R (R Z4789 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1293,(R (R Z6574 u40 40) u104 104),Z1293,Z1293⟩,⟨(R Z2267 u12 12),(R (R Z7776 u40 40) u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R Z3199 u58 58)⟩,⟨⟨(R Z482 u12 12),(R (R Z5313 u22 22) u86 86),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1538,Z6893,Z1538,Z1538⟩,(R u63 (R u15 Z2421 15) 63),Z3445⟩,⟨⟨Z702,(R (R (R Z5389 u22 22) u86 86) u126 126),Z702,Z702⟩,⟨Z1822,(R Z7200 u82 82),Z1822,Z1822⟩,(R Z2673 u20 20),Z3682⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5775,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2109,(R (R Z7649 u92 92) u116 116),Z2109,Z2109⟩,(R (R u122 (R Z3016 u106 106) 122) u126 126)⟩,⟨⟨(R u15 Z302 15),Z4866,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1363 u19 19),(R Z6735 u68 68),(R Z1363 u19 19),(R Z1363 u19 19)⟩,⟨Z2318,(R (R Z7823 u40 40) u104 104),Z2318,Z2318⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5329 u22 22) u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1629,(R Z6980 u92 92),Z1629,Z1629⟩,(R Z2504 u104 104),Z3521⟩,⟨⟨Z720,(R (R Z5412 u22 22) u86 86),Z720,Z720⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z7254 u82 82) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,Z2753,Z3721⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R (R Z4276 u22 22) u86 86),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u83 Z1168 83),(R Z5844 u106 106),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨Z2151,Z7692,Z2151,Z2151⟩,(R u127 Z3063 127)⟩,⟨⟨Z349,Z5105,Z349,Z349⟩,⟨Z1452,(R Z6809 u68 68),Z1452,Z1452⟩,Z2351,(R u127 Z3296 127)⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R Z5352 u22 22) u86 86),(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1734,(R Z7047 u82 82),Z1734,Z1734⟩,(R u113 Z2531 113),Z3591⟩,⟨⟨(R u79 Z747 79),(R Z5535 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1922,(R (R Z7290 u82 82) u116 116),Z1922,Z1922⟩,(R (R Z2804 u86 86) u126 126),Z3758⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4576,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1260,(R (R Z6143 u40 40) u104 104),Z1260,Z1260⟩,⟨Z2238,(R (R Z7734 u40 40) u104 104),Z2238,Z2238⟩,(R u63 Z3125 63)⟩,⟨⟨(R u65 Z434 65),Z5160,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,(R (R Z6845 u68 68) u116 116),Z1499,Z1499⟩,Z2367,Z3353⟩,⟨⟨(R u79 Z658 79),(R (R Z5371 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1789,Z7133,Z1789,Z1789⟩,(R u49 Z2595 49),Z3637⟩,⟨⟨(R u79 Z787 79),(R Z5607 u126 126),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1957,(R Z7574 u92 92),Z1957,Z1957⟩,(R u127 Z2852 127),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u83 (R Z969 u81 81) 83),(R Z5751 u126 126),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R Z2024 u104 104),(R (R Z7616 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u122 (R u113 Z2947 113) 122)⟩,⟨⟨Z282,(R (R Z4794 u22 22) u86 86),Z282,Z282⟩,⟨Z1300,(R (R Z6631 u40 40) u104 104),Z1300,Z1300⟩,⟨Z2276,(R (R Z7780 u40 40) u104 104),Z2276,Z2276⟩,(R u63 Z3233 63)⟩,⟨⟨(R u76 Z486 76),(R (R Z5317 u22 22) u86 86),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z6907 u82 82),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,(R u127 (R u79 Z2447 79) 127),Z3458⟩,⟨⟨Z706,(R (R (R Z5398 u22 22) u86 86) u106 106),Z706,Z706⟩,⟨Z1832,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z1832,Z1832⟩,(R u49 Z2707 49),Z3688⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3988 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1150 u19 19) u24 24),(R Z5785 u126 126),(R (R Z1150 u19 19) u24 24),(R (R Z1150 u19 19) u24 24)⟩,⟨(R Z2131 u106 106),(R (R (R Z7660 u40 40) u92 92) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u15 Z314 15),(R (R Z5076 u22 22) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u83 Z1382 83),(R (R Z6754 u68 68) u82 82),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2329,(R (R Z7828 u40 40) u104 104),Z2329,Z2329⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5335 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u88 Z1647 88),Z6999,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u49 Z2511 49),Z3540⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5416 u22 22) u86 86) u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1894,(R Z7270 u82 82),Z1894,Z1894⟩,Z2774,Z3729⟩⟩,⟨⟨⟨Z154,(R (R Z4292 u22 22) u86 86),Z154,Z154⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5859 u126 126),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2189,Z7701,Z2189,Z2189⟩,Z3089⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5143,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1470,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z1470,Z1470⟩,Z2355,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5359 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1750,(R Z7051 u82 82),Z1750,Z1750⟩,(R u113 Z2537 113),Z3602⟩,⟨⟨(R u79 Z751 79),Z5539,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1930,Z7451,Z1930,Z1930⟩,(R u63 Z2811 63),Z3762⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4668 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1268,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1268,Z1268⟩,⟨Z2243,(R (R Z7748 u40 40) u104 104),Z2243,Z2243⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z446 65),Z5166,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,(R (R (R Z6856 u40 40) u68 68) u104 104),Z1504,Z1504⟩,Z2376,Z3375⟩,⟨⟨Z671,(R (R (R Z5375 u22 22) u86 86) u106 106),Z671,Z671⟩,⟨Z1799,(R (R Z7145 u40 40) u104 104),Z1799,Z1799⟩,(R u113 (R u83 Z2633 83) 113),Z3644⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5710 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1967,(R (R Z7581 u40 40) u104 104),Z1967,Z1967⟩,Z2870,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),Z5757,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2029,(R (R (R Z7636 u40 40) u92 92) u104 104),Z2029,Z2029⟩,(R u113 Z2956 113)⟩,⟨⟨Z291,(R (R (R Z4798 u22 22) u86 86) u126 126),Z291,Z291⟩,⟨(R Z1311 u58 58),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u76 Z2286 76),(R (R Z7798 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u76 Z497 76),(R (R Z5321 u22 22) u86 86),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6939 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2477,Z3467⟩,⟨⟨Z712,(R (R (R (R Z5402 u22 22) u86 86) u106 106) u126 126),Z712,Z712⟩,⟨(R Z1843 u40 40),(R Z7244 u82 82),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u113 Z2732 113),Z3703⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4253 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1155 u19 19),Z5803,(R Z1155 u19 19),(R Z1155 u19 19)⟩,⟨Z2137,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z2137,Z2137⟩,(R u127 Z3045 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5080 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1401,(R (R Z6758 u68 68) u82 82),Z1401,Z1401⟩,⟨Z2342,(R Z7846 u116 116),Z2342,Z2342⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5339 u22 22) u86 86) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7016 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2521 49),Z3557⟩,⟨⟨(R u15 Z732 15),Z5460,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1900,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z1900,Z1900⟩,(R Z2778 u22 22),Z3737⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4303 u22 22) u86 86),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5872 u126 126),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2214,(R (R Z7712 u40 40) u104 104),Z2214,Z2214⟩,(R Z3094 u58 58)⟩,⟨⟨(R u88 Z382 88),(R Z5150 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1480,(R (R (R Z6832 u40 40) u68 68) u104 104),Z1480,Z1480⟩,Z2359,Z3319⟩,⟨⟨(R u15 Z634 15),(R (R Z5363 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1761,(R Z7104 u116 116),Z1761,Z1761⟩,(R u49 Z2545 49),Z3616⟩,⟨⟨(R u15 Z760 15),(R Z5552 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1934,(R (R Z7469 u40 40) u104 104),Z1934,Z1934⟩,(R u127 Z2834 127),Z3773⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4752 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1283 u81 81),Z6411,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2248,(R (R Z7752 u40 40) u104 104),Z2248,Z2248⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z452 65),(R Z5173 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1512,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z1512,Z1512⟩,(R (R Z2395 u106 106) u126 126),Z3393⟩,⟨⟨Z683,(R (R Z5379 u22 22) u86 86),Z683,Z683⟩,⟨Z1812,(R (R (R Z7155 u40 40) u104 104) u116 116),Z1812,Z1812⟩,Z2652,Z3654⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5715,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1971 u104 104),Z7588,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z2884 u24 24) u40 40),Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24126 ok24126)
