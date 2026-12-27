import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s17829 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135020364117164056) (lf 90117) (lf 90117)) (node (lf 33538124898317) (lf 990899676537126980) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995624981) (lf 8117513249515194957880) (lf 51132995624981) (lf 51132995624981)) (lf 17249050813)) (node (node (lf 42334217805837) (lf 1116992771199516724) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 990882084149297160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 121510733389981) (lf 3309861)) (node (node (lf 12282159251) (lf 16643981396) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 6936723446222775697420) (lf 516143) (lf 516143)) (lf 15772246187) (lf 3391869)) (node (node (lf 86441664369572614215221262) (lf 122604942589964) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314784459) (lf 801730900605157412) (lf 129207314784459) (lf 129207314784459)) (lf 8121147447) (lf 13825761358))) (node (node (node (lf 872488965) (lf 837755296490618908) (lf 872488965) (lf 872488965)) (node (lf 12953444497) (lf 972892974609006674) (lf 12953444497) (lf 12953444497)) (node (lf 135804250415303) (lf 9003002003250161090620) (lf 135804250415303) (lf 135804250415303)) (lf 2105535)) (node (node (lf 1171471) (lf 131948912214068) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 882803388063301640) (lf 1531963) (lf 1531963)) (lf 876647) (lf 3506491)) (node (node (lf 6107144219) (lf 105015977697340) (lf 6107144219) (lf 6107144219)) (node (lf 9445602264933595545760) (lf 8117540246923703418892) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7449960495) (lf 864780748316999696)) (node (node (lf 2214830105) (lf 860290893927120932) (lf 2214830105) (lf 2214830105)) (node (lf 5167947789) (lf 972867686445547556) (lf 5167947789) (lf 5167947789)) (lf 113643749955258445950943320) (lf 79168327221264))) (node (node (node (lf 2617319431) (lf 138548935098396) (lf 2617319431) (lf 2617319431)) (node (lf 33538930286643) (lf 828739301008310280) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426865689) (lf 9002984000946279481426) (lf 66526426865689) (lf 66526426865689)) (lf 8657969217)) (node (node (lf 10805715085) (lf 112162668904506) (lf 10805715085) (lf 10805715085)) (node (lf 35738222026797) (lf 945859281344233480) (lf 35738222026797) (lf 35738222026797)) (lf 7047258149) (lf 3162451)) (node (node (lf 18143888187405) (lf 108864469516296) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878448541828) (lf 9002812830075578630164) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7852679219) (lf 1134996726765027356)) (node (node (lf 1400995) (lf 860285396771553322) (lf 1400995) (lf 1400995)) (node (lf 131405532684431) (lf 8117450191423830261802) (lf 131405532684431) (lf 131405532684431)) (lf 1153058410180837560) (lf 918820090991050776))) (node (node (node (lf 5033271307) (lf 12885426220) (lf 5033271307) (lf 5033271307)) (node (lf 33538661720085) (lf 891794094777597960) (lf 33538661720085) (lf 33538661720085)) (lf 9224371956933029675210) (lf 3277077)) (node (node (lf 14161436819) (lf 9150666030031676768320) (lf 14161436819) (lf 14161436819)) (node (lf 68723570810925) (lf 990907372917112840) (lf 68723570810925) (lf 68723570810925)) (lf 15503777959) (lf 3457393)) (node (node (lf 121506572181645) (lf 860277698176778252) (lf 121506572181645) (lf 121506572181645)) (node (lf 860229) (lf 8117513229723985657876) (lf 860229) (lf 860229)) (lf 68727329169461) (lf 102265520603188)) (node (node (lf 8486322024707295297670) (lf 105015306682418) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 9002983983354093436978) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 9298289549712696230074) (lf 864791188308672536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630469656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852390) (lf 1098986074036666436) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133264076869) (lf 1098979471933636664) (lf 51133264076869) (lf 51133264076869)) (lf 139104664395965)) (node (node (lf 81000834017453136196747268) (lf 918839882200645684) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 66524279136309) (lf 990883183660941320) (lf 66524279136309) (lf 66524279136309)) (lf 121510666272924) (lf 3162411)) (node (node (lf 14429905047) (lf 131955757547606) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 8117333081340843999244) (lf 1564847) (lf 1564847)) (lf 16980517093) (lf 3383707)) (node (node (lf 1564833) (lf 860290892853379092) (lf 1564833) (lf 1564833)) (node (lf 8043708269824413548682) (lf 828752498369429540) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16712130743) (lf 14362632278))) (node (node (node (lf 1409392645) (lf 1134992876326256668) (lf 1409392645) (lf 1409392645)) (node (lf 131954281660560) (lf 118754235899992) (lf 131954281660560) (lf 131954281660560)) (node (lf 8191327264458147414166) (lf 7969939303522319876164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023663)) (node (node (lf 5301985295) (lf 16643981364) (lf 5301985295) (lf 5301985295)) (node (lf 103916399648939) (lf 990889780730806280) (lf 103916399648939) (lf 103916399648939)) (lf 1925349) (lf 3408193)) (node (node (lf 10537361555) (lf 12818645087) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 6789140490831622602772) (lf 680003) (lf 680003)) (lf 16175194319) (lf 1080953530431176720)) (node (node (lf 4362346521) (lf 945860936114782244) (lf 4362346521) (lf 4362346521)) (node (lf 112713566560397) (lf 6936741474914936373286) (lf 112713566560397) (lf 112713566560397)) (lf 136905775554777) (lf 105562780467216))) (node (node (node (lf 4764917767) (lf 112155286732844) (lf 4764917767) (lf 4764917767)) (node (lf 33538661834789) (lf 945832893064773640) (lf 33538661834789) (lf 33538661834789)) (node (lf 16644776150) (lf 1098997064119681112) (lf 16644776150) (lf 16644776150)) (lf 17249018097)) (node (node (lf 3422724115) (lf 117660227125306) (lf 3422724115) (lf 3422724115)) (node (lf 33539064504349) (lf 972885277557686280) (lf 33539064504349) (lf 33539064504349)) (lf 2007269) (lf 3539291)) (node (node (lf 51131384569869) (lf 115455096930312) (lf 51131384569869) (lf 51131384569869)) (node (lf 963883583311200390) (lf 828743702276407316) (lf 963883583311200390) (lf 963883583311200390)) (lf 16577896691) (lf 105564055535660)) (node (node (lf 10773348923200854310916) (lf 882798991828877354) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071978770998018190) (lf 972870984980430890) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8255332411) (lf 10469212184))) (node (node (node (lf 5033517067) (lf 119852807913516) (lf 5033517067) (lf 5033517067)) (node (lf 93089501971846011145191444) (lf 990873288056143880) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 9224371956382669815962) (lf 3490073)) (node (node (lf 46732801155093) (lf 117661435084876) (lf 46732801155093) (lf 46732801155093)) (node (lf 139101174472891) (lf 118754235842568) (lf 139101174472891) (lf 139101174472891)) (lf 1925227) (lf 3277173)) (node (node (lf 8117288054694580748428) (lf 860290892316508172) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7046995977) (lf 9002983966861419020308) (lf 7046995977) (lf 7046995977)) (lf 112434528969722038816768052) (lf 138549404860468)) (node (node (lf 12349391012) (lf 101162049855544) (lf 12349391012) (lf 12349391012)) (node (lf 133605361377491) (lf 7748479288848530505784) (lf 133605361377491) (lf 133605361377491)) (lf 14020102025499227619388) (lf 12482723864)))) (node (node (node (node (lf 1335429) (lf 16912449560) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 945866985240674378) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 8117450201319434911804) (lf 48933972254741) (lf 48933972254741)) (lf 1007711)) (node (node (lf 86321394720901) (lf 1116998268757737524) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737953542169) (lf 891806189405683720) (lf 35737953542169) (lf 35737953542169)) (lf 778331) (lf 3408175)) (node (node (lf 48932092846101) (lf 136354072559706) (lf 48932092846101) (lf 48932092846101)) (node (lf 96718788228421268288241696) (lf 6936804511016068513804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1135039063198040268) (lf 10939293740)) (node (node (lf 1564827) (lf 909808494965243924) (lf 1564827) (lf 1564827)) (node (lf 1679437) (lf 846766896878944292) (lf 1679437) (lf 1679437)) (lf 16577781943) (lf 1135026963804553306))) (node (node (node (lf 4630683653) (lf 9298023790048298139676) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 122610311299164) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777753) (lf 972885278631592004) (lf 1777753) (lf 1777753)) (lf 1958079)) (node (node (lf 13892722831) (lf 112162400469046) (lf 13892722831) (lf 13892722831)) (node (lf 138001260109995) (lf 891813885987192840) (lf 138001260109995) (lf 138001260109995)) (lf 1990887) (lf 3547567)) (node (node (lf 12550627475) (lf 81370235961352) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 738671709728833556) (lf 1728707) (lf 1728707)) (lf 16040911023) (lf 13086588952)) (node (node (lf 12953329809) (lf 1098983323445657636) (lf 12953329809) (lf 12953329809)) (node (lf 13758931085) (lf 6936804527508742930474) (lf 13758931085) (lf 13758931085)) (lf 141303956283577) (lf 9664364560))) (node (node (node (lf 11208417415) (lf 138546787024940) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412517) (lf 1098955282677071880) (lf 64324987412517) (lf 64324987412517)) (lf 51133398278219) (lf 3162371)) (node (node (lf 10134659219) (lf 9150503900445091135552) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860061) (lf 972886377069330440) (lf 68723570860061) (lf 68723570860061)) (lf 16443547813) (lf 3318163)) (node (node (lf 86322065875085) (lf 120959097602056) (lf 86322065875085) (lf 86322065875085)) (node (lf 581701) (lf 846758100785922068) (lf 581701) (lf 581701)) (lf 16577880275) (lf 1335340)) (node (node (lf 1368103) (lf 105014769811498) (lf 1368103) (lf 1368103)) (node (lf 925775) (lf 7969840214434912895026) (lf 925775) (lf 925775)) (lf 16980599019) (lf 11677319192))) (node (node (node (lf 13624254603) (lf 11677368366) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 801730896981164040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 51133398294557) (lf 3522845)) (node (node (lf 83418980840616371454885892) (lf 117661569302606) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138551351550138) (lf 6051198665889813790732) (lf 138551351550138) (lf 138551351550138)) (lf 1958123) (lf 3424633)) (node (node (lf 8117414157133615890572) (lf 909832137485139980) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7047159817) (lf 6936741473815424745508) (lf 7047159817) (lf 7047159817)) (lf 139104933028069) (lf 1135007172595253302)) (node (node (lf 90068884532266470469812234) (lf 122608163815484) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089990970752647314) (lf 7305793459875714990136) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 139105067245757) (lf 1116998268757737496)))) (node (node (node (node (lf 1335435) (lf 85767544471580) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 990902975072010314) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045589) (lf 7969939299124273365052) (lf 64327672045589) (lf 64327672045589)) (lf 2105595)) (node (node (lf 918813498284261508) (lf 113255335444532) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953526455) (lf 990885382684229640) (lf 12953526455) (lf 12953526455)) (lf 1827031) (lf 3424567)) (node (node (lf 84628054252200188107210760) (lf 105013293342740) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953559201) (lf 7969840193544191967244) (lf 12953559201) (lf 12953559201)) (lf 138554170441932) (lf 734172510832263184)) (node (node (lf 1564815) (lf 81370840555540) (lf 1564815) (lf 1564815)) (node (lf 51132458688581) (lf 9002893903664964468772) (lf 51132458688581) (lf 51132458688581)) (lf 66528440393785) (lf 981863889643962384))) (node (node (node (lf 13221601413) (lf 117658213859356) (lf 13221601413) (lf 13221601413)) (node (lf 1089973376620322978) (lf 666609712007053320) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5973401625) (lf 972886378143219782) (lf 5973401625) (lf 5973401625)) (lf 8658067569)) (node (node (lf 7600842263877932630150) (lf 119858981978166) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150619963546) (lf 101162049536008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1990819) (lf 3162443)) (node (node (lf 14698373275) (lf 105015306240008) (lf 14698373275) (lf 14698373275)) (node (lf 125907840311429) (lf 6936777493816350752788) (lf 125907840311429) (lf 125907840311429)) (lf 1974511) (lf 837759151358033948)) (node (node (lf 352291) (lf 882810541465698342) (lf 352291) (lf 352291)) (node (lf 5302214727) (lf 7969840210036866383914) (lf 5302214727) (lf 5302214727)) (lf 1153058410315284664) (lf 131951059927056))) (node (node (node (lf 13745036271621) (lf 12482723884) (lf 13745036271621) (lf 13745036271621)) (node (lf 64325524332597) (lf 801722100888010760) (lf 64325524332597) (lf 64325524332597)) (lf 121510733439179) (lf 3178765)) (node (node (lf 12013723795) (lf 119859653066816) (lf 12013723795) (lf 12013723795)) (node (lf 35738221912093) (lf 945866977925742600) (lf 35738221912093) (lf 35738221912093)) (lf 16040911047) (lf 3309923)) (node (node (lf 103914654638229) (lf 14966128648) (lf 103914654638229) (lf 103914654638229)) (node (lf 860231) (lf 8117450179329202356244) (lf 860231) (lf 860231)) (lf 16309182643) (lf 136352529055788)) (node (node (lf 11745419399) (lf 882803389875388466) (lf 11745419399) (lf 11745419399)) (node (lf 630801) (lf 882803390479368242) (lf 630801) (lf 630801)) (lf 16846315707) (lf 5637570584))) (node (node (node (lf 7453250302387237781643) (lf 981880382318870574) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010591510958326464662) (lf 891802890870751240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 68725718556701) (lf 3522847)) (node (node (lf 85771907383428) (lf 138552290541646) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564735) (lf 7231862344203410636812) (lf 1564735) (lf 1564735)) (lf 16040943819) (lf 3539321)) (node (node (lf 778273) (lf 990896930777956364) (lf 778273) (lf 778273)) (node (lf 99740291233316286277107722) (lf 6789203550022498926628) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 136355885498596) (lf 981890282822516800)) (node (node (lf 1053944578863022218) (lf 909834883244310596) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327403610195) (lf 882806689014251576) (lf 64327403610195) (lf 64327403610195)) (lf 17249050869) (lf 1117004865827602456))))) (node (node (node (node (node (lf 155653) (lf 119852807913496) (lf 155653) (lf 155653)) (node (lf 33538124849165) (lf 107764958167108) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135158341) (lf 9002956965054864048184) (lf 64327135158341) (lf 64327135158341)) (lf 141304224522429)) (node (node (lf 80999653353768227677749252) (lf 864793387331960884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515577) (lf 90166933094408) (lf 1515577) (lf 1515577)) (lf 139103053766813) (lf 3326245)) (node (node (lf 14429642899) (lf 16912449620) (lf 14429642899) (lf 14429642899)) (node (lf 1581247) (lf 6567806579146423091212) (lf 1581247) (lf 1581247)) (lf 16980517099) (lf 3416479)) (node (node (lf 1319067) (lf 860277698713649172) (lf 1319067) (lf 1319067)) (node (lf 120410282221707) (lf 9002812838871671652388) (lf 120410282221707) (lf 120410282221707)) (lf 16712130803) (lf 13826023502))) (node (node (node (lf 1409359877) (lf 864776894657495068) (lf 1409359877) (lf 1409359877)) (node (lf 1581201) (lf 115461539561554) (lf 1581201) (lf 1581201)) (node (lf 119311441649815) (lf 7969885260326791331908) (lf 119311441649815) (lf 119311441649815)) (lf 2056439)) (node (node (lf 3154255887) (lf 14362001460) (lf 3154255887) (lf 3154255887)) (node (lf 33539064487979) (lf 891810587452260360) (lf 33539064487979) (lf 33539064487979)) (lf 942187) (lf 3522875)) (node (node (lf 3959644179) (lf 107764958093380) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 972854492306014220) (lf 565315) (lf 565315)) (lf 7449731119) (lf 918823943845543952)) (node (node (lf 2214830097) (lf 882810541331480612) (lf 2214830097) (lf 2214830097)) (node (lf 6241755149) (lf 9002983975657512042532) (lf 6241755149) (lf 6241755149)) (lf 113643749955258445950943288) (lf 9664036880))) (node (node (node (lf 4764803079) (lf 11677319212) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579237) (lf 846753699786227720) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901657) (lf 9003002015344788996178) (lf 8120901657) (lf 8120901657)) (lf 17249050873)) (node (node (lf 87970662170764) (lf 113262180548666) (lf 87970662170764) (lf 87970662170764)) (node (lf 35738222026781) (lf 972880879511109640) (lf 35738222026781) (lf 35738222026781)) (lf 7852564549) (lf 3227987)) (node (node (lf 33537050976269) (lf 108858027065352) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 6936804515414115024916) (lf 127008023109831) (lf 127008023109831)) (lf 8255332435) (lf 10939170860)) (node (node (lf 1466531) (lf 860290894329774122) (lf 1466531) (lf 1466531)) (node (lf 1071978770998051014) (lf 882798992432857130) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2056315) (lf 927827290380009496))) (node (node (node (lf 2885804043) (lf 1135012667535654956) (lf 2885804043) (lf 2885804043)) (node (lf 64325524299813) (lf 909808493555515400) (lf 64325524299813) (lf 64325524299813)) (lf 8191345281055680184474) (lf 3293461)) (node (node (lf 1220629) (lf 113263388508236) (lf 1220629) (lf 1220629)) (node (lf 68723570810909) (lf 115455700910088) (lf 68723570810909) (lf 68723570810909)) (lf 1108016365720617126) (lf 3482023)) (node (node (lf 121508719730837) (lf 860278797688422412) (lf 121508719730837) (lf 121508719730837)) (node (lf 565257) (lf 9002956945263654748180) (lf 565257) (lf 565257)) (lf 112434676557187077582389332) (lf 119857706909748)) (node (node (lf 1368229) (lf 97863514972210) (lf 1368229) (lf 1368229)) (node (lf 102158438002440724053245970) (lf 1098976173398753330) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2072701) (lf 100061195714584)))) (node (node (node (node (lf 1106053) (lf 1135026961187029016) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852366) (lf 108864469794886) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672078421) (lf 7453367414664683094076) (lf 64327672078421) (lf 64327672078421)) (lf 16980353213)) (node (node (lf 86321394720907) (lf 105558753935412) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737953558553) (lf 801734195516096520) (lf 35737953558553) (lf 35737953558553)) (lf 138553297944732) (lf 3244331)) (node (node (lf 963870385950048390) (lf 136353804124246) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581121) (lf 765688909446594572) (lf 1581121) (lf 1581121)) (lf 16175112397) (lf 3506559)) (node (node (lf 1826977) (lf 882810540257738772) (lf 1826977) (lf 1826977)) (node (lf 8634004080183119200394) (lf 9002839860469435924516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577880279) (lf 14362894422))) (node (node (node (lf 2483134469) (lf 100066027552796) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 122610042863704) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 8117513256112264724548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023647)) (node (node (lf 9731956875) (lf 16912449588) (lf 9731956875) (lf 9731956875)) (node (lf 103916399648923) (lf 97863514603528) (lf 103916399648923) (lf 103916399648923)) (lf 1990885) (lf 3440961)) (node (node (lf 10537361547) (lf 105012755791880) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 6936714443421567451156) (lf 1614019) (lf 1614019)) (lf 16040943823) (lf 1116982327450206224)) (node (node (lf 4362346513) (lf 990896932388569124) (lf 4362346513) (lf 4362346513)) (node (lf 14832738507) (lf 6936777503711955402790) (lf 14832738507) (lf 14832738507)) (lf 136905775554745) (lf 918813494458548240))) (node (node (node (lf 4765048839) (lf 5637570604) (lf 4765048839) (lf 4765048839)) (node (lf 33538661834773) (lf 972854491231649800) (lf 33538661834773) (lf 33538661834773)) (lf 16644776150) (lf 17249018049)) (node (node (lf 5570207763) (lf 131953878499386) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860085) (lf 107759119400968) (lf 68723570860085) (lf 68723570860085)) (lf 1876165) (lf 3244381)) (node (node (lf 85835946946058649289785356) (lf 118753631862792) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035941177349128326) (lf 9002839851673342902292) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846332147) (lf 10939433004)) (node (node (lf 10773348927598900822020) (lf 891817740988891178) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 647245) (lf 9003001993354556440618) (lf 647245) (lf 647245)) (lf 8255266875) (lf 3490021400))) (node (node (node (lf 9597722763) (lf 688172) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 81370839941128) (lf 31339772796967) (lf 31339772796967)) (lf 1810525) (lf 3375389)) (node (node (lf 46732801187861) (lf 119860458373196) (lf 46732801187861) (lf 46732801187861)) (node (lf 139100906021021) (lf 120953259130888) (lf 139100906021021) (lf 139100906021021)) (lf 7449960523) (lf 3309941)) (node (node (lf 8117414157133615939732) (lf 882810539720867852) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 860249) (lf 990873288862040084) (lf 860249) (lf 860249)) (lf 112434676543674628493180980) (lf 864791194952532022)) (node (node (lf 1400875) (lf 122607895380024) (lf 1400875) (lf 1400875)) (node (lf 1089990970954113218) (lf 7969840217733447778360) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 114852675792889672658288700) (lf 918839882200645656)))) (node (node (node (node (lf 1138823) (lf 1117024657037197336) (lf 1138823) (lf 1138823)) (node (lf 11745419407) (lf 945866978798223434) (lf 11745419407) (lf 11745419407)) (node (lf 64327403610133) (lf 882808888037507132) (lf 64327403610133) (lf 64327403610133)) (lf 974943)) (node (node (lf 112709673787525) (lf 1135012667535654964) (lf 112709673787525) (lf 112709673787525)) (node (lf 66524816023605) (lf 909820588183601160) (lf 66524816023605) (lf 66524816023605)) (lf 778327) (lf 3162419)) (node (node (lf 48932092846089) (lf 138553095848026) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705601568) (lf 7231952416195958210572) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 138554573144292) (lf 119857706909763)) (node (node (lf 1826971) (lf 990896931314827284) (lf 1826971) (lf 1826971)) (node (lf 5167996997) (lf 9002857874867945439268) (lf 5167996997) (lf 5167996997)) (lf 16577650871) (lf 16107462768))) (node (node (node (lf 4630814725) (lf 112160655638556) (lf 4630814725) (lf 4630814725)) (node (lf 92487031319405306755432466) (lf 134153237332072) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973401685) (lf 9002983993249698086980) (lf 5973401685) (lf 5973401685)) (lf 1827007)) (node (node (lf 13892706443) (lf 113261912113206) (lf 13892706443) (lf 13892706443)) (node (lf 7010609527555859234970) (lf 945857082320945160) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1892515) (lf 3178821)) (node (node (lf 14698111123) (lf 105014366601224) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 9002749779680795328532) (lf 1613893) (lf 1613893)) (lf 16040714415) (lf 10939170840)) (node (node (lf 1335331) (lf 860285396503117862) (lf 1335331) (lf 1335331)) (node (lf 14832738445) (lf 828755796904312874) (lf 14832738445) (lf 14832738445)) (lf 136905641107641) (lf 8043744265628499492880))) (node (node (node (lf 13355901063) (lf 963870381587218476) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412501) (lf 738671705165299720) (lf 64324987412501) (lf 64324987412501)) (lf 67626072694859) (lf 3219847)) (node (node (lf 10403094675) (lf 113262583201856) (lf 10403094675) (lf 10403094675)) (node (lf 35738221977645) (lf 990900775847247880) (lf 35738221977645) (lf 35738221977645)) (lf 15369543845) (lf 3514795)) (node (node (lf 103914386186389) (lf 120952655151112) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047012421) (lf 9002857866071852417044) (lf 7047012421) (lf 7047012421)) (lf 16577880243) (lf 1597484)) (node (node (lf 30239724199943) (lf 93465468461098) (lf 30239724199943) (lf 30239724199943)) (node (lf 647185) (lf 846774593460338738) (lf 647185) (lf 647185)) (lf 16980599003) (lf 100059182432280))) (node (node (node (lf 11476787339) (lf 105564793733166) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957911) (lf 828752495148040200) (lf 101717107957911) (lf 101717107957911)) (lf 51133398229021) (lf 3359007)) (node (node (lf 85771907383428) (lf 119860592590926) (lf 85771907383428) (lf 85771907383428)) (node (lf 1135012671898730652) (lf 7969660049559096819724) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 2056427) (lf 3449251)) (node (node (lf 270363) (lf 909804096918732812) (lf 270363) (lf 270363)) (node (lf 50033081294923) (lf 7969759141945038684196) (lf 50033081294923) (lf 50033081294923)) (lf 1135043461982863588) (lf 864793393975787578)) (node (node (lf 837765199679471754) (lf 891820491177246788) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 7748515317645549535288) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980599005) (lf 112155823800344)))) (node (node (node (node (lf 1335443) (lf 10469343260) (lf 1335443) (lf 1335443)) (node (lf 1581231) (lf 111063493050442) (lf 1581231) (lf 1581231)) (node (lf 64327135043605) (lf 8117540273311982485564) (lf 64327135043605) (lf 64327135043605)) (lf 2105591)) (node (node (lf 918820095555379338) (lf 13825065012) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16711622839) (lf 93465468026888) (lf 16711622839) (lf 16711622839)) (lf 1827023) (lf 3522871)) (node (node (lf 84628054252200188107194376) (lf 105014769737770) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17248559293) (lf 8117414146134136815628) (lf 17248559293) (lf 17248559293)) (lf 138554573095116) (lf 89619861700624)) (node (node (lf 1826959) (lf 122605479460884) (lf 1826959) (lf 1826959)) (node (lf 42336231399437) (lf 891802893152731172) (lf 42336231399437) (lf 42336231399437)) (lf 70926621122617) (lf 9663873040))) (node (node (node (lf 11074183301) (lf 119857237147676) (lf 11074183301) (lf 11074183301)) (node (lf 1089971177395601554) (lf 738667307118723080) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526426882073) (lf 1098987168515031110) (lf 66526426882073) (lf 66526426882073)) (lf 8658067521)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 1098979471933243400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8929278100447367282850) (lf 3244363)) (node (node (lf 8043618171440365453450) (lf 105015977410568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125358017388738) (lf 7231925398996240449556) (lf 125358017388738) (lf 125358017388738)) (lf 2105585) (lf 864780749122306076)) (node (node (lf 417827) (lf 945860936248999974) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 8117414162626811232298) (lf 131405532717255) (lf 131405532717255)) (lf 9445854497302812229816) (lf 136349106503696))) (node (node (node (lf 1677860873) (lf 1135009369000722476) (lf 1677860873) (lf 1677860873)) (node (lf 31339638464533) (lf 828743699054886920) (lf 31339638464533) (lf 31339638464533)) (lf 138003542139083) (lf 3293453)) (node (node (lf 14161207443) (lf 131954281152576) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311917) (lf 972888576092618760) (lf 68723839311917) (lf 68723839311917)) (lf 16040911015) (lf 3342691)) (node (node (lf 103914654638221) (lf 134153237331976) (lf 103914654638221) (lf 103914654638221)) (node (lf 581641) (lf 882786897804951572) (lf 581641) (lf 581641)) (lf 9224480056519836713138) (lf 138549404860460)) (node (node (lf 15503581351) (lf 909832140035276850) (lf 15503581351) (lf 15503581351)) (node (lf 925713) (lf 9002893911361545863218) (lf 925713) (lf 925713)) (lf 16846250203) (lf 426008))) (node (node (node (lf 1155085) (lf 864791188308672564) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 909817289648668680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12839352759550854397980) (lf 3178789)) (node (node (lf 10470203524) (lf 14362001492) (lf 10470203524) (lf 10470203524)) (node (lf 532543) (lf 7969732107153134878732) (lf 532543) (lf 532543)) (lf 16040943787) (lf 3187075)) (node (node (lf 221207) (lf 990868890211549196) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 6936777502612443775012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 138554908754148) (lf 12886237248)) (node (node (lf 8633913991695749628042) (lf 945863686705791044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972369429) (lf 9002893914660080746552) (lf 48933972369429) (lf 48933972369429)) (lf 141304224719069) (lf 1135019264605519896))))) (node (node (node (node (node (lf 155655) (lf 688152) (lf 155655) (lf 155655)) (node (lf 1351112876580225036) (lf 107759119622212) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 46734814781461) (lf 8117540271112959230008) (lf 46734814781461) (lf 46734814781461)) (lf 16980549853)) (node (node (lf 81000833945388945089052676) (lf 102260219002932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737953558581) (lf 1098968476816801800) (lf 35737953558581) (lf 35737953558581)) (lf 139103053652125) (lf 3162407)) (node (node (lf 12282159239) (lf 119861129461846) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 6936741460621285212172) (lf 1564859) (lf 1564859)) (lf 16175161549) (lf 3441021)) (node (node (lf 1319063) (lf 860278798225293332) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 6936804524210208047140) (lf 129207314800843) (lf 129207314800843)) (lf 16712130791) (lf 1335380))) (node (node (node (lf 2483101701) (lf 85767544537116) (lf 2483101701) (lf 2483101701)) (node (lf 1974465) (lf 115455701016658) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 891820485338775620) (lf 135804116164807) (lf 135804116164807)) (lf 2056431)) (node (node (lf 3154239499) (lf 14630469684) (lf 3154239499) (lf 3154239499)) (node (lf 94905178124558541550665754) (lf 909824986230177800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 106994141370981130044981282) (lf 3350935)) (node (node (lf 3959644171) (lf 120959097626716) (lf 3959644171) (lf 3959644171)) (node (lf 581699) (lf 9003001976861882023948) (lf 581699) (lf 581699)) (lf 16175194347) (lf 981874338628845584)) (node (node (lf 4362346525) (lf 891817740586237988) (lf 4362346525) (lf 4362346525)) (node (lf 121509793849541) (lf 9003001990056021557284) (lf 121509793849541) (lf 121509793849541)) (lf 113643749955258445950812216) (lf 9664102416))) (node (node (node (lf 2617368583) (lf 102258474123308) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579221) (lf 882782497342062600) (lf 31339638579221) (lf 31339638579221)) (node (lf 16644776150) (lf 990910672257384536) (lf 16644776150) (lf 16644776150)) (lf 17249050865)) (node (node (lf 1204243) (lf 981886979388637242) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 103361072824328) (lf 68723839311931) (lf 68723839311931)) (lf 7852564517) (lf 3440987)) (node (node (lf 51129237020685) (lf 111063492804616) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151111) (lf 7231952420594004721684) (lf 118211393151111) (lf 118211393151111)) (lf 8255332403) (lf 100066497314860)) (node (node (lf 1351717) (lf 846770194809847850) (lf 1351717) (lf 1351717)) (node (lf 999912930287337614) (lf 8117513241818613563434) (lf 999912930287337614) (lf 999912930287337614)) (lf 8389615707) (lf 85767544340504))) (node (node (node (lf 5033287691) (lf 13690830892) (lf 5033287691) (lf 5033287691)) (node (lf 64325524299797) (lf 945837291111350280) (lf 64325524299797) (lf 64325524299797)) (lf 9224371956933029675162) (lf 3326229)) (node (node (lf 29139004497941) (lf 981896874993287244) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570745373) (lf 1098993765584617480) (lf 68723570745373) (lf 68723570745373)) (lf 8121098345) (lf 3539313)) (node (node (lf 121508719730829) (lf 860280996711710732) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047159877) (lf 8117540251321749930004) (lf 7047159877) (lf 7047159877)) (lf 112434676557187077582389300) (lf 1335348)) (node (node (lf 1515687) (lf 122607492726834) (lf 1515687) (lf 1515687)) (node (lf 102158438020455122562727954) (lf 7231970454783723536440) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 68727329235005) (lf 12214255640)))) (node (node (node (node (lf 1138821) (lf 16107044888) (lf 1138821) (lf 1138821)) (node (lf 11745452199) (lf 108858631249990) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076821) (lf 7748515319844572790844) (lf 51133264076821) (lf 51133264076821)) (lf 9445872513900345000124)) (node (node (lf 112709673787531) (lf 12885426228) (lf 112709673787531) (lf 112709673787531)) (node (lf 66524816023607) (lf 846770192460890120) (lf 66524816023607) (lf 66524816023607)) (lf 138553297830044) (lf 3391789)) (node (node (lf 31337759285257) (lf 138552827412566) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806208975238779568160) (lf 9002776796880513089548) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16980517069) (lf 3539327)) (node (node (lf 1269911) (lf 882786897200971796) (lf 1269911) (lf 1269911)) (node (lf 8634058123378647646346) (lf 7969840206738331500580) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16577880247) (lf 14631067738))) (node (node (node (lf 4630618117) (lf 102265050841116) (lf 4630618117) (lf 4630618117)) (node (lf 32439284441139) (lf 120959097700444) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061472918) (lf 9002956971651933814852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023615)) (node (node (lf 9731956871) (lf 105565330604086) (lf 9731956871) (lf 9731956871)) (node (lf 138001394393267) (lf 1098976173398310920) (lf 138001394393267) (lf 138001394393267)) (lf 1876131) (lf 3506497)) (node (node (lf 12550643867) (lf 76972189384712) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 7231862348601457147924) (lf 1630403) (lf 1630403)) (lf 16040943791) (lf 1134996725959720976)) (node (node (lf 10805813393) (lf 105014367158308) (lf 10805813393) (lf 10805813393)) (node (lf 13758980237) (lf 6936777505910978658346) (lf 13758980237) (lf 13758980237)) (lf 136905775325369) (lf 112159850332176))) (node (node (node (lf 11208351879) (lf 426028) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299827) (lf 990868890009567240) (lf 64325524299827) (lf 64325524299827)) (lf 2031833) (lf 17248952513)) (node (node (lf 3422773267) (lf 138550948364346) (lf 3422773267) (lf 3422773267)) (node (lf 33539064438813) (lf 1098986069003108360) (lf 33539064438813) (lf 33539064438813)) (lf 1876133) (lf 3277149)) (node (node (lf 85837127663781805736280084) (lf 122610042732552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 7969840197942238478356) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443662547) (lf 117658683621420)) (node (node (lf 88255274414894044026257412) (lf 909832139498405930) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7583948877) (lf 6936804531906789441586) (lf 7583948877) (lf 7583948877)) (lf 8255135803) (lf 5637505048))) (node (node (node (lf 10403029131) (lf 14362001452) (lf 10403029131) (lf 10403029131)) (node (lf 30239992635415) (lf 1098959680723648520) (lf 30239992635415) (lf 30239992635415)) (lf 51133398294605) (lf 3391773)) (node (node (lf 83417800140907063963435012) (lf 131955086458956) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139101174472861) (lf 1098999263142838280) (lf 139101174472861) (lf 139101174472861)) (lf 8255266891) (lf 3342709)) (node (node (lf 8117414157133615939724) (lf 882782499154460684) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 729097) (lf 9003001981259928535060) (lf 729097) (lf 729097)) (lf 112434676557187076642734132) (lf 981884785264377910)) (node (node (lf 32438747504683) (lf 882810542942093372) (lf 32438747504683) (lf 32438747504683)) (node (lf 981902380672499858) (lf 8117414170323392626744) (lf 981902380672499858) (lf 981902380672499858)) (lf 14020102025499227422780) (lf 12885426200)))) (node (node (node (node (lf 1204359) (lf 85765396987932) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 972888576562495562) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045637) (lf 7969903270327254335548) (lf 64327672045637) (lf 64327672045637)) (lf 909407)) (node (node (lf 112710479126669) (lf 112155823800372) (lf 112710479126669) (lf 112710479126669)) (node (lf 66524279119897) (lf 945849385739436040) (lf 66524279119897) (lf 66524279119897)) (lf 778319) (lf 3227955)) (node (node (lf 84628054252200188107210772) (lf 138554572243056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705568800) (lf 7969822179145682452492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 131957100675276) (lf 1335363)) (node (node (lf 1237135) (lf 990873288258060308) (lf 1237135) (lf 1237135)) (node (lf 6241755211) (lf 8117450188125295378468) (lf 6241755211) (lf 6241755211)) (lf 9150697582724241866934) (lf 16912769148))) (node (node (node (lf 10000375941) (lf 113260167282716) (lf 10000375941) (lf 10000375941)) (node (lf 133603213631667) (lf 134148204068959) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106603545) (lf 9003002007648207601732) (lf 48934106603545) (lf 48934106603545)) (lf 9445859000902036996286)) (node (node (lf 13892706439) (lf 12214501430) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029098) (lf 972878680487821320) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1990891) (lf 3260741)) (node (node (lf 12550627467) (lf 105014500835336) (lf 12550627467) (lf 12550627467)) (node (lf 5704884293) (lf 765693307493105684) (lf 5704884293) (lf 5704884293)) (lf 8855513644349823500462) (lf 138549404860440)) (node (node (lf 303139) (lf 860288695038050342) (lf 303139) (lf 303139)) (node (lf 990904631520952460) (lf 7231970447087142141994) (lf 990904631520952460) (lf 990904631520952460)) (lf 141303956054201) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 864793387331960876) (lf 13356032135) (lf 13356032135)) (node (lf 33538930286629) (lf 747678904554258440) (lf 33538930286629) (lf 33538930286629)) (lf 104576584825608357357961242) (lf 3293443)) (node (node (lf 12013707411) (lf 12885590080) (lf 12013707411) (lf 12013707411)) (node (lf 35738221977629) (lf 108858631045128) (lf 35738221977629) (lf 35738221977629)) (lf 7047274535) (lf 3162467)) (node (node (lf 103914386186381) (lf 12818645000) (lf 103914386186381) (lf 103914386186381)) (node (lf 4765294601) (lf 7748515297854340235284) (lf 4765294601) (lf 4765294601)) (lf 16846315731) (lf 131952334995500)) (node (node (lf 10847144907794593103878) (lf 122606955855914) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7583948817) (lf 9002857882564526833714) (lf 7583948817) (lf 7583948817)) (lf 16980598971) (lf 105557411659800))) (node (node (node (lf 11476885643) (lf 112161863598126) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669491) (lf 846766893925957640) (lf 135802102669491) (lf 135802102669491)) (lf 68725718605853) (lf 3408159)) (node (node (lf 10470203538) (lf 131955220676686) (lf 10470203538) (lf 10470203538)) (node (lf 138551150198940) (lf 666609717644263436) (lf 138551150198940) (lf 138551150198940)) (lf 1925323) (lf 3473785)) (node (node (lf 270359) (lf 945860934504169484) (lf 270359) (lf 270359)) (node (lf 99739700883462732043010058) (lf 8117333094534983532580) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1135043461982863588) (lf 12483584058)) (node (node (lf 1053944579064422562) (lf 891820484734795844) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133264076883) (lf 7969876246530466807864) (lf 51133264076883) (lf 51133264076883)) (lf 16980598973) (lf 13690830872)))) (node (node (node (node (lf 7158066364012550996100) (lf 1134992876326191132) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433745) (lf 111057654505546) (lf 1433745) (lf 1433745)) (node (lf 119311441748167) (lf 972880880585080892) (lf 119311441748167) (lf 119311441748167)) (lf 2105583)) (node (node (lf 918820095354028164) (lf 119852807913524) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16711688377) (lf 1098971775351734280) (lf 16711688377) (lf 16711688377)) (lf 876645) (lf 3359035)) (node (node (lf 1269787) (lf 105015306608690) (lf 1269787) (lf 1269787)) (node (lf 12953526433) (lf 846753702739410956) (lf 12953526433) (lf 12953526433)) (lf 1957999) (lf 89619861766160)) (node (node (lf 8191210140627507527822) (lf 860278799299035172) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458688525) (lf 8117513238520078680100) (lf 51132458688525) (lf 51132458688525)) (lf 66528306077753) (lf 702640712344371216))) (node (node (node (lf 13221666949) (lf 131951865233436) (lf 13221666949) (lf 13221666949)) (node (lf 1089973376418857106) (lf 765688905285599240) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120901717) (lf 972888577166475338) (lf 8120901717) (lf 8120901717)) (lf 8658034801)) (node (node (lf 1140957193) (lf 864793388674187322) (lf 1140957193) (lf 1140957193)) (node (lf 1548349) (lf 882808885621522440) (lf 1548349) (lf 1548349)) (lf 7852597349) (lf 3260747)) (node (node (lf 1286173) (lf 107764957872136) (lf 1286173) (lf 1286173)) (node (lf 112163408068740) (lf 7969795161945964691476) (lf 112163408068740) (lf 112163408068740)) (lf 1990771) (lf 927831143905607708)) (node (node (lf 1351843) (lf 105014501376038) (lf 1351843) (lf 1351843)) (node (lf 113813078204559) (lf 846770195413827626) (lf 113813078204559) (lf 113813078204559)) (lf 1121531563521802424) (lf 138548129792016))) (node (node (node (lf 1138699) (lf 105558753935404) (lf 1138699) (lf 1138699)) (node (lf 64325255864357) (lf 846758097832804360) (lf 64325255864357) (lf 64325255864357)) (lf 138003407855819) (lf 3326221)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311901) (lf 990902974870536200) (lf 68723839311901) (lf 68723839311901)) (lf 16577781959) (lf 3211625)) (node (node (lf 121506840682637) (lf 134148203995144) (lf 121506840682637) (lf 121506840682637)) (node (lf 7047012361) (lf 9002893894868871446548) (lf 7047012361) (lf 7047012361)) (lf 2007157) (lf 11678277678)) (node (node (lf 12282290311) (lf 972875382422962226) (lf 12282290311) (lf 12282290311)) (node (lf 1728595) (lf 8117513246216660074546) (lf 1728595) (lf 1728595)) (lf 16846250171) (lf 131948911951896))) (node (node (node (lf 24740957921293) (lf 100061195714612) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651925142) (lf 945846087204503560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 105181121517887267174711324) (lf 3195173)) (node (node (lf 3691192343) (lf 14630469716) (lf 3691192343) (lf 3691192343)) (node (lf 516155) (lf 8117306059743079727116) (lf 516155) (lf 516155)) (lf 16846250187) (lf 3219847)) (node (node (lf 221199) (lf 105012756545548) (lf 221199) (lf 221199)) (node (lf 120410416455883) (lf 7231925407792333471780) (lf 120410416455883) (lf 120410416455883)) (lf 138555110105316) (lf 1135012670153392192)) (node (node (lf 33538124898341) (lf 945863680263340100) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995625029) (lf 891813888269008952) (lf 51132995625029) (lf 51132995625029)) (lf 141304224719037) (lf 113255335444504))))) (node (node (node (node (node (lf 155659) (lf 14362001432) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 122608700686404) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 972878681561825336) (lf 64327135158293) (lf 64327135158293)) (lf 16980549821)) (node (node (lf 81000834017446539126980612) (lf 12482723892) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772813337) (lf 945847186716147720) (lf 31339772813337) (lf 31339772813337)) (lf 138553297944780) (lf 3211559)) (node (node (lf 14429642887) (lf 8855419057754612645974) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 7969759128750899150860) (lf 1564855) (lf 1564855)) (lf 16980467917) (lf 3539325)) (node (node (lf 1319055) (lf 828743701672427540) (lf 1319055) (lf 1319055)) (node (lf 8634058124478226456770) (lf 7969822192339821985828) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16712130775) (lf 1597524))) (node (node (node (lf 4630585349) (lf 10469408796) (lf 4630585349) (lf 4630585349)) (node (lf 1974417) (lf 122609640210514) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061571270) (lf 8117477227315245695044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056383)) (node (node (lf 3154239495) (lf 16107044916) (lf 3154239495) (lf 3154239495)) (node (lf 94905178124558541550600218) (lf 945853783786012680) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1892581) (lf 3375425)) (node (node (lf 6107389979) (lf 14966128703) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 6567779561946705330196) (lf 614467) (lf 614467)) (lf 16175194343) (lf 10939924496)) (node (node (lf 2214797329) (lf 909832139095752740) (lf 2214797329) (lf 2214797329)) (node (lf 13758980293) (lf 1098968476817358884) (lf 13758980293) (lf 13758980293)) (lf 113643749955258445145505848) (lf 102264245534736))) (node (node (node (lf 4764852231) (lf 105557411659820) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864371) (lf 891789696731021320) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777878) (lf 9003002018643323879512) (lf 1777878) (lf 1777878)) (lf 17249050817)) (node (node (lf 1812111379) (lf 12482936890) (lf 1812111379) (lf 1812111379)) (node (lf 33539064504365) (lf 891820483057057800) (lf 33539064504365) (lf 33539064504365)) (lf 6778560549) (lf 3490139)) (node (node (lf 51131384569877) (lf 111057050353672) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575865442498) (lf 7748461254658811691028) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7718199347) (lf 102265520603180)) (node (node (lf 10773132750418740527108) (lf 882810541734133802) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1071978770998050958) (lf 8117540263416377835562) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8389615675) (lf 981870486713761816))) (node (node (node (lf 2885902347) (lf 13825065004) (lf 2885902347) (lf 2885902347)) (node (lf 64324987297813) (lf 972858889278226440) (lf 64324987297813) (lf 64324987297813)) (lf 9224371956933029609626) (lf 3424537)) (node (node (lf 46731190542357) (lf 13690896460) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115557187741) (lf 990910671452045320) (lf 106115557187741) (lf 106115557187741)) (lf 13282196226605860044900) (lf 3178869)) (node (node (lf 6936696433977169445004) (lf 860285394758287372) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5973254153) (lf 972858890352525332) (lf 5973254153) (lf 5973254153)) (lf 112434676557187077582258228) (lf 131952334995508)) (node (node (lf 1515685) (lf 891813887665029176) (lf 1515685) (lf 1515685)) (node (lf 102158438020456222074355730) (lf 7453331383668640809016) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 14020102025499227619420) (lf 1116992771199516696)))) (node (node (node (node (lf 1204357) (lf 16643981336) (lf 1204357) (lf 1204357)) (node (lf 11745452175) (lf 122608834904134) (lf 11745452175) (lf 11745452175)) (node (lf 64327403610181) (lf 7969876248729490063420) (lf 64327403610181) (lf 64327403610181)) (lf 1056863)) (node (node (lf 112710479093899) (lf 1080969471201902644) (lf 112710479093899) (lf 112710479093899)) (node (lf 66524279136281) (lf 882798990016725000) (lf 66524279136281) (lf 66524279136281)) (lf 1826911) (lf 3359023)) (node (node (lf 48929945329673) (lf 131956025983066) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705601592) (lf 6936777489418304241676) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16980418765) (lf 89620667195420)) (node (node (lf 1269903) (lf 891794096455729172) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 8117414159328276348964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577781975) (lf 14631329882))) (node (node (node (lf 2483200005) (lf 105563585773596) (lf 2483200005) (lf 2483200005)) (node (lf 32439284424723) (lf 120953259155548) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 8117540277710028996676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1958111)) (node (node (lf 11745239183) (lf 9150449851752004452406) (lf 11745239183) (lf 11745239183)) (node (lf 138001394393259) (lf 882806686598234120) (lf 138001394393259) (lf 138001394393259)) (lf 1925351) (lf 3522881)) (node (node (lf 14698127515) (lf 105013292728328) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 7969732111551181389844) (lf 1663171) (lf 1663171)) (lf 16040911055) (lf 10939105304)) (node (node (lf 12953329821) (lf 122606553202724) (lf 12953329821) (lf 12953329821)) (node (lf 14832738501) (lf 7748434245155675324458) (lf 14832738501) (lf 14832738501)) (lf 141303956283609) (lf 113259361976336))) (node (node (node (lf 13355835527) (lf 131948911951916) (lf 13355835527) (lf 13355835527)) (node (lf 29140480991253) (lf 76972793364488) (lf 29140480991253) (lf 29140480991253)) (lf 1794139) (lf 1157563659344281792)) (node (node (lf 5570453523) (lf 112163071557696) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860077) (lf 945864778902454280) (lf 68723570860077) (lf 68723570860077)) (lf 16443547845) (lf 3293533)) (node (node (lf 85837127663781805736280076) (lf 120952453586952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 8117414150532183326740) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16443662515) (lf 119857706909740)) (node (node (lf 125355399856260) (lf 972870984376451114) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302231057) (lf 9002839868166017318962) (lf 5302231057) (lf 5302231057)) (lf 16980599027) (lf 360472))) (node (node (node (lf 11476770955) (lf 16107044908) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 765702099425329160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 68725718605909) (lf 3490077)) (node (node (lf 83418980840614172431630340) (lf 13825114190) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565801365660) (lf 134148204068872) (lf 105565801365660) (lf 105565801365660)) (lf 7181262891) (lf 3252619)) (node (node (lf 8117414155484147122316) (lf 891817738975625228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 860169) (lf 1098959680724336660) (lf 860169) (lf 860169)) (lf 139104933028083) (lf 1080963977066709046)) (node (node (lf 58827831894059) (lf 990895278490615868) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089988771729391762) (lf 9002857885863061717048) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16980599029) (lf 1080969471201902616)))) (node (node (node (node (lf 1204363) (lf 864776894657429532) (lf 1204363) (lf 1204363)) (node (lf 131403384971407) (lf 990902981514461258) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 8117477222917199183932) (lf 51132995510293) (lf 51132995510293)) (lf 115457138689183988937637950)) (node (node (lf 702640716170477700) (lf 13690830900) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524816023577) (lf 972870983906312200) (lf 66524816023577) (lf 66524816023577)) (lf 1827035) (lf 3424565)) (node (node (lf 84628054252196339615170568) (lf 105012756471820) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953559225) (lf 828739304229896204) (lf 12953559225) (lf 12953559225)) (lf 138554573144268) (lf 138549404860483)) (node (node (lf 1564823) (lf 105013293416468) (lf 1564823) (lf 1564823)) (node (lf 5167996941) (lf 882795693897973796) (lf 5167996941) (lf 5167996941)) (lf 2039929) (lf 79170474541072))) (node (node (node (lf 11074117765) (lf 10469670940) (lf 11074117765) (lf 11074117765)) (node (lf 837769598262853778) (lf 134155384815720) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120901719) (lf 1098986069003403332) (lf 8120901719) (lf 8120901719)) (lf 8658067577)) (node (node (lf 13892968591) (lf 117659958689846) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150620029082) (lf 990893079265738760) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1925283) (lf 3342661)) (node (node (lf 14698111115) (lf 105014769303560) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115943859833552900) (lf 6789203541226405904404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1657395039200723048) (lf 89620667007004)) (node (node (lf 319523) (lf 860290894061338662) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 7453331375972059414570) (lf 1695823) (lf 1695823)) (lf 1153058410315284696) (lf 119856431841296))) (node (node (node (lf 13745036271623) (lf 102260219002924) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538930286613) (lf 765693303332175880) (lf 33538930286613) (lf 33538930286613)) (lf 104576584825608357357895706) (lf 3326211)) (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311925) (lf 1098987168514752520) (lf 68723839311925) (lf 68723839311925)) (lf 6912794663) (lf 3195235)) (node (node (lf 121506572230797) (lf 6980100104) (lf 121506572230797) (lf 121506572230797)) (node (lf 729159) (lf 7969876226739257507860) (lf 729159) (lf 729159)) (lf 16846315699) (lf 136350381572140)) (node (node (lf 10847144912192639614982) (lf 882810542271004722) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 925773) (lf 8117450195821876772914) (lf 925773) (lf 925773)) (lf 16846315739) (lf 112155286732824))) (node (node (node (lf 13624500363) (lf 113261375242286) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 882795691481792520) (lf 135801968418983) (lf 135801968418983)) (lf 51132995575837) (lf 3490079)) (node (node (lf 10000416900) (lf 136353267253326) (lf 10000416900) (lf 10000416900)) (node (lf 138551351550108) (lf 6272631652368769122316) (lf 138551351550108) (lf 138551351550108)) (lf 1925291) (lf 3506553)) (node (node (lf 270351) (lf 972854491702034444) (lf 270351) (lf 270351)) (node (lf 99740291179273090748661770) (lf 765702103586127908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 138555110105330) (lf 1135009371618508858)) (node (node (lf 1053937981793255562) (lf 909834889686761540) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48933972369477) (lf 8117450199120411656248) (lf 48933972369477) (lf 48933972369477)) (lf 139105067049149) (lf 1080976068271767576)))) (node (node (node (node (lf 1089541) (lf 95667980976156) (lf 1089541) (lf 1089541)) (node (lf 1974447) (lf 122609103339594) (lf 1974447) (lf 1974447)) (node (lf 135804250415315) (lf 9002983988851651575868) (lf 135804250415315) (lf 135804250415315)) (lf 2105567)) (node (node (lf 918820095555379332) (lf 688180) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 136352328261814) (lf 846774590507466760) (lf 136352328261814) (lf 136352328261814)) (lf 942181) (lf 3391803)) (node (node (lf 3959660571) (lf 105015709261880) (lf 3959660571) (lf 3959660571)) (node (lf 17248559289) (lf 8117513225325939146764) (lf 17248559289) (lf 17248559289)) (lf 7584210991) (lf 819744752043212816)) (node (node (lf 1318945) (lf 860280998322323492) (lf 1318945) (lf 1318945)) (node (lf 6241755205) (lf 8117540260117842952228) (lf 6241755205) (lf 6241755205)) (lf 66528305946681) (lf 85771570872336))) (node (node (node (lf 13221798021) (lf 136349911810076) (lf 13221798021) (lf 13221798021)) (node (lf 8929061901273685835922) (lf 801717702841434120) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973385241) (lf 8117540285406610391122) (lf 5973385241) (lf 5973385241)) (lf 8658034753)) (node (node (lf 9731956877) (lf 105565599039546) (lf 9731956877) (lf 9731956877)) (node (lf 35738222026805) (lf 891816085010481160) (lf 35738222026805) (lf 35738222026805)) (lf 7047258181) (lf 3342667)) (node (node (lf 15944730714125) (lf 107758515421192) (lf 15944730714125) (lf 15944730714125)) (node (lf 125357547602052) (lf 801722104512135188) (lf 125357547602052) (lf 125357547602052)) (lf 7852679251) (lf 10940022812)) (node (node (lf 1368227) (lf 1098983323579875366) (lf 1368227) (lf 1368227)) (node (lf 131405532717199) (lf 9002857878166480322602) (lf 131405532717199) (lf 131405532717199)) (lf 1153058410315055288) (lf 85764859985944))) (node (node (node (lf 2885787659) (lf 963875879145439276) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864341) (lf 882786895388639240) (lf 64325255864341) (lf 64325255864341)) (lf 138003407855771) (lf 3178773)) (node (node (lf 14161240211) (lf 138551351017536) (lf 14161240211) (lf 14161240211)) (node (lf 33538661785629) (lf 1098989367538040840) (lf 33538661785629) (lf 33538661785629)) (lf 16577781927) (lf 3285391)) (node (node (lf 103914386137229) (lf 860268902083624972) (lf 103914386137229) (lf 103914386137229)) (node (lf 729157) (lf 7969939277134040809492) (lf 729157) (lf 729157)) (lf 68727597867061) (lf 100066497314868)) (node (node (lf 15503646887) (lf 990896933328093234) (lf 15503646887) (lf 15503646887)) (node (lf 50033618231379) (lf 8117540267814424346674) (lf 50033618231379) (lf 50033618231379)) (lf 16846119099) (lf 136347495333912))) (node (node (node (lf 42334217707533) (lf 12214255668) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653869361651826838) (lf 972867685371379720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 139103053766861) (lf 3260709)) (node (node (lf 5838675991) (lf 16107044948) (lf 5838675991) (lf 5838675991)) (node (lf 516151) (lf 738667311682322444) (lf 516151) (lf 516151)) (lf 16846250155) (lf 3375485)) (node (node (lf 778267) (lf 76972794044428) (lf 778267) (lf 778267)) (node (lf 129206509478091) (lf 7969795170742057713700) (lf 129206509478091) (lf 129206509478091)) (lf 8121147479) (lf 13691543628)) (node (node (lf 24741897609229) (lf 972885278027612228) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045651) (lf 7969939296925250109496) (lf 64327672045651) (lf 64327672045651)) (lf 17249050845) (lf 13825064984))))))
set_option maxRecDepth 524288 in
private def p17829 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a633486ac8de701cc03b8c588ddf060436b46e98a520f22371c69d05491b8607086d38ab208f2368c4c918ed03ee21d80fa8d8f104c64746b1837e324217dc2fb18fd0dee0da8c68862b00c463541c7836a071a105c2fb062907c6180820a837306e40f842ff864e0dea138c2ff04e1075e0db81d683ab06dc0ea4377864e0dda104c3010411072e0da81ca839b06d40e64233837608ca188c2fb06210c3e17d830e861b0bec186433786460cda1f1c32907c50f8619483e087cf0ca41f344578922115a339c6b10ce51abe35886ae8d471ac4351469b8d621a6a0c0c6d3030119be369866e8d4b1b4c36346698da619a2004c6a500111a0e35286828cbb1a9432e46558da21952367c6d10d9d196e368865a8dbf1b8c37046978de61a5a36dc7030e011a7e381869e8d1b1c0c34646578e12195a34ec7090d391b6636f86e88d9b1b7c36646cb8dde1b2a35dc6ef0d751b5637d86d48ca31bec32846c18df61b0230bc70d0c2d1b5e3858616894b1b5c25246d58daa129233cc6db094919de36c84a4830319dc0c046738cf2060232bc6730301002632b80088cab195400446518ca20022650c03d06810a9617e82a4854f0bf4153445589221152627c3d7189d0dd6193837486f30c9c1bc43e586520f92625c4111895083e0e0820e8dbb0cac36e4c95860a3252611c303184530e61828c3891030254440466389de198a1f9c55907e531ce1978c7298c3070c630438b865e0e2a3f8c4830fe10866184821883e707040f941f7838207da0fac1c103e90ea619783a888c3125c230433b86560cea1c7c32f071d0e261978388870f0cbc1c3457d838615f21e2c49b07890f0e24d83c28793126c1e4427b860e09ea13fc30704fd0a06183828087d70cc41f542bb860a0aea15ac30505690ace18282b283c306fc0f041f9838207e211bc1c3046d08ee0e1823a87db0cc41f6434d865a0d32217c499085d10b624c842c885712642154279860e09e213ec30704f908fe0e1823e8473070c11c423d838608f20fdc1c103f50d3e196834e86970cb41a54347865a0d1a1a4c32d06910e36197838c87e30cc41f844278932109a214c49908510c8618183208fcf14a43f34469892e11a2232c49708c9118e24b846288cf125c2334b57865a2d5a644c33119111f7e0e087de98bb126462e4c6d838631b2631c30718c51a5601e8694993f058c07a46678de6199a33ac67503011a663798698841f083c03981f6993b18243754c9b89be16e236ec4cb0db92d7e281850909752d5e02a84e1069d104e5ab83f90826103c5aa4b5796be101c2018b5696bf2d7c20d8c289933174c241860c87df0cc41f74c97880e30aa338c6b10ce132562ea82b49927149c29284ba8de31bcc3784c91841a07d2647cb5d18660fec6164c8d96da30d42028c4287df156407083ee856f0c1415b4c8b89321122644c49709320faa26dc4df09b618d2118c1bb0461321e19880d707dd30e62ea82b69847191c190489186620fba440c1ad05d612143f042b9860a0ae243dc3050baa0ae23f0c12d02d91f7e280807703f1073e0de84d1039d14b6298852d09751f563ea8c3106ba308a3eac36906aa30e23e9c7e10fa61f5443d829711011f56145828f11211f4e3f087df0fa60a343ea46398c7217aa331c1b900d207c201bc1bd006d18263688662806f00dc0e745778c1215da332c6a50cc93216642841908022b92642cae1080e2bb2641c0eb0299320628f83010146082a63fc63b062131f604f86430c6931ee196849b09320d3a349c6fb0d2531e605880c298ef12ec2b7851087e703841f9426f85fe09ba63ac49902060074094819c8d1f1c24347466d8312066406145d18e0619b204fc5d10b9e12ea04dc09b001a027a1c5c07107150f1e24d80b7078d31ce038838c98e30c142ee85250c6931be24b83050bbe18d2636c55901c208ea0b8c549097616142bc416f82de060c0b84c6b84a6106c06480f098d313040e545c18baa18d22dec5c10c3616f2633c03b01f1319634081c898c7164c084827c98c3155c2ef823c98bf101c06580f098bb164c084842a8cc319fc36f866081f703fc2bf81190b4e19a436986f681eb03ec00780f498b7034c068819c878f14cc1e3433d86560cf262cc49b078d1ae637d86b886830cac1a0469586561a52344c6fb0d111b761d783408ca7194c36e46fd8d761bbc361433f86560cfa343c6fd0d0d1a5626783408d0b1bec342468b8d2a1bbc3454c57837a073a28dc0d701f1041e0d6809102d1040e08181070039145e28d84a90a2d22be082810100391fc62e9812f08c91f9e24b837d078d0c4e17d83128afb035411d45778afa12ac2bb47e18fce1fc414a82890fc11fc63f388af050e1fc23f3c293050a0a443f34bff97fe0b4c15f885897ff22fc1638860917b0b1c45e4bf597ea0fd42048bf297eb2fd41fe8bfe98ab06140c6816c98a7061c0c7816c839306d40e44c51837e12c411a81e0979f2f3c6288c531726090c5ea4bcf979e096412082551705314e123825d16f531466288bcf979e09341318b78979f2e2c1248bce98a32e145e6825117dd313e1e888e280a30f641e587ae809b0134028819c875300e41d44c4d806a03e2625c3f708122d82578cc4b189a00840128af0989b312c529802b1471312e0118029005e28ea1d4c3a90681) (ReplayFast.packedGroup 6 0x1bda07dc22b13ad03be0e28d3f05f225bc36a89b7132e288c37b8267080a032c4948033039603bc07d46f7865228ca077c6810c1203bc08689548c6f003c00b80988b4f004c04c4457802e027207dc26701f50ca618283071a3d0be636a8a0281f7072c29f840701960ca404381b705f219ec340867f0d82182436c83e307ca317c07785690ad610ec2bf80ff0b8a11d409081a10c6e169c07d86f700821a940c0865100ca115a4b7c307060a339a4b5cd230dd90d562558354904316742b446d586c208ac18283070daa339c4eb826713151b564db89fb065225ac04384d5045606dc1828307061208dc673823913ae031400b898b0a7a12d4017840703f60dec4e3867b0d821b541f284ef089e27dc1bcc3ad1a490d762288378810f021c4f983b1010e27cc1d789cd1a72269450584c1072220841828309060619b4693835d045214340e486810cb625bc4da89bf00be26d405e8951029224ea1aeca0b104234ac4e5835d126d273604389a513e6208469586310332349c6a28d4312de07fc4e583a7079219b44e680bd07721eba4b7c821141634ac4b74d439a86021a6a2c9f31a8a0ec44954d459042349c4d281ff126d350e1d889f29a73208450589a5006634ac69c88211416269401589f31a560ec44b74a0b92aa2084695835b141500061518000934b20840f189a492df24ac1ae896e934b208469589ad06b22692011c02f004624ba6a0c4af0a31349e1828307061207d469381f29a7f34fc26084bf134534fe50184c7135927ce6518087810e20824a0c4c91a7d0d5625a851886a713243028572810f021c1a983551a560da450543539a5625544a08353010f34ac4f98087140534fe2888d3d896a15d269dc00b002a03da504c6070af5275e18283071412347c4eb4d3993e6021e1ae893c80bf017c0434d37860a0c2469ac50100ee07ea699c4ef06ed008e0128023130534c62628251039534be2628a329a5b19543404d2b860e0c24694c4e100aa0782693c4af00260782692c4f518e5348e34181ca9a43165c2264d1b80c2345e340865b01113456305816505e526fe09e82f28acb19fc36c8564937b0ec41a049b7860a0c1c4d9c0e10ab208fa4cec4f50a21261601c83408003000400181b90d1608ca4b1c3050612345a49ac305061232e2410c9bd060a0c0c41082f1104224d44ce8d1912c62614182818903220c0c4db81670286346c1828307136520864c28935133a0c141838d15136e20844d9c265049626fc4d98d1f8a9e08e2410c935133a34644b189851a2a26dc0a181890322059c18188211045345668c8305031206441818d1e904324d44ce8d19060a06240c889b71a2a059c41082c11029346626680369a2b0c1416182d9108926f649a899d007700ec66641cf8076073a4dac05f011124d64da89b3126a09444df8249136e26e618283031a2924d64de8d1913720da449a4d1d82c2313268ccd1d007a00e468c4d1d926a132c1a083b112c619b405e87a49a330c140c481910606346468e89b71a3f182c0b482ee9a3b26144b1818903220af40a1820302ce205268cc98512c60c140c48191060634644db81670286346e4118821058a20a268cc30506060bc268bc06f03e5344e26583af0675198633081ca9377035c07b49b5860a0c1c181823918da339c2a789bb130a26fc2038267005e13140e5867f0db2344c2cb829f0fa626d268ac60705e1344e1828307047214f42a78569137d0bee16b82fa8aa7155c2a94d11831a11a2687c095035a05b2686c1390bbe1192685c11f0b8e0a92684c5910501341e17281ed19750a3e23a8471120509c614780fd0b0209c2682c43b088223ea21bcd05101e10dc4034d058872110c4854af3828e05245794853821210ba06fc0fd01fe214a06dc0df01b60672681c1a905ae18ec14883109a030c14096819c99ff04b415c4cfd835a025405680c2870304bc1c0846699f307b467c4cd383ee14ac6694cfb8a6602dc1e44ca5858207b46524cf9845a2eb267bc2a706261a7c3544cf580de33ce27b81f6998b0bac66247bb8f760f4c47b4cf1825a30e2677c54f0af1329e090847119050e0e1c18139194e0ae2640c5cd190133b6264857499d701040eb46a18d420532630c23d18c215642324ce98c4616342c98c8708c9339e06a823699bb04242164c8183da320466e82a687070e0c09b846699cb0df430c861d19c7119c670c18f18b1337e338814e8d4319bc3504cdd8d3e1a422f5c6710bd5336e01a809699b3063c2334cd7835a31e266ac0390db9334e2808c5898d7174c63542098d1e0822668c4a9096a15e2653c1f703e614046534ccf844e145a666c4cd18ad332e189814f0cde1ab263ac09118e93326094812b0039331e2a68c86998b04b443d4cc38b1618d22a9c5530c69148e29181f08fc306bc3f04cc18076315a65fc6510cf60732648c2dd192132f631482189977047c2e382a6997313dc0fa4cb78c7632d618985ed19671b6c3544cb1825e31aa657c1ad012a31e2656c039067932ae457827e9953177c2344ca78272119a33ac5d10ce919c63388706994b049c2e682a69947132c19d4c918c760c4a647c12f08cd31fe270834c98ef063c0614c6b86fa119a634c37d0e1b04e42ef84668e17039c0a64709834a1c0e32083128e0307b40f846fb8ba6119a372c6af0dc9)) (q (ReplayFast.packedGroup 6 0x111a018c031008a281c26780431336058601e833e8087010c0b08a2b021e25620b0c0310086126422489590b6604344f5405d89ea0e3a022c4990f82111c51540318932125c51b80450722017450389f70986287c1cc839b146226043e18489090e04f40b085e3133600c43f9818b144e0cc41f98c8913ca14f43e3418b8a7e349c62f405d808a0e440a38981072e27dc50f4045808a281c02e81478072132c4de405d808a281c02e8a1f074e0e1a02ec95913020114503805d0336062c06180bd0462051c51883af0f55051e2358451028e289a118c4970f6d051e51889810316064c511899b02d205143ce405d946e01744cd841907da28c202eca371446289c1ff87c51461011651b87c3008a017465a89ea80bb0174515861f0c560a0c522405d808a00c44cd802d130228dc30f862b086216dc65a89eb0b3e22a412c87fd0461011651b84c3066e1ad436c80450a7e01740a3856904ce097c4d781e713d5051e0218a37008a14fc26183370d661b0402e80cb10020f8a02ec043093201742cb8c8b1a0a28aa023c0470ca101764cd8a37008a14fc3cc84c3066e1ad436c86b70cba158c2b4805d028d08c6123825d18c9051e4cd85e314620e2451b8d1f13d6051c09e80f4828f178c1d983ab1302287c030808905c227c418b816305ed017624b849b08a211d450f837313ee0eb427a838f13aa260402e8147011101163cc8a3709860cdc35a86d90d661a4c35b8043124e12642478497144e0cc41f989e50916150433284c30646094c18a80c90ad615a40d081210a8a08cc118847508aa0b4407e86c50d921a64351867304e2011465d48018b2e10ec66047c38836100c3e1899a8ffb057c4f847fb894e35023f9c2671a451f1e1298497076633541f684870912281c2f1813d098615ac64e83148f8b0ebc6654799892e23f21f6c499092e106c2038a07144e1b7400783ec8f2f12c411d4523807e315a245ca2313350dce24b849b00ee14041c741bb8a9e08f20a3c1ff1a39010e68a819b0316125c0218a270a4626040618959017a1e641ef87968087010c29189808087125c64484b5093612641f68017071e287c19384b1002a31ec5078a231336153451b83ef13ca094c0dd80c5028e0dcc2f1848b027a00a403080ed0cbe194402189588a47148c1d981468f87288c51347c186ce2562291c3730bc6051c1c4c497090d0e1e24b849b07120e1c00684a906810dce0a383730a46204424280f48a47125c40489f7143e0dcc68a849b14461f0c1ef8a2686e7125c24d899b0a4627dc50f87c1101620041b987fa8f83266c29189f7143e051c24b849b0c0a182c51b87c119aa281c20d88030f871fcc1b987fc8f8327c44cd818b0326125c24d898102ce050c3e087c706e61f0a291c147075e0ecc5038981102212143058a3313e2050c3e24147828e28c424b85231011090e65985e8806f134401b41479022090c63f8147133628c43ed824f13ca282c51384011009282e24c84971415051e0a380f49a570aa417746d385020a7a0a3cd1d0da627940a387db04a2181c51b46d3828e0bac06a823d0da6153c5188a37144e0ffc40241478316064c4f887db028e34ac0b680351a3226bc12489e51a73035407b4d2b81ea051e4f88a310316064c4cd816b028e1f22693cc9d0ad533066458a2a8487090c51b89eb0fb6097c68f899a8487090c3ed452388de2012121c9eb1462330429189af04aa096c12189f1133627940af854f01aa260411e82a913aa07fc3e74523946233044f584d1039e148a692c54f0af533063e48d25135e134401b8981028a33044cd4d2593d6096c07a899a98cb279463289ae9a4734644d745238316064c4cd8169006e348a054c0a90a45348e12d89ae9a3f097468ec03b135d345624c88069997132c6504cb5806631fa519c41b080a28dc5198a2698ff079c4d74c778c820c3a4a6ca2b06de2532633c43b1145288e24c84971445319606a8c66948b16e46454a338a9a3222511c0d707d9282e19883f293f7099c0e549f7892e126c4f9c4f5070d27b62ef81390571171631d85c5196915162a285c70465275e02a8c7e939b19242df45c18c8a17024e5c18318ed271e02581d486bb01841ce835c937f26fc128825314a526fe52c826714e126de25183e49363196c63249ab8ba61182472c45111c926a627b8514934f163c25d40838982072202bc05701052696226898b1347192431a499f825e11a24c5c44d0b0e111a429c59310a5260e0158025148921e60678249046621e40e64457806a115c07c406380c616924b0c3050606345249dc0950a2d23162628541039608c443cc6930cf5195e32b86a68aef16cc2bb4869834a332a330c66101e11bde067854707c91bae4f6836312751b5627a85188c6713242bd45e5858a211a17cc1fd05462112031c6af0df101160db8063008a002207dc0d71a3903be07780fb05f225844db8305060e0c24181823719ce08e40078017096a153c0fd899f0bca0bc44d489a313061014182863306120c0c17781650fe226ac1bc89a708a2231443c81ed10d117964d889a91346260c20280310a7a06240c889a104ca1b541aa83b3135605ac2f2814710511b5631386210bc618342b583b30dd60274304813d18bd0be61828307046e08e400784ab18ad03ee07d84bd0986280a07dc0fb097e) (ReplayFast.packedGroup 6 0xd340278c588bcb21142f2885082ef13cc2894173858207b4320851f02e607c40bb817d19ed05ce348868f0d3e1a9c15381730e052e461968b90829b053463f4bfb921e245423a883c96c32d845fc835117f915fe31e857e86f700941bd49f78ba627da4d8c59313610e062ed838097e30bac67840578042015a5c8c4d9097504260848c5c963b1b1c209841107ee2d8a334cb91163a07fc5de4119823219a4186408588e623f2003c14501e2001c042420b97e2082a5f9c0fd01fe22da55acab506de301a5b3c6a316cd2fc63728536978714d440b4bb980d234ca5d3cb19171a07fc5dc4a3d83fa28f2537c20114dd2d1e51c81ff14ad130e2618ba6968b2d145a58403168d2d6e5ad841b080a300a5adcbfb080e2fca2b5c53f0ad52af63bf83d70f252a6e2958c730c7d2a3e5ad836314d5292e5258a8f06c22a6a525c36f149515662ac8ac506c22af22acc36f06c6304a086cb2f021a2e1a0d0c1c3034103862ac80e096cf2d9c41748ed883a111a0ebc1d718d50f2e62788ed079623d25b3c8bf059a21825b0c36106b22fc2591c0e7100d1f065b0840316b110f63e08805087a203a105c6410415299e476833511fd22ee45d828b1019292e1b18bc29417282c46d482d91b60f5c46746a38d4620b4160881a90b30ecc06145378c8214da351c2d90586216234dc08d012622ba02fc1ff00bd04d664a81351871185e5b3836f14cd1606591836f14950bf60c2819501850a26272853684df09bc1cf8395181509be60b83931821075e0d481a50f9105360a682c505ba20b20a6c8cd0586210208fc5c7023e05342f6417b85fa1604144822d0c2e1a6c351826f02f60a92025c04b03ad1c2e23c870a991313c4288462f96862f341278b84834318bc00e40e181c20fc20a5c1a101ca052a3fec7fd0f511f0622187c0871f15041c746718c4a18a43384c8387a21ffa317c6310c5e03644e34c7f905e22fc16888de98f7153c11d463f81620f122bfc63f11b5018e2bf8062911f256421b47ef8fde223a29ac4a70a6931ae3f681a1105d319e46d88d3079a233a29ac4a90a69319601c8096984b013c1a54ba189f607da0a8c15101392e6e11e82809203002c009809c8f8310fc480410982121f0414048e185b2039c23888e09703189430e83b30c192cfe16a8ca6967b12c425a853491c3068418886ab0d5a199c33788e095ab0a444544ad18aea2f3a09ac13503ed2916522828080c70a5c681855f00c52a1608f82c9190529160c682ba946f13c42894a33837e070c13d4a3189f61972470c8e102291a864db82d1023e1a8240bc4f10a291bde29786f68f9b0b8c40b47cb86620cb421347c183860cc42ac84ba8e631cbc39884ba8eb31d5c3ac84ba8ea71d443a984ba8f7f09945d140eb8f821f2c3e680eb0f7d28ae23f8466941f01cc0fb467188d20634217414d8ce205324fbc483191d206615481f4902b042414047c18f82206440a47c181ca039c42547ab8f82283c3d58ba68237046c4fb47ab84a6099c5c0449b835a126a095c01702561eaa513c18d0501288e233846102662242365c6690d95287e23688d8941f1f045984a0b87a2234a1f9c1a901ca0b541f98116938f03740ce49bf87a2219a4d8c10904fd05d626b89c680bf00ac4d8805e823707144df8a6d049e2ab208bc11b02ea045a470c17b02991fbe3f7829511c1281e09c82ba93f729fc1b78ba093ef26fc54249f18b0203f437749eb80da055404e414b822a05ec0a5416582ca026a4f2c017012d2066074881890b716cc226485590aa0b5c15f885a90ab2154165886293ab06b40b349bd8a82032411948c581e2001c04448798a8e21e2410c4bd10410e661fe83988b83094446243838bbe0e0a0eec3050b81041608281dc8e130b643844083804a020a4c1c033130526de1688d0a80470714011438189020e024d7c1a51921266e23f8c6a8fe3120465846e981621ba224bc4970fe126060e181c105e20bdc09682ba80af0c9c03080570ca125662c98cdc84df16041374927825e1192485c25b04be2a12472c05306911f563ea8ad106a22b22408c18d030a05a23dcc7b907a60f6c47a47b98f5e0f443dc480b89b20d2a401c04f03391eb602887ad07a6238a400c8010f720f5c3d6480187b60f6447641dd83ba09fa3fec3d311a51fce3f98b3d04922cba3f9c26104962dfa3d5c0f702d102b60d680ad03391e763d587f30f3a0d6456547f38fe61eae1b187aa8fe71e7456347c786b62e6a3e1c0c90cc11f063e08be304ce2cfa3e0c251049e2dba3d5c36f06b630923cec36106a22b5224dc49b01620672365c1a9022911f60df832d09c2027a1ccc39908a2066c23e86cb0d851e66249890a8def14ac25d46c98c4a3162362c6430b6d1ade2a785748cc300bc33046b3899213dc359452388a226dc1ae44d389a6148a35ac2eb0c191ace30385128d3300bc4fd4673880e15a2332c03501ed197603781f68c571324504461f87fa0e64472459f98ce1f6a2b1c4c90af1151601c833e89170a4408a83f38cd20c421f6c2270a250f8e3038d2481f3005c00680f887570f4c433439b87aa219a1c7c0cf04650e260b1860b070f0c5c17b437387720dd219bc03d0647132c19f431580f60ed2138c4f70a2508c62678160839300ac0e4419b88a21bda0c5c54f008b035411e40438932))) (q (q (ReplayFast.packedGroup 6 0xf862eb863518b2162c1c284ba877b12c42598343074b1bdc1e183c9070a065421684ba81df03bc1f08a2906da0f844ab437f86fe27fc1b1894a86ff0db41af893e834306340ca86c908d1060e31283bb1a2210aa09bc18f077a11a2091c429084e065431483c881e70dfc25d40ef892a124424980ef01e624144798123083a0f0c31f85290f6e0f6c487412383420f8465e8123144a100c20383a482670f0c1e28629032a10ba079c0f301de32f424983e902660cc409b8183121a1e54496418381e603bc1f48133026e14a41988cbd0306116423f8445157a24b20c1c8ed026504de2498c590786063c058841d0f6a24341ec899b11d104ce1f480f301de32f423087b3065a04cc62c8917031e1e542e98468826703bc3128469133e03cc1f484610f660d14210832d074203ec09983d707b604dc23f87bd0f2a060a09bc5290c4a11ac0d08cbd0c2205fc0bc8abd1066230437b855b112e08ac54282c90dc619aa099c0ef0c4a11a4099813701e614a429583e908c21ecc1a2832d074232f43c98915003a11fc19d8a67194111861d08493121a174c23f846911d2063c1eb8c590a5224221f4c44701de0fa40918cbd034203cc2b087b3065a11843b2891688c332f40d080f3024603bc230846b07d203ec3d9832d084218944cf86a10bc6123423483450ac20f6c3d38765030704cc09b8183065a250c00e46a18a5218940bc8793119620f437b86a110191e9e31281790e4e1e7c3d386f70f361a862ad80e70d410fa665e80ef01e60cc4223841d07d20f0c31f85290dee1e1e39383db0f2511861d088ed08b30f0c1e2862519b10e8623084630c4a33821a0cc93134903ce24a8123034203cc47c8561113503ee09c8ca881e712540d080ef07c232f409189f70ba6116423f88e301f611a44ae8133092a20d43ff83a101ce27e44c6839701e600d44b640fb892a048c65e83e101de068422c847f11c627dc41a83410ffe0e8407389f9131a0e5c07d896c8ce31e143c38903122e174c29486f711fe0fa41eb846108fe239a0d0c49111fa12544778cbd01de0e7c0d083c3065a1e1448b41a18a5218943148cbd01de0e7c3c2878711fe1bdc1eb83db07d2239c3d8867108d2156c0588345030604dc0d08943812631e2496c3e90ded0e7e24988fa872b27e41cf8a1887270e4c1ca8a00868303bc1f08cbd068200e44bf839714390e861cf840307420e4c20d89728d4308ac35049178786316420e8343031e175c23447b38ce20f0a2ebc5d70bb612ea28dc52918b103be28d80ef07c2048c51787b3140a0e7c20a88e68f670f8465e87b301de0f84517851b197a048c1d188e70682106401e89988f670ea44bf451b8a360df407783e1197a048c22cc49508b223ba374c0b10791146e07783e1197a048c24888fd08b328bc20a8419074b28140b0899881df124424980ef074a241424a84930a35111624a849311d223c41eb83d912121ba43da43a5874a32f419d83e106a328341a88a04874b03bc24988e901de0cbc24a8493074a116c22c88f107761ecc222890787ae2422222c4930f1232f4247844518d6268a3d9c3e1125111662578385068d0e96077849109260f5c1ec8907044e1eca077c3e1197a13d40778459074a0e34006834114090e9622c83e107491b3631483bb085d116622c841d06a20d8c4a1445981de0f8409186cd197503be09183e1128e1164366892d024632f41f084f5128e3304199832f091e239c3c283a1134e0c1448b896301de246c48e88c712c20a8c490492d82460f8427a894719820e2c49683a112fd330622c849506fa1b34477494787c2251c1d2c3a5140932864918cbd091e00444d3495d994228942038998928f0f8465e833b140924b624a88e28d9b100c51246bd8922124c48243e186c20f844ae451b86fa23c21f0ccc107220ec41d783a7197a0f84091851b08320dbc0b089308a370dbc4a943e18246146c1f086c30d761af4366451b8a361b361b7892c8a37146c35ec68906de251a28dc6bd0d9a0dbc4a48953092211ec09e8145126200f428d4a1389ea12ea4c8c5390c6925ce4b98a191322284a034c495092201a427782fe934f145428c85290c8a174c31a858b134d330665e836106de0cec49f4cbd899628d2038c071006a02624c8c0fb13211a2624a84910d1132ee24888fc87c31244249853f07c128d651a836306c2255a51aca0512bb0dbc49f4015802a2242035c06b00e23162344c06106e906e61d8809a824725741b78a3480cf1a2403381b902461942379c5290de633ca65ac3d5113532ce2b785710ded32c618385890c692df602a8b7c993b161c2dc4b3b8022006404c404d809a0782596cb2d04ce094459d4b7d89c20d2a216c58f08592cb6596825316f915562a982388aa315542a886349923099c3304c8b8a96152431a414f83460b9403e814e89a313442bd4c7f8baa0aea639c1ab05b60c4a2e8c5d10d520c32635c5850b0612ea627c98b0b712d7e3248b5f0b0615bc2dc47df845202dc29987de93ab06b44ea8c178c1605a2609c56f0d890fce14883f29817137431a4c0786460ed2601c5cd02e522f60df82188fbf0f1c3ef8218910b32f4140485d83560c4a42bc4c91a7a144a428c54d07d52116422885110960afc42b485185a60b04442484590ba22f4445469f894e12bc2894691868e) (ReplayFast.packedGroup 6 0x1a416482f508d60cbc255854b0a9a15240cb81331976267c07d81a1026e10ac62c86710a5220dc46388ff05a20f6c3d88cb7044623520cbc069092223f41be80ef065e0bd4164806911ce065c29483d711fd065e2a4854f091e322c0cb8c6f060e021c69b891b123a231c45a82a304d624842bb891e865f0b2403483a1065e0cc43c28cbd0dee245c1c2837d0976163c22d842886630e7c16483a1065e01a4247878507490cbe198832f065a1eca1d2c6f7077a0e942eb84bb070a31640cc84610c690e860348cba85eb01a424882f511f90e7e07784cf06fd0bd6164806901de0bd41d08459066215341a1841d0f0a0e7c22e8ce2873f03bc295844506fd0bd6164806901de123c1be82f503320efc645845b0b1e1e1434442f586fa0e1416480ef08520bd42a585d30d120c56256851885eb123c07782c905ea10a4034878507c10bd62a68465031a06443668c8a859301a41cf411f89921442034c2f50b2e01a4077849109262414164811f062a20e467683538a9615344934315892624342478479124a0c542948c8b19d90c562498491120a18440bf817912122504486855d06fa31a41d088c90a9a0b442b983e9099e0c5208fc06909260b244868491120a0bd42cb80ef0aba184c30881790c1e11ac1a985e70a7a152c2a687050dfe1bc434e8427107212341c8837d075e0ecc23480fb031e23243f382d1023e26dc48483e7082213942d044278a9612d42648491092624143f8851887d3337c31c42c980d203bc21386050922124c48285d30f121e2c24783e906fa0e14474858b107211dc4f786a11a1a232416488a28d43124c6638b231329162e2e984c9025e125c2a68cc709761bdc0b581870312302c1e444278c0e03ba1f4ca230a9a0e8217ac06909260bd440343138e0e1abc18942f580d21e642488493120a03bc17a8839114603a41f4890d092e331c48c842687d3124c03488a307d20b8443643e98bc6124c03480ef0f32228c07482f5107212444828cbd0af6152c2c587f107d1162e247854b0a9a322c493891902c6248217ac4931146124c17a88d70606039c09e855d0c2205fc0bc860f01ea109c48682e30675109e24987890f161244482848f0ba632cc6588635116e16ac143898685eb039c09e84930f121e2c24889050c22123c0bf81790c1e0c2c17a890d0ba632cc45180f5052224644c385ab0c690bd62ae833b05ba0b9442f412385ba0cea034c069033202c409182f501de1244247878f0f1a1edc488858707b20f6c475890f0a52322c31a84c909e612ec1a18351074e0f0a17ac12300d203bc2648199091e03bc24880b10f6e0f6c487852919160f6447585970a1a15ca091c2f500d2066424780ef0246322c058845b08c20f0c197858b083e109c65e83a48d130f84077458b824601a417a845b0b0e188c0cc848f01de322c0c7835308c911863118425026d116e0588199032a123c31a845b065a0d0c077842708bb13242eb445b885e11741e144278efe0f6439342f5824601a40c7899b0332123c0778c8b19da048c1be83c306860cb4034818f1336066424780ef1916061c2c38c6f0c6a176c222837f06860cb4222837d083a16cc1d08481084e0bd42ac4427857a0c840a6412380d2065407786290a5e14ac1e0842f06621534222835080d311840348429024603bc2478427083a10842c58c5906fa1dfc0c1845b1246322c1f0445b891e0d84512892907fa18d422d8a2e8b17048c22680690c4a048c2308427083a0eec1d0899f0a520cb4077858b08fe03bc2648a368cd722ec46d458b8efe32cc246442781de0f141e4837d0306109a230c069085219ac23083c50b160f22335c44d02451186077806908c2048c20e84210cd60eec30283a08cd7174c077848f0c6a18140c884648bd715341f04461872201a40778461070a132428c458b870a0cbc07783910a522af4368446198b232f41f4c52919110cee23c85eb0e15060e267833a80d301a40c18c5907d20f12222c4cf067e004425d43e98a5603bc248878d09922e420c1c0690852048c07783e9030610741a844298a5e0d0c1e4442787760d461a8836106b227d20c1c12300d2113407784910b6620243c6818307920d0c1f041838a5e0eec1f4885316c222e414388a480d3048c0778491091e153c034844d0b662294631880911720a1c48f89e919160d641dd89e680d30f1c62c85290922243c077854d0a9e12d429e83d703060d841b7842713b201a41f344278a9a12ac19f833b075e252401e8953080224c21f3c491092627e44fe896d019e0f9c37e868880d31244249865d028e27e44fe89c9019e0f9c37e8068830712442498a1d13c6289406783e70d861aec034868913a633d44bf412381de12442498183085214ac2948533084e14f42a7854d02460eec487880907ae10fc50a8a2113ba033c1f386c30d7601a434489cf0cba25da213c6290f9603bc21384c90ded10a6077848f18b20f240cb834307d20dfa213c4910f190fa619784cf067e0cec00880f287c30cbc2648a128307060c62c837d197a0cec1f0833513fe0dac5024197991615340cb43e187920d0c62c838506fa0cbc077848f07d21dfc25d83e1032f15240cb842a87d30cbc2a6877f0975060e07784c901de060c2a686290f9614ac29783e90975060e314818302450fa6008833f06fd)) (q (ReplayFast.packedGroup 6 0x21e22b9c1c3037e070415a82b30c46289a167c179037e07040f682cf175115ae25684b70a2514de0e181bf053209ec13c861b030a0c820bcc75d043e1e4c10e81788a6318ec63941798e4e1d740bc852b87aa1e02288c5370dca31da280c2c50e8d0b0e280873705861d1a280c2c105b21ce2278c7490efa0b3c3b944d7802212b419f4179816e14cc0bc44c38b9a049c24cc1a70c7a27c224ac1ff1519124e25684b7044a144a234c13908d1123e20e89d6884f0adc15984ff0cb9104e2d485af0c69103e2c284e2880b104c363842708090d5e3ea835f06da0d5c56343f9881e0fe4615448d881610241fa8c2c890711c423c891288d3070c0e085df0575068e0d281a30e41118e23484630ba61232240c9cb02cd118632485b888bb1894306445b8b1209fa0a7c0a30cea053a189c6230c190486090847305b20c4a1fdc3fb18550cb61fa8b5486570cac196879c819f151c0674193832618d2119c58904f5033e06782a304661a2c3314065825a0aca023c065008d002600486bf05fd11660da802b00c232fa221c26304c22da2091c5890245012e26b804a880b2da42028c40884f10c458e433b888e262c217433586760cd2176c1af05da308a208ca43147a28ea201cc3f185e100c62344078a520f0a1f8c21f03ed0fa61318b7e87cf132428a43bf877e098c19a43bf877e2ccc1268b26877f092c1328b82877b17fc2f986348753110c3ed43a58c86111c2df4197965a065a1d0c4f109e618d2084c59302110e7e32185be873b15341f843958ade15c425d43938b0e10aa1c5c3cf11a50e162a0823287072bfc0a28b3087031b84631437f8b2620520cbc19717310d4e2ee82ba86a313840f28c6303c101de03b850103ed0d062a883f086770944131826716710cd619a824f04c22f5219acb5304922d02198c4a9096a15ea044c06102920e74044432f860a06240c8830305de305c178431f845a2f3218ac499198508fe2a9823e86270204434431198b603da0b5c80d0fea0f343ff4071825e27dc241816b02da0eb403842fb96b62d1217ac0e110a50b4658f8bc503fe2e72164c2c915aa1fe2164c293052e1f5a146c4f507190a2625b8314841701741da41a188de17120cbc1c5165a2f6c1278b5c82ff12fc2614179838222f2091c649053616fa08fc3070202271c2c4827c820f280c1b7893c81f70c14183823681e706a40d5879a81df13144b5856a81cf032c203853f07c901a6265899c80b70c24298863480a328d402d806916fa12540288835197a124c478849111e603bc2ae8611091e05fc0bc860f11de0cfc0058039007e0d2c40584b10b1e039c33681e901e631bc31a88c30ba623e4168833b0ffd03ce1418cbd00b603bc30a849502f2047c2d8831f11ea23dc46984e50415039e02d8cbd067e00e40778183092a23bc02888350f5e1ee41d7850d11f2219c23c807d12f501a602d84950ffe016c24a8051106a32f4477835101ce0cfc01e898f06b624c2028c06906fe01a424a805b092223cc028848111c623bc2418cbd0f061e0424783d711ea0cd44918519096a176c1a0406980b6125424888f300a212040c180ee80a303bc02d8495092223cc24988f10f021e0c65e805100d215141a983810976163c097861102fe05e4307833f007a041c3dc8c93023e31bc07d88c280d3014465e898501de014434a849500b612444798cbd06a604bc3c1878101e612bc0d0405181de016c24a849111e60d4c0978cbd0f061e04034812311c603cc257819702da06b402841a182de065e3038518824701a4077805b092a12444798cbd0f061e0424988f1091e065c46185df060a0d4c1c084bb0b1e048c2bd85f90c6a14b41c141978926125402d88f10f0203bc24888f306a632f43c183810976163c0978611091e048c0b68189035e234c0cb88f90bf2174c286863511ea219c296817310ed065e077855d0c2205e430782c5026f0c4c2f4412386a6282207dc55d02d205bc40881af057a181c3ff88d311f217a437f87070d3a1abc152831104560a0c145827d116501a624a805b01de12444798353025e01a465e849500b61e0c3c0849111e603bc471839301e612bc1c5839481e7175c1f0846680d303bc02d8495092223cc1a98cbd075a27dc2bd405b81de132407d80690c36048c3e580f300b618741de8137032e2af425d838518b202c4400419780d2016c08f80ee826f01a4079805b01de33942fd857a824703cc02d80690c3203bc2ae861102fe05e43078493197a04dc67287f10bf620e42b9890d11f6192c46b8123100d04de65e849300b601a407788e9120e047e32486450ae503ce08f82830922124c48280f3026e22e463180e118b903ce69080f2826f124403480f3023e165c02d80ef051a23643238cec823f03cc09b86f50dbe01a430a849102f2183c08f8289121d047e322864d1226047c46c413781de1574309860f0b4a0dac2d1411f8df21abc17d88a481e701a435e805b0c3a03bc248878f0f1a24442d78649121e0e7c1eb83db11d61edc058842901e6316202dc11f01de153425580690c3a186c2488493120a03ec21581951012316402d849111fa10fc4a5405b8922016c1bf87b707520bf207dc06901f603ba08fc0690c321874077854d026e0df425a85f90a76047a09bc3c3026e316207dc5af089901a6077861102f2) (ReplayFast.packedGroup 6 0x90c2b0878480cf05e400482f100ce1e1c03f832b0152143459d40a9838606f40e08b03161a094457b407f8f0e0894393878700120af403f80a905e2170c234877b0f2a1e340d58cb708de1e1203fc50d0ea201fc3bf401980121e1c11282f705de12dc00c81a108d207040e18c7f031e14a4286830a86fb099c59b437b86fe0a7a1a8cb6518962d62195c009097218aa121c009057a12e425684b709661c9c3a982250f2a1dec054863b0a62170c121430b871a31620d0c1a106561e4c112877a83430cac3c983510e4e1434185800905e211a40d58009057a1e543c681a10f090d46393877f079e1e02197c22505ed0cae2958726863f18cc2db430f80a6200a136c26d02d10c065c9825316f50b3e05a801c858f032c1f2415180da054207fc6290c3a16e2074c0e9052210d407f86cb06190b0e01e89ba8583136460542b386560e52153c32b08890a9619585d685130cac63a426d86563322117c32b16bd08161958c6a83e30cac65541ef865632ca0e9c32b0d3506ce19586f683470cac29641938656324a0c0c32b18f905c61958170813f0cac04f417f865622ba081c32b02050076195801c82fb0cac25d417b8b3e22a20b9c7c7150504660d4811882cb1194105414f8322064a093c40b07f1049615e83be819b346419740bb80aa0d42054c981001102962e98a2a812f131c0bf4069874e01a2042c3b302c901f62c18c12800f00a4003407195361ba2031c477010901660d28b3e801305e4052875103da016403e81c1044e1c9c004877f167601fc582400980b214340044059896e12b4031805900e2025428a407180b2002400d8011157a121407b816e80c7029403e8059001205e40e181c100c606bc1768071015214dc04b876f19f21d9a054c0a900b2002403181af00e20bb4052807d02f2070c0e08537012e07b45d680bb0eda08b43b140bb824e3202054c00900b2018c17681790e52147c14e80a90c7a1caa054c0a500b200240d780710e4a173424882ed00fa0a7429b872b0e3e05ec38e40a79a1e02544e540a5838607040048c950ee901f60e181c1001232543a8807d05821dd203ec77b044601f2051c0b118b101f603e80a3057e0b043a140a381461dea03ec07d044a070c0e08009192a1dcc3a382d30ec1028e112807d838607040048c950eea002402c806305da06bc038807d058e025e0bc8301097212b425b84b3053a0a6438d87550e9e1d6439887450146147c24884c280fb01640048063035e01c4176817906021c743b387630146147c24881270b9a0a7414c88a90e6612643af40598ea201640e181c1001232540bc806783da1dd202cc0590ea1018e0bc8207045101660e181c1001232543ba805904461cfc166805902f2089c3bd87150f261c2428f81730d4e172c2e4868f03e2029c05281c1037a2dc40e18bad037e2ea40d98bbd151a135426080250cee129432a8687045e33aa02cc0190022025c02c873f038607041668bad160a01f439085370e3e08b438e40598022006404b81c30382002464a8179040e0c2c1618b050452143439f807d01021c8a004c179038606f400c81b303820044249806300b206040a7826d03de0a2405d809703461dec3ba844f0c76019c0f682cf0b8e1a9c3548bad16e22c14347869d0db600ac0548d07054e17a4387873d02fa033409285c106fa07c40e98bb70a4200220f7c4ad096e144c11384930ef60acc0e081bd030205e403182a503da2dc425b8bbd09820a24256851303862eb402c85c7059e09b423581b30c7607bc35386a90d3a1a3436d8ca5054e08142f480cd024a01ec01582510b82314c0e581d30fce19ec38986508567124c0318179054a07b40c080590ef618ec0f786a70d1e02a43c042a5829e1dd2136c14f0eea06040318179038207b45dd8289075e2ed41b08bbc8347068c39f414f8176053c02c863b0386070415982b50b8604b4234818100ce1aa436d873f0bda068e23a878c829f070c0e082b3023a04b42b9846903020164031849302f20c0400c81bf00221de43b5873b092211d405d8721012e068c03e814f160209b4587418180b2018c24981c303820b6c17284f100ca1cea02cc0590e5a02ee25684b707d901660bc8063092607043be80bb0eee0b040f680590ee2151c0de8b7103862eb425c84ad0aea1da41288bbe80b305e4031849303821df405d8777058207b44e281bd16e2070c5d681bf175206ac0518717060206cc13581d304da08b4117830d0d5a06045468bbd0e6a049402c8d2d06f502ee249877d035605e405180bb00c60c040e18019037e07040088469056615cc0968791023a1dc404b874109220b6403e8b01161e09ac1368657061907be42e872680cf18ec42e89af0e31018e24987490eb614040338737135e1a9c34e86ad0cde06943a180630e8e11a43a78ca70e95019e249875b0a021d2431d858b0e8e0c7c141830f0d4e1a743a180638b8e18ec38881c3037e019c3a2837f0a8e1d343ab872f0876018a033c179038606f40d981bf038208b45d68b7b17562f4c1528a9f03de074c041802500ce19ea18fc58b0e8e124c3ad85010e92070c0df87430af60c7c1198744863f0a1418f458b8386070403245018e92070c0e0850105ba0acc09687368af712e40e181bd095a2b422a3c1c3037e0a6c11945018a021d22000c5470002)))) (q (q (q (ReplayFast.packedGroup 6 0xcb21a8cc4b07f60d42192c4b506490b2e45f82cb11bd19ae0a284c287170e2c3d44621922a1ef41ea88f880c7018c41b43cd879a226a21ac43511cd0c0613982ab033904960928300886b23a421a87f48c2b17e42f785c48b7f0f5c33540d981b21a72170c2e10a2d105e054852709c50d0631686210b7d0cc61a083310832105a22fc4c9074217bc28940db88be036a27cc0dd01b2185411c438d89f20e32365c6430b711b26505849305221b1a27ecb3d08c913e627c84fc8d8f320c406411781ca045a361c8a7196a1e92172c29715a9010e02182e505b2224a35fc57103011af630288568aa7190c2a946bb8c8618322e2c3070b891abe32185e08d532c840a18b6483f704b40fd45b78c4618642db469b8c5218942ad81b287fb0ff46204499893220f234ac6430d350c2e47f830b0f610c96255851285c313242fc83a10a29031e28780c6808f0c94023404385c21a52014c02900850cd62ab833485d3191c17440a98d5202a2066c03b01991aa611380188bcf14242818227003205f21fcc1d107f111661938458891706a424542e384c2098c5a542dd8d520b8c16b82dd104d09e62f381bf04f1105e200841718590b8e44682e3105d1aa642088df05aa22aa0f8ca3303e10a1e14386a18d421f6c14287e48d430a2c148887e85d70bac3fa45bb856616ea34ec0dd0339106e3f98b4d171a093c5e841fb80ea07ea1a0cc8d0836325c19840db81b60d021cfc587073d17ee32281d1010e06fc2fd4315862a06922f2c8550bc91a5634a87cd10c51a6e10285e10bde069219ac2ad0471007604580910039053e097814e822b0bdc19a82f081bf037c08a45d186b22b5a0a7c191029e04b42e84699835a0254061469585ae0b5440e468d95860dbc60e405f872e017a1fcc08707f105560aa84c68d170e9c36a40e9835203a231ac63506951a2657e820116e91a1e10181fd16110a8e20082a28cef2fac5c38203162901e60c6807902fd19d6170882305b620a2326c9350c990b3616688228ce3156429881fd1495198e5888b8503fe2ec232fc5090a0614ec10285530bde0682098c2b90262129415a465797762c6c0ff8b8e8cab2e9c32a8b0703fa2bea32ac20104062dca326c9a112d207fc4e1463d812a17264e585c88c7304442a9411981fa0462238c8eb11ce11c441941d383a60bf231ac01319e518ae2c784e28c2b0c140ce46138c260dbc1b18bf88c272abc1b08ab88c230dbc53c460f86b20d6c54145938b261122280c0310a020672301c37f16fa25622fdc1df0bed0b8616982df05c220c22fbc5030a12027c2e245ed90d2209a2f4c42d03c1179e2c6827c8b5f163414044838b620aea147c28f090623f20a8c03502a10fb618281a507da16ba2f0c2050b6d177664d85b90b120782144c08b051107d627f81f48bb72034072883c8baf177c50345d1874217822e6c50f0a0e16320fac2af03e90e061c08c5c8b971e5c1a545c9835a05a22e3c623055a0a022c8c5f70b2117162c681a48b832e2c5bc8253165116d6218888e882f105c198441b8662106c6464287911a0a1c3f645b189e616be2ec817c862b0c542c7817c8b53313c22645a791aa1fb421a88d68b4b0acc07f45a388d2036c44845918c0606922c6c5910b1a05f22d0c42116ad13f627e81a486d316ac2d881a4832f065c08d83690f55167e27b817c8b1710ec2be457b8bea18040d24573853e15562d685b50349146628c85cf02f9154e10285b88aa301bc21381f28a971334138427783a2021c21d82770a6f0e840be45318a6229dc1b78b968a630d841b18a8282bb05740ab819c8a5b032c648452b97de099c5a14523840a0602290c5f908c91406211834889e3097c5c944db87f2078226cc9cd0b7a132410244c7818202fc0ce43ab87561e8a261c0290c12196c46244bb9a2e071a25cc4c50d3112de27b88188007000c0e5438f8d260e3a256c267183d129621d823a89330f4441a449391360f44453445f88be053a152c2a508cd0a8e065814500520a8c32f80f0866b06b42054301866a0c04595449193620fba198c33109222d8c20a8b5489230ff41ff8b5c86631f045b642e98baa0ba4306430f8a5231641e38a0e822701d40ce4111899218cc19885490a960684289410f911a0ba4443410d821a0444089810f16510446539811114a504360868a7e806300c418742c180620b020d0c0310341104e018841288d700c42aa43a180620e821a0c03106810ef601883bc862300c4188423f806208fa02dc03100b5047e018811e88d300c42a844658062322a026c031009911160188cb0815b00c405641dd8062077221dc0310aa5102e0188d0081b700c406d43f98062136a0c0c03103010fb60188c7087cb00c462d41a5806218d20cec031033901660d282d50ba201621e7c3c719a504fe018830f0695031e01881bf0bde17e428384db02f9010e063813f01e100c6021894d06d600c20fcc01703f10a8e35c86c10a450a1e14388ac80030a8c00043bf801a005c07b439591f20f4c3de432b8a1a1ee2185c3d511dd0bae14588b085930b2446887eb052a2222121c2270f5906f625a84ab0a2906ae00585a6834314ec4c840a98a0a142c0be407f8a0e143c102401980321d92033c34d0f3900663c38225003212e425684b709661d4a00cc01900ce002417587870f2a) (ReplayFast.packedGroup 6 0x1ee226821880c701bc03d809d044e024c09c8063105a0b4c08540638912018c22d409d823a024c09c81a7013a0236046884c8127089c0de823c811b0b64446406f853e04941bf835f02f61a3467a84f08007149c0f3830104460a6c177821d017e030400181c30556059c263807d00de02340498103088d01be11381bc8007000c2a8855680070bbc15085e300de0ec43058597088e046c00184a50f39000e04b84030a62138c24f86e70dda1a4c3418003070901be17785d50aaa28c463f806d0bae16b4321822700de0e3401c860b178618fc480822709fe1074198811b07f50c06293822303ca087405f80c105de0a7c2ea830106fe180467a8a450c520d7c2ab85cd076210143c2455785de01bc01c8218813b089c454857f0bda2232037c9eb013a01bc63f455187620862293c227099a145c11182dd07621562236c69f04e211b2240c1ad0901042e085886489071a7c265856b04e2120a231c46306de1742231cc3b06b62bba085c3d710dd014e029810a854b190424540a5814a1a7c15244058892168c20242b7856e188c2db86d2883f0ef4244841f08c514965ff866289ff0b041a644fd86fe34241a740cf97ee30445eb8241019d0bd617a8c6289f719742a884b502cd13e62f785f90ad913c616e8125192a0b32236c00908d9138e2718aab06c22a82271c36f06c62f62268c13504e1133611182f6897b089c25e42d985b2209a25ecc790795117e311861908bd0f3644b83cd114d069e0d3889688e72bbc53582671505069e4138473114903ce07984bd034e1ea225ec0f30fd908ce119857d0299129620e8330881f067c0b481d6858b0bc41624353881e1292091c3a10245016e159820500b5034607b89bb01a10a3e147835283f307e418544bb913e22ac23788a484ef0c1c13b400183fa0002196c43106590b9e17387e0871714bc1c5421789f6085a256c1c10b3d09de32285f68493070c13b40018492000208cc28b02310dc61b888d486a70d4c41b44698d3a11a2246ccb905d209c223cc2591a722f3a1cdc86f07361e8a171c2e30d12195a03cc58d00f110be1f48a3683f307e423c8620881b29bc53a42df805612ea05bc1e5016e08a211cc23b081a08e216ac42f05be0b54430442f90360b4c41740d181a210ba23bcc63089111c61e3822880f301e413e413589ee04d465c446982260692220c4f71972283c36d813481bb08ec11c80dd10f50b363518883059a211a1fdc8251096228444a888b113a04863208120842f085c507424d849a227a171c6870cad0996220889e84b30994234825909e22caa12cc25904ae2cca132c3fb05c62e2c1328b288377186c0dd446d8b620ae2234c25b04aa09745a944439a5207a211bc0d9046d05360a684430f7e2cba22ec45d0d1906660cc863118b111761b5836d1589116e5a78b8f04ce308213ac30704ea0e820a6cb4d095a2e3208dc7ab06de046a04bc14d012e2e6425e8b96882b229c1ed87a4881f0c1411b440388060d841b18aee81a7034c0b7416d8f621ef423787b681a703dc069816c87df13f42bc436593ae3174694406386ca018a1bdc41d07dd0d7e1bd844884330d7c10c4403959a0dbc61b43fd86862562167c0b3059d0a361e480b305190fa630e845c8627186c189438b868618aa1afc36d06be0dac56542d799ce15f42ab8cfe8597107423442c5847204920a6c097098a130461b40cf97ae2f0461580cf184d049e093848d058a10540a642c5891a0ff4619424d849a225a15fc2c505960b5c15f88cc80c7018c23842c5858a2232093c403024e30d41fb8c4286e3287c467436588e211b423b883a86a72104237883a8683175423542b181b21292126c46d114908fe07089ed0dc108ce119823f049a0fa211fcbe104922e8a119cc1f17a209445c641f9907a1e7c1ea88348377188c314862d0629059e27c823a829b0ffc6144123858205f2089c4ff056207e411f4043808619d2039c0730225040600789e4819b03340808122819b05340918649044e0064066414d83d2048c11380190a72346401d8225029a197c117850d0322062418283410dd6103c0b382eb0d460e2a0a6c1e9099a315c0058225007634640918649029a32742dc858500cd0536088819103120c143758167029904062c482330c9216e422d810103760d4c2a784d103d10d4e1b281dc819b07a429c80cd099a197c62b821f044a0bdc178800d001e04b467984a506a618e21b2c2270032149429385a485d70d0c223429785d6233a09bc63b026d048e112861302461f4c4d8844b043101e60ca8078852b0a5c14a83650fd90a5614a829111b90d9e27183ec852f22a444682970fb50d96149880e824710c41128365087a273409185870d42169a1b2c36517f20dc4557436586ca0d9c55c46df9576099c52d446988d20faa1c5c38b119d110645484410fb51b565be86d48db7036411d427f8b1a09fa36ac9b1068e239426e827e8b2b33cc32a40b78a6602da10cc21915d20d84564421986de0d8c61840b7816e08622b6c1a505821652248c4911365159e62680f901a603442638cda886710cc402449f8ada127c2b3415f82be115a368c3250c651a761088ba0836706cc051452b88ea1eda057c0af141d103606e82b887f714ac5c2423d81b208f21a8c1b307850b1644382c511550cb66258351081a)) (q (ReplayFast.packedGroup 6 0x30f45e480bd00bd084e26284c11892084c2ba42178a5e0f0c1a18219078e028c62c8217086e02cc14c8225062e017411680e9028e1652116c4b1094e106c11980dd0d6d08ae20d8414842f14bc1e184e103d1084e30a84f880bb14bc257807700b905b6185862108de05b447983d5121d07b610684b683c72dbc1b78a6c83af0b742ac41cd8f4a0f4c44d41c9831e061c0b441c398c609244d841a996ae09ea0d3cd290bd105ee32485dc82e3186c31186290231059e26981e882cb0f0c10b83c482c707a426980cc82bf191c0d88320827313d409c40898a7e19ca015c3a3040600ac1dc80610112196432d86b90d020ddc24e81cc82bb13240a8841282af0a344f94155874e328a0a8c4f30a3105362648177146e0da442b414b891a08a209cc4cb074e1452094c5890d9502ee556836f17c50156270805501760d32046c1e70119021604283b30c16333a090c60b075e145a08ec31509fd04660d2841319a205c208bc229042607a2087c02b1a360722084c22902070a7417640fd898a09742b281ca81ef192406b40e9909e0f6c3d040638caa018a071c1ff1765018e0b780631035037e5f38be917da187c5f240db83a2021c0df86be81af16e42c185850151034627a83e6815b19b400140ab8c8601fc28385ba814f2fd45fb8c0107ee3012050c53507dd02360f180cc80bb283c62c405989da114c16386fd05fd014e12989bc808b108c029401b890a05ba008c411081a080c24a400380b2011414d8223000600ec008821d011a1a6405380ab0f8a121467982d700ca0302008c00300b2011414d8223050601742fa860b043a023404a8caf02a61a6467e80ab0036059406b80f7002201fc2bd880b0f39006e34c80a1110232e467386010bea143c28382bd01c60b0c01e849701ee006c03f85e10af6156c09180d10862147405680db11aa218445f88d911ae22b443983df045a07b45d740db81be089c07480fd01b6203207ec64118ee1a9c34780fd0fa21c043f440fd97e6122a074c22711fe201445a80fd0549037e43587cf01d221b2056c0ad114a2234113830d0d56199c06f88a7110e300c43840df81be1f3a06dc0e912110176113832505ee0bc42be8095195e058c0a9821d0d32120c1da80ab00ba01dc2eb40598006016406d80f480b3000c02c845681b706b425e4059835a02fc1f28664808b01140018059011a029c3e2807a815b1f6c0d4888c80b3088c001821d03ca016402280f5193e054c07a869905fa0efc6798caf053e089c19b820b19d20a0406a8c61198a1a7c612879c80b3011404a85670005011602c8003044e0bf44e5822303ca087414f8517037a02340d68cd7015a030c0558cf3198a011427e8ccb0f39023607a800280b302340048003006a115c0a8808b04460164263408d82be000a031c06315e61aa2031cb4d1632051460d405982fe0a7a001c06300b202340018431087a002403f86c48007018c046800300b2120411181e701b604940a6844d0536040c1d7822305aa1562081c64307d20d0435d40db8902272c14182270926266c45287db109a229c446811d104d027644b884d114e223441381211149023600180590902328c111855905aa023202cc0630006027402c84850b91016602c80630006088c177809d03ca272c21885d50c02141c28780db0386178414f85b5086e0b0408440db88620aec0e085e1053e0dfc21b4059821e02740f3800300c60af402c821d04460a0c11387c9105e20f440f851f0a220dbc2728119107e0a6c41540598506088c10e860b057a272c06d80590fda046c0728d2b022e0dbc0818b6a822f2d1c529410387062cd40ff8af480b3088c0eb82bd05060c343558667043a036c113811b045634ac08b880d0506040c4cd880900b2201208bc6ad0cde1aac34b8667022d040e1e882270d8e040c43b40db844e218442187cf10de190428f80db07e5043e0018223013a018c4e58283044e124c4cd82ef0542089c08787db109a229c41388a5023b1904470889e813b079c0018223043a018c15e89cb0506089c04e860b13aa103c416830d0d561ab433386970cde0474113810b07ae20f42ed880d01022bd41b5814a823b089c41682bd044e046c085822b1a5620cc08e836d06d611ca08ec227023a1fdc08bc0e50296045c134836f03fe2cd208ec8750fea040e28f811701b70dbc288409d844e01be44b83d7114d018e0f380630006333c037822309020b7422e848105ba272c1138559064a04941d784cb08da144c2178177058a09d42aa864e80df120411182dd044e156424983af00d2132c21780a280c7000c11189cb05fa089c031869f022a02c40c3813f0f39018e17b85c9075e333a001c1e7000606b4031822303ca087405f810302520a7c04e8643024a051c08e815706260fa406d806e823b04742634129801202fc0458091012a06b4113817f098e05742058129062606f45cd410380060554081811d84321e7421184468207024404a833c8183156433885e4813b08dc0b3812d0bb213ec15c406f8662227a031c003044e24ea001c1e70a4e000c03182230536190c10e80bf018202745c083b119ea0ac4037409d818202fc113809d037a059a04ec147024a027467a8c94813b0b342ac406f89e21562031c00303ce088c0f2821d017e030414f806f04e6131c03180938762) (ReplayFast.packedGroup 6 0x14340eb403580ce089c2db821f19ea14e4112808d003200d41d6850d0a160f0c17585b100bd00d603385b7006a01ae1c58446806b089c29c806b013200d42db8623043e33d4112808d0c9200640a884ab0a12053c02f85d7084e0de404283c303860cc40cb889e80cf089c0c185830b0a161c05481ab00cd062626485f90a0e06240be42098c0e1b420ebc2f703ad07ee67d822883ef07dc3f182850fb107de148828b10f907ce10a822883d717141a941138b82044c0f1824f0175044e128837c808b32140f1804514d1007e00f811283c3007c29b4173803e05ca0b8c01f02e1077e00f849a8233007c08c411d803e04720e8c01f09fd028600f80a08247007c09141c7803e11a20e2c01f0881070e00f82ca813b007c04e40d9803e0362055c01f0155070600f845e836f007c17041b1803e15ea0d2c01f0d29068600f8500833f007c2b9419d803e0da20cdc01f0aa9064600f85228223007c088413f803e04fa063c01f018d00c600f80308313007c1604183803e06820c0c01f08d505a600f83a082cb007c1de415d803e1192026c01f0099055600f843a829b007c0c04149803e0692083c01f033903ee07d843f087223ea07dc433100d03c612e81e281db007c69d80b90621022612183ca810f08442684083803e27340ae846080ef007c0a6405799f601dc0b2404194ba0dbc5a84039838634a2001c01f0005009612a824104ae2c9a00fc1b1003d008e33f86d90111007e01c8025003e0ca40838231099e0cfc2a2818312aa008c4978939001a24ac260824f03961a0432d8041072224ac0838231125e0c1418481f302aa03ec49b4025820e007c267830506120cfc2a2800d004a07cc0208965137207f432640419372067a012c107003e060c2678545065208c4182818903220c0c0aa8169004a206c4af899302920bbc4c44025820e133c2a2818300ae020c340865b09820e440128305061201044ef8967028a26d408789c11a6a276a020c0830cf61b04083818300820e9c08384cf0a8a25e419f800f0c4e06444b88467073a25d4200819a8083032412780830d0218242608107099e0cfc0078183004a021c0208627032211640768a1708ce05141ce80f108022842076c3a7020d015e1c88025010e041c11881b7060a0c244cb89e112fa093c06481c70cf61a04304865b02aa28b40a289b501da015c4e88d35143505561d7810681f726d40a28950803f007c1918106803f007c01cc93306de26b200fc10702aa041c01e8039126a007a01cc99706de24ba00fc1c5003e021c0db80fb0382093c06481cb0d0600e426a836f12b6251449b8541064e13bc33c4039820e00e4043897d12aa286c4e8804103fe11620e2c4c11a5d070649c836f13c103ee00780fa8363134c083c1b106c6041a0d8c95506c2041a0cfc1c5040619320b9c4c909b2064c2094143859e0f12059ca8f06de02ca098c43d00c5044e14d83350aa903e64b7858a8187181c109409d8c320272057c4f7041d004e1138012815b0c1409840ab835a0a2204ec625022501d60b9860f0c21016e02d8bfd06b62ae202dc35906de2ac2022c3ff14c9004e10e814309ee02bc02280130a1e1a64266401399ea0bf402284f7103232e4138893500b6000c0fb800d002609e407c4045843a13dc057809d008a016c67a81f719720034009801700ea333405583250d3e08ec0f080c305fa0adc0f440ab89ee07dc00b800d19ea02bc04e89350286011402d81c10a1e04d411d80ab0362216424640ab89623334001847901561f4c1328677109902760a181c100b602b428781d3126a13dc0e0821d03ee32e409a8013002e000c04e827e815b01140568270818708840d88cf50185050e02289a9015b132c10c4045843a011428b807719ea09c426583b509ee07dc00680450a2e152c67a81fb00b607ac116819f036202b40f482f703a20b7423c88a7111a1c0c43886a70a3e082204ecc5102fa077c11d4045808a027422681431972016c2ea86bb09ee07dc0098935001a03e62ea860109b633340f4409d80b6050c094859300b633d40228cb905d213dc0fb807503f603e40a18129001a33340f481df00ee1bec10b850f046e34ac12c809c846f0bf413e421789ee07040be823508ed050e02d89350005011602d8045060e000c02d85ff0b5101ce0dd820508950116223893509ee07dc00b800d0c1604d403b81fb00b603e436e8143077a08ec63684ab167a315c31f804500e606c40018259113e0a1c17d414380ea17fc27b81c10c52163c0a1841e83f713dc10b821d19ea07ec0fb83bf13a9085e10e8216845b13dc1078858842f33d40d684f70382145c6798935141e00340098859062209b2109c9350a42153c108813480b7087435984c904e2016c67784d080b70704264864309ee17bc02d82b307f213440fb800d002e315c63d829b03d1080626581390365066657f8b77040219a20a1c50f013e0c52071c9bf10dd03060718b88817b132c34540b394d60d8452f405f85e2030202ec52f0786066402e84a7096612bc34a84af094e144c26e84b10c920c7a02ec2170a5e0f0c1a18219094e0f1c0518c59086e02cc26e8199096612c4257805d13f6185c109805f017a15142c0405f827a31942c0805f028605141b7868d15ce164417b40bd80be0dbc56d8a97072e07fc087405f95d2))) (q (q (ReplayFast.packedGroup 6 0x3b2001c0030136216c10c4077883a0052001c0030f7201dc09c8470813701dc001809b027203e204dc0030f72026c14d807a8137000c03b80b7082a000c03b82290422026c04e819f0431026e0f384e30a6209442014077853a113414e843d062e08640f384cb0532000c03b80d3064a145c1388233002203a203bc31d04360c5c10c81e7028e0a6414e80770d7a08c403180c30389024e030837706ea128422881d5150d000e001809b00ee181c0a380870446004c04981c1056a2d9c2ac409b8006132404d8abd037a0344091409b8006132417e89cb03ca088c08186070a0e021c0498c39001216bc14f8b67013603d40f786c7008212640728492820701dc00140d381a60a7403d40d38996058418b864719460ebc174829907d206040f3850d0446049420a40ab829e178204dc1c10339004633883b10021006e24182f28003040c000864300361ee44008485013608a43ef853319f6076c0ec81e50155006e2868019011214a40698151006a1424281801b18a60644214844681a7022429480190a12140c06940c7855a0bc2008c01106de046203ec1bf0a0e01f406386ae81bb037469441518a12140c10281b0829f0004088414b895212d427a835082871e6c1ed880c802b0d1c1a484b1002904f611187d2822731744ac842504ee07741fe86e10c0502ee08980bb04ba04f200dc01b00021b12017c3ff005d04fe113820080b3150c02c413d848e097c593413581ce2e241338c088177078c05d82450225029e05383db17f504ce265853b0a7205742bc40ad8baa17140564017997233cc09a85d5002e07aa098c7ef004f0b943ee829310250086013898314ee008457c407f8c8601fc0a4412d82221782095c58903e1036e40084070f5902ae32189d70156036c64e41198cd206640fe8203161503561e1814301aa1a6a011c02309710406020862f04b609145bd40cf99f608a4067850f053a079c2bc80570c0e021c302854d0a9e03d40808133086e11241154101875a113409840cf8c0e141c00c81fb184606140c383c9078a14bc2d281390bd61b342248356805b17bc0164067819e17cc30580090bfe019c2e683af088e04140e88356819f143c28385f30c1600242ff80670b8a11fc28681010c0a0bd44d88c63172207cc11a80cf0701019e1d7860500ce033c10c40678a1e141c033860b001218142a987d28203040430285bd0231048e0d980888233019c305815f05290426226843d1569019e302810100ce2ad2080c5ff0c0a16a207cc4710f7103ae07580f501cd03c628b8589036e04a2077c31b0491039e52d836f169100ce1e3814a805b17e40a44027805a009c0198a3a81bf037c04a86de81bf29cc4858a5281bb318c1a784dd03510236269808c8037006c1894085845e140c28484b1010a154a069c20502c9033e226864b0b5102fe5e58b2503fe2e92055c6230b0e0742050c18d030a065428d813e805f00bc05040a78f3e14ac3de40a189721a04304867b0d82099c07780e708ea317a04ac25b01e1024e049854f0ac5024e303854f0b56190c14d823b01ba005c0e340878c0a17e42f786070992006c0a48183102e024c0b780870a9e062c07c82e7110208a2043c0010036181c302809302de31540508095010d02863038009099217bc2fc854d089a321c091842d03c1025600085ef0bf2006c10e84c90292060c40b8caf0141021e2f785f90036052430384c90306021c302809302de00040e78c55012a08a40d7832110b610ac21b8655013102562f785f90036052430384c90306021c5f88605012605bc0e78c5318aa000410a8533110a086c14f87d30d8614941cd4093800217bc2fc801b0292060c2648093102d00de05f80aa803715242648579000315c42f786070012000428182050305000630380090bde18142b785710c86178c09e801b033a052408c844505da0e7c2c2820500fe12b41f084e9198a08e44fb8851019e025400081cf006e05ba04ac0d3014e0252067c147199605ba04ac0950076033a053c4350666025401d826f108a029c1fb8bdd178a2e7412082f8819f30440678b9503fa2f02069c24d06e22ffc06f8285116a10241fa8c0c800300041268bff1832303c60a839917a1000660d8c2f173e311461f8bdf178e12fc00040958b4e0cb442281f701bd006e30380090c0a15bc2b880f903de04240d68817012a006c68780d301ae04bc01e820a81f3081c0bc81a281af0034095405180a21bba062c0510dad02e62fe85f10291026e2ea86b481331e8c1ed886e812f1714102829e811f0cac3d64067886216f421e405f91ce0f643d84035844e006401a806700be15bc28180858bde05ca033c03500be19242d581690b66132411380190ade064c0d2405f822200d2027c2db0ff900d60a385390c92089c0468097009e00d40aa805f0766035c14d80f918da08ec19880c5020204f42018531192202ca02fc1550c6e017c032c29b06a5017e2dc85890475013e10f8649044e07942ee80d7035500d610f8cf50a7208940468649044e019c31185b7006a021404781ab0a1a142c3ce805f009e01940968098811f021401a8067044e16dc311821f19ea14e4112808d0c921e741a584a709621eb4286808f00be053c05c84270133089c00c82f102b606841b34085844e08940424035844e089401a80858136) (ReplayFast.packedGroup 6 0x88c1d4836f09ca00140988ab4802b00941d38021004e051c00d801f0052000458b8015092500a601283a70002008400980270036007c249884d002a0302010c0250042009e2868ca2804b009400d80270002328c07b844c804f328c1d38505044e000400f84cb039a14a420383c70a3601740508691016a09e40d381e8804b01a400f84cb0ad60c9401081b30925008e3fe839501e604da00dc01b0a7214ec0ae86330a7614e40ae8001005a179c26f81e88037006c010c01f0829006e00f84cb09ae006c0b886d1005a11340f784928037051c4e58ca30036344c0a384cb1946004c00086d100c6059c03e843c8037088c00d401f80020cdc05d801f004208240804021804a039c130824b16f1007e1138019000214e429d801f02ba04cc0428632803f000405d822719460e9c1d88505007a0064265801f00420f1c1878079088500860008bcf19461434197801f00022f3c05d815302b200c410f80dd03d1007e0008bcf01761f14161822719460e9c1d8850d007a006426580d5065e056410f809a80370ebc1138607046218f400d4015800218fc1e380a300aa18a407f827b0279001e11388db044e009a002cca3075e0e9c1d883910002007c19b80df15e200840028015098a072c340800700522a4c0ff802280532bc426281cb0cf61ae4014802f03fe2a640a2841905461f0c54a837b151500be087814515322ee41db802b96fa07a2014ca6914ae2ee427783b706ba01dc532402395ba298c20c866a800f328c1d8833715e2000406f8021003e001400a84c5039619f4329867f0db21a0432d8609075e0e9c1c8802316fa01dc022802f005229945598ae1150e001c571859d09aa0f6c2734029800214fc01482a300ae039a014cab710422baa011c4f700260ebc1d384cb061e00ca00acca3075e0e9c1c88aed03c62b7c0a282a300c20b7c57281ff083a2a741918015015e00341e7400588c6008465183b1066e2bc400f83af074e00140118add0832298a011c0450002037c26281cb0cf61ae4349839100c2008c20c8ad300d60ee45dc837706ea2a64274844f0d62038415080531551008e030800101be13140e5867b0d720e440738a6914c20ee41bb8375094611bc07e859d14d5001665183b1066e2bc400080df004213140e5867b0d72007c1d783a7072200ac0178061000a29a45328a6108a20dca002c061064e13140e586810c1219ec35c8685036a00040148005156e253c5698ae10772032c62f802300b20ddc3288047028216642cd84eb00920142002c4c5028a0a8c33084c3016e2b3c002820303fe0ee45608a95096e081c1068092805f2b74531802f15b100ae65183b1066e2bc400080df004213140e58681003e0ebc1d3839100562b7453181450f86130c55281ff01c22a4c38684f70d621242015caf10002037c26281cb0cf61ae4342806100be0194035803501ce29541dc802b02ea012c5dc8041040e09ac52b84b714b101ae35c8685156e2a241dc804b06ea09ac22780e1155101965698a61028a0b7c3e1820303fe2a8c55f8a910552124202fc061098a000406f805f15a629840a282df0f86080c0ff8aa3157e07b4548405f80c20f7457880df098a072c33f86d90d02182433d86b900be2adc4a78a6900520ee41bb8375094613ac27684550ad21a942cc859b0189017e0308af101be13140e5867f0db219ec35c803501ce0ee41bb84a300af2084535403580c22bc406f84c503961a04367814505be1f0c01a80e1089e11ea01ac0df01920ee402b88988043328c19b800101be007c1d783a714f6294c54082a314fa000403a848f03d1007e26581610646328c1d88a51147600045208af1075e29340688a390832003c52784c504ba072c33f86d9104214f44488359083a291a00bc1ef029900460f780b88007111c55a4001802208640018539089a066c1128001002e182c17885d9043e07d400f85d70b5a15dc1c481e503ce089c24380a9082e0bac06140178042113400b4021802e000400180110a7208940f38227003200d40a885b3003e066c17882af0bbe0a8402f80210f3a14c420184e3083a094469884bb109a19ec1c782d080bf111c00bc0110431000600881e70a6208642ac800104c6216c20140018006089c00c80170a1614e40088505012e188c29d8001044a156415f83ed0432079403581cc802f000400183550ff618cc00881e7044e1e7429885590806098c00b86710f420f6442440178006087c37986348003005c00180110a7214ec11282270032000428685030a12021c64c809d012e0a7c2e785f302260fac093805e802f000c03285090a06004410f85390a76089411380190ab2005c0568b6680cb00442ac8003044a0b72008c00319461414265833f001a0fc4007850d02c2344c11380ab0372079c00880d3087a0e1c03140118006143429c853b044a079c226885b00ca0bdc08d80111099034e001853b044e006409640d194722924528802f1475032651f8a8b03fe29c2055c0030192051c2658ca31a2605842868505102205bc05581e50006089404b82f10b8e0a7a055c0030a76089c00c80aa8193000c0a384cb0a72079c11381611a2605bc0e4809d017a146c226801f0b66030e08d81cc816f198429680c9154d027600182270002113204bc0030a7214ec11282270032025c0c1409b81ae)) (q (ReplayFast.packedGroup 5 0x3c1118009195e151c2c482f7002204a2007c00f1946006a007c223052e000a004c013001e088c0018009195e0012004c00f035a088c0048003059200842c480b119ae041408f801c801f004c00782230012000c00282950162162432185b9074a15c42148016801f003c009c00304460a1a007c0130162088c0048227001e0c940e9813f003d004e1118003000b089c36440038c26134c3098013004604246518003075e089c09c84d713960bf41138c07007a0ce4052800501c20f8c19d802b01fe028a001c4d70006272c17e82270726132c0908139014a0cdc07080048047051c30940138c26051c3098ca30446272c0118013075e198c687804310f62d9a011c22701c6335c0754021844e0f340b5829118cd000e07d8002803f0b7408a8558803701ec11380f0802b002c00a400f8a2e002e000800f044e006400584d9087a089c000800f0032002c26c8ab5044a0a52005c00b044e0064282814b0111003e005879d0036143428581610a7214ec007815509a60092007c01b015214ec112801b0a1a02f41d78147001e00fc603400f8a1a089c00580bd080e0e54007800103d20fe42e180230aba03dc3dd855f0399006e651800b044e0064000808901b614a467d83c9016a006c1aa87fb07c203340bd844c8037002c0448529044e036c0ab80190296142432285d300e60522007c0290729002e046801b003e00045be86d5019a0c8c19b800b001e172c012401b8002058c01089d70842138429482270032000400d850b0106113200fc0010a1a328c0138529019a17ec00f40278a1a328c00080cd004214242d0847d0305008601080268053013c1d540278002058a010c21f00422df41b280550de608fa010c02709a6087c000802103d1009e10f8001019a00864eb836516fa14a421281b10a762df42948225043e05240638054803f087c694401b89c2000429c853b043e00e200ac0151002023c1d385070032132c00084d3066e001400d8553082a11340a180df021a0254000836f0269006e269854f054e0d44175805c802b1ee419b84d3004a344c00d814700d2132c51b817704e202646718015014e0f8c171401b8a2e0ebc2658a37028e01a419b81c918b21ee200ac069099605dc28b83af0036323c1d88271146e007c62c81c9007a34e400a401f861618840b680bf0ac21b0a00dc517075e132c0bb8a3700d2006c1478ce303f1006e265806904e2145c1d783b1002a1a7c51b82e3099600043dc83c718b2063c0c3811703d203bc0264015866e001600f8025004e01bc01280010036007c2658507000a22a43b28552800b005401280210b2e007c000801b004e) (q (ReplayFast.packedGroup 4 0x5c00a80030a0e143c00880190686001c01180010ade1132000c017002a000c00885070a1e00641a1800f068a191c00e8023083a000403383bb13560f0417680070846004c00f860d0ab60c6406c8107027600340368c068033000400a80170006002c0088cfb001200843238c9d0049005600180110032005c28785070002005400d40198892008a001c0030016006408880010c26100c12e825f0a6200ec0594025889a008e00182188023002c008401f8002019c17440178016005a00ac00b0ade17bc00f80208007000c00a4005800a01fa010c003019d007e0028188803b001408e401b800a154a00cc0030829005e0018800802700140dd401180061ee2007c005013d00260018228800f05f4002c0190007000400183d700060e44044800519ae088c00480070045002600183910112001466b808b0122089c111800f0012275c09585bf0045002600183910112001466b808b0122089c55e822300e204bc0ef817f0011003e00183910112001466b8227157a088c01b8587020a0d14004c5bf00b5001600283d7000500160018391044e088c085883d0102001401185bf195a006a002c00307220014520836319462c4a002c227000620341c88223105a0a4403740038446001414a8002800b000c11182870006002411180048013) (ReplayFast.packedGroup 0 0x5c00a80030002002c00480110032008c2878343001e14cc002844c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17829 : (runProg 6 (evenMask 217) (s17829,get4 s17829 0) p17829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h36 h40 h48 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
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
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17829 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5035 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1084,Z6555,Z1084,Z1084⟩,⟨Z2143,Z7674,Z2143,Z2143⟩,(R u118 Z3218 118)⟩,⟨⟨Z267,(R Z5519 u90 90),Z267,Z267⟩,⟨Z1393,(R Z6760 u68 68),Z1393,Z1393⟩,Z2383,Z3495⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6921,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2745 113),Z3874⟩,⟨⟨(R u15 Z741 15),(R Z6092 u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1905,(R Z7224 u116 116),Z1905,Z1905⟩,(R u63 Z3025 63),(R (R Z4634 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5103 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1216 88),Z6655,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2223,Z7729,Z2223,Z2223⟩,(R u127 Z3252 127)⟩,⟨⟨Z300,(R (R Z5569 u90 90) u106 106),Z300,Z300⟩,⟨Z1447,(R Z6808 u68 68),Z1447,Z1447⟩,(R u49 Z2514 49),Z3595⟩,⟨⟨(R u15 Z622 15),Z5911,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1655,Z7027,Z1655,Z1655⟩,(R u63 Z2821 63),Z4006⟩,⟨⟨(R u15 Z759 15),Z6190,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1937 40),(R Z7284 u116 116),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3092,(R (R Z4785 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5189 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1289,(R Z6719 u68 68),Z1289,Z1289⟩,⟨Z2258,Z7836,Z2258,Z2258⟩,(R u63 Z3273 63)⟩,⟨⟨(R u88 Z393 88),(R (R Z5676 u48 48) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1502,(R Z6833 u68 68),Z1502,Z1502⟩,(R u49 Z2545 49),Z3697⟩,⟨⟨Z682,(R Z5994 u68 68),Z682,Z682⟩,⟨(R Z1763 u106 106),Z7106,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u49 Z2921 49),Z4186⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6298,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2022,Z7449,Z2022,Z2022⟩,(R Z3123 u116 116),(R Z4912 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1305,(R Z6739 u68 68),Z1305,Z1305⟩,Z2342,Z3417⟩,⟨⟨(R u65 Z452 65),Z5750,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1518,(R Z6870 u68 68),Z1518,Z1518⟩,(R u113 Z2636 113),Z3829⟩,⟨⟨Z715,Z6034,Z715,Z715⟩,⟨(R u40 (R u36 Z1830 36) 40),Z7159,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,Z2984,(R Z4374 u90 90)⟩,⟨⟨Z969,(R Z6438 u116 116),Z969,Z969⟩,⟨Z2104,Z7626,Z2104,Z2104⟩,Z3175,(R Z4980 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1151 u24 24),Z6566,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2147,(R Z7686 u116 116),Z2147,Z2147⟩,Z3222⟩,⟨⟨Z272,(R Z5533 u90 90),Z272,Z272⟩,⟨Z1398,(R Z6775 u68 68),Z1398,Z1398⟩,(R (R Z2396 u106 106) u112 112),Z3517⟩,⟨⟨(R u79 Z557 79),(R (R Z5857 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6942,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u118 Z2790 118),Z3881⟩,⟨⟨(R u79 Z745 79),Z6126,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1919,(R Z7235 u116 116),Z1919,Z1919⟩,(R u127 Z3051 127),(R (R Z4678 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5114 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z6679 u116 116),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2237,Z7754,Z2237,Z2237⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1478,(R Z6814 u68 68),Z1478,Z1478⟩,(R u113 Z2526 113),Z3615⟩,⟨⟨(R u79 Z645 79),(R Z5943 u116 116),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7041,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2840 127),Z4038⟩,⟨⟨(R u15 Z764 15),Z6210,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1957,Z7296,Z1957,Z1957⟩,Z3100,(R (R Z4855 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5331 u86 86) u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1293,(R Z6725 u68 68),Z1293,Z1293⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z7847 u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5694 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1506,(R Z6843 u68 68),Z1506,Z1506⟩,(R u118 (R u113 Z2572 113) 118),Z3741⟩,⟨⟨Z691,(R Z6007 u68 68),Z691,Z691⟩,⟨(R Z1813 u100 100),(R Z7115 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2940 113),(R Z4270 u86 86)⟩,⟨⟨(R Z887 u20 20),Z6311,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2028 u104 104),(R Z7480 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3137 63),(R (R (R Z4917 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5398 u86 86) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1309,(R Z6744 u68 68),Z1309,Z1309⟩,Z2347,Z3437⟩,⟨⟨Z475,(R (R Z5803 u48 48) u112 112),Z475,Z475⟩,⟨Z1530,(R (R Z6875 u68 68) u116 116),Z1530,Z1530⟩,Z2700,Z3847⟩,⟨⟨Z719,Z6058,Z719,Z719⟩,⟨(R u36 Z1834 36),Z7166,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2989,(R Z4418 u90 90)⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z6483 u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z2121,Z7637,Z2121,Z2121⟩,(R Z3199 u54 54),(R (R (R Z4998 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1159 88),Z6606,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2151,Z7693,Z2151,Z2151⟩,(R u63 Z3239 63)⟩,⟨⟨Z284,(R Z5540 u90 90),Z284,Z284⟩,⟨Z1406,(R Z6784 u68 68),Z1406,Z1406⟩,(R u63 (R u15 Z2417 15) 63),Z3538⟩,⟨⟨Z581,(R (R Z5864 u48 48) u112 112),Z581,Z581⟩,⟨Z1629,Z6971,Z1629,Z1629⟩,(R u118 Z2800 118),(R Z3911 u86 86)⟩,⟨⟨(R u79 Z749 79),Z6139,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1924,(R Z7245 u116 116),Z1924,Z1924⟩,(R u127 Z3062 127),Z4706⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5147,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1259,(R Z6692 u116 116),Z1259,Z1259⟩,⟨Z2242,(R Z7760 u116 116),Z2242,Z2242⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z335 79),(R (R Z5621 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1491,(R Z6820 u68 68),Z1491,Z1491⟩,(R u113 Z2531 113),Z3620⟩,⟨⟨(R u79 Z656 79),(R Z5959 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7050 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2850 127),(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u79 Z792 79),Z6230,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u118 Z1969 118),Z7423,(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3110,(R (R (R Z4885 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5339 u86 86) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1297,(R Z6730 u68 68),Z1297,Z1297⟩,Z2300,Z3317⟩,⟨⟨(R u65 Z434 65),Z5723,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1510,(R Z6851 u68 68),Z1510,Z1510⟩,(R u113 Z2576 113),Z3756⟩,⟨⟨Z702,(R Z6014 u68 68),Z702,Z702⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z7125 u116 116),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,(R u113 Z2952 113),(R (R (R Z4298 u48 48) u86 86) u112 112)⟩,⟨⟨Z917,(R Z6338 u116 116),Z917,Z917⟩,⟨(R u40 (R u36 Z2036 36) 40),Z7583,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R u127 Z3152 127),(R (R (R Z4962 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5427 u48 48) u90 90) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1366,(R Z6751 u68 68),Z1366,Z1366⟩,Z2355,Z3458⟩,⟨⟨Z484,(R (R Z5824 u48 48) u112 112),Z484,Z484⟩,⟨(R (R Z1548 u86 86) u90 90),Z6884,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u118 (R u113 Z2727 113) 118),Z3860⟩,⟨⟨Z723,Z6070,Z723,Z723⟩,⟨(R u36 Z1838 36),Z7191,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z3002,Z4466⟩,⟨⟨Z1048,(R Z6524 u116 116),Z1048,Z1048⟩,⟨(R Z2134 u106 106),Z7643,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3210,(R Z5010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5081 u86 86) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,Z6615,Z1181,Z1181⟩,⟨Z2155,Z7718,Z2155,Z2155⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z296 u86 86),(R (R Z5559 u90 90) u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u84 Z1425 84),(R Z6789 u68 68),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u127 (R u79 Z2446 79) 127),Z3575⟩,⟨⟨Z590,Z5883,Z590,Z590⟩,⟨(R u88 Z1646 88),Z6987,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u118 (R Z2804 u86 86) 118),Z3978⟩,⟨⟨(R u79 Z754 79),(R Z6159 u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1929,Z7256,Z1929,Z1929⟩,Z3075,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5179 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1283 u90 90),(R Z6713 u68 68),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u36 Z2251 36),(R Z7788 u116 116),(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R u63 Z3266 63)⟩,⟨⟨Z349,(R (R Z5643 u48 48) u112 112),Z349,Z349⟩,⟨Z1497,(R (R Z6826 u68 68) u116 116),Z1497,Z1497⟩,(R u113 Z2538 113),Z3661⟩,⟨⟨(R u79 Z660 79),(R Z5978 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1757,Z7096,Z1757,Z1757⟩,(R u118 (R u88 Z2889 88) 118),Z4142⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6254,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1978 40),Z7439,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R Z3119 u116 116),(R (R Z4898 u48 48) u112 112)⟩⟩,⟨⟨⟨Z152,(R (R (R Z5359 u48 48) u86 86) u112 112),Z152,Z152⟩,⟨Z1301,(R Z6735 u68 68),Z1301,Z1301⟩,Z2326,Z3372⟩,⟨⟨(R u65 Z446 65),(R (R Z5743 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1514,(R Z6857 u68 68),Z1514,Z1514⟩,(R u113 Z2632 113),Z3773⟩,⟨⟨Z709,(R (R Z6020 u68 68) u116 116),Z709,Z709⟩,⟨(R u40 (R u36 Z1824 36) 40),Z7133,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,(R u113 Z2958 113),(R Z4308 u86 86)⟩,⟨⟨(R u84 Z949 84),Z6411,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z7594 u116 116),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,(R u127 Z3163 127),(R (R (R Z4972 u76 76) u90 90) u106 106)⟩⟩,⟨⟨⟨Z244,(R Z5489 u106 106),Z244,Z244⟩,⟨Z1388,(R Z6755 u68 68),Z1388,Z1388⟩,Z2367,Z3467⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5834 u48 48) u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1553,Z6907,Z1553,Z1553⟩,(R u113 Z2738 113),Z3864⟩,⟨⟨(R u15 Z730 15),Z6086,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1896,Z7215,Z1896,Z1896⟩,(R (R Z3015 u90 90) u106 106),Z4534⟩,⟨⟨(R Z1074 u86 86),Z6539,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2139,(R Z7649 u116 116),Z2139,Z2139⟩,(R u118 Z3214 118),(R Z5027 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5037 u76 76) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1093,(R Z6558 u116 116),Z1093,Z1093⟩,⟨Z2144,Z7677,Z2144,Z2144⟩,Z3219⟩,⟨⟨Z268,(R Z5521 u90 90),Z268,Z268⟩,⟨Z1394,(R (R Z6761 u68 68) u116 116),Z1394,Z1394⟩,Z2384,Z3496⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6933,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u118 Z2781 118),Z3875⟩,⟨⟨(R u79 Z742 79),Z6102,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1906,Z7226,Z1906,Z1906⟩,(R u127 Z3045 127),(R (R Z4636 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5104 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z6662 u116 116),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2224,Z7736,Z2224,Z2224⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5573 u48 48) u90 90) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1452,(R Z6809 u68 68),Z1452,Z1452⟩,(R u49 Z2518 49),Z3596⟩,⟨⟨(R u15 Z630 15),Z5915,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7028 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z2826 63),Z4014⟩,⟨⟨(R u15 Z760 15),Z6194,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1939 40),Z7286,(R u40 Z1939 40),(R u40 Z1939 40)⟩,Z3093,(R (R (R Z4795 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1290,(R Z6720 u68 68),Z1290,Z1290⟩,⟨(R u36 Z2262 36),Z7839,(R u36 Z2262 36),(R u36 Z2262 36)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z5683 u48 48) u112 112),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1503,(R Z6834 u68 68),Z1503,Z1503⟩,(R u49 Z2549 49),Z3701⟩,⟨⟨Z688,(R Z5995 u68 68),Z688,Z688⟩,⟨Z1808,Z7107,Z1808,Z1808⟩,(R u49 Z2929 49),(R (R Z4258 u86 86) u90 90)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6306,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2024 u104 104),(R Z7450 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3124,(R Z4913 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5372 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1306,(R Z6740 u68 68),Z1306,Z1306⟩,Z2343,Z3418⟩,⟨⟨Z459,(R (R Z5792 u48 48) u112 112),Z459,Z459⟩,⟨Z1519,(R (R Z6871 u68 68) u116 116),Z1519,Z1519⟩,(R Z2645 u116 116),Z3830⟩,⟨⟨Z716,Z6038,Z716,Z716⟩,⟨(R u40 (R u36 Z1831 36) 40),Z7162,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,Z2986,(R Z4402 u90 90)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z6439 u116 116),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2107,(R Z7631 u116 116),Z2107,Z2107⟩,Z3177,(R (R Z4984 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5050 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1153 u24 24),(R Z6590 u116 116),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2148,Z7689,Z2148,Z2148⟩,(R u118 Z3223 118)⟩,⟨⟨Z275,(R (R Z5535 u90 90) u106 106),Z275,Z275⟩,⟨Z1400,(R Z6780 u68 68),Z1400,Z1400⟩,(R (R Z2397 u106 106) u112 112),Z3521⟩,⟨⟨(R Z562 u76 76),(R (R Z5858 u48 48) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1606,(R Z6943 u116 116),Z1606,Z1606⟩,(R u118 Z2791 118),Z3885⟩,⟨⟨(R u79 Z746 79),Z6130,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1920,Z7237,Z1920,Z1920⟩,(R u127 Z3056 127),(R (R Z4680 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5123 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,(R Z6680 u116 116),Z1235,Z1235⟩,⟨Z2238,Z7755,Z2238,Z2238⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1479,(R (R Z6815 u68 68) u116 116),Z1479,Z1479⟩,(R u113 Z2527 113),Z3616⟩,⟨⟨(R u79 Z646 79),(R Z5954 u68 68),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7042,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2846 127),Z4042⟩,⟨⟨(R u15 Z766 15),Z6218,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u118 Z1958 118),Z7321,(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3101,(R Z4869 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1294,(R Z6726 u68 68),Z1294,Z1294⟩,(R (R (R Z2293 u76 76) u100 100) u112 112),(R u127 Z3297 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5702 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1507,(R (R Z6845 u68 68) u116 116),Z1507,Z1507⟩,(R u118 (R u113 Z2573 113) 118),Z3745⟩,⟨⟨Z692,(R Z6011 u68 68),Z692,Z692⟩,⟨(R Z1814 u100 100),Z7117,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2943 113),(R (R Z4286 u86 86) u106 106)⟩,⟨⟨(R Z888 u20 20),Z6314,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 (R u36 Z2031 36) 40),Z7485,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,(R u63 Z3139 63),(R (R (R Z4938 u76 76) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R (R Z6745 u68 68) u116 116),Z1343,Z1343⟩,Z2348,Z3451⟩,⟨⟨Z478,(R (R Z5807 u48 48) u112 112),Z478,Z478⟩,⟨Z1536,(R (R Z6878 u68 68) u116 116),Z1536,Z1536⟩,(R u49 Z2712 49),Z3848⟩,⟨⟨Z720,Z6062,Z720,Z720⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z7167 u116 116),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,Z2990,Z4426⟩,⟨⟨Z1023,(R Z6484 u116 116),Z1023,Z1023⟩,⟨(R Z2130 u106 106),Z7638,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3200,(R Z5003 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5054 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1161 88),Z6607,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2152,(R Z7694 u116 116),Z2152,Z2152⟩,(R u63 Z3242 63)⟩,⟨⟨Z286,(R Z5541 u90 90),Z286,Z286⟩,⟨Z1407,(R Z6785 u68 68),Z1407,Z1407⟩,(R u63 (R u15 Z2420 15) 63),Z3553⟩,⟨⟨Z585,(R (R Z5865 u48 48) u112 112),Z585,Z585⟩,⟨(R Z1630 u24 24),Z6972,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u118 (R Z2801 u86 86) 118),Z3955⟩,⟨⟨(R u79 Z750 79),Z6154,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1925 40),Z7247,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u127 Z3063 127),(R (R Z4710 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5161 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1260,(R Z6706 u116 116),Z1260,Z1260⟩,⟨(R u36 Z2244 36),Z7762,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5628 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1494,(R Z6823 u68 68),Z1494,Z1494⟩,(R u113 Z2533 113),Z3632⟩,⟨⟨(R u79 Z657 79),(R Z5962 u68 68),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,Z7052,Z1712,Z1712⟩,(R u127 Z2852 127),(R (R Z4066 u76 76) u90 90)⟩,⟨⟨Z811,Z6242,Z811,Z811⟩,⟨(R u118 Z1970 118),(R Z7431 u116 116),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3113,Z4889⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5346 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1298,(R Z6731 u68 68),Z1298,Z1298⟩,Z2312,Z3320⟩,⟨⟨(R u65 Z437 65),(R (R Z5728 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1511,(R Z6852 u68 68),Z1511,Z1511⟩,(R u113 Z2577 113),Z3763⟩,⟨⟨Z703,(R Z6015 u68 68),Z703,Z703⟩,⟨(R u36 Z1821 36),Z7127,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u113 Z2953 113),(R (R (R Z4300 u48 48) u86 86) u112 112)⟩,⟨⟨Z934,(R Z6339 u116 116),Z934,Z934⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z7585 u116 116),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,(R u127 Z3153 127),(R (R Z4966 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5460 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1370,(R Z6752 u68 68),Z1370,Z1370⟩,Z2357,Z3460⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5828 u48 48) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1550 u86 86),Z6896,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u118 (R u113 Z2731 113) 118),Z3861⟩,⟨⟨(R u15 Z726 15),Z6071,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1873,Z7197,Z1873,Z1873⟩,(R Z3012 u106 106),Z4470⟩,⟨⟨(R Z1070 u86 86),Z6534,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,Z7646,Z2135,Z2135⟩,(R u118 Z3211 118),(R (R Z5022 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z6618 u116 116),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2156,Z7723,Z2156,Z2156⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z297 u86 86),(R (R (R Z5562 u48 48) u90 90) u112 112),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u84 Z1429 84),(R (R Z6790 u68 68) u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u127 (R u79 Z2447 79) 127),Z3579⟩,⟨⟨Z591,Z5895,Z591,Z591⟩,⟨(R u88 Z1647 88),Z6988,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u118 (R Z2805 u86 86) 118),(R Z3986 u86 86)⟩,⟨⟨(R u79 Z755 79),(R Z6160 u116 116),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1931,(R Z7262 u116 116),Z1931,Z1931⟩,Z3084,(R (R (R Z4747 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5183 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1285 u90 90),(R Z6714 u68 68),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2252,(R Z7795 u116 116),Z2252,Z2252⟩,(R u63 Z3268 63)⟩,⟨⟨Z353,(R (R Z5647 u48 48) u112 112),Z353,Z353⟩,⟨Z1499,(R Z6828 u68 68),Z1499,Z1499⟩,(R u113 Z2540 113),Z3665⟩,⟨⟨Z669,(R Z5986 u68 68),Z669,Z669⟩,⟨(R (R Z1759 u100 100) u106 106),Z7097,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u118 (R u88 Z2900 88) 118),Z4146⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6270,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,Z7440,Z2015,Z2015⟩,Z3120,(R (R Z4899 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5362 u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1302,(R Z6736 u68 68),Z1302,Z1302⟩,Z2329,Z3378⟩,⟨⟨(R u65 Z447 65),(R (R Z5747 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1515,(R Z6858 u68 68),Z1515,Z1515⟩,(R u113 Z2633 113),Z3774⟩,⟨⟨Z711,(R Z6026 u68 68),Z711,Z711⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z7134 u116 116),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,Z2961,(R Z4310 u86 86)⟩,⟨⟨(R u84 Z950 84),Z6418,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z7596,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,(R u127 Z3164 127),(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5510 u90 90),Z247,Z247⟩,⟨Z1389,(R Z6756 u68 68),Z1389,Z1389⟩,(R Z2370 u48 48),Z3488⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z5839 u48 48) u106 106) u112 112),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6912,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2739 113),Z3866⟩,⟨⟨(R u15 Z731 15),Z6087,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,Z7216,Z1897,Z1897⟩,(R (R Z3016 u90 90) u106 106),(R (R Z4538 u48 48) u112 112)⟩,⟨⟨Z1075,Z6546,Z1075,Z1075⟩,⟨Z2140,Z7651,Z2140,Z2140⟩,Z3215,(R Z5028 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z6559 u116 116),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2145,Z7678,Z2145,Z2145⟩,(R u118 Z3220 118)⟩,⟨⟨Z269,(R (R Z5525 u90 90) u106 106),Z269,Z269⟩,⟨Z1395,(R Z6763 u68 68),Z1395,Z1395⟩,Z2394,Z3498⟩,⟨⟨(R u79 Z555 79),(R (R Z5853 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6935,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u118 Z2782 118),Z3876⟩,⟨⟨(R u79 Z743 79),Z6106,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,Z7227,Z1911,Z1911⟩,(R u127 Z3049 127),(R (R (R Z4658 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5108 u90 90) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z6663 u116 116),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,(R Z7738 u116 116),Z2229,Z2229⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z314 15),(R (R (R Z5577 u48 48) u90 90) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1470,(R Z6810 u68 68),Z1470,Z1470⟩,(R u49 Z2524 49),Z3613⟩,⟨⟨(R u15 Z632 15),Z5939,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7033,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2834 127),Z4030⟩,⟨⟨(R u15 Z761 15),Z6198,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1955,Z7289,Z1955,Z1955⟩,Z3094,(R (R (R Z4822 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5328 u86 86) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1291,(R Z6721 u68 68),Z1291,Z1291⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z7843 u116 116),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,(R u127 Z3292 127)⟩,⟨⟨Z406,(R Z5688 u106 106),Z406,Z406⟩,⟨Z1504,(R (R Z6836 u68 68) u116 116),Z1504,Z1504⟩,(R u49 Z2550 49),Z3737⟩,⟨⟨Z689,(R Z5998 u68 68),Z689,Z689⟩,⟨Z1809,Z7108,Z1809,Z1809⟩,(R u49 Z2930 49),(R Z4262 u86 86)⟩,⟨⟨Z864,Z6307,Z864,Z864⟩,⟨(R Z2025 u104 104),Z7475,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3127 63),(R (R Z4914 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1307,(R Z6742 u68 68),Z1307,Z1307⟩,Z2344,Z3420⟩,⟨⟨Z471,(R Z5797 u106 106),Z471,Z471⟩,⟨Z1520,(R Z6873 u68 68),Z1520,Z1520⟩,(R u36 Z2664 36),Z3832⟩,⟨⟨Z717,Z6042,Z717,Z717⟩,⟨(R u36 Z1832 36),Z7163,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2987,(R (R (R Z4406 u48 48) u90 90) u112 112)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z6440 u116 116),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2108,Z7633,Z2108,Z2108⟩,Z3196,(R (R (R Z4987 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1156 88),(R Z6591 u116 116),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2149,Z7691,Z2149,Z2149⟩,Z3226⟩,⟨⟨Z277,(R (R (R Z5538 u48 48) u90 90) u112 112),Z277,Z277⟩,⟨Z1401,(R Z6782 u68 68),Z1401,Z1401⟩,(R (R Z2400 u106 106) u112 112),Z3528⟩,⟨⟨Z579,(R (R Z5859 u48 48) u112 112),Z579,Z579⟩,⟨(R Z1627 u24 24),Z6945,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u118 Z2793 118),Z3886⟩,⟨⟨(R u79 Z747 79),Z6131,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1922,Z7243,Z1922,Z1922⟩,(R u127 Z3057 127),(R (R Z4694 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5134 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1236,(R Z6690 u116 116),Z1236,Z1236⟩,⟨Z2240,Z7758,Z2240,Z2240⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5604 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1480,(R Z6817 u68 68),Z1480,Z1480⟩,(R u113 Z2529 113),Z3618⟩,⟨⟨(R u79 Z647 79),(R Z5955 u68 68),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7043,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2847 127),Z4046⟩,⟨⟨(R u79 Z786 79),(R Z6222 u116 116),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u118 Z1960 118),Z7412,(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3107,(R (R Z4872 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5336 u48 48) u86 86) u90 90) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1295,(R Z6727 u68 68),Z1295,Z1295⟩,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R u127 Z3299 127)⟩,⟨⟨(R u1 Z423 1),(R (R Z5704 u48 48) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1508,(R Z6847 u68 68),Z1508,Z1508⟩,(R u118 (R u113 Z2574 113) 118),Z3746⟩,⟨⟨Z694,(R Z6012 u68 68),Z694,Z694⟩,⟨(R Z1815 u100 100),Z7123,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2946 113),(R Z4290 u86 86)⟩,⟨⟨Z889,Z6318,Z889,Z889⟩,⟨(R u40 Z2033 40),Z7567,(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u63 Z3140 63),(R (R (R Z4945 u76 76) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1355,(R Z6747 u68 68),Z1355,Z1355⟩,Z2353,Z3452⟩,⟨⟨Z480,(R (R Z5811 u48 48) u112 112),Z480,Z480⟩,⟨Z1542,(R Z6880 u68 68),Z1542,Z1542⟩,(R u49 Z2717 49),Z3849⟩,⟨⟨Z721,Z6063,Z721,Z721⟩,⟨(R u40 (R u36 Z1836 36) 40),Z7169,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,Z2991,Z4450⟩,⟨⟨Z1025,Z6494,Z1025,Z1025⟩,⟨(R Z2131 u106 106),Z7639,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3201 u54 54),(R (R (R Z5008 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5074 u86 86) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1162 88),Z6611,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2153,Z7707,Z2153,Z2153⟩,(R u63 Z3244 63)⟩,⟨⟨Z288,(R (R Z5552 u90 90) u106 106),Z288,Z288⟩,⟨Z1410,(R Z6787 u68 68),Z1410,Z1410⟩,(R u63 (R u15 Z2421 15) 63),Z3557⟩,⟨⟨Z588,(R (R Z5870 u48 48) u112 112),Z588,Z588⟩,⟨(R Z1631 u24 24),Z6977,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u118 (R Z2802 u86 86) 118),(R (R Z3959 u48 48) u112 112)⟩,⟨⟨(R u79 Z751 79),Z6155,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1926 40),Z7253,(R u40 Z1926 40),(R u40 Z1926 40)⟩,Z3068,(R (R Z4718 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5168 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1274,(R Z6707 u116 116),Z1274,Z1274⟩,⟨Z2246,Z7765,Z2246,Z2246⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1495,(R Z6824 u68 68),Z1495,Z1495⟩,(R u113 Z2534 113),Z3637⟩,⟨⟨(R u79 Z658 79),(R Z5966 u68 68),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1723 36),(R Z7079 u116 116),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2855,(R Z4118 u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6246,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1972 u104 104),Z7434,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3116,(R (R Z4890 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5352 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1299,(R Z6732 u68 68),Z1299,Z1299⟩,Z2318,Z3325⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1512,(R (R Z6853 u68 68) u116 116),Z1512,Z1512⟩,(R u49 Z2598 49),Z3765⟩,⟨⟨Z705,(R (R Z6018 u68 68) u116 116),Z705,Z705⟩,⟨(R u36 Z1822 36),Z7131,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u113 Z2955 113),(R Z4302 u86 86)⟩,⟨⟨(R Z940 u20 20),(R Z6340 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z2040 40),Z7587,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u127 Z3154 127),(R (R Z4968 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5477 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1371,(R Z6753 u68 68),Z1371,Z1371⟩,Z2358,Z3462⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z5832 u48 48) u112 112),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6898 u116 116),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u118 (R u113 Z2732 113) 118),Z3862⟩,⟨⟨(R u15 Z727 15),Z6078,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1893,Z7198,Z1893,Z1893⟩,(R Z3013 u90 90),(R (R Z4498 u48 48) u112 112)⟩,⟨⟨(R Z1071 u86 86),Z6535,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2137,Z7647,Z2137,Z2137⟩,(R u118 Z3212 118),(R (R (R Z5025 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5087 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z6619 u116 116),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2217,(R Z7724 u116 116),Z2217,Z2217⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z298 u86 86),(R (R Z5567 u90 90) u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u84 Z1438 84),(R Z6792 u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u49 Z2510 49),Z3589⟩,⟨⟨Z618,Z5903,Z618,Z618⟩,⟨(R u88 Z1649 88),(R Z6989 u116 116),(R u88 Z1649 88),(R u88 Z1649 88)⟩,Z2806,(R Z3994 u90 90)⟩,⟨⟨(R u79 Z757 79),Z6170,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1933,Z7279,Z1933,Z1933⟩,Z3086,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5187 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1286 u90 90),(R Z6716 u68 68),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u36 Z2256 36),(R Z7809 u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u40 Z366 40),(R Z5656 u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1500,(R Z6829 u68 68),Z1500,Z1500⟩,(R u49 Z2543 49),Z3666⟩,⟨⟨Z671,(R Z5990 u68 68),Z671,Z671⟩,⟨(R (R Z1760 u100 100) u106 106),Z7102,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,Z2912,Z4158⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6282 u116 116),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2016,(R Z7441 u116 116),Z2016,Z2016⟩,(R Z3121 u116 116),(R (R Z4900 u48 48) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z5366 u86 86) u106 106),Z194,Z194⟩,⟨Z1303,(R Z6737 u68 68),Z1303,Z1303⟩,Z2338,Z3380⟩,⟨⟨(R u65 Z449 65),(R (R Z5748 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1516,(R Z6859 u68 68),Z1516,Z1516⟩,(R u113 Z2634 113),Z3794⟩,⟨⟨Z712,(R Z6027 u68 68),Z712,Z712⟩,⟨(R u36 Z1828 36),Z7136,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2965,(R (R Z4354 u48 48) u112 112)⟩,⟨⟨(R u84 Z951 84),Z6431,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2083,Z7619,Z2083,Z2083⟩,(R u127 Z3165 127),(R (R Z4976 u76 76) u90 90)⟩⟩,⟨⟨⟨Z261,(R (R Z5514 u90 90) u106 106),Z261,Z261⟩,⟨Z1390,(R Z6758 u68 68),Z1390,Z1390⟩,Z2373,Z3489⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6913,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2743 113),Z3868⟩,⟨⟨(R u15 Z732 15),(R Z6090 u116 116),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1899,Z7217,Z1899,Z1899⟩,(R (R Z3017 u90 90) u106 106),Z4550⟩,⟨⟨Z1081,Z6547,Z1081,Z1081⟩,⟨Z2141,(R Z7657 u116 116),Z2141,Z2141⟩,Z3216,(R (R Z5029 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1129,(R Z6560 u116 116),Z1129,Z1129⟩,⟨Z2146,(R Z7679 u116 116),Z2146,Z2146⟩,(R u118 Z3221 118)⟩,⟨⟨Z270,(R (R (R Z5528 u48 48) u90 90) u112 112),Z270,Z270⟩,⟨Z1397,(R Z6773 u68 68),Z1397,Z1397⟩,(R (R Z2395 u106 106) u112 112),Z3500⟩,⟨⟨(R u79 Z556 79),Z5854,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6941,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u118 Z2787 118),Z3879⟩,⟨⟨(R u79 Z744 79),Z6123,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1918,Z7233,Z1918,Z1918⟩,(R u127 Z3050 127),(R (R (R Z4660 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z6664 u116 116),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2236,Z7744,Z2236,Z2236⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z317 15),(R (R (R Z5581 u48 48) u90 90) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1471,(R Z6812 u68 68),Z1471,Z1471⟩,(R u113 Z2525 113),Z3614⟩,⟨⟨(R u15 Z634 15),(R Z5942 u116 116),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7040,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2837 127),(R (R Z4034 u48 48) u112 112)⟩,⟨⟨(R u15 Z763 15),Z6202,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u118 Z1956 118),(R Z7291 u116 116),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3096,(R (R Z4845 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5329 u86 86) u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1292,(R Z6722 u68 68),Z1292,Z1292⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z7845,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1505,(R Z6839 u68 68),Z1505,Z1505⟩,(R u49 Z2551 49),Z3739⟩,⟨⟨Z690,(R Z5999 u68 68),Z690,Z690⟩,⟨(R Z1812 u100 100),Z7112,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u49 Z2932 49),(R Z4266 u86 86)⟩,⟨⟨(R Z885 u20 20),Z6310,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2027 u104 104),Z7479,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3128 63),(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1308,(R Z6743 u68 68),Z1308,Z1308⟩,Z2345,Z3434⟩,⟨⟨Z472,(R (R (R Z5798 u48 48) u106 106) u112 112),Z472,Z472⟩,⟨Z1529,(R Z6874 u68 68),Z1529,Z1529⟩,(R Z2669 u20 20),Z3842⟩,⟨⟨Z718,Z6050,Z718,Z718⟩,⟨(R u36 Z1833 36),(R Z7164 u116 116),(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2988,(R Z4410 u90 90)⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),Z6459,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2109,Z7635,Z2109,Z2109⟩,(R Z3198 u54 54),(R Z4989 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1158 88),(R Z6592 u116 116),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2150,Z7692,Z2150,Z2150⟩,(R u63 Z3235 63)⟩,⟨⟨Z282,(R Z5539 u90 90),Z282,Z282⟩,⟨Z1404,(R Z6783 u68 68),Z1404,Z1404⟩,Z2401,Z3536⟩,⟨⟨Z580,(R (R Z5863 u48 48) u112 112),Z580,Z580⟩,⟨(R Z1628 u24 24),Z6960,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u118 Z2796 118),Z3903⟩,⟨⟨(R u79 Z748 79),Z6135,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,Z7244,Z1923,Z1923⟩,(R u127 Z3061 127),(R (R Z4696 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5144 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1247,(R Z6691 u116 116),Z1247,Z1247⟩,⟨Z2241,Z7759,Z2241,Z2241⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z334 79),Z5606,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1482,(R Z6819 u68 68),Z1482,Z1482⟩,(R u113 Z2530 113),Z3619⟩,⟨⟨(R u79 Z648 79),(R Z5958 u68 68),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7048,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2849 127),(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u79 Z787 79),(R Z6224 u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u118 Z1967 118),Z7417,(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z3109,(R (R Z4879 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5337 u86 86) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1296,(R (R Z6728 u68 68) u116 116),Z1296,Z1296⟩,Z2295,(R Z3316 u112 112)⟩,⟨⟨(R u1 Z426 1),(R (R Z5721 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1509,(R Z6850 u68 68),Z1509,Z1509⟩,(R u113 Z2575 113),Z3747⟩,⟨⟨Z695,(R Z6013 u68 68),Z695,Z695⟩,⟨Z1817,Z7124,Z1817,Z1817⟩,(R u113 Z2947 113),(R Z4294 u86 86)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6331,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u40 Z2034 40),Z7577,(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u127 Z3151 127),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1364,(R Z6749 u68 68),Z1364,Z1364⟩,Z2354,Z3456⟩,⟨⟨Z483,(R (R (R Z5819 u48 48) u106 106) u112 112),Z483,Z483⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z6882 u68 68) u116 116),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u49 Z2719 49),Z3854⟩,⟨⟨Z722,Z6066,Z722,Z722⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z7171 u116 116),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,Z2992,Z4458⟩,⟨⟨Z1038,Z6519,Z1038,Z1038⟩,⟨(R Z2133 u106 106),Z7642,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u118 Z3208 118),(R Z5009 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5077 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1171,Z6614,Z1171,Z1171⟩,⟨Z2154,Z7708,Z2154,Z2154⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5555 u48 48) u90 90) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1413,(R Z6788 u68 68),Z1413,Z1413⟩,(R u127 (R u79 Z2443 79) 127),Z3566⟩,⟨⟨Z589,Z5879,Z589,Z589⟩,⟨(R u88 Z1643 88),(R Z6979 u116 116),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u118 (R Z2803 u86 86) 118),Z3971⟩,⟨⟨(R u79 Z752 79),(R Z6158 u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1928 40),(R Z7254 u116 116),(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3071,(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1282 u90 90),(R Z6708 u116 116),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u36 Z2250 36),(R Z7767 u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z5639 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1496,(R Z6825 u68 68),Z1496,Z1496⟩,(R u113 Z2536 113),Z3641⟩,⟨⟨(R u79 Z659 79),(R Z5970 u68 68),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1737,Z7095,Z1737,Z1737⟩,(R (R Z2881 u24 24) u54 54),(R Z4126 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6250,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z7436,Z1977,Z1977⟩,(R Z3118 u116 116),(R (R Z4894 u48 48) u112 112)⟩⟩,⟨⟨⟨Z146,(R (R Z5356 u86 86) u106 106),Z146,Z146⟩,⟨Z1300,(R Z6733 u68 68),Z1300,Z1300⟩,Z2319,Z3327⟩,⟨⟨(R u65 Z441 65),(R (R Z5739 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1513,(R Z6855 u68 68),Z1513,Z1513⟩,(R u49 Z2610 49),Z3767⟩,⟨⟨Z706,(R (R Z6019 u68 68) u116 116),Z706,Z706⟩,⟨(R u40 (R u36 Z1823 36) 40),Z7132,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,(R u113 Z2956 113),(R Z4306 u86 86)⟩,⟨⟨(R Z941 u20 20),Z6410,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z7593,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,(R u127 Z3162 127),(R (R Z4970 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5484 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,(R Z6754 u68 68),Z1382,Z1382⟩,Z2366,Z3465⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z5833 u48 48) u112 112),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6902,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R u118 (R u113 Z2733 113) 118),Z3863⟩,⟨⟨(R u15 Z728 15),Z6083,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1894,(R Z7199 u116 116),Z1894,Z1894⟩,(R (R Z3014 u90 90) u106 106),Z4510⟩,⟨⟨(R Z1072 u86 86),Z6538,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2138,Z7648,Z2138,Z2138⟩,Z3213,(R Z5026 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5098 u48 48) u112 112),Z35,Z35⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z6620 u116 116),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2218,Z7726,Z2218,Z2218⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z299 u86 86),(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6807 u68 68),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u49 Z2511 49),Z3591⟩,⟨⟨(R u15 Z621 15),Z5907,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1650 88),Z7023,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u63 Z2815 63),Z3998⟩,⟨⟨Z758,Z6174,Z758,Z758⟩,⟨(R u40 Z1935 40),Z7283,(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3087,(R (R Z4764 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5188 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1287,(R Z6718 u68 68),Z1287,Z1287⟩,⟨(R u36 Z2257 36),Z7833,(R u36 Z2257 36),(R u36 Z2257 36)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u88 Z382 88),(R (R Z5659 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1501,(R Z6830 u68 68),Z1501,Z1501⟩,(R u49 Z2544 49),Z3670⟩,⟨⟨Z676,(R Z5991 u68 68),Z676,Z676⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7104 u116 116),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u49 Z2920 49),(R (R Z4174 u48 48) u112 112)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6290,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2019,Z7443,Z2019,Z2019⟩,(R Z3122 u116 116),(R (R Z4905 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5367 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1304,(R Z6738 u68 68),Z1304,Z1304⟩,Z2340,Z3412⟩,⟨⟨(R u65 Z450 65),(R (R Z5749 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1517,(R Z6862 u68 68),Z1517,Z1517⟩,(R u113 Z2635 113),Z3823⟩,⟨⟨Z714,Z6030,Z714,Z714⟩,⟨(R u40 (R u36 Z1829 36) 40),Z7158,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,Z2978,(R Z4370 u90 90)⟩,⟨⟨(R u84 Z952 84),Z6434,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2084,Z7623,Z2084,Z2084⟩,(R u127 Z3166 127),(R (R Z4977 u76 76) u90 90)⟩⟩,⟨⟨⟨Z263,(R (R (R Z5517 u48 48) u90 90) u112 112),Z263,Z263⟩,⟨Z1392,(R Z6759 u68 68),Z1392,Z1392⟩,Z2382,Z3493⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6914 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2744 113),Z3873⟩,⟨⟨(R u15 Z734 15),(R Z6091 u116 116),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1900,Z7222,Z1900,Z1900⟩,(R u63 Z3024 63),(R (R Z4606 u48 48) u112 112)⟩,⟨⟨Z1082,Z6551,Z1082,Z1082⟩,⟨Z2142,Z7673,Z2142,Z2142⟩,(R u118 Z3217 118),(R (R (R Z5032 u48 48) u76 76) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17829 ok17829)
