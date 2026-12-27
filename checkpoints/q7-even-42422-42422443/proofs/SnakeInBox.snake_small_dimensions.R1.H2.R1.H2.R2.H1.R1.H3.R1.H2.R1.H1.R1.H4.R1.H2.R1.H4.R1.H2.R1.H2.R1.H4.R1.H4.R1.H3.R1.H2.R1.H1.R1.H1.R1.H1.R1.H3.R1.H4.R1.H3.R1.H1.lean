import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s37045 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 990900775847247920) (lf 57349)) (node (lf 1368227) (lf 113259361976336) (lf 1368227) (lf 1368227)) (node (lf 1053955576127045770) (lf 666607518017028104) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712081641) (lf 846753699786522636) (lf 16712081641) (lf 16712081641))) (node (node (lf 22541666230281) (lf 3178813) (lf 8117477227315245695044) (lf 22541666230281)) (node (lf 828755251310133384) (lf 1117015860944044056) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132995625029) (lf 122610311200816) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679251) (lf 909808493555744788) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 3260781) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 8855274917277769089064) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555817037) (lf 8117197971152999383048) (lf 53332555817037) (lf 53332555817037)) (node (lf 13872528070710259515448) (lf 101166076067876) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330320810210796666888) (lf 11677319203) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516143) (lf 136353267253326) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 9002812823478508863496) (lf 1990887) (lf 1990887)) (node (lf 115457138689183988937637950) (lf 11140956198) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597575) (lf 3473695) (lf 127550597431344) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 9298113855443775946768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 1004393985764278284) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 107761535320076) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 3162443) (lf 111063962566726) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 12482723868) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470319301) (lf 1004418178778546244) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 8560172037099036901396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 720655664502898824) (lf 3375481) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 100617327796375) (lf 9298239969427482083368) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 9002677715489687502856) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410180968632) (lf 909817291930681380) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12550627467) (lf 13826023502) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 136354475212896) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 8560172030501967134728) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 103365502009386) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630814725) (lf 3408169) (lf 8560172056890246201400) (lf 4630814725)) (node (lf 26940786663461) (lf 981877083783626776) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101190289) (lf 9932890132) (lf 15101190289) (lf 15101190289)) (node (lf 7584211047) (lf 990868891083964428) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 3424597) (lf 1098989367538319434) (lf 1155085)) (node (lf 61026049777679) (lf 138546787221532) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248573974) (lf 990902975072010314) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664461525) (lf 9003001981259928535060) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 136901614297257) (lf 8855446057362144362542) (lf 136901614297257) (lf 136901614297257)) (node (lf 778327) (lf 6789149491433807593480) (lf 778327) (lf 778327)) (node (lf 9298289549712696230074) (lf 846767993437683750) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270359) (lf 123158389325900) (lf 270359) (lf 270359)) (node (lf 12027736550504384708614) (lf 1135020364117164108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 990866692060708872) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 11945787440) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3162419) (lf 8117450201319434911804) (lf 4765048839)) (node (lf 31339370061833) (lf 14630469656) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410953392339) (lf 14966636582) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 747678905225494548) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 3514795) (lf 1099005860212736104) (lf 5301739535)) (node (lf 62125695688745) (lf 8855220874082240544808) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003542139091) (lf 884799) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130803) (lf 801730896981262372) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 286744) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 119859250413626) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 801715503818473480) (lf 843877) (lf 843877)) (node (lf 139105067049149) (lf 8560118003799113007142) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826959) (lf 9663905808) (lf 1826959) (lf 1826959)) (node (lf 1908873) (lf 1135039055815114828) (lf 1908873) (lf 1908873)) (node (lf 66528037642281) (lf 7453223273088327909388) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326217) (lf 12616958000) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548869) (lf 3424537) (lf 990902974870536240) (lf 548869)) (node (lf 1315073083908046852) (lf 123154966773776) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 59928551710789) (lf 882780300131205128) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063144) (lf 9395634188) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9740061028098951421958) (lf 3178821) (lf 8117513256112264724548) (lf 9740061028098951421958)) (node (lf 1044936279962452104) (lf 1135043453861691416) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 46734814781461) (lf 122607492759602) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332435) (lf 81371108605972) (lf 8255332435) (lf 8255332435))) (node (node (lf 26939175837705) (lf 3285391) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061901273685835922) (lf 1008898681950797864) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 6051198663690790535176) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775554793) (lf 9002857874867945439268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345582600) (lf 107214061273134) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12617973920) (lf 131955623329876) (lf 12617973920) (lf 12617973920)) (node (lf 1925283) (lf 101164197019656) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 1044926380263669798) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3195173) (lf 107764085456946) (lf 1597587)) (node (lf 96218610196615) (lf 229400) (lf 96218610196615) (lf 96218610196615)) (node (lf 12322920488879339913230) (lf 882782499154460684) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129722712141) (lf 9002893890470824935436) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5033385995) (lf 3375437) (lf 127556637229126) (lf 5033385995)) (node (lf 12684927117) (lf 14362001436) (lf 12684927117) (lf 12684927117)) (node (lf 121510330671253) (lf 1004423676336767044) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867109) (lf 111060607123476) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3422773267) (lf 3473785) (lf 3422773267) (lf 3422773267)) (node (lf 1107986675685277846) (lf 113261375242286) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103322218715) (lf 6789140484234552836104) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615707) (lf 11006738468) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537051025429) (lf 16107044899) (lf 33537051025429) (lf 33537051025429)) (node (lf 11953940561512599404548) (lf 138555109113976) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241477) (lf 8117459179931387346952) (lf 15638241477) (lf 15638241477)) (node (lf 17249050865) (lf 108863060230186) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221568645) (lf 3195179) (lf 111063023042616) (lf 13221568645)) (node (lf 31339370061863) (lf 819750793317302296) (lf 31339370061863) (lf 31339370061863)) (node (lf 131956429406352) (lf 81371108990996) (lf 131956429406352) (lf 131956429406352)) (node (lf 7449731119) (lf 738671705970737172) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143965709) (lf 3359067) (lf 134154512400466) (lf 42333143965709)) (node (lf 91277957943850287122137102) (lf 1135023662652096540) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108007568553951430) (lf 14093639762) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117027414004498644) (lf 6789149506826970382372) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487979) (lf 113261912113206) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 7748380183268449107976) (lf 1827031) (lf 1827031)) (node (lf 70926889558125) (lf 945847186716229670) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 221199) (lf 1008926176385433690) (lf 221199) (lf 221199)) (node (lf 15503909063) (lf 1117009263874179148) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 6051198665889813790732) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 846777889042399280) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3326259) (lf 8117513251714218213436) (lf 13355786375)) (node (lf 89462576903014139050622984) (lf 16912449560) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 120410819158163) (lf 11409285162) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129722695729) (lf 91269397528596) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5301985295) (lf 3228003) (lf 5301985295) (lf 5301985295)) (node (lf 1369155862660497448) (lf 11274911784) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 138003542139035) (lf 16376389748) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577880279) (lf 909817289648767012) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 13086851096) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486385306) (lf 138550948364346) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942183) (lf 891787497708060680) (lf 942183) (lf 942183)) (node (lf 1153060609606975708) (lf 8117414160427787976742) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 2214830097) (lf 1134986279256293392) (lf 2214830097) (lf 2214830097)) (node (lf 43435877294091) (lf 8855401042256591503444) (lf 43435877294091) (lf 43435877294091)) (node (lf 13282196226605860028456) (lf 6272640659568023879692) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326221) (lf 1098981670956531760) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 990907372917112880) (lf 1106053)) (node (lf 1315106069256880132) (lf 837748700628860944) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928551710733) (lf 9127583752) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 1098955282677366796) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342520455) (lf 3293509) (lf 13154222148) (lf 11342520455)) (node (lf 10994736874783047434250) (lf 927833887449874460) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672045589) (lf 14966784056) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 101165002326036) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035244966473436872716) (lf 3457393) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 93696104730989123407855638) (lf 7822347321140702724136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767885) (lf 6936642379230459625480) (lf 53332555767885) (lf 53332555767885)) (node (lf 141303956283577) (lf 8560172045895129923620) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959660571) (lf 12214362166) (lf 3959660571) (lf 3959660571)) (node (lf 17181376672) (lf 131955757547606) (lf 17181376672) (lf 17181376672)) (node (lf 1876069) (lf 7231970428395444469768) (lf 1876069) (lf 1876069)) (node (lf 2023663) (lf 909820588183650346) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 990889781804892210) (lf 1409359877)) (node (lf 100617059360903) (lf 131948911755288) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714439) (lf 1004423672578670604) (lf 16040714439) (lf 16040714439)) (node (lf 110016824881924623630630988) (lf 909804097791148044) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476770955) (lf 3457359) (lf 9003002008747719229510) (lf 11476770955)) (node (lf 103365502861452) (lf 16643981340) (lf 103365502861452) (lf 103365502861452)) (node (lf 990909030104334484) (lf 1099000917779185732) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724918087124272316500) (lf 8117513229723985657876) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 31339772715033) (lf 123156980039726) (lf 31339772715033) (lf 31339772715033)) (node (lf 123160135155924) (lf 90169080578056) (lf 123160135155924) (lf 123160135155924)) (node (lf 16980599019) (lf 9003001990056021557284) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237020685) (lf 16644333688) (lf 51129237020685) (lf 51129237020685)) (node (lf 14295801989) (lf 1008906378532192310) (lf 14295801989) (lf 14295801989)) (node (lf 15369543845) (lf 9002920909869565952008) (lf 15369543845) (lf 15369543845)) (node (lf 17249018081) (lf 11409391658) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074183301) (lf 3326251) (lf 9002956965054864048184) (lf 11074183301)) (node (lf 57728185999399) (lf 1116988373152940056) (lf 57728185999399) (lf 57728185999399)) (node (lf 63228026200147) (lf 1004418176631062564) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194319) (lf 7453223277486374420500) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887797112474236461060) (lf 3244381) (lf 14764834908) (lf 9887797112474236461060)) (node (lf 131403384971407) (lf 1080983764853276700) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 1044950569250971730) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 8117315080136474017828) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182981046450943836164) (lf 13087408144) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550600218) (lf 123157516910646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401457348640) (lf 747672312182259720) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 68726792364093) (lf 91266713255974) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86441664369572614215221262) (lf 1117024662070427760) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630405) (lf 1008926169741606988) (lf 1630405) (lf 1630405)) (node (lf 9076870068535266164902) (lf 7453151215494289850380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 12348489776) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 8560280145480326545468) (lf 13355901063)) (node (lf 128104447402149) (lf 116553870311448) (lf 128104447402149) (lf 128104447402149)) (node (lf 133605092909203) (lf 122608163455024) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577380161132323242032) (lf 765693303735009300) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 11745239183) (lf 3211625) (lf 11745239183) (lf 11745239183)) (node (lf 63225878470707) (lf 119858042454056) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407790235) (lf 6051162634893771505672) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577650871) (lf 90167201628196) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 286748) (lf 12282159239) (lf 12282159239)) (node (lf 173726931304476) (lf 14630469708) (lf 173726931304476) (lf 173726931304476)) (node (lf 942115) (lf 1044909887320358920) (lf 942115) (lf 942115)) (node (lf 1153060609204125884) (lf 8560172046994641551398) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6509830161) (lf 8264898028930557345808) (lf 6509830161) (lf 6509830161)) (node (lf 99739700883462732043010058) (lf 9298167936022699835476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712016103) (lf 7453232280287582666764) (lf 16712016103) (lf 16712016103)) (node (lf 3440913) (lf 13153894448) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 16375513136) (lf 1597573)) (node (lf 15369281669) (lf 1116971880478769168) (lf 15369281669) (lf 15369281669)) (node (lf 59929625468941) (lf 74774039224328) (lf 59929625468941) (lf 59929625468941)) (node (lf 7181262891) (lf 101164465455116) (lf 7181262891) (lf 7181262891))) (node (node (lf 11342585993) (lf 3227975) (lf 9003002007648207601732) (lf 11342585993)) (node (lf 15772016811) (lf 1080956277062172700) (lf 15772016811) (lf 15772016811)) (node (lf 12544308438262509764628) (lf 122608163848252) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880243) (lf 7453367392674450538516) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956873) (lf 3178869) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 8855401018067335692328) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555702301) (lf 81372987424776) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445854497302812360888) (lf 891802893421166628) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 622659) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 131956025983066) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 846751503984590856) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 93465736511530) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 7453367412465659838520) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 11274616856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1843407) (lf 81370236190740) (lf 1843407) (lf 1843407)) (node (lf 13429788191944845590604) (lf 127552744914956) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476885643) (lf 3277139) (lf 13556875338) (lf 11476885643)) (node (lf 26941189349391) (lf 117653516156956) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 122608834936902) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 9932996628) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423445192728) (lf 1116988373153185838) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 138553499295956) (lf 9002749773083725561864) (lf 138553499295956) (lf 138553499295956)) (node (lf 16846315707) (lf 765703199339659302) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127537679366701088780) (lf 16912449603) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687883271) (lf 963883575726948428) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986815079) (lf 127552476479496) (lf 7986815079) (lf 7986815079)) (node (lf 2105569) (lf 828760191729549360) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1105927) (lf 3211569) (lf 134152767569976) (lf 1105927)) (node (lf 57727649128485) (lf 622616) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438020456222141603906) (lf 122606553235492) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911055) (lf 8560027921910960783380) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 3408225) (lf 16375513196) (lf 1171471)) (node (lf 130853629149326) (lf 1135043453861691420) (lf 130853629149326) (lf 130853629149326)) (node (lf 50033349713947) (lf 14967079004) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986896951) (lf 7453250307880231714852) (lf 7986896951) (lf 7986896951))) (node (node (lf 14228299922) (lf 1008913528579162128) (lf 14228299922) (lf 14228299922)) (node (lf 138001394393267) (lf 12482871354) (lf 138001394393267) (lf 138001394393267)) (node (lf 17248821469) (lf 6789167505832317108232) (lf 17248821469) (lf 17248821469)) (node (lf 114852675792889672121417788) (lf 8560090982201348735014) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826977) (lf 819734300642705424) (lf 1826977) (lf 1826977)) (node (lf 1630345) (lf 1080987063388209228) (lf 1630345) (lf 1630345)) (node (lf 66527500754985) (lf 6125057699778824273932) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211529) (lf 1098979471933243440) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271623) (lf 3391803) (lf 7453376426261984362564) (lf 13745036271623)) (node (lf 101716168319113) (lf 138546787221528) (lf 101716168319113) (lf 101716168319113)) (node (lf 8929188018558074372242) (lf 122609103093808) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248952553) (lf 801722100888240148) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222791) (lf 3342697) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 138549740404776) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 6789032397843495747592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926621122665) (lf 8117369123332002562084) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13745439023113) (lf 11274616867) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091067) (lf 16912449612) (lf 16980091067) (lf 16980091067)) (node (lf 1990885) (lf 6936777487219280986120) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 8560199068592405823526) (lf 1007735) (lf 1007735))) (node (node (lf 319523) (lf 9297942718657935556624) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 9298239996915272777818) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175145189) (lf 9002758782482003574796) (lf 16175145189) (lf 16175145189)) (node (lf 3178773) (lf 1098986069003108400) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 1044943972181000240) (lf 90117)) (node (lf 1400995) (lf 116557896908816) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 738665112055087112) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905372803241) (lf 882782497342357516) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 79790579942186610048679940) (lf 3244349) (lf 909834884116725828) (lf 79790579942186610048679940)) (node (lf 1044936279962468516) (lf 1135030259721961496) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 64327672045651) (lf 14966161456) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679219) (lf 9932505108) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175854093) (lf 3309933) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089973376620322978) (lf 954855485617045544) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057755) (lf 8559919828922833928200) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466164280) (lf 8560118002699601379364) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330428900450345598996) (lf 11678277678) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12685090977) (lf 138552290541646) (lf 12685090977) (lf 12685090977)) (node (lf 1892547) (lf 6936804508817045258248) (lf 1892547) (lf 1892547)) (node (lf 2105595) (lf 134151559610406) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204363) (lf 3490079) (lf 1099005860212703280) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 9298167898639304491024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028197556295) (lf 1004396184787566604) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 8117450174931155845132) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 3244363) (lf 8117477228414757322822) (lf 2885804043)) (node (lf 12684976293) (lf 622620) (lf 12684976293) (lf 12684976293)) (node (lf 117112149942421) (lf 13154115652) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 882786898073387028) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 100067235512366) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718491165) (lf 6125057697579801018376) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056315) (lf 115459727441956) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 14228676692) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 138553498501216) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 882780301003620360) (lf 7852564517) (lf 7852564517)) (node (lf 8658034785) (lf 8117414162626811232298) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9463472261) (lf 3424553) (lf 882806689282687032) (lf 9463472261)) (node (lf 31338833174565) (lf 1008898681950502936) (lf 31338833174565) (lf 31338833174565)) (node (lf 1974497) (lf 14966489108) (lf 1974497) (lf 1974497)) (node (lf 7584211023) (lf 1044912086612508684) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944059559947) (lf 3359063) (lf 120960372670546) (lf 15944059559947)) (node (lf 91276186993368266130636814) (lf 963883575726948380) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 135804116164807) (lf 1004423676739420234) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513108) (lf 1044916484659019796) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15944596496403) (lf 3383707) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711622825) (lf 9298239972726016966702) (lf 16711622825) (lf 16711622825)) (node (lf 778319) (lf 6936723444023752441864) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 882796790993518630) (lf 2072701) (lf 2072701))) (node (node (lf 270351) (lf 131952334995532) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 981901273039798348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 1044909887589253128) (lf 16577798375) (lf 16577798375)) (node (lf 3227907) (lf 990889780730806320) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3227955) (lf 108864268189756) (lf 9597689991)) (node (lf 57728186064937) (lf 15033171992) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605092925651) (lf 1004423674323501094) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129856946281) (lf 6789149498030877360148) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154239499) (lf 3539297) (lf 3154239499) (lf 3154239499)) (node (lf 62125695688721) (lf 9297942731852075089960) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510733439131) (lf 884831) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130791) (lf 828752495148138532) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910035) (lf 548888) (lf 1677910035) (lf 1677910035)) (node (lf 846779546229620890) (lf 123157785346106) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 876645) (lf 828737101985349640) (lf 876645) (lf 876645)) (node (lf 141304224719069) (lf 828753598149492774) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999887088542466190) (lf 79169937702928) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 127556637982856) (lf 1135043453861691468) (lf 127556637982856) (lf 127556637982856)) (node (lf 13282160193960349040680) (lf 90169349013516) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178765) (lf 990895278289027120) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 90119) (lf 3490073) (lf 111057922768944) (lf 90119)) (node (lf 1315106069458231330) (lf 131951059927056) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 42336231399437) (lf 891787499385962504) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 990868890009862156) (lf 1925227) (lf 1925227))) (node (node (lf 9740061028098951421956) (lf 3195205) (lf 9002956971651933814852) (lf 9740061028098951421956)) (node (lf 1400875) (lf 783718697226534940) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 882806688410271800) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332403) (lf 1098959680723877908) (lf 8255332403) (lf 8255332403))) (node (node (lf 26940249612297) (lf 3375473) (lf 26940249612297) (lf 26940249612297)) (node (lf 1499191) (lf 1080956277062467624) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 6124985639985762959368) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775554745) (lf 7453367401470543560740) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 1008913530592428078) (lf 1269787) (lf 1269787)) (node (lf 17181409464) (lf 136353669906516) (lf 17181409464) (lf 17181409464)) (node (lf 1990851) (lf 8560117987306438590472) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 9003056034351061729318) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 108863597101106) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 5100503064) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893198023) (lf 9396019212) (lf 13893198023) (lf 13893198023)) (node (lf 68727060930661) (lf 108861046964236) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033517067) (lf 3391821) (lf 13288439878) (lf 5033517067)) (node (lf 12617859236) (lf 14630469660) (lf 12617859236) (lf 12617859236)) (node (lf 134705007206549) (lf 1044942872669577284) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867093) (lf 8117477200926966628372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570453523) (lf 3506553) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685179542) (lf 116559910174766) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103053766869) (lf 7231862342004387381256) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615675) (lf 134151425392676) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025421) (lf 16107044931) (lf 33537051025421) (lf 33537051025421)) (node (lf 11953940565910645915652) (lf 954863182198439990) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241445) (lf 9002902895471056437256) (lf 15638241445) (lf 15638241445)) (node (lf 17249050849) (lf 111062083518506) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 8117477220718175928376) (lf 10000375941)) (node (lf 26940786663433) (lf 927837185984806936) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 122605479493652) (lf 1728595) (lf 1728595)) (node (lf 110620845065368920025317422) (lf 6567779561946705330196) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887797105876965343236) (lf 3391835) (lf 9003002015344788996178) (lf 9887797105876965343236)) (node (lf 91277957943849737030778894) (lf 981902372551442460) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 999917328870719638) (lf 14966997074) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135041812513980628) (lf 7231871364596804927524) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 67624059232307) (lf 116560447045686) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827023) (lf 91268592222216) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 11140464678) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778267) (lf 1080987068958376032) (lf 778267) (lf 778267)) (node (lf 14430036103) (lf 1135023662652096588) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 6124985642184786214924) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 882806686598234160) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 120958896275516) (lf 11208351879)) (node (lf 89464347826474012186542088) (lf 1080963973643681816) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 133604958691475) (lf 14966669354) (lf 133604958691475) (lf 133604958691475)) (node (lf 70926084186161) (lf 8560036929110215540756) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 81605370723237347941498886) (lf 3309923) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11216124826914795094032) (lf 113260972589096) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003407855819) (lf 120953527591004) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577880247) (lf 11006246948) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 136347495194648) (lf 5838921751) (lf 5838921751)) (node (lf 1126002723126591642) (lf 13825065036) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843811) (lf 909801896485978120) (lf 843811) (lf 843811)) (node (lf 1153060609606975676) (lf 8560136018197622521894) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6509830173) (lf 92368640737296) (lf 6509830173) (lf 6509830173)) (node (lf 50032947060747) (lf 9298122900026426048596) (lf 50032947060747) (lf 50032947060747)) (node (lf 136905372803303) (lf 6789149493632830849036) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162383) (lf 891820483057057840) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 14764703792) (lf 1138821)) (node (lf 11342749829) (lf 954842291477512208) (lf 11342749829) (lf 11342749829)) (node (lf 59929625468997) (lf 14966390792) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742763) (lf 6936804511016068513804) (lf 7315742763) (lf 7315742763))) (node (node (lf 92918464454789) (lf 3342661) (lf 134153572876356) (lf 92918464454789)) (node (lf 10994736881380117200906) (lf 963862685005709340) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135043605) (lf 122607895412792) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 9002839851673342902292) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035244966473436872712) (lf 3482023) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 93696104730989123407757334) (lf 8265069178910537269288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057749) (lf 7231790284410349322248) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905641238713) (lf 882795694166409252) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107144219) (lf 13087719478) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 136353804124246) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 103363220307976) (lf 7315726437) (lf 7315726437)) (node (lf 2023647) (lf 11408900138) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 1044932977333436466) (lf 2483101701)) (node (lf 127005875364007) (lf 136347495137304) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714383) (lf 76973062479884) (lf 16040714383) (lf 16040714383)) (node (lf 13429788193594314408036) (lf 9002920912068589207564) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624254603) (lf 3490127) (lf 115462277578826) (lf 13624254603)) (node (lf 12617810060) (lf 16912449564) (lf 12617810060) (lf 12617810060)) (node (lf 1098999269653364884) (lf 13288333382) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936101522781798484) (lf 9002956945263654748180) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136297) (lf 131953073193006) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135030266232520916) (lf 8117306057544056471560) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599003) (lf 1044925280752042020) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569877) (lf 16643981379) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026937276495052932) (lf 9298122883533751631926) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1099005867796758692) (lf 115457848393736) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 2105593) (lf 134151828045866) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 120958627840056) (lf 13221666949)) (node (lf 57727112241161) (lf 1135002771930857496) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026216531) (lf 11006369828) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194287) (lf 7748371182666264117268) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940491) (lf 3277149) (lf 134155183489116) (lf 9731940491)) (node (lf 131403384938639) (lf 1135026961187029020) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 122609640243282) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 8560036937906308562980) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046451145187332) (lf 107212048007184) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178124557991190806554) (lf 131953610063926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450695200) (lf 9002758780282980319240) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419804) (lf 1098969576328527910) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319067) (lf 79166716444688) (lf 1319067) (lf 1319067)) (node (lf 15637995717) (lf 1080983764853276748) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 81373255860236) (lf 1908841) (lf 1908841)) (node (lf 3416479) (lf 990893079265738800) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13356032135) (lf 3277113) (lf 990895279363031100) (lf 13356032135)) (node (lf 101716168335497) (lf 119852807847960) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361344659) (lf 107756703440944) (lf 133605361344659) (lf 133605361344659)) (node (lf 13577380161132323209264) (lf 7231889370199221420052) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13892722831) (lf 3228009) (lf 13892722831) (lf 13892722831)) (node (lf 11289668611578869858322) (lf 123156577386536) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956933029675210) (lf 6124949611188743929864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9150697582724241866934) (lf 1098968476816900132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 548892) (lf 14429642887) (lf 14429642887)) (node (lf 173731159187484) (lf 15033172044) (lf 173731159187484) (lf 173731159187484)) (node (lf 106994141370981130044981282) (lf 74774038839304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056887) (lf 108862791794726) (lf 1056887) (lf 1056887))) (node (node (lf 1319057) (lf 8855193839290336739344) (lf 1319057) (lf 1319057)) (node (lf 99740291179273090748661770) (lf 9298276022413756923988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915945) (lf 91268860657676) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457297) (lf 990899676335603760) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 1044956066809086000) (lf 1138823)) (node (lf 1026913085091496068) (lf 1134986279256686608) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12249052438445024641036) (lf 122604674187272) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040943819) (lf 828739304498331660) (lf 16040943819) (lf 16040943819))) (node (node (lf 756683911430455428) (lf 3260743) (lf 1044942872938086468) (lf 756683911430455428)) (node (lf 12550758539) (lf 1134999473395925020) (lf 12550758539) (lf 12550758539)) (node (lf 121510330785989) (lf 891820484734795844) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315731) (lf 7748515297854340235284) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940489) (lf 3277173) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 8265123222106065813544) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 8117233999950018412552) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284664) (lf 111061680865316) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590957988797898440714) (lf 1597516) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1614019) (lf 136354072559706) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 7305793433487435923464) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 1098971775351783466) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 7748515317645549535288) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 92364077334552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1974479) (lf 122605479002132) (lf 1974479) (lf 1974479)) (node (lf 13429788193594314358860) (lf 9396125708) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624369291) (lf 3293523) (lf 134153975529546) (lf 13624369291)) (node (lf 61026184060971) (lf 119852807847964) (lf 61026184060971) (lf 61026184060971)) (node (lf 65426781003847) (lf 1004418179181199434) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028069) (lf 134150351650836) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 3473789) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289750265880) (lf 8265069182209072152622) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1826911) (lf 6272640657369000624136) (lf 1826911) (lf 1826911)) (node (lf 16846250203) (lf 8560054953404329705510) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 16913031292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504854511682) (lf 981897974504865868) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 9127690248) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 846774590507466800) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 990893080339775544) (lf 1006706695)) (node (lf 31338833158153) (lf 13825064984) (lf 31338833158153) (lf 31338833158153)) (node (lf 102157552558725185994768402) (lf 882796792805621798) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911023) (lf 738671709997269012) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973579) (lf 3440993) (lf 1044956067077619804) (lf 1140973579)) (node (lf 130853629116558) (lf 95668786282536) (lf 130853629116558) (lf 130853629116558)) (node (lf 104576584825608357357961242) (lf 15570108479) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798679) (lf 93469494558756) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558232961156) (lf 1116999919636250640) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399583387) (lf 113262180548666) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304993) (lf 93467615510536) (lf 15101304993) (lf 15101304993)) (node (lf 114852675792886373586534460) (lf 7231952430489609371686) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269911) (lf 79169937670160) (lf 1269911) (lf 1269911)) (node (lf 1908933) (lf 1117015860944044108) (lf 1908933) (lf 1908933)) (node (lf 66528037642341) (lf 738667307924226060) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227913) (lf 882808885621522480) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541129293831) (lf 3440955) (lf 108864805060676) (lf 22541129293831)) (node (lf 128105521160357) (lf 1008926169741606936) (lf 128105521160357) (lf 128105521160357)) (node (lf 8929206032956583854226) (lf 122609640030256) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140753663541480) (lf 846758097833033748) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706439) (lf 3178861) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 819747496258879528) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 6936606350433440595976) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528306077753) (lf 9002812838871671652388) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 18143619751945) (lf 11275624488) (lf 18143619751945) (lf 18143619751945)) (node (lf 2072765) (lf 119860592590926) (lf 2072765) (lf 2072765)) (node (lf 1876163) (lf 7231925392399170682888) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 9002920926362240368678) (lf 1007727) (lf 1007727))) (node (node (lf 352291) (lf 100065222246416) (lf 352291) (lf 352291)) (node (lf 129207314768011) (lf 9298240000213807661152) (lf 129207314768011) (lf 129207314768011)) (node (lf 132506789388457) (lf 8117333081340843999244) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195157) (lf 909835981346619440) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 1098987168514752560) (lf 155653)) (node (lf 1466531) (lf 117657408552976) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 1004392885984198664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175145129) (lf 891789696731316236) (lf 16175145129) (lf 16175145129))) (node (node (lf 9740061023700435124228) (lf 3350935) (lf 9002920942854914785348) (lf 9740061023700435124228)) (node (lf 1044928033423917192) (lf 1117024657037197336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51132995624981) (lf 134155384815664) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896979) (lf 990873288056373268) (lf 7986896979) (lf 7986896979))) (node (node (lf 26939175854089) (lf 3342701) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089971177395601554) (lf 963862685006004264) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555816989) (lf 630578721870413832) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259417144) (lf 7231970443788607258660) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428896601853558792) (lf 11677491246) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17248526521) (lf 117661971955796) (lf 17248526521) (lf 17248526521)) (node (lf 1892515) (lf 7231952413996934955016) (lf 1892515) (lf 1892515)) (node (lf 2105591) (lf 8560280133385698639910) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335435) (lf 3522847) (lf 134148204101680) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 9298239956233342550032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 122604942131212) (lf 43435743043599) (lf 43435743043599)) (node (lf 1126030764498567338) (lf 8560172032700990390284) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5033287691) (lf 3293515) (lf 115462009143366) (lf 5033287691)) (node (lf 11476967565) (lf 13825064988) (lf 11476967565) (lf 11476967565)) (node (lf 134704470319253) (lf 14966882372) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867123) (lf 9002893894868871446548) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 3424633) (lf 3422724115) (lf 3422724115)) (node (lf 828762948696850582) (lf 102266258800686) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 105181121531399715726983244) (lf 738665108900970504) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389615731) (lf 120957285662756) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698373275) (lf 14362894422) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565911115702338) (lf 136355548954736) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6778560549) (lf 9002893888271801679880) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 107763548586026) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10000343173) (lf 3506473) (lf 9002893914660080746552) (lf 10000343173)) (node (lf 22542605918217) (lf 1080956277062172696) (lf 22542605918217) (lf 22542605918217)) (node (lf 1843345) (lf 990873288258060308) (lf 1843345) (lf 1843345)) (node (lf 7584210991) (lf 1098955282677858316) (lf 7584210991) (lf 7584210991))) (node (node (lf 42332338626571) (lf 3408215) (lf 127557442535506) (lf 42332338626571)) (node (lf 91277957943850287122169894) (lf 981901273039798300) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118211661586583) (lf 122609103372362) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863588) (lf 9003056024455457079316) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46730922074131) (lf 3408255) (lf 46730922074131) (lf 46730922074131)) (node (lf 136351858475176) (lf 102266795671606) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843423) (lf 7231871349203642138632) (lf 1843423) (lf 1843423)) (node (lf 68727732084845) (lf 891803990382477350) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 778273) (lf 1008919579315667022) (lf 778273) (lf 778273)) (node (lf 14430101703) (lf 1008922871206674508) (lf 14430101703) (lf 14430101703)) (node (lf 15638257831) (lf 9003056017858387312648) (lf 15638257831) (lf 15638257831)) (node (lf 3252619) (lf 1044932977064558640) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 3277107) (lf 111063291478076) (lf 10134560903)) (node (lf 57727649128457) (lf 16107044888) (lf 57727649128457) (lf 57727649128457)) (node (lf 118211795902611) (lf 122606687453222) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129856946225) (lf 7231871355800711905300) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5301723147) (lf 3162467) (lf 5301723147) (lf 5301723147)) (node (lf 62125695639569) (lf 100066832859176) (lf 62125695639569) (lf 62125695639569)) (node (lf 138003542139083) (lf 1826924) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130775) (lf 882795691481890852) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910023) (lf 1597464) (lf 1677910023) (lf 1677910023)) (node (lf 1126003273486450858) (lf 131953878499386) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 942181) (lf 846751500763267080) (lf 942181) (lf 942181)) (node (lf 141304224719037) (lf 9002839861568947552294) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1318945) (lf 981863889643995152) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 8043744299713359953998) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 8560027917512914272268) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244301) (lf 1044938474622779440) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3326235) (lf 1098989367538040880) (lf 155659)) (node (lf 10773348921001831055364) (lf 136349106503696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59929625469003) (lf 945830694914506760) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449976939) (lf 1044912086343614476) (lf 7449976939) (lf 7449976939))) (node (node (lf 92918464454791) (lf 3227973) (lf 120959433146436) (lf 92918464454791)) (node (lf 58827831894059) (lf 11274616860) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045637) (lf 12348547128) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 7231952420594004721684) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 3408241) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 1116985074618302504) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398229021) (lf 6272559592575707807752) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905775456441) (lf 107763145932836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946378259) (lf 1135014320159031342) (lf 1946378259) (lf 1946378259)) (node (lf 140750106329248) (lf 138552693194836) (lf 140750106329248) (lf 140750106329248)) (node (lf 1990819) (lf 828737105475076104) (lf 1990819) (lf 1990819)) (node (lf 2056431) (lf 846770192460939306) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3260709) (lf 127555295051826) (lf 1089541)) (node (lf 100616656707719) (lf 119852807454744) (lf 100616656707719) (lf 100616656707719)) (node (lf 16040714443) (lf 14966423564) (lf 16040714443) (lf 16040714443)) (node (lf 62129722662989) (lf 111060070252556) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9597722763) (lf 3359055) (lf 134153707094086) (lf 9597722763)) (node (lf 11409850508) (lf 15033171996) (lf 11409850508) (lf 11409850508)) (node (lf 134704470204565) (lf 107759388057668) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300565) (lf 909808495837659156) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 117659421818926) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103322218709) (lf 7453223270889304653832) (lf 139103322218709) (lf 139103322218709)) (node (lf 8255135803) (lf 8560280132286187012132) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537319477269) (lf 16107724912) (lf 33537319477269) (lf 33537319477269)) (node (lf 97926681115943859833552900) (lf 963870381587398710) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 111059801817096) (lf 16443547845) (lf 16443547845)) (node (lf 2105597) (lf 120957688315946) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11074117765) (lf 3260715) (lf 909828287046959160) (lf 11074117765)) (node (lf 57727649128487) (lf 1008901980485435416) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618231379) (lf 90164181729316) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194347) (lf 6936714443421567451156) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797112474236461066) (lf 3490139) (lf 1044950569519480914) (lf 9887797112474236461066)) (node (lf 96218744414351) (lf 1008923970718318620) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553951382) (lf 990907373118521426) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135043461982748884) (lf 7453232293481722200100) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10182981046451145187346) (lf 9663963152) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 33539064422427) (lf 117659958689846) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843297) (lf 8117315064743311228936) (lf 1843297) (lf 1843297)) (node (lf 68727329366077) (lf 990883183661023270) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 188431) (lf 1117015865977405536) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 981902372551442508) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 666609713886167052) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 891813885987192880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 127555966140476) (lf 13355835527)) (node (lf 101716168335525) (lf 102259682131992) (lf 101716168335525) (lf 101716168335525)) (node (lf 133605361377491) (lf 122606955888682) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323242088) (lf 747678909252026388) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956875) (lf 3342691) (lf 9731956875) (lf 9731956875)) (node (lf 1369155862660448272) (lf 116559507521576) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 120410684874907) (lf 1099000919389798492) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781975) (lf 990882084149395492) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 107213658325020) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 14227767372) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 9127198728) (lf 942187) (lf 942187)) (node (lf 1153060609606779068) (lf 7453367402570055188518) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 2214797329) (lf 6862945479326081286160) (lf 2214797329) (lf 2214797329)) (node (lf 58829979639883) (lf 8265123246295321624660) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175145191) (lf 6936723446222775697420) (lf 16175145191) (lf 16175145191)) (node (lf 3375377) (lf 909834881834975280) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 15570108464) (lf 1204357)) (node (lf 15369314469) (lf 963849490866470928) (lf 15369314469) (lf 15369314469)) (node (lf 51132458639373) (lf 990866691188293640) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960491) (lf 7231952416195958210572) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731907717) (lf 3162439) (lf 8560280149878373056580) (lf 9731907717)) (node (lf 12550791339) (lf 981877083783626780) (lf 12550791339) (lf 12550791339)) (node (lf 12544200348022960848916) (lf 1098979471933300792) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662515) (lf 103364025614356) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035244966473436856328) (lf 3506545) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 101717107957927) (lf 8855364989270316662824) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555767837) (lf 7305577260705321746440) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956185273) (lf 9002893903664964468772) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959644179) (lf 13087752250) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 138552827412566) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 8117414143935113560072) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 990885382684278826) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 103366441533496) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 138546786828312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532717255) (lf 122604942622732) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429734148749317144652) (lf 8560235083095773691916) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476787339) (lf 3162451) (lf 120959835799626) (lf 11476787339)) (node (lf 1433647) (lf 113254932774940) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 14966898758) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028083) (lf 120956211920916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 136351119769646) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553499295962) (lf 8560027915313891016712) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980598971) (lf 9003056033251550101540) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569869) (lf 16644595832) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 927843783054819386) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 945830695786921992) (lf 1892455) (lf 1892455)) (node (lf 17248952545) (lf 990885383758381098) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 127555697705016) (lf 13221798021)) (node (lf 31339370061861) (lf 12214255640) (lf 31339370061861) (lf 31339370061861)) (node (lf 50033618214931) (lf 11006631972) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943823) (lf 90169885884436) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940485) (lf 3318163) (lf 15570141288) (lf 9731940485)) (node (lf 96218677297294) (lf 1080987063388209180) (lf 96218677297294) (lf 96218677297294)) (node (lf 51133398278219) (lf 1099000918718709842) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147479) (lf 747687705345048612) (lf 8121147479) (lf 8121147479))) (node (node (lf 10000416900) (lf 927848735286345744) (lf 10000416900) (lf 10000416900)) (node (lf 103916399648939) (lf 136351656640566) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 765686706665242632) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419772) (lf 6789203551122010554406) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319063) (lf 756683904919994384) (lf 1319063) (lf 1319063)) (node (lf 13356277897) (lf 1117012562409111628) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642343) (lf 8559955859918876213260) (lf 66528037642343) (lf 66528037642343)) (node (lf 3383707) (lf 1044936275599491120) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7305658333200028598407) (lf 3326265) (lf 9003002003250161090620) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 123151745384472) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206034056162730178) (lf 107758515421232) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13577380161132188991536) (lf 93468420816916) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 11745222795) (lf 3260777) (lf 11745222795) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 131952670539816) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191345281055680184474) (lf 630578717843881992) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2039929) (lf 6936777502612443775012) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 1597468) (lf 14429905047) (lf 14429905047)) (node (lf 1548475) (lf 16107044940) (lf 1548475) (lf 1548475)) (node (lf 1892581) (lf 1098953083654111240) (lf 1892581) (lf 1892581)) (node (lf 1056879) (lf 8117459196424061763622) (lf 1056879) (lf 1056879))) (node (node (lf 1843361) (lf 9297915697060171284496) (lf 1843361) (lf 1843361)) (node (lf 99740291233316286277107722) (lf 8265123247394833252438) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638257833) (lf 8117315066942334484492) (lf 15638257833) (lf 15638257833)) (node (lf 3490065) (lf 1044942872669356080) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 120953527566384) (lf 1204359)) (node (lf 1368103) (lf 7896134284241535614992) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153036) (lf 1099000913752653832) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943787) (lf 846753703007846412) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 3293511) (lf 9003056050843736145988) (lf 1138699)) (node (lf 15772115115) (lf 11677319196) (lf 15772115115) (lf 15772115115)) (node (lf 134705007206611) (lf 1004411581708681284) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315699) (lf 107762072190996) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805715085) (lf 3309941) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 8855446054063609479208) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556749) (lf 8559955857719852957704) (lf 68725718556749) (lf 68725718556749)) (node (lf 1121531563521933496) (lf 8117477209723059650596) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550627475) (lf 13825064995) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 138553095848026) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 7453367386077380771848) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 101166478721066) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 107764488110136) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 927833887449874456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695889) (lf 882786897200971796) (lf 1695889) (lf 1695889)) (node (lf 1957999) (lf 134149814779916) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3342675) (lf 990902975944425546) (lf 13624500363)) (node (lf 26941189316623) (lf 123151745384476) (lf 26941189316623) (lf 26941189316623)) (node (lf 47834326425623) (lf 13556768842) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028053) (lf 8560280123490093989908) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161436819) (lf 3506557) (lf 14161436819) (lf 14161436819)) (node (lf 12416639145) (lf 9150512897748741242926) (lf 12416639145) (lf 12416639145)) (node (lf 794719) (lf 747672308155727880) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 801731996492890150) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 1008913531397734458) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027664488512300269574) (lf 1008919572671742028) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 134149546344456) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 882803388063301680) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3309873) (lf 1044936275868319800) (lf 2617319431)) (node (lf 57728185999397) (lf 14227767320) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438002440724053245970) (lf 1004410480183771174) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 9002749779680795328532) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973575) (lf 3473761) (lf 9003056064037875679324) (lf 1140973575)) (node (lf 1071952929991475342) (lf 6862972514117985091624) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 104576584825608357357895706) (lf 15570108511) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986798647) (lf 8117333094534983532580) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558232961156) (lf 13086457880) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393259) (lf 116560715481146) (lf 138001394393259) (lf 138001394393259)) (node (lf 17248821409) (lf 8560054936911655288840) (lf 17248821409) (lf 17248821409)) (node (lf 139105067245789) (lf 7453313359374526644262) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269903) (lf 1008885487810838544) (lf 1269903) (lf 1269903)) (node (lf 1613961) (lf 1135030259721961548) (lf 1613961) (lf 1613961)) (node (lf 62129454227497) (lf 6789140486433576091660) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260681) (lf 891816085010481200) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13745036271621) (lf 3506491) (lf 8117459212916736180292) (lf 13745036271621)) (node (lf 128104447385737) (lf 1135026961187029016) (lf 128104447385737) (lf 128104447385737)) (node (lf 8929206034056095482002) (lf 778288) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 882786895388868628) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 3195245) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 837761894768394280) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810525) (lf 7231754255613330292744) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259515496) (lf 6936804524210208047140) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 31337759285257) (lf 11274838056) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 123159127523406) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 8560090965708674318344) (lf 1876131) (lf 1876131)) (node (lf 1007711) (lf 120957419880486) (lf 1007711) (lf 1007711))) (node (node (lf 417827) (lf 102264245534736) (lf 417827) (lf 417827)) (node (lf 1053962173398212802) (lf 9298276029010826690656) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712016101) (lf 8560054939110678544396) (lf 16712016101) (lf 16712016101)) (node (lf 3227925) (lf 945864778902454320) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 13556596784) (lf 286725)) (node (lf 1351717) (lf 119856431841296) (lf 1351717) (lf 1351717)) (node (lf 51132458688581) (lf 74773166424072) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712016041) (lf 909804095509233676) (lf 16712016041) (lf 16712016041))) (node (node (lf 9740061028098481635332) (lf 3547567) (lf 115461874925636) (lf 9740061028098481635332)) (node (lf 1044936279962468488) (lf 1135039055815114776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158341) (lf 14966734898) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896947) (lf 1044916484390125588) (lf 7986896947) (lf 7986896947))) (node (node (lf 18143082815497) (lf 3211631) (lf 18143082815497) (lf 18143082815497)) (node (lf 1089973376418857106) (lf 981877083783921704) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398294605) (lf 9002641686692668473352) (lf 51133398294605) (lf 51133398294605)) (node (lf 13872528070710125199416) (lf 103365099356196) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428900450345598984) (lf 878301994572759086) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 17248493729) (lf 123159530176596) (lf 17248493729) (lf 17248493729)) (node (lf 1990891) (lf 7453313342881852227592) (lf 1990891) (lf 1990891)) (node (lf 2105583) (lf 990883184735125542) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597579) (lf 3178789) (lf 101167015591986) (lf 1597579)) (node (lf 100617059377319) (lf 92361661317144) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322920488879339945998) (lf 1004406080392364044) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930667) (lf 882782500026875916) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885902347) (lf 3342667) (lf 120959567364166) (lf 2885902347)) (node (lf 12684976269) (lf 14227767324) (lf 12684976269) (lf 12684976269)) (node (lf 134705007206597) (lf 990899676537126980) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329415253) (lf 108861583835156) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 1107986675685277862) (lf 11677564974) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709890978005) (lf 6567779555349635563528) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615723) (lf 127554355527716) (lf 8389615723) (lf 8389615723))) (node (node (lf 981886983751221386) (lf 15033983072) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11953868503918561476612) (lf 138554572243056) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443580645) (lf 108860778528776) (lf 16443580645) (lf 16443580645)) (node (lf 17249050873) (lf 8560172049193664806954) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074084997) (lf 3162411) (lf 108863999754296) (lf 11074084997)) (node (lf 57727112241189) (lf 11677319192) (lf 57727112241189) (lf 57727112241189)) (node (lf 1974417) (lf 1004423673115541524) (lf 1974417) (lf 1974417)) (node (lf 7449927727) (lf 6125057704176870785044) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559941) (lf 3424599) (lf 14093746258) (lf 15944059559941)) (node (lf 91277957943850287122169870) (lf 1008922871206674460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804116066455) (lf 1099000918181838922) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863572) (lf 747687701318516772) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 15944596496389) (lf 3473791) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 12214435894) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 7453232278088559411208) (lf 1827035) (lf 1827035)) (node (lf 68727732019261) (lf 909818389160394790) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 221207) (lf 1135023667417153620) (lf 221207) (lf 221207)) (node (lf 15503843527) (lf 1080980466318344268) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 1098953083654602760) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 97863783039024) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3309875) (lf 8117477222917199183932) (lf 11208302727)) (node (lf 57728185999369) (lf 16643981336) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361361107) (lf 122606955397162) (lf 133605361361107) (lf 133605361361107)) (node (lf 70926084186217) (lf 7453232284685629177876) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301723143) (lf 3195235) (lf 5301723143) (lf 5301723143)) (node (lf 1369121227842846736) (lf 102265856147496) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 121510733373595) (lf 16375513183) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130743) (lf 891802890870849572) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 10939367448) (lf 3691192343) (lf 3691192343)) (node (lf 1126003273486450842) (lf 136351925076026) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 876647) (lf 882780298319101960) (lf 876647) (lf 876647)) (node (lf 139104664395965) (lf 103365233573926) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214830105) (lf 1008885487810871312) (lf 2214830105) (lf 2214830105)) (node (lf 50033081294923) (lf 8265105228598277226574) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860044840) (lf 738667311950757900) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3260685) (lf 103361341259824) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 14093533232) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 138548129792016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132458688525) (lf 1004418174752014344) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255283307) (lf 76973062094860) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731907719) (lf 3260741) (lf 127556503011396) (lf 9731907719)) (node (lf 10994736881380318601250) (lf 92364077334556) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 51132995510293) (lf 12348809272) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 7748461254658811691028) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035244958226898321416) (lf 3441009) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93696104730989123407855654) (lf 1134999473396219944) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 666607514862911496) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283625) (lf 8117450188125295378468) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946378251) (lf 12214255651) (lf 1946378251) (lf 1946378251)) (node (lf 17181409440) (lf 123159664394326) (lf 17181409440) (lf 17181409440)) (node (lf 8929278100447367282850) (lf 9002839845076273135624) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 882798990016774186) (lf 2056415) (lf 2056415)))) (node (node (node (lf 872488965) (lf 3309861) (lf 11946262578) (lf 872488965)) (node (lf 127005875314855) (lf 123151744991256) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893197967) (lf 990868890211549196) (lf 13893197967) (lf 13893197967)) (node (lf 68727060930637) (lf 8117477196528920117260) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403029131) (lf 3408207) (lf 990900776921169990) (lf 10403029131)) (node (lf 12617859212) (lf 16107044892) (lf 12617859212) (lf 12617859212)) (node (lf 1098999269653364932) (lf 122608700719172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676557187077582389332) (lf 115458653700116) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 119858445107246) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520916) (lf 7748371176069194350600) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599027) (lf 990882085223497764) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537050976269) (lf 16643981347) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369674949) (lf 981884780365316150) (lf 15369674949) (lf 15369674949)) (node (lf 16443547813) (lf 909801898767892488) (lf 16443547813) (lf 16443547813)) (node (lf 17249018097) (lf 127554758180906) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221601413) (lf 3309867) (lf 115461069619256) (lf 13221601413)) (node (lf 31338833174537) (lf 1080959575597105176) (lf 31338833174537) (lf 31338833174537)) (node (lf 63227757764691) (lf 882795693293994020) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194343) (lf 7231862348601457147924) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797112474035109892) (lf 3539291) (lf 127558113624156) (lf 9887797112474035109892)) (node (lf 131403384971431) (lf 1008926169741606940) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553853078) (lf 1004423677276291154) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 91270471270436) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 9664225296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 119858981978166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585337444088922204) (lf 8560036922513145774088) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727329235005) (lf 1044926379994775590) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778263) (lf 1135030264486920288) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 1008923970718318668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 7231790286609372577804) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 909828284765110320) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 12617351228) (lf 11208417415)) (node (lf 92919941079177) (lf 1116994970222805016) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410953375891) (lf 122607492284464) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577312605488510992432) (lf 9002758786880050085908) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956871) (lf 3178857) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 117659019165736) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 5460866824533992112136) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577781943) (lf 1044925280483147812) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 107214061027356) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 14362001484) (lf 68723570860061) (lf 68723570860061)) (node (lf 942147) (lf 990866690986606600) (lf 942147) (lf 942147)) (node (lf 1139548161054572732) (lf 107763280150566) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6509830169) (lf 7822176171160722800656) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385855918146) (lf 9150593983432754987092) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 132506789404841) (lf 7231871351402665394188) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408145) (lf 945863679390810160) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 884784) (lf 1335429)) (node (lf 125905424130181) (lf 1008885487811264528) (lf 125905424130181) (lf 125905424130181)) (node (lf 59928551661581) (lf 1044909887320743944) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255266891) (lf 7453313345080875483148) (lf 8255266891) (lf 8255266891))) (node (node (lf 11342520453) (lf 3211591) (lf 990899677409542212) (lf 11342520453)) (node (lf 11745452171) (lf 1008898681950502940) (lf 11745452171) (lf 11745452171)) (node (lf 12544308438262509879316) (lf 12617244732) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880275) (lf 846758101054357524) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956877) (lf 3539313) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 8265096200508301541416) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057741) (lf 7453151213295266594824) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153058410315284712) (lf 108862657576996) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107127819) (lf 622627) (lf 6107127819) (lf 6107127819)) (node (lf 614467) (lf 123159932829786) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 8560136001704948105224) (lf 7047258181) (lf 7047258181)) (node (lf 1153058960071049438) (lf 1044928579018031146) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 8560136028093227171896) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 783718697226534936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092016033906830) (lf 1099000914021089292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408012) (lf 120955675049996) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624270987) (lf 3195219) (lf 127556905664586) (lf 13624270987)) (node (lf 26941189349415) (lf 116553870311452) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098999269653250196) (lf 1004423676470984774) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641320661) (lf 127553281785876) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 66524279021593) (lf 138550143057966) (lf 66524279021593) (lf 66524279021593)) (node (lf 138553297944788) (lf 738665112927502344) (lf 138553297944788) (lf 138553297944788)) (node (lf 16846315739) (lf 1098968476817391652) (lf 16846315739) (lf 16846315739))) (node (node (lf 85835946946058649289785356) (lf 16912449571) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47834057990151) (lf 954876376337989708) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449944167) (lf 120955406614536) (lf 7449944167) (lf 7449944167)) (node (lf 2105585) (lf 1044928579286925354) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7231862348606289805445) (lf 3178801) (lf 12348915768) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 12482723864) (lf 26940786647049) (lf 26940786647049)) (node (lf 63227757748243) (lf 14966620196) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040943791) (lf 8117306064141126238228) (lf 16040943791) (lf 16040943791))) (node (node (lf 79174300680324) (lf 3375457) (lf 134155988795496) (lf 79174300680324)) (node (lf 130853629149350) (lf 1117015860944044060) (lf 130853629149350) (lf 130853629149350)) (node (lf 67626206978131) (lf 14764728412) (lf 67626206978131) (lf 67626206978131)) (node (lf 8121147447) (lf 765702099828031524) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558232961156) (lf 963877532305375248) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648923) (lf 138550679928886) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585337444088922144) (lf 6567806576947399835656) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 114852675792889672658288700) (lf 7453286337776762372134) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319055) (lf 9663873040) (lf 1319055) (lf 1319055)) (node (lf 1908935) (lf 1135026961187029068) (lf 1908935) (lf 1908935)) (node (lf 62129454243881) (lf 666609717912698892) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178761) (lf 101162317971504) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3359035) (lf 1044938474891575356) (lf 1122313)) (node (lf 128104447402121) (lf 136347495530520) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043744303020015894674) (lf 122608700391472) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194345) (lf 765693307761541140) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706443) (lf 3309929) (lf 13892706443) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 136350717116456) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675162) (lf 6567671468958578475016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440393833) (lf 97867541135396) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870385950048390) (lf 123158389325852) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091067) (lf 16643981388) (lf 16980091067) (lf 16980091067)) (node (lf 1925349) (lf 6789203534629336137736) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 111061815083046) (lf 1056863) (lf 1056863))) (node (node (lf 303139) (lf 95667175669776) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 8855446081551400173658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803301) (lf 8560036924712169029644) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522833) (lf 107759387836464) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1098999263142838320) (lf 1335431)) (node (lf 30239724216359) (lf 8855391997673941401616) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285601103884) (lf 1004384090159480844) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846250187) (lf 7453367388276404027404) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885787659) (lf 3342663) (lf 1098986069003436100) (lf 2885787659)) (node (lf 15771984011) (lf 12214255644) (lf 15771984011) (lf 15771984011)) (node (lf 121510330785941) (lf 1004413780731969604) (lf 121510330785941) (lf 121510330785941)) (node (lf 16309182643) (lf 8117450179329202356244) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669463) (lf 9150666016837537234984) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995575837) (lf 666607518889443336) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153058410315186360) (lf 8560199067492894195748) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698111123) (lf 13825065027) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 131956428636256) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 107761266884616) (lf 7315693605) (lf 7315693605)) (node (lf 8658067553) (lf 9002839863767970807850) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630683653) (lf 3375401) (lf 8117450199120411656248) (lf 4630683653)) (node (lf 1384489) (lf 954855485616750616) (lf 1384489) (lf 1384489)) (node (lf 16175079631) (lf 1004413777510744084) (lf 16175079631) (lf 16175079631)) (node (lf 7584211051) (lf 8560280119092047478796) (lf 7584211051) (lf 7584211051))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 1044946171472969802) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 136347495530524) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 14966931530) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641205973) (lf 990873289130475540) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 8855419035764380090414) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 6567788562548890320904) (lf 778331) (lf 778331)) (node (lf 16846119099) (lf 828753594659766310) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 119852807847971) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027736546106338197510) (lf 1117005965339246668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 8560280116893024223240) (lf 6912794663) (lf 6912794663)) (node (lf 3195139) (lf 909824986230177840) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3326257) (lf 107764756545596) (lf 4764803079)) (node (lf 57727112224777) (lf 14362001432) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020455122562727954) (lf 11140849702) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 6272640663966070390804) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 3490145) (lf 1098999263142969436) (lf 3154255887)) (node (lf 26941189333009) (lf 8264925063722461151272) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510733439179) (lf 15571083368) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986667575) (lf 765702103854563364) (lf 7986667575) (lf 7986667575))) (node (node (lf 14228299908) (lf 107214061027352) (lf 14228299908) (lf 14228299908)) (node (lf 138001394393243) (lf 117660227125306) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564941984) (lf 765686710691774472) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067245757) (lf 101166210285606) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237135) (lf 1116971880478343184) (lf 1237135) (lf 1237135)) (node (lf 15637979273) (lf 1117024657037197388) (lf 15637979273) (lf 15637979273)) (node (lf 66527500738601) (lf 7231862344203410636812) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293449) (lf 909830483788398640) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666164741) (lf 3522875) (lf 111063828348996) (lf 22541666164741)) (node (lf 128105521160329) (lf 1080987063388209176) (lf 128105521160329) (lf 128105521160329)) (node (lf 1744981) (lf 1826864) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 891794094777827348) (lf 7986913395) (lf 7986913395))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 8264979106917989695528) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555817045) (lf 76974940848136) (lf 53332555817045) (lf 53332555817045)) (node (lf 113643749955258445950943288) (lf 7231952429390097743908) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84626873552489231146975240) (lf 13087604776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516151) (lf 131955220676686) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 801715507710803976) (lf 1925351) (lf 1925351)) (node (lf 974959) (lf 127554489745446) (lf 974959) (lf 974959))) (node (node (lf 1351843) (lf 9664299024) (lf 1351843) (lf 1351843)) (node (lf 981897982089117834) (lf 1826879) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638241449) (lf 828739301008605196) (lf 15638241449) (lf 15638241449)) (node (lf 3277077) (lf 13288128560) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p37045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4434780804103ee01a48b990590b2215f42bd802b222645f644887cd105e45f2886c06922e641642be857b008e415c0159155024616c481e839320ae16442bd85772302386415482a5206a3e743a686130c6623ec47f87bd0f8a218445a888d221a1024209904920a6100c26984df209e121c340845ea21b0e4c8a791131d2244340989026a303105c01d9113111a1f1447f86370c6a1d34309903505463e72889c393229e0eb474884870266413a885c6130c690c2644787c90ffe0542034d18720ae0c2481a80690b6240f401d82a91c3101a68c39057061240d478080391c3201a41538f9c80d3461c78080671ebe091c82b81f900d2411c2dd80591fa20adc8859112861316448b9905900b2019c7af8069208e16ec00e918723023e741848f010b6240f401d91971c310c26309800303f245cc82c85910afa15e4123820b104e1ef4419884710c20894149910d06160d1c1849026a303019c7af81f90b224624780824720ae46041055189a30e16c481e803b2335461e8c391891e02462c7ce918f23370a9470c518fa3163e748c380671ebe463c81e905700d2411c2dd839500b200742c88417075222243de8895077e108482b841703f245cc82c857b0aee46643088401209146662c883a911121ef447290570ae64654341874d204e459c81a518ba30e019c7af918f207a4624780905700d2411c0fc85bb072a01648b990590b22184c8c591978c2607e415490351fa21d34334824d056e18cc111886311f546561d48639232722348c8c91f11fd462e70c8417013e0ea444487bd108e462c148518980ce3d7c0fc85912311463e0fc85910b623c048c4c247041d461e034904700b200748c4903d230e46362d88f00a3170adc7e85189905e1f3444888270f7a22542dd839522e641642c8857b0af20f041d584b908fe121c23c904ea30f460482b5185a25241228c0c0671ebe091c2c89180a3071d34359518190521f044788069208e16ec8aa85e2a2e7415c8c091730b5e3c042d6903d22ff01042c8917ea2bb4574423517da2fa083a8c0c5af1e0216b481e80410726415c2c8917b075216bc78085ad207a01042c888910f9a20bc8bfc20d22fb09647e8517b8812105c8bcd049016638628b9c82f0f9a224441387bd112a16bc78085ad207a01041c985a720aa16442bd857722e63a441d48409082e412470c804b01ae046c6c49177880245d6210842b208e16ec02f83bea2e720bc3e688910b5e3c042d6903d00820e4c2c89173209210241d451738b5a40f42bd857722ea45cc20151758b5e3c042d6903d00820e4c2c883aaa2e712242479171a0a6137c827516f8f92246c359516d9e0200e482c81f70b22084420b83930b2215ec2bc8827105e1ef43e688a111220eb48a7847f091a121c7489053209e04cc23d84d309be4124050861107e945a62e982ef03fa16442be857b0aea1a8c34185b30ae616ec2de90471ebe01cc1e79169047645ae3788175065145a61378d891fa2042406551678afa15e41aa8306a2cb07dc1085163a09e458626f847aa2bf22848aec92f1111456e6c481091fa1456601c8210a2af11ec82751558cd23f428a9c393229e3a448a8c0230026055a8a7c5a1007e124c1d6514d8b1615e41d947d382a2053c00781e702ca06f440788110faa1f4c40d880703a2016c0c3514b8d3a1cfc18351498916049c0a851478b4608428a2c6f102ea13328a1c1eb03a2154c40d894311ad450626984df209e0e64340812708bd44fe0fb847f0936413c093821102a244f6416913b92121ffa89cc59f007207dc1cb841122724164108882710561ef43e288a111ca1f9447f83f5019e18e4287905309360f6c1e8904f20aa411c34085bb0ae544e61cb84a1094e413c82984d50362103c1fa80cf114224bc3f151378e121c3c3cb513583621064068513382d21b540c387052263202c470892aa25f075c0ea82db0f220caa0afc65305b505660af801502b144a61cf91288c77171413a831b00de08ea31bc63b0ac618da896d12302a944ae308840d0c7144a631180bd0801449e2b485e4a24b163c32f86910f2d20f600380051079448e097812d03c54486430892f1231445e88b88328ee3152c32e84368edf1dbc3c18770a23f01c401550f7840a43da41ec68305e91f463e8883c913b235444e490b9286242a88ec92f1141446e3de8894a23307fc10d510d800e00148865117925e23ba884c39b22113b6630986111db144564978846a227001c0018613052144462068ff290eb1f4443a48b98f9222e2887c7c111e144361a4868305ed21963e48864912f1f0444b510ba20e088a41ac931106944262d684ad076522963e688a4a20f20d44988848a20b1e843804863925e20ca425c863123e212a881c1ef0a7a02042aa9101822a43fe46e87f392261fca87ec16f02e600aa87dc17102da00aa87cc54701e603bc015846909ee13d430f8400812701cc11d408d811a024c01546cd852e0b62363c6cd0af21b1a87bc1310d2a0c1287ad0f5209a105c81c50f58822102c82150f38b2a1bec357420d83ee0832878c2010b020bec11e50ef8f060a6c1b450ed80d601bc0f150eb84da0aca874c04f0765439e025815ca1cb4394873802f00663722873d0e51a1200e467750e5806200dc01e8cf0a1c7438c71d841521a1438e20b84131c6d) (ReplayFast.packedGroup 6 0x19141c082e301be0b1a8ddc79d0e5218bc28587590ce224d449b890ca3731eb41c751b78a7a1e942aa51b583e60e3a8c4c59b231146ce88a88268ff346b43fc51b1a3161e9c3cb47158e1a1c543cb51af81560a428d6c92f10c146ae0ff805104353c5678a85a30b3e427a78acf130b363c528d4c25704963b2a8d3cee5048a3d0a8d2c13d08f90c461bf8310a347055c44551a1806a0ea28cfc39d00da03f41e742fd805643ec17e8328a33b02cc1ff48539286214a8ccce49048a39828cbc53d0aaa06e48c7c8d9231b24dc408490b921622b28c5c7310e5e163a8c0c61b0cbd45fe1008238a2f702cc20040938402024a8bac7b3067e0e428b9c61f08020ff401287370b1d45b62d387130c1145860e48110a2ab064c26e51538c8a0b84339513f8c8a087c16451398166100a46fc8e111bd444e1bd876a991b012c891802a91ff19343cb48f18436015402884b6914317c438b489583ea0e42423c69f027a0c12419c0f10fff07cc09047d98ae645fc31c47d5892604940a8420f8b32083a3e9c5bf00c20f023e6c2450f9308343e2c085042320a40abc9310fb101a62c8806920aa16ac2d48f01207a07dc0208211105e1f3444881568e431844824415780d241542d4903d20ae1c84204904922f6055a3e0c0430f7b046c06b472180d241542d4903d0b56169c82b916d1c320e4c780804120b216448a783ad1d2211fc025911302b9055e03490550b5240f41c985ab1e0201042d3916120b101a62c880691b12454c3908f0103ee097c0ab8f5f22ea1ef4419820f10521f043ec88f10fa9055e0348d890e423c0412f9153112a41242c890570c22083441587c511fe055c8aa863282af01a46c487211e02097c8a9859102ae415c106882d0f921ffc41387bd116a228442387bb112a412430881f722e641642e9857d0aea1d0c3a5874d20a640d46468e19009e0a9c1448f9d01560a443e982b50a7208e400d844501ad32363a590530e8618441cb80a108221f4c1fa84d30a6d1f4e23f861103ee0e5c6468c8f0e961d34829849b0952413c7488681024e44fc89c87d30326117a0abc0691b121c84780825f03ee454c2c88157041d45e6025815482af01a46c4903d22e6454c44a9049072e41642c8882f0f9a22441d483ab081611fc2498e191d22012c8c08156a2eb07dc413820ea2e3174c1f147d583f216f4129805d044602142f182e31fa11c860348d8922e21f5238ec7210f0a1c723ead057191e32348b9905900d236242d8903d22a6225482484090c220e5c2c883a911161f04478888d0f8a23fc8aa85910bc617a431885b90b6e1be43a587450f0225043ea88d70a9e2dd42218b72a2a700d4019918d207922568a9857b0aee22541ca9047085610028b1c7a90ed122568a980691b1216442bd857722c640f42d88f0104be100410688270f7a22548ba5177a32220aa8b8c2651fa145a646189431009458e8b9905922a601a46c4916111121ef444a857b0aee45da8b0c5910af615dc1d5848d090e45c4201515380d236248b990590b22008c0598e19005e458481e839322d2454c1d5917922c6414a8b4d16920ad45f612f820ca2d322343e287e511121ef44728895108e01a46c49161207a0e4c0598e19005e02f47ce81fb013a008c8b9905922f6184c8c7902722ea45a28b0c0691b1202cc70c802f017a3e740fd802322e641642c885b11e02415c12f8613041a209c41587bd0f8a239447f915720a6458482783990d0215cc2dd83d1208d45862bd8579093645828abc74b083218e2034c069207a16c48be8f0080d345cc82c91570ade01a42c8919920a612348bc83a511121ef4423918b1c3202c48cb8f9ca317455c2b7917320b24664829848d0b2201a48bc83a511121ef4423918b2092465c05e8f9ca33345cc82c91570d02413c03480230af615e48cc90490166458c26f8e1908fa00ec25c917320b21a0482784df0ade15a42c8857b0aee0ff4210842b208e0eac1dd919ba23622228ccd1990812415a8ccc069231638640588f9d22e641642c8915311121ef44239197a2e641648ab8683204e15c42b68069013a008c8c7c57d0af2463a8c5d17320b2455c34190270ae215bc2b6856900d2027401185910afa15e4205915311121ef4423918b1f3a463e1498347060d462e01d9198a2af455c82b5179882a101c8bc51638af615e423f848722c5459e12c820ca2af01a48b990590b2245f478085b1207a0e4c8bd915311121ef44729157209202f47ce81fb0c2615cc2dd83d9208d454e1c983a508fe454a8abc61100d245f478085b1207a45ec1c9802322e641642c888e507b2411c2dd857322ae459c81a91898e9a18e28b3c1fb03fa3e748b39026a2af0e4c04e80230b2215ec2bc88fb11fe1ef43e288a1111a0fd41d284d308fe121c8ab51878ae645fe47d892f11c945f62e99173040e0f742d951598e961244359406980d20f7481e420b83ee082a8a0c1f722b14436308863480d345f48b990590af615dc8bf88270f7a22d40348043008a3864748840b082a124c82490532282100a034d17f105e1f34448910d1e0201041c9806922e641642c8857d0af600ac8c08e9109260eaa8c0c82f0f9a22441c9917320b21644099904f090e0eaa8bfd10d22fe3c028bed10d1e0201041c981f722e641642c89181008a3a448be914ea303)) (q (ReplayFast.packedGroup 6 0x2e9440cc65305b1073e0f381490a4206ec4088937100e23640c481830102073c50684450aa22e8210dcf051e1211fc1a2830b0706299c4d891cd06da2bdc5d482a305520dd45b38ab11b02472c2d791d70b021a3c34a8691043613f4008804710320cb40ef8e2f141a020492b8d3c903326c411c8819245a194c16c81e10f2d3606558847f068a299c4d891cd136a2bdc25a84b724aa39bc0a3925f1b0249ac16a82d723de077c3c8869f0659360653389b1239a2bdc2d582191b024964935cb3524d30b7c1708a0d088e2e9292fcf5324c23d0a92cc2d501f203c404d4e6f9cde372c73286b10076497a6c0ce69028e36046a992611a8936066c08f4aa4ab13f455883450616299c4d891cd17520c5418e831b24aa086c0088047103248b42e282390ca60b6422181dd03c214d427082d290332bdc1f188190b9e45fa92ac4fd1562299c4d891cd15ee2ea42d5922b10324864078844505b214d43ca84e303c520669328ba51066283404082e5103235848658d669033079c0c8837d037620646878c0119de20440b18103126e207640e81d09e132ea45c58a6706da0aa41ba8b67156206440f381490a4206ec4088937100e39a44d891cd1e1248ac10d801122fe17142e7804707c548ae2ba85ab24a208e2784ca6715ee3c2403b81889e1320cc50680811a313c165d48ef513620144034821a9deb26c4028821b0b5e050453391cd06da0d14185837516ce2ac48f4815903ce048c099847f103213f4257481983221cac1be81bb1032203c4438943127e21dc1a782f510c224bc48c86b10eae47843cf8ba508862e82726d2431f0536061328f7e871b0e2c1c68a6715ee2ea41a28f071562360418a91b5141a0e3c76381d724ad364601f83aa9a4347241d54d118b4e1824421c5810d890e361c686c708fe26c457b8ba9239647342d786950d22086c8d5804714ce46d4506838b071e02041a281d306160d9c5588b6706de34446c890cb1af10e365d492591a420e341c58a6715ee0d14185831510862ac46c0c36f16ce46d4506838f0102074c6c08363166a0a2c1c082df01be0b0c92a826890873c247268ef5024a0bd4430892f12321ac40a48ab0907b249c421438d94ce2bdc41e838d03e622469158a0d010234a241ec345062a20f45588a6715ee0dbc5b391b5245628341c7808103a634946c082df166920f61a2831506163c2477a815908fe1ac448c891d125e2354430889105ea20f41d581231e0a014c0aa486d924e21b2933c51b1741348692c8ba91a4226c4028821b0b5615d457b91b514ce48ac506808107160e3c1a281d3062a0554558801d047236045b3836f1aca0b945d292658ca619ea6c0c29506c534861c589b1068a0c541858a67239a2bdc8da8a0d24320e3c04081d3156249946908d811b4a05248655265a4ca36446888d790926432a932c36f0e9a2d9c1b182a51a3e06bc6825263846a08dc00885750435496692c8ba8a4c31ac492fc3ab24bb473c48e525b824a48a292ccaf7236a28341c781d724ae3d047a8874d1ea5495e17282df174a057c59a525590a620fa929c80112394946033807307c50b4e3cb82d303c5493e03985cf079d493607c80f500550eae1c983aaa497160c010917ea49314b42af52479d0a3f8c0d78e0aa1df06848775245a48a122c2438e9ca48b3abc249908688f30e8423c52439ede124c7345241832206ea844c48b211148fe0d180ed03c548f60f588e3037648ee4438818a4730664396844d09b548de39a83648aaf14f42ab5235a11e3adc24790cea467193c326858ea463236c492c927124948be29e81eb0a2a154a67dccfb245e06cc0da8ceea45f346c0d78d00a45b17143044cfb9a2233ec0d88d94a457019c022809a9c67102420b8e32a1970e4c01f814307560bd48d68888a1333b0484c8489219548a61c9803f029e47241d544798d3e11e2913c3a1073612d2912c7a90ed5488e2a486ed0792133a23cc13d08f148869108ad70a222afa910c5150a3e2f6a90fc7a911fe48242c7521d87c610ac1e7521b873e188c2c75219808e019c04d52178c26027c2b9829111da21464428850a42b01541d95213826611ea908d2092419483e00e809aa41b019c11d520b8a8e152423a52098b9a17243cb42f583fa0bd2903c4891b3d48161d0813308f1480e39a8366a40336dc2428db291ff1ea447f51ff8f5a0e328fec3a108f147ee2dd805f0bca021c8fcc8f70fbf23543ef51f78402171411b51f581be0b228f9c73506d147c62cb85e4a3df0b5c8f6c65b0cae163a1d3c393074d46ee0fd809f052538be154812088630f8c21883ce9c4f1ee41c84e23974a2e6c8dd8ba89c3f387c7138e2308123902713ce1f1c5e101c71351eb8b2e0eaa718c1ff04da0ca411e4e2f881a387e7188e2f0826387a8f4c05102a9479e3c587830e3d2f4e5e98be10a062f628f2c265049637da8f1cd511ae609346e151e18f3a1d5a8efc40f0816425a8eec03b23a5476e348869506c947660fd80ab0525475e8e591d58d8e1a4c25851d38b3a0eb28e8c4170b3a184c1c981fb013e00ec149915d0759473e46a8890a39b16c402a821aa39716bc362480191aa20028e4c8931007221440151c78afe16043a040938b9e024a8e2d0d10812104484690e91c6d470e3dc81f5071947063d6876ca37f1ee40fa838ea37b) (q (ReplayFast.packedGroup 6 0x450a8aac39323293c261008f089e0b08047825147840248aa89fc201242144d60f591968f9b00cc3e648f183fe23c24a5d1a9234d154e3d18552929300dc89a49478b3645624a2c59b22ad250e170913e9283151492449378a8e48fa49ac53f247124c620891de925f105c8ee4927806a47aa47fc73111fd247e1c091f492370e4c8e9491387264682488c619235d238629f9154912b1ed444a48d5807a451a107c1f7041d23361cf91728fab00fc3ea48a18dc62282443c59922cd0bce0fe82f2841307dc10442c787020b1a147c1fb051d0a4e0fd8292852307ec14843f7872e0fda1ddc39507750f061ca83c086270dfc189422583f20892111c1f9044508860fc822085930e0416442c387020b0a1f9c39707e50c3e1bf830e85970e0416542c587020b1217bc1fd05ed0ea61c983a8874b0e4c1d243ad87260eb222ec39908b90ef61ca83bc877f0e541df43c3872a0f0a22cc39908b1116e1cc845a89bb14fc26e44278a86109a406c887101921fe443887e90e3221c43847f7910e1fda0e8c8e103a1205e470881691672384459488591c223323fac8e10fe9202e470880a833722140cd400f910a003a42fc88510bd20c644288308fd322143f447e1910a1f82434c88510d11f2e46a87ca9177235445d490992262442458c9131161230649388c0918f249c4634907926e24d2465c937119522fe49b88be915724dc4554879926e21e2472c94311c91f3e4a187ce9193250c46448c39286230a456c943115921de4a1887690d7250c43548ed9212246a469c90911a521ce484887291a3247c46848a3923e228a441c91f1105216e48f885a8fcb247c3f2464b9262192a42cc93110b1208e497882281d724bc07547bb925e1eea45ac92f11691e064a3878091d7252c3c048e9928a1e02473c9490f0123964a087808c97241c325457391d215ca412c8e70ae5208e4728572904323b42b9481f91d615ca0e8c82303a1206e41081d0901b20940e847eb903e07423e7c81b03a1066e406819a81d71fac075400f8f9e003a3e5c7cb001d1f1e3e3800e8f871f0c00747bf8f7e003a3ddc7bb001d493e02984a907650d4e1be8352869f0df41a7435186fa0d4226dc53f09b512fe2a084be8983150426044298a8610a21f8c39707e10fd61cb83f487df0e5c1f7445f8732117a90dc53d0aa5153e29e854e8aa314f42a8521984de4862713c1f51c4d4836100920ca1d30e6c874521587364852909c2032435482e1d09212a3b307c48db51cd8c3247628cec39f2339469634f91a4a2730e7c89c514f8726453a8bdc59f2281452e102914aa29b0e7c8bd47d3872a1f4a8a2c04f229910de2a5843689e7151c27943b387360eca202c39f08090ffe1cf83fe87fb0e7c1fe4475874211d211dc201047508de1008236847b080411e4301840a0c02182c205060911f61d0847c88ef0e8423b4235840208d2268c54909a1133e2a484ce899b15242664303840a0c0a183c205060d0a8610182a0879f0e741e74401873e1002201c39f080511ee1d0847a8993152426444cb8a92132a2afc5450abd13ee2a384fa89ef151c27b44f58a8e13d227cc54709f144261ce924e9df70e849054ef98b5e46aa729c1ff2399392e2a49144908f0814423463b840218ea693c0532211086e10d8a6690230dd45b345558d061d5a10dc21b15622ea43638b8b02b205243538e5c84370d14558838315ee086c4088ecf00ee315c1a28ab103ce2ea43928af7062a019c6938a0d0136010c6ed8ba10a7a1e7c28d8555172605a40c38c050aa5155629e914508c2112c5cd819309b623244a185549a4f2ac40f3836d17521c942228ba10a7a1e7c28d85531dee23643418937126a1d5a408c38306da19f45d48ecf062a0dd45b38811141a02046928d2705be0b943418b35174a34e436285a724c920460f3844517421e7c28d8d3102f20e3210dcc57068a2ac457b8ba91022086c72383151c961a0c3468e5d1ca612742af92671cad086e1a28ab1043634be022920f02a9204633e8ba91022391c7248d09062a09947258e590d063974430c5a70d89204610d8a0d0102348c18a8d270d061a3469c84a51a5d086e2228ba10a36086c7918ecf1e4a1a34340831509563bea10dc4a5093e3b4479883150d063be203fc21b00fe3c023fcc12505ea1fe40a8438d8a7a154c46c893710220df40c89143037a0364060812080ff0e345d4821b00fe299c558886124af2e2c0a48e5490c32ea4533834507062184558455591ae155211cd1452446118411c81a703c60b341564ddb88862ddc5d280c905ca376a430cecf062a2182448ca0d010234c2430cc5724ae11fc1858e551dee050c86582f51e1a2184253892f1e562464358407f80fe3b24448925583e60e42448ca6711222bda8ebc183180b236c404c927101101fe1c1834515ee01fc403ca6718ae01dc1c1834506da0dd45b38ab102b20644403925680ff299c1b6837516ce2ac40ac819100fe301440391d71a65201e0f3814109fa127c0dd914510222e4c49b8169100e05fa03fc07f18ae495492bd1d71e49495623f84a909563c349308f2aa3af157c9334f09846a08ec2e482d89e0b024c11d85c507c539be4198447166a0b845d24e2f8266057210dc38d0436299c57b82a30722075c0f98a0d0102360479f92191ac5360616f82e5166a) (ReplayFast.packedGroup 6 0x24fa93bc1990e5a0d42939c811022101fe1bd807e908b066426e407fa4e62e845d48ab103d601fa33ac06722fd01fe42287b700fe081c3cf8674a2c345840de46758a3619d293ac5c522fd49ce2218844a4e305a40c352698e521372422c84516ee49c43d68ba517421e645d4862f0a2e49a41b6872391b2241c39152718f722112937c885127945ee2cf917b24db45dc31c525f83d6497a935c1a50e7e13e24a0c14903751dd63c884ce8ceb205490d466f8cea1dd433747238e461d62422cb77174a01fc57b8845174225041bd8ba892831e941b6862f0a2e2504934d21b249307bc533494191b2237448389090eb21dec33882590cd921165bb8ba515ee49a49358ab106da111450681e9019221143f7918d06ee07d45b38941249121164228114a4d72e945bb8ba90c5e1e749348af706da2ac42918a6703ce111450680c9010204543f787f5120e24543ac877b0ce149a657b82e5088a2832933c0f105b149860239118a4bf47648c781bca4af03842135249832206f291fc1bd2473463c90d494192822e2c28f8b76a457011c8ef407f86f601fa90fce5d0aad487622684daa3bb190c3394e6fa436397646f89149c4722b43f64ddb8cba0b62420c649059120fe4568428902b23648c688d710ee0db41ba8b6703221cac1a881bd0516030415647f782261fdc33948118fe62052391c72b10211a9e45c888e8cff03843e7407f80fe2ac43538ba117521c8c33f4807918e12fa391caf70e46146c3cf81eb072207540eb81f323b919fe57b8ba900fe376a2aad21b0eb20f7e48388d884d74764134d0ff022501fe03f8a668437094c777407f865e086c135807f15621a9c5d081eb1752146c3cf8af706da0dd415482a316ce0df40c883df1c4619f48e581eb1752146c3cf853d0e4a2bdc03b804704d2087492c921b20323e4c59a88df0cfe0afc47343df8e4a20fc4208877120e15541a7426b9dd6086e19786a717422ac45d4807f0e4a086c0f5851b15ee0db41548807141a0b7c0408b3504d608741ef48078f3e2bdc7378047223216ac9348b3524ca2e9490d8b7711b218bc483875884370cbc55886a717422ea403f821b15ee0dd45b38191049a07ac28d879f0e4a0db472e921b1e4e235c2d388771e561a0c1a746a794ce389c558807f17522bdc1b68383100e1b1c0ac8b8b0d4e052490e8e8a900f201c90ec443088a2e941728a0ca42f473c40f521190a220828fac05123bf16ac88c4ef582d2060a03fc07f1752477c77a51eb91ca235a8efcaf715621c8c1c881e503aa075c0fa81f317421e7c28d91dd95ee299c50680810a7a35b402392192232026c2bc8375054600741838b6705aa0c941be8191166a2d5406f921b02ce474e3e788d6a35f018c03281e2a3531f2c40f5101a20247628d3c1d111cd245e08886710fef1fdc48b4ef595ee2ea403f8ddb95621c8c7754d818036026a448c5a124c11c8e1b683911c4e07940eb81f3174228343cf851b1b020a2c1ba8b6703221cac44846ad878a133a2c8c72911c1073e070811280ff01fc10e8ba915ee0db455881cf0b223bd4729911906ea011c5b38ddb0e462bdc356884514193bd677a8ab0a32f3b942d08ef29deb3bac53385911752397657b821d06ea2d9c3958191049a079c1b68ef5166a0b7c15b8a0d06a2111472e51958f3e432e28d921a9deb2bdc1ef8a0d01e23c9c16d815f0cb6182272ecba110fa1e7c28d9194972703d416a43df83d20db41728ba506ea194c2218b6705ae2e840c8872b1725073e558807f043a0cbc5d48af706da299c1ef8e531dea397402391190b5e0dd41518b6724b2064459a92692196073c5c550cb88fe3fc480c8e83007e498272ecaf71bb639745c581491d0539761c18ba915ee0db44038ba10a36079c1548e239c4628340408d6c9c471e7c4198447087a2cd490d8b77174a2e0432488dd0c5e24243384ddb85520a8c7378a0d05ca0b7c5d28b35107b194c16b43df956201fc57b883d07be3baa403c55f0a4e10e42218b8116ee2e943218e2287bf299c03f821d065e2ea457b824d100e495c53381e7068a0cbc57b836d06ea201c5b381910e560f7c50682e505be2e9459a865308860b5c5d08b9385161e7c28d8891a4360d4443fc87f11c50f7e395819108fe0c2c0f3844517423954793879f0a360f7c90d8f0d11ae432c43b834e907b3bac1258d30847304f434f830680ff0cbc5d4836d00fe164411c8e5322320dd40238ab116ce0cbc57b86ad141a20f4422c08114cd20f613587239ae616746b3426b83d20b9416f8ba5166a194c221867b1742174c3cf851b04d6486c46f88448d5b11148cb81eb174108e65588ba914ce08e4363815917161ab40a48e5c84733b3c57b8ba91562299c1a2889100ee315c1c1832f06da0c7418d8067107a283404d8013002a010c0248ddb17421e7c28d82391dca09a42ce85a11082241c3ad423995622ea428d879f03ce2bdc1b689b105ca0b7c5d28b350ca60dd43cb82390e462e4c8b98169127246864048186907b01dc55881e717522bdc1b6844517421e7c28d921b11b6236441e890704d616542c9875a9123079c1b6837516ce22448cbc72b088a2e843cf851b22e624f48cac8df243545ce3ab859b0eb10e360f5838ca2cf080490f50f981da43e28acc39f2439455e0fd92169c6338c48bf51438a7a)))) (q (q (ReplayFast.packedGroup 6 0x1184266417f8a7a05a48e98556820706441be81e9102606dc08181090fd620240bf48139026203c40487cf020a05fa97ac05d04494b5e32e92d6a5e71ee42af52f183d64652977c7290eb14bb61718670a5934b240dd4ad78c5e49e255fcabf15ae148c5ed4abf8a36145c55f514b860e452c34f84f6a5c3144c97052eb82da0c92974c42725cf22c446e52e58a2607bc96f52e382ea133a970d1e107be476296fd21b07be1d5a96ec87111d52cf607080df167915563cf8554a5b70b6c114823106894b6692682daa5af03f416d467f82ce19fa96ac1cd02254b4e36f8310a5a300740aa52c7a58e061a967c19f03c52046089881103754b3619e83910f0a1e1c96052cb927e06f2964c81710f949e60c8872b24f206f2963c8090fd54b1649f8756a5870df443b87cf069e05841778328a583089c16d81df0655230e1ba88c29bb703f46ed52bf81964ae63f48892a54b0a4c02e92a18f96213a94fc5e524ff443c445525f80ee08742e98286a49307ac0a492b9245d2ea68c681bc974b04c40ad4ba1834a0d9a5cdc5770b0e1b22558c29b15612e0646388da96ef05240dc4b678102044a5aac0e1022126be94983aa922f18bc48b48c3a54a0a541c781d303ae4a8236ec1d7071d06ae46188d70aad01fe36e81ab00fe26ba558c2f9005526be3db91b4835726bc5d09249174a2e845bb925f03562ac259ac16502c60bd43e3c8650f8d06ae3d2807f0dba4aec5d485172436235c43b81f3071e1e1c0d58b3501e249fc16c8b6715ef0a2c533c191253d06ae3d2807f0dba4aec5d485172436235c31781f3071e1e0c1c4832f0a7a0e041708af7067a299c5aa816703561f3c0748b8083572d5446c89071156236c436807f0316064c0c88b9b16ce0d9c1778847062213ec3bc83e50eb206ac20e525f974249245d28ba116ee1b7492f8ab0970310f45c0525f8f4a146490d88d911ba241c48481f300fe4aec1c78ba90f0e18bc338877b0c8619143ac8b81166a0dbc079925ea57b09cc16d529f86de4a7a95dc1f32371206e3f9881a915f232c45752b9980a062295bc7850f161db295ac63925671fa448252b1a5464762703ce0b1c06101c70352af8dd21e5a956c3e72557192421346998d321e5a954c7b7071d440e32482c69717443c4144a0d8f0e0b6a4dac9b5082a103c7f649b59fe6102c80449b38c420a824d8c73d06d1245e06f8645122d1b7636e89af80fe46fa36ecb8b0cc21b7457b8b7715622e8428c8a0d019207a403f89b5136226cc4d787b7071e0e2c0eb81d914ce0d148818b350ca6057c119831d0f2e49f45b392a71752462c2fc9264a54f07a48ca864786de191a881c08105be04543f988dd0aa12e2e36e8af716ee2ac45d08519141a03245d282e50f4a440c53346dd97422e2c36e525fa4fa2d9a5c5cab1141a01fc3db838f0716075c5c58b3502be09d49324b8b8f6e299c03f838b067a2d540b3837f071e074c5bb851901be2e2c5d4925f032606445cd8b670e66480c8f992252382211c34a852b09f61b24894842d0bf619ea92fc53d03d21f3c46b85509717037c5aa816706fe14f40f4807f232a235c45687cf0876064c0c88b8117362d9c32484270e7e0f9494e46dd96ee2ac45d08a0d174a112492f8ba90a32476446d886d0a961e9411f80c900fe26d44d887ad071e0e2c53381d7065e0cf45aa81670dba0b8c59a865d05b649f410e822b04ea09b45b3831303221b3c89a87970292462c5c586c1075e16ca36ec1670a32476446e89090fe6236c43687a5019207a44d989af2202044403e80790392036c06f9135166a050c32e87bb05b623bc10e83130efe1b7433886730c5a179292fc51923b2237448487f311b2463446b887710a61e94064862f254e0b8c59a80fd0cba49f45b3836f24bd4a9e0f49161022219c41b780d901be18f45b3927d16694a9614a87830f0e0da40ee927ca547237448487f311ae214c17280df0c8a454c48f825302254a8693e878d06d1497e28d819124be030403f82af051646f459a829516ce064494fc72b06a14a7627d884706cd468603b91a0a43f487c338529b8aae30140c348fda21e23f294cc077043a0a1294bc191252b06f48c688d90aa14a4e4188892a52343fc2ab528f822246f4946c8530fd94a2e294855ea5131cb41f384dca50f0a643125285a1f60caa93dc0e9085101fe1bd807e8e471cfc27d407f95622ea493d8ba10e462e9403f9284902b0354069802a871b13ec27c84610a7101fe03f87b703e60e44533833d16aa059c1ba8b670a361e7c0f5836d2436205413c838ca50b1c8c5588ba924f62e84506851b0f3e07ac1b689b3135e0dd45b3921b0c8f1cac0c8837d0a361e7c0f5853d11ae236443b918d120e0d441a781bb037a1d643ab9173013e184c3418125019218d447d9115235a208c14882f50dba191c472472395622ea493d8ba10e462dda941c6dd05e91c8e28d879f03d60db431787232435495e3219256a4f7110c93d52818096035a93dc7b924f549fe078927d852a0b6293dcba516ee2ea493d8ab0a4df18bc3ce852303261ca41f3875924de137293dc62f0f3a148c03f836d03ea0e441ba833d16ce299c5aa837d03221cac0f381670eb224f4499881710ee06f41a880c101920a2c50684411702150c0e880d901d2048459a827305a949e63ac893fa476) (q (ReplayFast.packedGroup 6 0x141455b51418b3245029e7d3cf1885518626a93eca8bf1a540988306a79f12b423f8ce5194a33641c9892f111a464444987e91112447420b803b19be164c65f80a10c220fd405093cea8bb09e493053f98b4a4fe2a2dc5470a964672211c1ef08461e943cf8630a29301842df83be94f71a0453d9148a8b307bca2bc7a3243651569188704a2670cdc89954538a8a151c29854518c22103426a83eea89f1284a16516fa2de223aa26cb73154614145b8544b88160eb2a24c4a32855511e1d6929327f151162c3847ca887006c71854418a8e152ca1fc0bd0c461012299c7670a6550f634a8306884712f425d84250846469a073c5470a960ffc1fe80130aee0eca072c0e501ce1eea9a8c9250e09494e2a4854728512a0e0209351075929f620a83ac94f7494c3594a2d945a2a0c53d851b14f92a0e282850f1505440e0749102a877397490d5439824e1a048d454378f4a476472ece5d0ce51f0e3f287c2a86b0adc1115433826611f2a18c8ed11e950ae2a48547285550be09891e8a85b1a4c77d542b826611da9f9c683024a0eac4448893111e46b440193f2a8530e848d253e78bc64f9c04253dd8e7e06941b44e078c2216749ee49b5936a381a51ac20103fe0a0a517c53d0a261aac2a992310e0128b65168a35145d509e3d7871ea84b49fc2f1542384ca4e6aa10c31521e20c12a0fc061044550762e29406a7a3028420793d0a83715b422f54199176219aa0bc44b09fa13cc26a840f1785505626a8bc2a82707dc46a54118afe45faa07c623080550361328ef2a817028420880caa733097c9cc43f3814218441f954098b76017c1df491da30606bc48e8801229146ee30991baa80f0c5411d54058e6a1daaa01c5bd25e950062dd85e48f7f20d43df43f388220fca9ffc31506094ff60fb88bd106223529fdc41707514c36378930ca7f301048b253f7807200cc67e53f584460bac41bc85b106d482e26f920aa7e723b417b87d506de1aca9f8c5a30d06083417a93efa35a209a9f6c12b0d1a117a9c6d38d11cd4fae20486110c714fa600682f6a7cf0b8c11153e585ee21a6434882091030bdc8d68880a7c7135422f47d1875608943e88892a7c3218c11153df802a008c06b53dd875a4f6e8c98634a7b3091410653d78c2618e41b791cca307122c3409182a7ab1bec35853d38c2625129e8c4d507e945de8bb8634a79f033c287912aa79b02148fc85e2a79716ec2f153c98d2647f29e3c74b22554f16106929307514f0e01a83ab234602129e0c89d103d4efe30c921123994ef68ae83a8a77705a498493b9a262060a9dbc88f0d0623b4358525b8926496a9dac05f010d4ece37d807ea76300f40be825b267d4ebe2c386c4a75b004400e815aa6d320a48879368a75726bc10653a98c52208a9d3c05f02fa021a9d2c3030602160400e823ca74702c415053a1813e032a9cfc57f04794e7631180bd05414e6e33485e2a73300cc10753978c26208a9cac61907e54e4e13691aaa72300541d9538f9172226a9c6c54301d207429c5c8bb105d4e263e5882ea70f173c039823ca27b00f40be913ca70b180438b53838b3e45948bb912aa703006c06b537f885644a21ddc5bb07754df626f9138a6f702ac30c83f4a6f316b49bc480b90de202c0c15379894e43a29bbc5a921d14dd63348634a6e71a541815371813e033a9b7c69326db169c364513d829e44f410743c18b76017c1e0536b807a053c89e820ca6d316ec8f853678d1a04ac22e5365894a38ba9b1d1650d6223b441653618b5a4d7e02483b2a6bb1a0c358535b8d26482a9acc04726af16bc88c535580ce08d2976c64525d94d4e1be872b11c94d46949820ca69f080c10082d6a69b11c4268469d8f5e180c33d46998d3a1a623acc72b0eb11b36015924d0d994d2e01e8208a69303240f481bca68f1ae436091eca68b0b6416d82990456163a955c0e925554d0e3c287910cf54d0636a816909814ba60f880e125d2155a99fc08704230844106511f83c604dc88f533d82d21e8c99dc1ef2673060c40488db0aad4cde0d2873f09ed4b7e3cf92dea66b03b4077802aa6670644395834ea6631bbc196532f83e2155a189c6df02d60c4a996c1f3263b0d0c98e532b8a3606f2994c1690daa12fa993c1e7264b148c93c532390622082990d0211b86095c799531f84b63bba1efc3df0eb54c763d98390a4f30dbc93c531ba6364c7478182571fa94c76132825f1dc54c6e6b18d8b04b234a256bc36f15ad4c661328d98a62f155c988887190e2238a98ad0fd099d3236058820319194c4e0f581930a0a48fa85ec33521794c4619a81670dae0c4a987c49d09f547762f091dca61b05d42684a358a0628d2985c1ef030d4c2636a8700a17b059c97d50819c3e24c48408417217904de09d813703c54c1e2348534a60b42e471d840b21212b4e28b85190a022b4a981c46109914c0698085170a3628aa980ca790a3228d297fc4610969438e871908ca5fb145c28c8511159149263d29248a5f71e8c94dc1ef2535225619e8894a5f3497435752d382d64b4a94fd29f075121163968844a5ef1a54364516183d21e7406489168feb07a43fa881722c1465606481e923294ac60f487a50a2a4ac28cad19521ff43fc088529182d61b7c0e8886f0621474e07c823105b5206e40d8110902707c49488112836f) (ReplayFast.packedGroup 6 0x304c539817b02fa4a446488315175d078609393e281cf32d41ca87d90a8e152c2e98ca50b2e039c00381e118861e246288c2d18ae33946658c8703ee010434686f9104622241d48409233a32fa37cc60b0c221be465f4c518ba6039c62181e1000e329463090f7062a165c6168c5719ca3244a2d804104ba32fc20493c4988f1a4c23e40e7988e32940738597007e0eac445910f18c231443ec85e31846315c12c8c7e98a331fc3348ce498970b940894c47996a0ed48b84c3f8d2a4ffa61dc6950d8930d615182d89837013461385af1846446411f8c1b274e324a613c5af04da446260ec7a32625303e26a941b27a123560fb88d523662442073c0e7181e32942498ce8981f303c23f9464981f039c2448ca481cf039c23f85791df616b4a298c3a81cf11fc9af847f196a15242a38c27186a43a4073939108ed039e0738c0f091629f460e40e78282439423f80e718ae017c1ca859904be30fc9da8157105245f261fc25f0b3207dc0a2820d104e1eec65f80a1185930ee61d8ced0916333a61dc491090a335261bc89d105d30d623f8c35285a33642488ce8986b33642428cca986300c49d34c2788fe4852612c04301621ef2611c26f26b129ee0d9874f14f530861368e52983f00fc1d58889235a049417a931124511fee0ab87fa97f700f40a74bf990c61f5a5e9c04127552d060fd82b712212cfe24084072829221e02e933e8f131294a1546f98a8e152c059840483c3310c0f085450a8e14c40f087890df11e3e154876a8f1312ac3c4878f0a8a151c154876b0a691be60038c2c8ae707c4880453383f6164c9cb41e1800e1e3c3c481e10eda0aa461641e18a66001c2b98bd303c20aa40ecc78903b20e3a0f0ccdf0f2a07843c485450a8e30c461a874b0ea230dc61385af05464e4c16c8c230cf6309461082b70cd22cfc2818b408ae714cc0038cdf0f2a1e240ec867b17f6221c2b986f91861221e3c481d90a8e2fe43348c350df30aa41c7457397f615242a388870cd230d437c82a9054a516c64c8c6d198a15cc0fd839707424694a248cb7191232bc33e83490b2e4efa443c5450a8e221a5fdc5470a9630946418c8105520a942c98c7118ce2fec8ce8c7897f7184c206912b015623ec88a911d239a0fd41a484d518de494c63d4bd383b21e241c8488797f614045e94573998a13546694533988e312c0038c1f19be1e543c787890a8a151c2a5919d187e1034154876d187619ec3348bd2800f310c66f8ce5000e221c2b98cc318a2332ca2086810a6633a2628cca5288231ac1c98cc30b2651040fd8613199614cc6748487125e22243ec88228a6703042994be9a4fe47c22b9d4410ae631aa3f2c74b0d5d15ce4438cdf0ae619f465b8be919d2329433e8cb719961a34643945f19b212041a391d08ae7221c66f8ca50ae61f662de85bb196915ce2c98cd9082e00ec1c9861303f615cc41187d90fca22249b88521125d2fa630981fb0b262fa41c98bd518c6333c2438681242e24ba5f4c61303f6164c6508c5d19520e6420c874b0d021f625eac393091a4f4c8c9892e910f03043c487950cf607842a281d90a960f74a0b4811805e47ea299c533055d1f3615b93f48df315242a585bd0b76319226cc02302a9114e02e87cc820f184c9ba400799be15142a386f91886001c2cc8039020e0024298882f239e330c25484ab17a9041e37c8c43000e00e463c8c830c22114c6388533190a041c0ac445383b21e241b6838e88a304c40aa40098072221a003c6f91886136466f87950f1219ec01d802d198631640038c5119763282003c02d000e12a44088c56800f164c01d80090006001c2a48c9f18ee317430884110cd24dd447d911d10460fd4340845308a232c42558be8998f16c490a4c59998e316226cc4d919c9331e6578cbb8952204241fc3ad2572033a26ccc430df2337c26c945308fe12a42558cc7190a32c420886691c0d136637c84d928a520462d883b289b3041c3088cbe820f1be462184a908fe337c2c98cc3020e32ec63c8c9f073219a420b93db125d041e35186f9188612a423f8cdf0b26330c27e80a1082232945ea8e0710222224449888d0cd2198c03b911d0fd2464463d83f307ea502c067918909b2038408383e303760ed441f880e9023104405086a30b262f54703888911262234334911d0fd2464463d83f307ea502c067918909b203840f48810997316f402e82530445319665c910918c914ce2a28547095614ca661c49f28552f566528cbf19d2332c243944a94fb129ca2947938ece1b2a37ccc431986336453e8cbf0df251243c487930e2e103c2a38ccb09aa2f5237cccd9198629f465f840f2892337c2a48547279e33a437c8ccb09aa50cca318bcd0aae151ca31832f11b6202477a8a72a8c707bc53954338a8a151c5e853cf99d21bec64853c7900a061a22ac455076e1eea64ec59704be179262ec5490a9616f42dd8c5d2212327253ecca51986336466f859700764f3c53e888d232233a465f93c719c932d62a4854b18c2442465a53cf891a33a265bc5490a8e50ca631c5490a9616f42dd8c63221232da661d3cf1886349c6618cd8a82f04842244cc399861e3ca31941728cb50b466554178902505aa31c40f285a1e3c2a2854719421354a0b8bd10a2a2aea661d42d1976330c64f8481082a15142a38bc3178a))) (q (ReplayFast.packedGroup 6 0x1d6ea16875aa7734ee438052c383221cac96154758dae4d4aa39c7a30aad51c6197838aa8df475c2a8546d82ea0cb272cc2571cb151ae0b584bea8d32abc0a48b88830f059c4048925030e099478e5299a53242f291ed23d2435519e19f871893e307bc0f689f0a8cb2a7c0a48b4aa8c72e7c85e8b52a8c31e1c3c883430e31227644e939286270dfc36f92dd0625516e3f9810ca8a7074c27b5451889a12fa8b4d169030d513e0b7847aa897071c89a54499e22095c6d0544782ce2b32a20c2ef159950ce3d1942aa85b241c491542b83de4c5aa12c7a50aad508e0b38182a83f1e942a7490f8f42243aa0dc05f22ab45549e5517d809645f2a0bc6d7066a1c126f0c7a51bc2155aa0acdb90cd236eaa01cbcd21eb0f1432f4e1ba262061a70bc1670f4a4a6a70ad0f51c3638542048e16a7ef1d1447253f58f0e49529f5d3eb1b5e102c68253eb881236b2883c2b72726441c48853e78b7e0f0a9f1c40912354f860d2819d08f54f6e2298f80a7ab4e5c10653d380664e6402f87c4a7a3061c8988700a78b4f1410653cf82ea0caa9e2c82b10b60ba29dfc04104194eae9f08826a74f01049e25397a312209a9c9c5bf283d4e4685f8e430816426a0e0d0d51c72105c847418989fa13520c2c189038206129bac1c7037549fe0c787ca837f146c978918f037d467e884919f05a947c68f8927f07494d7e00083a8a6b701fc4eb833513f54d4603f8b53066a29929a6c06f04754d169a28d8b049a35029a2c26504963d82999c52709a94cae11c832c9bcf3c4c6f3840b1e414c7e0d2836a9e173c2c7908f13080e3cba989c07322fd4bce691824d1a6947ae03791eaa4c7498c69852e580ba3e2a88bc5bd1972445c2f152e38dae28ba96dc7d701093b1675088a51d894b3e3c387910e3d4ae65e68344a34f1b5c0b391a6a55b3c9c1268ecea5231e8c0f78556a51305b4183526384963b3a929c409194148ae2048912a453441c111489d907622743e95215844620de41b82e6a3f70adc8ab51eb863608ea8f1c4091a59474679486691e4d46ce0188d2aa34b1e54182830306ae04d40f151a38896039a5c9c42d22522e4a8c4d115122145f63ca912ca2e3077c0905155a3f202128a3c65d089144f637d90d8a2571cb48f5510180ba4f0a87fc13708f943e63c387910e2d439613291e2a18310b489440d181a2155a78ec6d70e093c3e2048f1a9e173c74787840d1e153c7620484131e39034646d86d726a10336068800301993e2e01a8f8aa13f485c8a74f8b810a468c4894efba462155a77acf8b04963712487c66d0e0a24944874e0781e20b526f0c8dd121219b2676c2cf0cbd33a63348b7499ab335478584111bbd335620b84091bc1334e0e981dd0241333e84f90c1081639125c9c65f172610025a0c2b71682441c65c4ccb806a017465c8bf901093316216914c998705a494d4cbb8d06049417b4cb7a84a0ea265ac125035532c64908700995f017444488931116218c3f0910f27cd32a60ee90f8810700cc04146cda69e1b32652d1ed268905fe0f7817e81f303e496d42fd8b160bf2650c59d22a90f2e37483ca993f16549ea4a7b890a29ea3f2c59b0fc928be3cd8a2e923b166c48e4c998812381a649c59328453246133913c991307ac9954c878f3e4b92642c5b1228d1e260f587888c2f07c430b44558b4a11521fac50507e9320e01c820c990300f41064c7f8076512a63dc5971b2131e62ce93ea98ef03a49564c7183324a22637c1ff24c5154e29e855292870e044a14c5d8b4a3172636c7b7072122f60b888bc98d7094ca014c6780824fda632c6e92699318e1b79332925f0e4c49749278726249a488c1fb12213186252935a98bb01041d44c59802e00649194c578b2e244a628d31b04aa098c69a4c43813e306e30982909827137c20143cb8b1a162c87e802b0796133a5ffd12302b92f3637892e2975f17042e18796959b1b5c1884acb816202b416c4a7da4364b9c21443df8f4a18bc1ef92f094e7008c00a811d01ad26fe3c8878d0d4248ca036c06d03c522f6116832a91770984133931e914b12342498ebc842309f49154083848a0844041481f8d320c1a3ecc54b01e6078a3c4c50524351be61bd92ba8d1319542c7461785c6037c87f91d88a770384321842889ab07d497944558082511a212c7870f1a1da2211c7a70e2d103e2a392ce87eb064c0f581bc83c31e8c98441ab8d060bd2073c7a303de06ac9944007996a0e542a3854b0ba6039ca2781e1185a332c003803714fa33640d883f5081e32fca2083ff18d6027467281fb0832033c55d8ab508aa1f8a207c4d5081e2aea1fac5450a92151c55c8acb0a022b320f0c0e7009e16b41d981e10b2633920f0c0e7095a310c65a937919b2516c65f944f199613541ee8c1300620784093847f18c20e543ec854707ea1a2430b845f103e22f40fb89bf0fc2315c2068c1a87eb039c2568c43196a4de466c944f1996078463087d919ca240ca2d8cbf09aa0e542a386f9081a26fc40f868d28b632fc206812709aa2ffc1ca85450a9214ec2a3854b179a2f445dd83f5076e0f744538c1314e600c421180a9001d0786073944f199612b4621812708fe4de466c945b197e13546308cb5117622940f0946108b615b467283f5990e516c65f84d517fe14ec2a3840d28a20fd421280a907ba) (q (ReplayFast.packedGroup 6 0x2da42868c70aa27544c27d55218c5e155293cc1e724f1545634a8304aa2713e42348538a7b703bc03a4bd5832248e25d6cbad17aa1e1c039868929bd48d63c682a706ce54225ead3db050a084c5d685c7073a111c080823f087a0f44a5d865f23021874a90951522e207fc22281010f2207cc37c8121239603bc99a8431099a11940998539246a0bb442e87df2a2633fc6cf8d5b1b7a2f546db5513a6960214045805d28d239a291ac6692a2648d45b655158f0e5452a90cdbb212243547c0951119954f6e1eb8baca34b3ca484885a527b52eb63c391a5175a09b492a55138cd238e420890b6a42b415c3349054975b46941098447175a10f4a5d83e307361e1c11f868903fe04043c391b503e61be41ba82a9054604848e5830301da4cd4a738123242a0bb442b885d10be218c3ef88f92a26352c6ad8da7056e4e4aa89d517010a00bc71d8e2b1c7253c62dd8c92a69700bc0188dd2a42b505490a90d521ae42a485b8faf205a3dfc71c859b072a017c30880ab03f61a0c2df802f2351485633490ab1f0254442dd805f242946962238bad087a53c4a5d83e307361e1c11f878d0f2a0a1410092090b1e460430e82ad022e047434482ab055a45f408094df234a0164a8982ed10ba21643ef88292a3e34c49a58d18aa3f021401980311ca9546e02f951980661f22a85c59f27611f1601987c504112eb63c38bad04f649525d6c7872a1608fc1ed87870f2a1e345d78447087a4604a8e865f0c3a0ab408e811722fa53fc018879101a6162406a93150ba61114080951b04ea1a2437c8bad05da21743ef9518975b00c4080863d175a1f6c0454bad975a2ecaa7fce9d1d523ae4a7f8e5497672e8c5b98b310c5e54425d6c1ef1bc21e94a1288db124a01fc3828f1d0daa2eb43178bb2aa3b34c46d68dbb29fe367aa8dcf012092415c81e94ff8b3e53faa8cc0852a2f017c02e8f728fb71f6c0ab885b10520b9c1048edb056e3b3aa8ac2a923694f6e6dd93db1e51544ea0a91d12a2a527c01981f70412544c4135515a82a52848e84ad18a3214045685513a16e3ebc8168397015604943dd5295955e2e7c0f387a3252954467c082b71f61543e29c8535093613eaa59cfad056e3df294ad295037a2e8c5c78b63101e1504a59550d855246faa85c32f24a9542630e82a0aa0f064c0c88b60aa0b1e949ba517183aa45c2a78c57529e1540ea6f8284aa031e343c386b90ed553fe20493a685fb22f417e5315a9264c52a7ec5bd1ee552563d19494a9b31a54a6c54fb842a16caa7cc20303fe0ab2a7bc78d0f0e14ac3b644318862171c1f154f5855e0d9c15054f38c5e37820dfc1eb037d53c62bb865ea9df148c2878bd0884b1b0421254ed8daa2d32a75c59d1f1553a659b927b1705537e3c687950f0e537aa73c61b0801539634a91caa9c71e54a70c0af015a078a1abc13906ae0c020b5c7a303d605aaa6fd2090479537630d914ca9b712c425b86930d89536696684b4a9930cd4a6454d78f1a1e1c1bb876b25521a540e99202a9ab1454a37512b8a7a44ac3c454d38a0a064c8a154d1866a2c8a91fc519247d48e628d92391911533e46c81c7231a06e2a66c06502ed53263cd94c8a997052455154c983ce052435593b8a98f14b426a54c582922bb2a61c1890eb151060b39440a92b07bca3988db124a1e343c880e7292a4c2225fc335097d5156a3986d528a953063c38791270952fe10081ff050111b623686a0a97b095c6a554bb8b02161c32f54a58a8631c439694a4a773059c36b93b8a95f06443e751678f1a1e543c8923322ce080c10294aea9730ca4193817122fd52bea57832c897f07bca399231097d52562259494897f1e8c25f54b788c61332a5ac1d3071d06ee29081baa9671b549a954b182b23a52a57c1db06d54ca62259328a95b07bc5174acd83de14f436b816706fe1e8428d921b11b6235c404886d26a623940c18acd26221c940a1803105ee017404287df10cd52ae1008205064d500e0ba9402a95308e4725537583ce486c46d88d9101246349ba8182a807488ca0154a7a6a61cac1b789330ead529646588e8a947170430454a180661f149cc4689867a495232cc6590d1105ae2ab816b11b5060628a81490aa230140c0549f9d7219a475b549d83ea4c72a4dc6692121526682b903d082e38620b5c92502d61a8c98454978bb618b448754958d461a82a49c3a1073a1322a48c175065a392c966c20507421a7c2c7512f867a4b34113912ea45f181c38f44bfa85642f492f8f1c82d71b7c0b5878d0f22231c43684bea3af07bc0a491d7245d136e82a82591e010666396819909b546268c48888a55b0f3c1f14e518406080470347078e0e4ab21dbc1ef28e6236c46388090daa05a426092fb03060edc01880848e0f096438347739c9e39442048e5a897f12fc969844b05de1a82383c2411efd1c0e38387730e05523e3b386c6a91b1aac31790d8a917118c2644c5198a2098498d5489802208f2a42c79f2909521e2d78284a90b145c2a7548388323882a27c4cf289e1322457cc71115e31daa40c149153924fe0f7816728dd06ee3ab893f03751d6e3cd875b0e0d51fe3558aeca8fb09641208d4ea8f71e7c94d547983de29f2068c1eb01a151de12b8f26a85b08e425a4c8784ca092c12b8ed28f8707bc51786ab0ef2321a067c7c3019d) (ReplayFast.packedGroup 6 0x1e3493f8b53155e2ccc1bf86d702ce42f4a2380df0e024ce408482ef0f9e1a8c1b381a9149a2f524eecbad14122eb49ad807f047e275c5058787071e0794a3988db124a1e8c31e89fb13c21b5c85e94970e01200e40188f882d7038406f8b3a81a3277422180d102d6298a542c04301ad03464ee844302d62ab403f8bad01a22774542864d0ca245340b5878d018228240f3938116622df45b980df184a01dc021810d01ae1fc43f680af118e22b463b8b97071a13ec9948b8e984b1e1c94c878717461e6c3c6863d16a2537c0b382852a620aa415294b506d12a169c0953f0f0e0dec1c58a85067a0aaca6f8c2505094a6619e838b05520a22535c33d071527760b58bad13ba0dec8df815706f646fc50449dd93ba29fc0b5807f13ba18f494c81571c4e46fc19e8375087229aa94cc1ed01821e841718157237e0dd426a84fd1491475e3638eba93bb2eb40b5807f141246fc1ba80c109aa13f44eb8a0b13ba2782525c523142d05ae94c878723ae194403f87a301a203040b5838b05520a2403b81f10aae23743f9810d01c2037c594416baa820a943c682a90f0e0e3c0e98369175a15348eb81ff150a1934662821504260cf4197929903e21944327866100fe1e8c060855711ba1fcc525810502d552564cf899d0c8e2d6a0b5c0c127be035c18080270b1e07c43d1855711ba1fcc52588d7119214f431e816b2a8e0e04a3a949512c2258c3238a56a92b1e8c2ab88d70f1a5254a915475953e51d455055238a9a14f428d94cf02f21f3ca838191071a2d7a0b5c54d0f1a2acc5ab952302d60e345ca5541867a0cbc94c81f123ae194403f87a301a203045d6855711ba1fcc52580772a894a663c3807f01822eb494c838b07220db41ba837b03ca550294cc78723ae01fc2a68bad0f1a4a640ff82a9054a0e3c54281e503a60da406089e113fa283c1b79540a5330cf403f80d1175a275c94c89faaa8f2a744c28981254e2c92a71c511092d292e0f8810d28b6038406f8a4a950b084c54294e2aa870854144478f8f1a1e1c3c751d780fe03045d6878723ae0e2c1c8836d06ea0dec0f28bd52a81516e3d1855725f623740e6945aa3af475c197833d2a8629faaa2d3812a05550e03f80d10f1a07c4a3988db10da235c29e927f16662d4c557838101be059c94c94470f9e0aa415282ef03220d945b2527f83e251cc46d892510da235c3d1853d05c626144c08a9d16460dfc0b390bd2856511c78e9339020a01e403e8cb9024a1f3c93f883aa3af2eb403f89d7067a0cbc060823f0c7a475aa4bcacd0d46293450751d783de51cc46c88ab11b624943d189e113f6282c4ff86d702ce50ac85e8f1d292e14648eb805d0cd24f0c20f52998f464a64a1554e38c9a33143c687870552084c10a92250eda035c91980af2a021a4c27d8530a99f07bc2a894cf28dd0346302954301a2389c0ab95430f0e03441c881e507160dec1ba836d018201fc5eac7a329c62e9c5b28bd5155d538e1718a9d164a538c59b554381a22eb47138a0901821e1c1c5837506f60e440f2807f06da55063d189e113fa2f5450754558f465152a97d3df22f1547e1e28bccaa3b04f423d54ff8a464d22a71c51b252d4f9e03093e6a34b1e7c53e4ad786f64702542c02701ad29363c6878722251f6e15b88d481a319dc068827b04ea09fc0608bad047e0cf48df84d5054e0dd41bd83db27be45e43ed8a4d14ff2994528c2e3148d293627e827b04fe08fc5268a5100fd29aea97816716a529462e0863d08724604a7f951d02f254ba526c1ed05c601fc3d08a49953a2c9c5928ad7166d27763d081e7141e27fc56b89fc8fb717041eb8439230253fca8e80312a2e1f6c04249d99f660adc7c1415796620b8c5cf40d182ae0cbc2e98bad0c0a0cf44ee8a4d0f4603440f8855711b6249478e8a6b05c62922068c7a313a603444ec4a4d950a294417189de93bb293453f82e313b945f623e84b49767118429a41578cee0f6c2ff833d176609ec13a827f175a08fc8d282ab06f60e0ca9f8791292611241eb842d08661964264951d22fa522c34994ff0062055a94ac2ab071e02c40e99234976709fc13d8bad067a2ecc027929505560e0c9ef938101ae05dca715295809e02c406b4bb3867a09ec13a91a505560dec1ba83831765378609984ae976718145d687950bfe4f7c9c0817729c6035c00c95412976161c025802d05560db42e980c1047e18f41eb8cc508665474a7f81e32a2e05ec0c581a72a3e2ecc03f946908ce12c427e929497670b8c59b8b270c5e37845d9551f8fb6547a8d2c7870c3a0a9c0589509071e074c91a88470bfe18143c387950f1a2ebc5d6823f27be035c182802d0096536434a876b0a724cdc20194ff02af51a403f951d0a720f5ca8b815705c62cdc595948d164d055ea8e91a52a3e055c41489ff0c5a08347855541aa7e1964224553f802e009406b553d87220754195538180224e02a9dc1b513d154e634991ca975b02645d6552f96662abc5bf8b53174e54bc5b25531955a2cc45d18b7d16a254c45b15537853602faa97c38103ce06443cd952eaa6b09e4137832aa85b50f4a16553381725422a98c1e707020644a97c72b0dae150c9c6552d8c5e2c9aa95c041007a3a72895c37d225554a62e383ceaa4f102c75155258f1a1e1c3b594f70d91548e5ce8b8316f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3474984871d1d31769fc929318b934d62d190249a47166487042519da6350469a8d2304a234a26a0cd4104ba090c6a74d419a82362a769cf6104ce093c12d8ed29ec33d8476482531e053d8612f82451ec14b4e2ce85971e654b0e2cc859f0b4a426a94ec5c922fd465e81284931d1141462048ee89a83091c6a05045a32e168c2d28ff89997094c665503ba076124c2449050a0774114245903a9e9f40642498e829c5f012c6b8c49f1c5d086e10d8d71253a349210dcf4f04363b1a7a7c25f048a3d3a95acd7104ba349294ec25f048e34f28d2c24523494a666b68f4b048a3baa94bcd6d202a094c7a5408380ba020a93fcd6d1dd6097c80a523f9b123c041228f5ea34b01748d252218b3e164c793521f8c223e428d2c59f2a3143d672a817d1e0110d621a9180a197424486c8487218d420e01f84931121420634f951c9d6300f46894e1f8c26027c95a80ca9c37167478a4c258c3a197a5eac1eb252d2f0e97392aa975b14145e14ba1866a4ee25caceb1090e3a7a5c7ce091fe2401c775840b16ef16949d3430f8dae0c3a5afc12527e12cfe8098ff1200e2cfc8074b4f9fa2405437d901894bf1e9490f499f83ce2dda4cec39d07360f8a4b0c13d09690de614a8379055524ce2bc8306926304cc350487fa5e221fc533486f836e14d242ecabf24422fca3e9c19f2a251f1e29a84b68853119c29c43b78b8e43d21c6c7a31df607821a7c61b085a0ff2165c52b0ed1066e0f8834e82ff1aac28992de8253387c84089310832105484140d1926604a4068837b055e05fc8df878d15ae53e4328864f0c9a44a40cd95090596009c29895010b1d066e3c3837b071e074c1c5833d237e535c0cd920300520c121a7c0c9247d066ea7c864f0c9a1e341bc817f244a066c2c742cb81a21e340bf9225055e5494a99869309f5066e3c3878d0eda540434a8ba10a6105fe10a82b2825324cc221812914c604a45568933025205fc328816b174601fc0f687870c7a1e440cd832f066a0e2c1c88b7d16622d441b6837503aa150c1c082ca833724cc094817f174619440b5807f03da2df42a1879b0f0e18f43c88b310702066c19e838b07220db41ba81d505972d8c19481910e560bbc11c834f10fa22cc0e8842902d20ed49868b8e83372cc41c085430f1a1e1c31e8b5102ce54c41ba838f03a60d9c1778847288e21bc45981d1084e064c1f284fb172d05fe0948bad141104a6499812902fe29a4328866114524bc446d886d0a361e7c0f887870f1a18f43c88a5b12c2258c32380e114fa295c1da837507160e3c197833d03a6075452a836705de211c96984d114bd05fe5d689d682530b2c03f838d126619440bf81ef28e6235c45687a30a7a18f454e8aa50702037c9748429076a066c54f83350251066e3c3863d0f220cf41c5839106ea0754550832926a608e436a930d155104a64b9897103de51cc46d892510da235c3d1853d153e51d436b81672856511c78e834711ca1c043e785bd0d0604a439487270d5202a40cd882082ff07bca3988d7115a21dc3d1878712661944330878d0c7a1e441db832f066a0e2c1c8837503a60754aa3838101be5254974842907ca0e5c1da87c702fe0ca23e3c98f0c8e2d121dbc1ef28e6235c45688770f461e1c49986610f1a18f43c883b701c24ba421483e5072e0ed43e387d3067a0e2c1c8837503a60754aa38329070205fe177823918c64c3427d8b5f2a0e05fa3e9c63d0f464ba41cb83e50cc21e344c78b470c8e0f9c5a28b4f06ea069494e47c783de51cc46d892510da235c3d1853d06fe1b5c0b390bd2856511c9a987010f9e01e403e81f90d0604a417b818f0f8d0ede46d886d0f0e1944330878d133a267c3238b5b06ea0e2c1c7833d03a62d24a208366871b2acc03f82cb126607bca3988d7115a1e8c3c386510c7a1e44a748b83166e0ed40708381071a0cbc19a838b07222d5c1ba81d516d20ca40c8823902fe4c345ca438d8c7a1e8c3288b8325d20f9407081ef28e6235c29e878d16f2032428c83e728b6533c5ce81790f9e062c1c684fb23462e52165cbad00fe283c4f089330cc208fc176885d0fbe215c88d911503de14f43c38651175a1e4452488d705960cbc9ad838b13ee28041b6837501d24b0c4fe42cb8ca227dc50080e903de1e8c52488d7115a214c28d853d047e18f43c891a5084e0edc3e99317059627ec8e6833d06de4b0a57bc061044929fe0b48e1b261124ce5d687870f2224cc19e838b0722389c1ba837b03ca075419482ef15ee29fc54e82e3155d29fe03f8a7f174e2e7c5b289a91356191c5244a7f85c62cdc0ab8a7f16492bde4f0807f13fa283c5048a7f98c621fc52449418a422502524c79b2195277643b8af692672eb411f89dd06da0dd41bd893300fe29fc5248b5305c62c8a524ca49155e2ccc5b28ba70322309440794ff16e929261718a9d066a0b8c3d081ed17aa055c26a84fd164e0324524493393ae27ec505863d12652b363178758926701fc9ad8acd141227843d08a0f13ee27f4612892112663c7433494c2959b42f44f08acd141d3096435887726220adc53349dda37e277259dc1d50abd27763c3947113ba055c4ee8a7f13ba2cec03f4bd583e251cc46b853d24fe2d4c5578b3316ca0dfc0b380df295d2cee0f8947311b6249443688d70f0e0e3c0e987a30a7a) (ReplayFast.packedGroup 6 0x576e15980b105554fa61a493e90525576612a8bd38b4a2f4a065c03b013e032c3f187e9222a224c148856307510c2601f8415091e0c241d455d784c60954793516982d245a49a055d58ca254a2ae9c7b10dca1c7aae8c0f105b551b637284cc9a4355d4a6a414d9a42053262bc6f128d92fa65f48c56ab9f137c84055cd853a1cf41b54457853247ba1e0c05f0732446c3dd84570781572e26f847cab831274ae042eb909221641755589805e5622ae4c61f09ca100aae3d40f1bb60ffa05bc0b7085e0ffaae2c4e528e9570e11d91f700d60b62111c2b70445570634995bf89be11ea4eec5232b7a203c4ee82aaab7b06441b781bcaae715dcab953d384be4f4aaddd0cf0cd243428ead1d50d8956e6253948eab6f0adc62155b5894e331a630c4df18c14abe1bd838e800f001ca7f45498a924abaad9c4b7182612d2ad8c19f08d213d297ac4a7038716b41d9411580be092c2df808517f24bd2087c10f03860452ad7c37f02ce203245fc6a90c561d4a24cd21b093222fc46c511188124442ad6c7b707151cd639a91c0ab570decaa84acd8f3a2b32ad4c05d2b4f165c9e155a58aea1604365528d85ca087c06f8645123e4a3408947958f1a1e543c38baf22d9568e19f86e70e3d40ee17186451cbb1e9472e932e9a8340ec6a055a1a8fe2be2acfc07f066e2ba24b4cb6d2a622de24b3c96912ce00aaaa9c12b2aa54fbe09593ef2aa541062d28599208156762cb85a121ad566e81e904f09123a42accc57f0aee1822acbc5830af61822acac5850afa1822ac9cbcd26264e52ac8c6030f5e0d0438f47bfa46619ea111c7bf044545de2cf9177274d219e2de85e2835704940d58867239e0eaaac7ceb921221224863558d8c2618e273dce7b1b9a06cc7004bcb956e2f2c28d8bc4ab1707ec04f87baab1304248aa5587a57e244aac2c12709161a0422f5583809e035aac0c19f027d48a69148290aaff44541484b8b8b32097c9cc8b8b28014eae9d5820c89df13bc27484b0aafb19a49e2557b8f6e19ea96fc51b03d64b7aabcc0df103555de0ea839091971b9426448c591962312abac6bf0d6e163aab6c65b0f2d068e0d1956caac7010cab155738b0e1b2a965d2cb0ead55c60f98388aadf075c63652c5834a1cfc1b349418a424b144a046c38b4e1b0aab6c19f0055136600984d887f711849dc930309961e2c37681db21fa163c1fd84fa8e470694391556b8e6e1cec2c746a78b421a9aab4c5c30dd2163aab3c04f2abf02cc06b48a3809a4462001c5430a7e000a44cc03b2abe457c1d443f18f625352001c8992236228c44483f100060ea2aafc5430a7e557aab2c48d19ad482e24f920a8a4b14fc29e85248d4f121c1d586a70a7e15043408458aac702cc01545258e9614929c7d38f2ab15586130800087df150c29f861107dd0eee2a185410775557e05083f0aabb00fc24483a72ab71a9caacc53f0a82049c22d5557a2360f02aaac05f0779065688a80a7052606543dd55538d1a0bd2aa8c7ad07152e0601780848f9300cc06b81010f911306a128b810981553e3a6859b0c65525607494948ceb49842ba86749cdf07ec737554d8dce1e5a899c1ed010244caa07c0bd281d43b6876823ca5e71c1c979554baa622be2aa4c6ed099d551e34c8302a6c7168c9b152c983224b245335545937654c44d155419d7e3a8c2038eacaa631aac03f40f5a25203d42005525a03a40242088e0aaa471a6c34b8796aa3b1ba43cb869b09a103d607a82d8aa27171411d54ff8d221a3c3cb54e98b5e1b2a420c0e91081537e37186e10b1d535e1b691bea6571bc499554d58dca1c5aa67c601284d200e4018150a9871ecc92a44738be211ca211c7330e5e1e2c21186bd0d76513c1e4918aa96f1af4211532f8f4a4cba239c5fd2315022e37284ce811311cc27d40018116000404454af8b961e5aa54c7b10abd525e9a7802b249a019c16d4c47896e311c25854958c924aac2fd82c8a9173d3c7f8547d9d163fcc80f84931d0940467f9901109123a12a3ac61f07f951ce6b7840d1ad551c63c687830cf551be2f685f92315516ea54916aa65705d45e68e4b26264caa9b5d3a30555440e3c1878b0e2d17de2fb85eb2315337e88192ab0bf722cc42a45ef8bde17ec8c54007800e337a0a9c5a50912049c9b5414d82a600140a65389a7120822a23c257274d455602f86690b2609948aa543b8f4a07aca1d544187ce190c3ce862f0a161ca43368915110a22cc26e942b8392109a73dc1b1036a39ea974c2cf25d14fe624989aea307166c8c1491d806e24728b0c2e322c133b630e8ceca5a7169496953e58dd252da9e7c335288d4ee6374948aa4f7192493d53a78b3e320a9cac6f1279d4c4e2e79312998b186c6624c6582de319288fc39d223d2cd60fe93e4933b059c59a4431933a10c299ccfd71f96105c6ff5329a3260e9298bc61b07f917062e0865ea5e73bac80a82471e954ba6033929ca5cf076c27b48d191a222325f6c50d0a322fb2745d2e71d16123473e52e78922123c7fc5293a2e20caa908c0f102413d862e482369cdf18649088910990f1e9473786708437321c10d4f3f8936331a676c5c919d93b4e6b18fd504a63cfa749c1eb02925352747cd7304be3bc2746c1ef28dd362e055939499970adc6654c87990e51f497949afa7f2169402089ae9a83)) (q (ReplayFast.packedGroup 6 0x4a324aec0c90c2d16461f3859092b71b9c38d49598b4a4efa4abc6e7064d243e38e807e90970d2417b884b23990fce8af83f2914f16842cd90908f7b0aa47f043f7854e55c2007c00f114e0fda1cfc1f70b3e184499191648737169454140278f6646d200cc39b13360e7c00c8021a60a243c83f84111c410066010802700321ef24aac79f29a5243e204890e92a71e7c91c49419e0e095c6c9490f882e38b22c5c7b30715160e2ce8611081218d22bdc27104750e7637395908053102c70440218af60e6c00c839d07c6162c11f8029121e35b44a0802122323baa1d0c59d245500861cd8ff1006a08fc010858304b609147e88f4b0742501c7e04941888e26ec4a943a18742403c346839b1fe2160cacb916d0dea40642438890921f162c11f857b003225049259119121b498c12094bc8053162c486802905be25044c440298b1635b4040890d00520084013801912cd24362c589bb0202009c1cd8019073e0b7c4a080d712de4c140648e21081238b22c5c39d07360f8c4bf89a312ba269c4dd89410b160b8c4c584391c4e46fc26a81f50f724abc1ba833d12be25bc4c692d3130d162e4a0839d07360f8c4bf8605134625744d386070ba6162c4868439088a389c4ad895712aa0cbc321890e921b0e6c1cf83a1139625644c5843d0c8a271433680e9122a243437c88b3120e273c2138c772122101c4e4872312ee1d644de458b92820e741cd83e312fe268c4ae89a71376181c1cf862d0b1641ec83f8d9f0822017c71095191e1a09c413d82a51ede389c7d282b71315162e2c5857b073a0e7c1d084091b5a42cc850805f278611fc24386c9217526ee57b9016934f27042228953073625044c48e2705c609ec4d2cff116ee3baa4aec99b073a0e6c1f1897f0c0e01fc4d189a51256237ca12929103d625724d2c9a70d9e1b54a4989a4934f268c3d2839d07360f8c2e983a10e0a1bf419786a3134e5214a12941f03ca13f42888391095e1eb44e349a7873a0e6c1f185d313461e9437e86a30e0a269c625839b074226ec8654c4b87360e7c1d0907f090e42ca57bc39b073e27467f88409200d269e46e890913461e941ce839b07c6174c38286fd134e26ec4d1839d07360f8c2e9866d0c8619046dd90ab2122017c01a85a1077e466c1d549bb865e268c1ce839b004e00643168409082241ec6cf8e2100be035c3e48f0d135b0aa4ab849a7873a0e6c0138019073e36b483f90a1200e017c2d093c30202042406b8e2c93470e741cd83e312fe18144d649958b3a18d48c9891292af1b3c36a949312ad25d62df8af692db49148498ebb091243224b2c78b0ed5254628088ae928325444e881f3118625048df838f0f0e499c145896d12e9250600c88c303e600842bd858312824c748ba91190476381c14582a7106611141f0896512db26ec4ca887f134d2596979896c928301fc1b6858b0af61b1400c802902aa230c4ba89bb132a2594395879b0322489c0f389bb2a8a25044d149d18df225424d0c1ed0102312a3fbc7a10fed25464a889748fef038432182e50bc21fda4c9c31d04752546b1b895113a2230c4b2963d1326162c01483072c620e741d0930d225e58ac4d0808112fd26860f489a1132a26944bf807f0a8603841be819102d20cdc963563d92ca230c4a8963113764b4e4ca816706fe07a427e819106de26842a180e10f9e203c9a4899a93a31eb42bd802700320decad5838f03ae27440af926504ea446496949d1939a58c422449cd86f646fa4e5c9cb139a1e944e849cb8f421e8c4e55637804e006406b9636ac771e0c1c756398f42178489945558e561552a5ac7ad06ee52d4901563787360e7c094899aac6b0a2c43f475986de1d62b19c0c90ae558c632e839d073e03f421b562fa186423424390d28ee303f43b8562d867e0e2ab15c33f0dce0ca40ea91748bd715d42c085eb0f7d379e34d847490e307bc5248871279d335666a8de6ac531ccca5b847aac4f005400981a6ac4b1e5c275962090df21bc29c562383e645d2b10d52308f5587e195961d8f0a4952a9bc1a12a6d586e0f5850524792b1628085190a222b12b0ccdf705594afe38b95f50e3d155628d81eb0aa931fe95f8c7e9bef18841ae82a09bcb3b2c766840b1bb337641208de49bb337dc12c8dd8a4932bcc57a8a3924922a32985c167066a4c2a51bca3705c62752af4d5e9071d585e1e494918de25242b0ac6930d95584e5c48aed05ca280ab08d46914c9583e3c186a0ac1b1e9c38f5609a5ae539cb0453af8aee4eba09ec13d1c95582e0eb878705b1582689482d6ac0f0a6415556059e1a3c8c2448e54ac0711940b7946ca5a7035c15952c38d2611ea788d2c325a63c4c2c98f10ac031ad435d858eabff3c9c37d8f2aa27b44f486a55a38f66568aafecf0117a640f2afdc6e50de20d12a02c7ad280957e675c849321b157de2e586e5079d57d613c93589bfb37dc15b8dfcabe724bc95fc03b257d57c67b7824d211d57be26f8534abdb14e429a95eb89be12d2983d3070a713de63e985349e3f12ac0ac4ecb9e3e3b2c1268f109e3f09641208f709d9b3b3412c82411ef13b3678f824d1d99115e2c384569bcb09346f255e983ae0b6aaf3c03f0751579607980ed0801578e7af82b71f3911c61ce83c902de1334238858eabc300ecaefc5970b7a32daaeec65301a1) (q (ReplayFast.packedGroup 6 0x1ebc30192648d131a2419e957105021e141549292ac87071c0c05625859a078a6e2c2072c4a095c12c8dc4ac830d5411c563f8f0a157a945c7ab251558f62159108ac7701bc03581e2ac6f097c5e951c980be099c0be8031010d3b061b081e29d674cc40b6847c9b2316846c847d589261f548e48c049d4b12ac8734e9b808a2b4a5cacb951d4a3acc2468e9a9d4b12042418ea4972b2e547605631a6264e1c1a0916aa2631e8ca0b9131261558b605c81e2a8cf1b9ca3352df8e560dbc96f56259de6408c12f8d74ac4310041ff861f09ed586e1ec84cea1eb43d469855458b3e082a0ecc1d92a8901b60ec806c8bd307642f448c583b223124a2c1d91289551e0ec9546ac030764b12556d83b25882aa6c1d92ad954760ec951c903f076440f54e183b25382a91c1d92a4553fe0ec94fea1db076487652b583b255325ffc1d917fd2ebe0ec8bae8d33076434c511f83b2447a646c1d9191904de0ec8136a35f07648d742d383b20b4a47fc1d911fd48260ec9208a27f076489f471583b21c528d8c1d9236144de0ec9136a24b0764892512383b2448a3cbc1d90f2d078e0ec81e291770cbc45d8c512569565e0c8872b259556460a48ba0a1ff0764a9190fea25b4c1438d4ad383b244b255dcad3157555d62df8822aad320a488793caa4b7064cb0d4cd98af21822443c033048a221a2a5c5a124b5088e093839703f202ac11145478d0214ca2a2c5810d9107660ec854b19b215142a39568aad709ec729556986f614d2657c24d195d537e20b8b76a83b09d4a0e4caf995e249a968c01125a1303e88e88b5181d140ea6f851b0a062aaa2bdc5c50af5558e0228154861306c418447fb8ff6052a0a6c03f029927964f489e50a06279a672c597007e0eb265fc8dd0fe604425ebc16926752aee5eb8ac10a062aea5ebc5050a362f5a2a5c54b0a8a151ca264bad997e14545d64cbf957613fc55b454b8a9632fc2068ce4985b537c5d1454b8a8e152c8ce8ce5083230b2454c7910d3913760c983e7083622a445688c9084e1dec26e4d8180263602aa2c7b72a4554fe9898bcca35716ac8d553e98d06166c3a686130d66246488a91ad27d1525ea4b816f099553be2d3871318751c8e4238722a9bf53bc55654d988323fdaa69c79d0c5e4bb2a5ec7e326e104460f88110a95f1e94339495d8a322572a56c125271101c62d386ca80db01c403654a58bfa17c42c740fb81f600aa0bfc1f102fd09ae0f8826aa35709ec8d554a1894a4dbaa4bc4c9179a1ba418242eb85d6310a9e0d3c1077d524e093845ea90b3ca464c8f1aa8df012c0978154a8d71ccc3b54bdd8a422f72a15c7190cf52216285864311094bbe3ce862f25dd1c663c887870e314e260fb9388a77f149c2af81d5036d4e3602981330946056a2f4c5c50402169c387913729fe18842c745e78d2a16bca1e8303002a089c88c45618bd215842f348c58b8e52ba226c8c50899006600c96008bd700642f552d980324b6222bc01908ad348600c8d20a70b0064aba53638032558a9a3c0192ad50fee00c83faa66b0064ab447bf80321efa0d1c01903454c8e00c94968bdf00642f74473803211ca211c019084517de00c85f6a60b0064a6f528580324a1296ec01928dd2ac600c8ab08cb3006432c51678032459a4dfc019137d4b4e00c93468d9b006436652c780324cd2652c0191949323600c8c8ca3db00648f6481580322052919c019246547be00c91eea38b00648e251b1803246c28c5c0192315449600c9124a1f7006487d4ca9803232a287ec01921f9023600c808c80570064015458f8032163a3a9c50b0c8618bc3ce8729110a24f43a949498d36138423e4945803244dc3109574920b0b3c15647e792921d2c3f387e911da2414359856d12894abe0ff820125e54a3601e92698d064d8a7b6c411082e3db259ac1250d062cd2931c03b074d491e2bc924692a707ac4a949178f3a245a2c8c50b0b212266205889885971ccc1655235816248d217ec58d05f949363d9962c8ceb09bc33a4089833e0222925c019056a260c92651a786fe469a0c3c331030d48f60f5923ca48f1604a6c418183ce060248bc2e3122d26760fe899c85fb1bac17e524584be5282189c54106250f7e28b83de97db147c5f64a4983ce29228cfcddb233d15f62c6857d0e261b12318c59d0c61490696e9310a473110c29a522f8686162a915c24f1d9d24d616a878703ae0e4236ec7870db9231646289349307260c728ce51244f54fca7c51cd864e0c943c29576a17707fc10182aaa1670d8c0e9963b06c90b7632b82dca13f171413b920ca10b02cc9404e7b80be16fc12587cc9c6716942cb8eee8dc71b8c2e84e2d9cf6491a714c4fb09ea1ccc29c4ccf82fa35b2625c0190d6e1afc6524c058b420eaa57bc3432b552a0e3d792648dbf1ebc9c2444d8dbe11324e7c2a50511272e3d8922e93931b9c19549c78f660dd41c549c58d521a9484f499b8dae266a4e0c7a30a9d26f680e9111201126eeab880d6934f333c7199085082238a24d1c1ed1741266e19a94ac931b0df43d0898c8c93150c324498d8c865292226c44d28d5262e602855293131eb492a48b3866e01fa134c1f104d12216459888507ce50ac934498786de4902324c649271925fe3d692ae92ef180c38e496f85660ab41ba82a092cf1ecc1c7495f8102) (ReplayFast.packedGroup 6 0x51dea3b8db8adfb5bf41008324aeeb13ec27c849b0a715dce01b9650aee31eec44483aaad730ab41aa82a0a1171214b5c908aaedf09546b6576d803645fa1aac2ad06aa0acabb5cdb72026099486757699b2a3f8c1329070ace359c429c576792d23e0e7d98dbd21ae424c7c18ccb20314a16a559284ac9713ec24d964aaecb464c3194721aeca1c8482b4a358c0628d2825c40920950bfe85d82ff06d15afeb5f8b0e94db29d45368a7910fe28aa959d40b25664432bb2d03d1c32415c824859d007618d4959940aa68b1a54a745037a06e3f241328d828f9b01742de87cc9da74d147695763a6861c7a5f8c51f0a462fc2175c2b705d541962049064a0c741b47838d9327a6418aa35c76f28d614c2bb0c6c124655d7e30185ea85ff0a7417f8366aebb161c310970dae1a1e5abadd387050943f687e84ccaeb3433c79290a727a636da8edc2a523b653a2b7ac0d501a643f4b6693db099604ec40a56b7a4665bd2912d46b034d17de85d85f70e2648922f5c7a90bd619ec3269704a5fb105c2058dae817302e4150509988e235bc7a682451dd9422684c96b721122e52289c54d25fa144ababc53509615c3eb8784b6aeab14e427084b4acfb04dcab645139796144c28a8ac09e5b095c79651c5a38a42d2b06c6e52c1917be2f78796946b28d43d493430bd659f447f8018aea748cc3cb5751823e04640f145498a921e5aba7c7af0bd55d361b78554ae971ea43b657498d2604faba3c0bb07fd5d16b1d917eae875ccc7e857418bf2163ab9fcdb71e4a095c809447188e235341208d32a533243494c573d86b21e5ab9dcff108aa3baab9cc1ef07195cde13282591a610d661ac881eae6b08fc1a257339b12095c7805731a9fe4db2b97c7330f2d5cb63c6876ca66b1e2c99a53298b3a4ca431a424384b6090c6a5572ba41208da1cfc397073d54fea9f8c56ae53076c05f90fa952b140428c8a94ae47145cb91572788f225b2b92c4b72ce312d42718534a35f46bcb384bad958a2f445e2850915792b165628baca63722ec98d57238a462a5a4a8cae915ce2bac5798adb12a22bc2a8ed51d2a92163a6e4c03f1b915c865868a3b15f642f4584571f9296359ab8ec48f2d2d5c6e891813709694f3601793cc996f01042de8247196d4f3612993ccae33169412292e4ae2f51ac29c57159b76435479493d321555c4e7f28d6504a63d02b88ceeb1ada40549e98ffeae1f252425a570d8b861bcab44d6891c1129ee2ca8a7aae172d3c03f57098dca05dab83c6032686509ab82c01921f15c0e2cb85931fed5c0601f8e48adff01fc52c92fb16e534d62cf8d34adfb5a94194480b82ce202c98856fb825225a2b7cd6a506595bde1548280adeb18942c74c65add20a02238c25704963b421e5c3cb08e23192214c4290a695bce39e873929495bc65d7916c8e0b1e843825481965652045234e1b8b42169470d8f36addf169ca7f86c4addb12d44b68a5cadd702cc21b56e98b8a43b2b73d4ff2a4612d20a9c17d02a55b9620390b8a8331e443c3871a827b04f48b553358c4a4cd2890d41926cd251e8908946a63f1e2c98f5627a60a1c5a274c35f09d2589a98fc6252d491cfe39f931eadc71ea433d56e186860a22a60c64d270a5302b49c01b2d255b7e928823ca8571ebca1556ddadb208f2a2dd45b22115b6ea7f91caada72b4c0aa92d12da5519e3d99466adb30cf414456d784c209246a556d5a23e0f8ab69c02301fd5b46b1d8234acf759ec14256cfa41243b2b66c11d022e078ab65c0e714115b26b528796ad8f01ac11d532380364c8ab62c09307c55b0e7bc802aad830b3419656bf951e21fc57e56bda41208eab5dc31d0f2d525e4239496ad2f5a5c86f56b9891e2e52b5bcb950926426226ec50d09b94c8e00893228a931524376858ead6b146c55156b394c60cd45a856b196ae0cd45344e3d892638f20bfc1f102fe1de451756af94ba01fc5a59433170d5ab603f8a6926222d5ab55c3e3087644229fad3f524cd11b69a3846cad5304dc8fe5527aa4e3ab26e8cdcf1bae10246e856a78926124484656a58dde1bac2c756a3834613e2b50c2b51306196c32b938521f15a7e30f8796ad3b57e4848569b8b0e1bcab4cc70b0e221e5ab4bc4930922425ab4ac1370d415a4e0118176ad2304fc925568f8212378ab46c265196d5a2e3db9264ad1300ec65b5687ab3a4f0ab42c05f29d528361c4838b03ae2832b41d12900415a0685d967f8f524b743b5567d8e321a724c9c5cd132559ee9c383e29c5338a4298567983c643ec87656778f4e1daa991c01d264559d60189154ace709d4916567182ee078ab37c5bb196d0bfe17f858eacdb10dc224566b8632593ab34d4ff0b1d32de2cb8cb6a79b01742de93ccaccf180c3d791e7073a5996904823cacc704c401556618e961d447f452cb83261ca496556158b5a1284b0a565f9406275c0a489e0ac9b4d1cb2654d180fe5344523565d834613dab2dc29d0c4959669a384f2acaf04d40bb56558afe0a8248ecfe11c12406480b891d201d461e0fc9186aca754449c951778c2245da7fec39507323ff2896d385225959469d0958b0fc5593e34c8304ac9b187c202564ba68e13e28c3c611072e166c34091872219592611c926b2851591e09f92c6834306840ce802a97872f0c97856458dea54c428990d2a527)))) (q (q (ReplayFast.packedGroup 6 0xf74a458d81088a0f641f0811f00ca588cbbd92610df215e45e48bcd01da00940118013096a12dc23e95ed126e2cfcb944bc7ad3e0ff259fc31705465e82031c063011e2cfc022811f0232448ca7c802a978b5f3c52e4bab855a43744b74b3f87ba2cfa365c75f0d952cfeb9d806329862cfc9ac973b00c610f4bd7926294e32eac5e38a711c2e2f12957cc130b0e56fa59fd2af2e76018c08f8119012a023c1f08445087a440cbbd81ff24c200ac37c8577026e14e420084f3167d019e0338e06af9f2e1c5a58e1717112bee5848a3b1c2e2beabe6c7132985511625a84b72b66137ca2252af80c6025404783e10232047cbe484b5026e00ac957897aae770f74b9d97c9a6b25f2ab9dd73b00ca0f84a458bc8ae775cec9ac83dd2f955eeea8a8135827204d40f1573b87ba018c08f8119096a04dcb9d579389c611f2b9dc095011e5dec0ff802a80c7483cab183dd2f52018aae5c535188d2ece3b895c72b925eea1f9c08b2606077c21b81abad3e100a031c06326b20f74bc3406387ba5ea41ee948b16da06ac1ee83e1241e12dc25a80632f265cec3d990f929aa00a4b7395ca80c706ac1ec83dd07c2483c032804724c2026c2bb857900c656cc1f987b321f25354ac8966c87e712d425b83451c4e56ac5d983f2af270d14b8551ef870a4ba20d5c1ab26b20f84ad183dd00ca5ea48f7526380525e1a8f7d79315d201fc2f08b7483570f74a4583e12b4601940d58bc9a02a5ea45e441ab87b22f341f0830b07ba37349078065096e0fcc3dc95910a4e19f42bc96e723de0d3c930802915d206ac5ba43f3a916112421097c9005238247f89017200e0fcc93154d9af9a380ca6c8ff2af9b5f3420984151c1d5f3680e84171c155f2ebd49786af9356cc25a858707f211f2be3c04724b25f161518a0caf87597c1729610af831b1c80c541984aa2dda84ec71d2e153b16a0c94a2946f28dc52248a59d8a229484e57bf855a188c4b7572f8f5a5cbaaf5d5eb096d5ef61ba939caf6352eca7f569f8c365a7ab27d64f06025ec418257bb89d612c2bdcceb704b23952690c08b28da0f2469092c2919b539c466404980924bd23f3c4910fcd5e5e26f84769b9b5e5c01f803b1b995e6ebdc8ae8a8ff2be451c807f15de2a343cd947f2f355ee659382e116e95ede57c974d15195ed6a8497a692c304c44b057b3af662bd44f582e315b55ecebd982df05ca2ccabd9ca0b05c227dabd8c8c329754d3e3d986e7269d10a621484b4aa3b2dd44ff82e515d14a361aa8306a1bb188430e969886670ccc52a5045a08a4a323bac7752a393db680b9007082238226e7c0411b9d37be7b68dee914b3b14452848f21b94bfe29c92ff0a695e8eb0497a2ad874b14a5a8534817f068c27c80bf2d8523364668796af5f539c20083ff0e765a62bd6d1fd12d95eaea7395c90f2d5ea67f88e09082e405a974c99325d21e5abc8c2992f215e9e3cb95d11bed5e968478eb70926435a6e4c03b1b91373e01c803d1b9d4ede23f8cc6a51b4a3422a83ad1de64edc770573ba9165ceaa1fd43f27395e8ea0792c527394c1e98392c6af433f847048ff11f82406474181af0fa95e7e7f08e09035e3a0aa1fd2c5287d33662c08cd8af3b120486455d788ce59625a1c771089128968468c5d1e49136eaeb84da93f3289417082e513f1289651282df16855e6e0f38a7eaf3347b416d57979c0600dc73e5795a3a61b3284ed09d092242525e4cbc9160617845e357939fea3174777406780ce4d540788f08af2308cc2c7578fad4a4a12b93c5e11fea1154777520f802a483aac8c4b7096a149c23e4891a626173c8cf41aba91641140d585e1251a11544488ef28357408c7fa8e8703563f12032c077088e489c6c083d908860f841ee843b00ca44a49a187b72af64994a848375056656b402395f5065e4c5438b802127b124ce49995f129821844994553d88fe5c9aa60d0d5049a3e029ecd6ff16de05a452c52bf9e4e26bc8474f77ab3e2962032c3e100ca1ebc9a192bf055920f62cc825927890196223843b07ba0f842218d8100ee4f6441e82ad008e01947bb957b24c2539c2d7806900424d6ca68959f2e420b7c5a78a769eef4d0c942406580ca0d12499cf77049a42da032c447055a011c04d8065003a4f641f09343055e0cb49308375126500a680380291fe14f66223921905594d3e19f953ca5df00cc9ec4c4b83ce56424cace5118951cbe39789948ae3105c2b852d98c9e53023eac03f0fa9142e28592eea48f4d3c96c44578aee115a211c473084547be2c39246994b394465247379ca247ba044c73701115e3626f849b0aee100c011857908f558a604b80910132489c015400f872e003aac3c0352b0d19261c08648932b1e2cb1445718c2626521e0c571078106560fd8194a3bb1e848ee578b91662bd2b0bd617179922fe3d088be9cdf0e5c73752c986de4b2288bc253222d2ac61028ab0996f40547758ff1196e3d2abc4cf7d049a433a2aacb7916b22dcc2aa8aa297e3144c5f88ac6af0f3bac62e8ff0af0b00ac17fc19d05fd3ece73a84931f655e0e846909309223a72bc0cfe1202e3f0480c93e91f255dfe9ee9428ad6f111c91396b6aefb010c9c0809aaef73fc47418eeb27f24062bbcd38105594a367fc8fbd1dca4a3473e56bfad7e2c22ba4c6952e915dde19494ab21f5) (q (ReplayFast.packedGroup 6 0xa9c01345c9834613ea2b9c7a1226513be9a384f689b71e4498f43338aea210a08fc07f066601fc5728335147103f63c2838a800f001c08d80fc823306cc2b940fdaefa001a047c1350055001e003808f0232047c74d408f9a5e001e1ee80fd088a001a033c02116d901968448b950922422a031c7b10f561b1a003c0fd011e19d4be684db0cea4d6404786f500ce03f408f806307b2019403b94c30f660cbc1c780071e2213bc97985c9055a5844bde802115f5172608082b505ce2164414961119024742003c21d241a1724003920d227e15d4365467587c2136c047806701fa047c08c806500ee1c7419787b30e2e1b8437296a912da2f1226dc08f2c4603f204ac66921b1023e07e808f068a49543c2807700fe1c44199809529324f6204ac07f06660d1403b961b02c25264b7f408f80ce03f404786f90d8d023e031806507c20f645e680fd136a023c92a95710f0a0254930867506ea15e419592892399025603f84db0dc62bbc5798a39234625b2047c0fd0df20cbc07e843d011e0254033806307b22f341f0807727b253e43a09751063614e4a3f95f12f12104ca6049b581fa10f403183e100ce26d44c493f5225200844b490d720b2098cacf8a3a936b0cbc07e806707b22f3403b86f927b2394421e808f012a1d04ba890fb06362cfa3a0c53903465d1c09443f395562acc5528aaf28822a8a033c067088a03f2033c3f301fa019ca61435d95ce5edc57940bf94d228a443f8a5680cf03f408f83f30f660e3c08c8095011e0f8403381ff2bea0a8c37c84b7220614d4af680be80cf03f408f83f30232019c1ae8023026e2eac25a435d80c60f6407e83f3023e1ecc1c7809507c210f4033962326aa0d740478119235e1d0435e94f90346572a3a0d0f9096e12d427190fe86bb1ecc23f81010dca232ca6a9303296e12745e38f11025253e498a8375055a027414596bf1d9a376463f8eca80cf03f421e83e1011e025408f83f30f660e3cb11832f00ca01dc72880672d420a2c89495d12dce264c906913f296e15fc1ae874103465d440b0802114da2dcc94d947b0f4a2f824a4d0dd27091c465d9807e86670cdc19943f387e603f408f8119088a1c444a49359096a12dc4da8989026e5c948d749b588c226d259fc29724b1252638880fd087a11141f983e100c601dc156912909b60084b90471181fa10f4222808f012a0fcc1f0811f0232018c1ec8bcd0e2207fc93093590af212d425b8137129211f429584df017e0a8cab84711aae226241ba82ad051644a426d870780425afa371c4db2ae226245a143f3868a0cbc07e811f02320f6403b8bcd07e64984afa8579096a12dc09b847d09c6137cac8975102c20084b7f43f380ca11fc1f0832f068a0f645e683f30d4603f42228b9123dd0fce23f80fd023e046425a84b7026e03f4222834500c601941f080fd0232025404786f929f200acb3895ed2ea254dc18d8707167e2be207ec06300ca0f8407e83f323ce4b3cad187b3072244fc0eb82db2f6513be74e8dd31d4e3adc2778e5487e70fcc07e83e100c60f6403280770e22018c03286e28e23389c3888bcd09b6584c5778af314722a340b481808e23389c03f871126b64d441728bb395e628e485e8ae48e23136c38843f388fe03f41f0806300ca0fcc9ac8e2709b656ac1598b4395f20dd459fd2bf15e62bd45468ae70cd25d321f9c0fd241e360403183d900ca0fca371d2192f8e5eca1f9ce271686389c25b84b508c256ac29a40fd9b02018c03280fd176610e41f997af167d0fce5d9806500c60f8407e83f30f62483c38b86e50dc52f266e895270822105c74c4bb381fa0f8403180651766011cafa809b21f24c8cbd94bb387c20fcc197806300ca01dcaa58711a492584a371c7170dc23792277c00904b24da21f9c0fd07c2483c6c0922707b22f249ac95a307e6135424e88cb299a13ba1f9d20f179203f403283d926b236041f98bb289df1af435b87110e160ab415990dd07060dd49c2896f2a9a5a843a086e309de58925d9c6bd0d6e1afc91384490cb25a645d9896f0e76572a1f9c6b70d7e1c443858d8107b2019491384490cb20fca5e4c3e101fa483c87c84b7096a2f243d8852729aa5b9c23e4bc981fa0f849078d8100c60f6403287b329aa2d0ebd99445168503f607e8bc925d24a2aadfc9930f2d552ebe197b8a5d346fca4784d4a51701946c080fd00c62f2436387ad0892547401097b3085a571cb048ddb26461ccc974526386f60aca8f7c07f15e62bbcb9c8a38972301fc95f85e1173e2994b9c8b909793018c6c08065179210e426a852707fe2cfa5e4c0651b0203f49ac806307b21124a8e8021085a5efc96b8ddb17664c8c8f782b281fb2f2403183d9068a2f341f0920f00ca03f493085791bcb47f44b6961281fb0d145e680fd087207d426a87b92a3a584c4b6847723fa5e5c9459523297624144d38de52a95385e12c8bd281fb0d145e684492c2625b423b91fd0d2e1a6cbd9865d25ae03f43b88797063613b41c381e29793018c1ec920f1b0201941a28bcd288a2cfe010951c94e3039c584406380c60f841ee97c9213926d64c4853480c7018c4da80232ac526d61ee97c9065e018c6c0844507c2047c1ee80ed0046019403b948b167e0d143d987170dc21b94a6691af126e02ec23e84b514e214c44da4b3f80c6) (ReplayFast.packedGroup 6 0x47c2bbfcee717a63faabb7c0d1274947c62cb91f08d371a6c26457658686001ab14cff517a63bba0d1c1a32981025e04b962929db0a5cb7f53639fea2ddc7774b21a44e4f7c9b140998132001a571c273000d294636b94ec93f3299452889d693eb27e45718b2105c627d2badc2db03ae25fa39cd0b306d21ce41824f859b7e092c7c257519de63d4c1228d74ae87092c6895593a11a564c79246dd85aa1b7416b568fa5325a3ab9dca09141e2784ba689fc8e471c8c181568fad1e27aa05ed0bb273a02f4bc2494192823f826f0cde1096d503693a801123bd371694c8b8e9a73371479a940d1a7153265a38a5915462de4a648b6cae73275c4fd89e1141e53245015729867a43b4142568f934a4c0c5bb968f1a615b2e50296cb13ad11ae39b846b2dfd5c8654f8a2928662ab2b7fd24b05a95bae2c083cead4b08a4015569182ce2d42b3dc24d04ca354ab2bc26504b234cab0dcb4514ae50cc5b1430f861e2ab41b78ba2861f01fc2a7961b11b6235c1a4886d10ee0c3cb568c63153d58be4ff8b7505c62c9ab16c33d2eb5589698983e2997f32fc2a7447588ea25b2b0dc54f017e235ca19887716ae2a7c5338b44aa070cf4a8155f1867a59eaae1c7a10ce1568600991188e031e8c380559f84ca096469555939d6a4fe4869505f8f62589a783cf07135e417aabcc8d520fd553672a8bd31d3950a66ed940f0ee13ace2c094291d654046808954ba01e12047f84c2d806a00fc6844abb957630b2aa4cee51fea097c6b3408f84060b341148297011d4e967f88bd31dd5418618a93a486c7012c8bc8451025e0d8a567d179158b54bc096812f2d991d065628acf0e813f8e7798b771ff13e8e0288ba49b2b0b540ee81df2d21332e7f18f691b2a41847d18ccb20e124c616b873705aa1e443c6924b026224c2aa3d24b05b13d86776901b04be35ba473c0a12b0d01ae98982351ec201ac21b40f781ee10da07dc64511cd03de07b80fa8aab54a42aa54dfaefe08e2a66c7870ba1257e0f6895ea5f330142d092f8a977027cac34e6f8b7e39ba169c4e105a5379e87d832c8a0f1ccc6f3444d95ca2ba45738aef15e2141c22645218602551c1818135086652ea28fd4cd0a42147c58754cd953614745474badac5e2eb424694cc975b5e748494741958a1d045d653e18f0a537a840d3dd21020d941b1869b27c119be2f0866e97e317848a94acf975a141c28f8ace97972fc45e55537870255e2a94cb7915460dbc5ac528b88ea52ec9455527860652ecaa3550b97462ab41b78b62a9bf1e2c3c88548a99b120c843504b955e2e9c1b78b648c3f187c8a64635a09618d2a60d34709f544aead0807e9df71b5c8954e138036539a6c1cfc91b06042470946fd8f463bec3d186fca9733f5c7e58ee329be37faa5bd18b0ed551fe02f950aa88b005418340b5816a58b28add15b1c31350623f91fd1a814f6657c8ae715e625e44be92a715194da67f48fe70e963f8a9aad69f22714d3605696eaa647354415b8d5ea63f34642498dbc9c7b38f46e953039b3e042471046318c62246a8c3c17d1cf9416e05e97a2864b0c9482d5065856e445a192c60506490bae08482eaa0b70a1c192504d8b7a461a825d1930751410e0ef97289d83595c7605039a0ca41ba203c4072072104c8254e9b8f161742203d04320b6101c82649d383e207ac4e94631a32618c2192ce9b064a0f8c979d68b26253a6e1929343284e4bcc19286611fa2415474d8d8920ae3d7c2c991172bc60a9cad652f3823e0cac0ea8c6ca5d31ae4360858e952312d42628dd895172a4493d8a8aa07f57aca145039a07e103481c52bfa9c2035a192ce2706494a2ea9184748d8753fc36152898ca65e5292dc28b24572bcc57c8a8d10fe2b9a7a1c01312dd1c860108ae88e0f1c1c12482611a891c1e6b3824f1e850c9630087212b5a1edc636837503aa075c33b870723be0a8c008801506491c1e39095ab0cee0f6c21d8c6d03ae0754ad6837515f648ac156828b22521c1a915c7b72b5a111c153938127be0c9640c9275103e0c9408f4721888e19847e88d8908760f6c92d92590e4248aa92dd03d20ae2bec780921917a6496ca4c49d193a2405a930c0b3053e189292dc40908264124829919d210a137cacd4721a2520a9470c949902121c8292cc04d23bd49262ce9765075548fe23184b4a45740f46c490571c3215c47ce5219a07a2ddc780520f9a4e2d3a63fc01d18fd483623084c3178d47be203900aa35f04d41824945840625128d1c3d72cd944fe3d2925a928b251403850ffaa26090a845c2631b71422669289af1acd333e6b6824f1e952e467e88ccf1d052beeba18b912e86098457d4ecd975e163a121c243247d3b2e2d4922c9d3752646c48f5f20aa386481e82532bc1379620490b49bb312d425b84c310dd37462e295c29b031e5c46286f298ff006c0d3963a97db5a941934be1a97247da5e2d4a50c3a188489b47f7810207b43fb4afb9ada096c775424384862bea5d9d63b24e92eae049934d011501c63878709236253fc0384b95888e27aa2e6ce4b0126132426585cd26992e46bb78d309687564c11a9313046e05ccaa44b3f8c8a297a57dd22b1a612b1e09a8306936b3a7475784811d69210e24290868f570a64b52474197da2b1a388c1a32e8d1b8e32e95288d9712dcbc984b48ceb))) (q (ReplayFast.packedGroup 6 0x13ec3c697d4817702ec20045458aea15128a7d6971d7d3f96a02922499db33b43cb4fa1aeaa35ca7b3cfa120de364c7b387cd20d93e16a4d908e9afb4fa46be4f539aca3d0402e8f529d4339943e68ea09ea73f6c6b295a71fc90d861b097a29e7b40846e1824b1f113ce62cd86392326453a4edcf392fae276a79ccb792d6a2dca1cdc41307353c3e7878f289e6b104cb724f2da3c634da705d2c70ffd37862739746990b16848b74bf7972e389472184131c7d2e5e5cb909b082a436a5cbc419082e4252580d6571e592b7693f973728ed290e5218f330b363cd2521c5990b2a164c79b47c98f923c9a4edcab30a322e8a280c50113b5020e7be8db701063c924f8ccd310665b424f6c81522e11f9e2cd87e68a670f0429949db955a2e5c2868b72937f14345fb4933902a04823d5c66327ed11f67fb8bd31de108667fc8f8f1f7a4fa47fb42179e7a3d447a993e91e710766bce89f1148504c65808add05c627b207fc0ff0f52489c1ab911281ff086407f89611266276c3db835922f213648f4956302620d1418c87970c9a194cb5c41318c0a04c207fc93307061edc4ed82190cc210ec07f823f0c0a0cf4abd92652a5e193caee96df03b253647f88f4b1c12578480a41d9a44e127c4df96d3042e16ca07fc43b12660e0c22187b713b608649138345000e1eac2f685f90cee0f5c8d58bcd190a12bc6f081d908fa4d1c3cb831f063a54bc26c92d11c1603fc27c4e0b800e13b4094968e990b54bc1a29227093e14d426c92d1268e1e5c18f831d190a530407fc1e32c1203fa642c535000e139c010968e8f571edc1f1957b0f560c6cbe94a71853a0aaa499c9331bc20864a9791e905651eae3d592652a7d24ce10c952f093e24cc3db843b088618149549471268614d426c81d32f5613ea499c219093e489c22182b3000e0abc8d580510a6a4b441f1937f28e217221abd2dd28e104c609887b7067a55ec1c1926506ae193c8f497288ae335bc80e8ff31c1615c47ca47aba6865aac1964219a44e0864526837b2cfe55ea10cc9db096a112c25b84430cc2489c21485352bda11843d589332702086430285ed0bf20f84a4b925924ea163c14e807f2d964a649ec4219a702110c9138f852af616cc10c8431042a026a4edc6012fdd24ce91389330f5712dc25a84430a6a1384af687b70ca649943cb85f92fda1eaca4b4933896e12d4221853509c21184af684290f6e112c330847f244e00844ed89330c0a17b42fc83e10cee5fb4538858f2fb21e5c3059329063a567c80b4933888657b43308f850b6608545388007190a24cc94b57f59c5a2a8abf9c79f0aad515e1819456afe307b4a9b57efa6861b7abf6c6770bf217b422184b7096a5b9caf685350b1e525c230975ca9935b9ca644e9b8ed63a6ca5b46478c8e2922b8fd71f129634ac1208d44a92f17b42fc9496aeab35546b28d7527d23582acfcdbb04963e02a4bc4290a6a5d54b5b5449abd60ffa7c2d57b085248ca582d59f289129c651d8b0514e22c326a6cf8504ca09346a65261a4c20a7c1574eab882610247554da39b4636742088cfc9c6738cc77285991fe93d2679e93671e9143f6011846521f928565e6949693b728544ed8a1701ce2862bf5d62109e95f4e3c88c57065a05c4aea4d81aa463602a64ca91096e5f4c25a507987260e5483c54898a86190ca534bfd9ef212ca34dd4c900fd15269f0869b0a912f9ea4496de97c72ff4bac4ad98a7a15042a18be6957f2afc56c8be29e5b3cb46df57e98a36146450d57e785be2c9a980c7131a2127a69808a6293cf279c4f1851713d15f962218538a91352241d9410d83da0432bf1c3db07ba0a22a66c78529995f862f697df8b9e0f8a657c597195d5f7655d9012afb7365c1258f6a885310a429c57d9a6063fc25fed7d920250d4e0c8835295b32afc56c851917f95f666db81091c6d5f5e28b852315595f563cb85d1268d5f4e29a84e11b010c3e03f97212c360c3c1b787a317455f36be6908d1b6e433c8698eb51efa56742498cae9a1309641328d088a3b144c5c38ba30a3a2dcabccc9f7140e27f44578a00a25b4c1438f85f122592b565688ad4ae9f181c38e47cd84961f32657c035195d2c869c08b20ac933944bcc43598f060d62376c6ed2c91598e255948ea80b0ddca0245858b0a5d3a22bce5108ad081610296629387489c22389c2aeab1cccbaa43cb8af20f2a9e0c395278127161c989c4a66b1e4499a564ba68e592a8edc2a923b55d7630e975c8f9b19a43e652cb8a1e4b2ab3cc2012cf15f460e98ad2995f16f465743598f1a0d62b46c0352d1918fe31f864110455f3e2fa858eac170e2cb058388af9b38b4a3e8aa695532aa455680e71451274ea68935105c64d6a263c4c703c50c0e0f789d282730c14181813923e5492e92591ed05b1147e28f8bcaaf930a0c1f08280af8f0f5c21b4737a45a336439b56338a3258cab52c2972d492cee3c28b3aaf7f0f8c21c83ceaf731e8433657b780a22ffabd1c13506015e8696b8448af3b27c44e9564987921322a87d649096551360ee950e8a035134280851915555e5e74190190922404a035c0930ee201aaa56c39500be52b25afc03116bd430e75a90d30916430a07bd22707a203dc224579584521b32bc9c3d12cd95e26366823ca80f09fc00353ffa7fe1604a0357858b7a) (q (ReplayFast.packedGroup 6 0x8fc3ff8521095204047c188a70f8e5ea40e08e212196105c67f8caf1be51f1e08087c70fce3fc46b68f93297638223f3d4151f0a3e2c005805d2b0e37ca290cca90a411f1e2238b748a432aec08085208277023c1428cd3070a07cc19e87ff106604ea391c797063a5992047cacf01074cb40478723010609ec15947238df2023c13d80830f8e0f6c70d82ab051617fc06090bb04ea174c11f832f020204741eb843d2dea44a419e838f0f0e57443f384fd0a7210a4391847f096a29c4225807f155210d4783954d035a20dc05f945901ce1b5c5a64837974627745b147e79c36040425b843513b647123e3c083237d1c8e155853527464b1439195e5235d197e90192c50a690d56156844706aa0a6c14a95cd0cbe5e9a041c08f010610f413d83db055a44a470d8275047e04043e347c5a86a0adc41b40838182023c13a827b054e381c42f8607088a0cf41c286f906ea386c3f387c513b6111c08085391d6a020c86996a716da2e345c48aa716ba18bc4dfc79d264d217e1ed808e8fcf040406891a48f8f008421a446f88de14da3e2c4b7096a5b9c29a84e108c25c32388c40d20fd171e47c885f05d913ae3c69774886b10d45bb8f6f08a6367a21acf0d1d9e4b94698430f8b8e10d2114c49b076502f60809758811f02f414281f3061e58b4114838f0f0a1e0c3c3926703e6484407880d509d6023a114c30f017a0a140f9962d24220cf407881f311865e8c11484eb87a216ca1b0d48b27490c3e19e81f3017a0a141878cd310660484159963b24fe0e14b32430f867a07cc98e80bd050a0cbc08b84eb061e0aaa047c201011e5a94b4a8ca4861f07cc8df86f9043a04041b089db20c65d64b61830e84530a9c10082290de6499c65288150f225a52275c1f3067a0dd41b680c10df24c7405e8285043a08fc08084452e22276c223810100fe5c84b0d84eb17aa2e7a1b0c3612f462854b1d8ec08de71e34153926689d75c54a0a91d10cd21f1410bc05f2151067656a8ad1137d04ee93f96ce817b13ac05e826d065e067419e81f3263a01340ff823f042a0a9406981f3071e1e1cae887830f0a1e6495d91bf08fe045c09d8fe1042e10f41e893150de64f74859919d0a6a543a379d7a32f01085e23f81010de65e8c10c8f97042e56a47d0413b8f8e293c21e83d10fce076c9ed88150e2204ec5fe47e788fe030408096cd06d20584a9489db1bf61f9c1f28e3f1efa36dc7d695bb1cf51f9e22387e6949f034cb9281172daa12d2518c6691b7d1f9e5298a630fce296c5438a311786293a529c101061e542c94d854f267600c402e88d9010a22ac3f0841b112656741d547e794c6296c2a788d711b222b445592ab083a18bc52947c782023d9a379d3dd0f8d067627580bd04da08fc0f9931d067a331c95d91bf03fe040415285390a3a0674a3e901b1fe635bc7a697032201067608091bf257614e428e8ccb03e60e3c3c187e714ba39cc1b490b3033a0bbc40a80591d421bccb438d1a9d4351945538b8700fe21c45c64e73954e2d741b78b8c8fcf111c4528065229e4204334904a89d70aa405e413fa966404a05ec4eb027e334c3f38e7325763a8405e504d8e9e59848124f69a03a1d3480f40bda57616c402a81ff22e209b422283d127b607cc419838f02421e0ca668ca9055e02f455d95252fe93a8e8098e090832405a750c5b104da07fc222843d07a238fc89482ae9ce71f9c02a81ff027e45c466981f3237e4aec1c781210fb21e0c07782af22525134b518e3787a22aec71b90d1219e36dcac490a69a0341c483a8f6920e6419c68090689c7f14d424d964b2eea53343c5916e9a0319a482647e789d612dc27581ff027e084c8df84b525764c1c3ff4431abd6503a09fc4eb22e2334c13681ff020210c402a82a31c0e07cc19e83850df21ffc09f92c7093611a42af8d011c12404c80c8e830fce405a680c1011c7e2aec6804e3f82020f4455d8dfb21a23ad48678db7006e45526fdcda721563dcc85487cd1f5137d615b80612451344e2dd85bf1efd34066898d009bb300bc01b8d0e9a2737d471f8dfb0f9a3902218c4eb03e64c7419e838503e604840779171088a0f8c37c94c91bb210c209fc1f30fb207fc223821306ea4b1ca93813e8fa710f495646f38de6344a3a0c613243d1bce7398ea11d4513ae275917119a609b40f991bf25760e3c09087d90f06331c0ff8213055e4b1c29c91290fa61d04be644eba65a11142754697ad3e5792290cf7d1b6e433c86890130f9a3eb2275c26d0546381c1098215198e45c466981ff088e040421e83e327ee07cc37c833d0ffe0e141ba806d0a4203b4963813f0d2e13ac91188cd02525d9a275c3e3087a381c223810108624a2c6c08f8309d65bea34bc4c30b961a5c37953f78df214e29f5d7170a614f665c48b8d279b18bc5b6536d99b24db23b5c7870f1a1daa8d2cd6d1dd63d2c8d29016a65316ccb13526d8b3e49b49d34cd599aa095c6d150459b9a00a4822527f81da5862612c5f1184a1c52912d0bb0b6652da8f1d0bb258a5954a6050cb9b763e0486595a89c4338846cf8f6f1f0a4f326d1d3eb1b45290e2cf8a42960b2c14aa45097a4621c1284ac26d054a0b52811cff3212a19a484b4f979f2e408c7e28ff520423a1c24993e89e2b184c79c4c6598ca0a2270dce1b1e2911362268aeca2df) (ReplayFast.packedGroup 6 0xf9c3dd856b077d246648c9183055241b28b7c5590ec614e28a7c17d2ac1442e9fe9584931712a40ac43cb8b0e0f2a0d0d0bb03411426284898aa1fb005487e4ec18b02442a236c58d08d91cd63c88ec086ef0ddc39a4caf874632ba83cc39720f12e4e22392270f525d4a038c5a700e1186e30d8b92a28758b414446358b3a18d21e5c58d079544fe728924aa21715e4aeb480b866a202a236c58108d925162d38944a1cb46fcb6148e184065e4215cc1910f3a0e048a182b910fd203e29394a88ef707240cd442781c2064c1f381b9101e22b446484270ef62382871d471088e489c3d487690d721efa865cb7913fe2dcc0bf8b6ca0ff012c95f50758bfe5f3a838d0f10b1e08bc182506b89b20812834c6bf0bfa1c72833c47f2f59418e8f392cf0c4911ee9be84df0b0e02dc23d8a73026d2e2e2cb8b8a9f1710449594c9d882e159a5c5cf8b0016561a4d1c25f00be00cc56f820d2a322e2c73981ed104e1e849dd9556844b094c2de805d0066083c4138863044a20a4887882f0fbe166464e808510ce221c3d089a28347004c05981a288db1ba4236504da4ea0c92821c79f17ad410688483269ed34da48268f68a06f104c8f74fc586920adc59240fd867a03f4bbb415782ae28227cbd54b20251cc632b873097db48b4acc8bec8acf00d42b34f83a70249d27b3d39f05413cf66f3832d01aa45c2783cb9f088e2822781c1d303ba5eda41fc03b107d3bfe50a847885a30b441564ef59d06123c8094dddab6600a267ccddd19f2095c6ff4ec981320f6c23f8afb2bf9114e2298d291e063bfcad48ec888a741045e98d8508a63d6a263c4c70f2d06860d091f29d9b53145464a538f161e149048a529d831e14b35490b87ce495c48591dc92b71ecc19f895a9b2f40dc13182611b2d3aae82184db065536462498d909d43105ca75425b84ae54620a9c25b02a53a7e080881500b2546274cc05f17013a3615382d8867305f419c4e7b84ee001a739c59904be55a49cc4e3f8b3255a46404e378b32097c02f8ade9c4309c4a064dfb84f6477a2b3c6690b265a342b386349beb09e400348fd8b26178c47e910a9bcb09e421a4dc9acf63bd26dfd63b2a2535c60d580232ad9350ea048c372731344e21583e28e631cc494345fb8bf649ea680cde521a1332e3b596e292cb1e144b24cc3a176332a5f1c73105412c7e3b1875d29fe3b3258cd6fd04760c9223ad44f08e92bfe8fa827b15fd2c2e35a87be960f15142d79668952b1dbc3b685450b5e462a543d5411d563a7c2068e98945f190c54348d191a20eb24eec039006633d231fc23f000e4c6a1f6c127006216ec88d88b50c7e208ca04949307da039421349cb81062b4a2a3c3990a8d03fe22380fe9317064c90e4967a56a5c22409c27513251386264879709c259f2401c7ed115a495a390c4ab09a9155e1f392568a9b073440941e182d215343cf81ef0aae236c4639341124a039c36a8cc328aa2f5c0f08a2f00fa16549e5812710051536040833728f50d5637389ca825f020c0aa854d000e07cc390812101e604cc66980ed025e05041aa96212fd60db422389671ca60f441ed898b152a2c2c547913f160d262e0038be292cf04a45744721810607cc08b8ad28a9b020c0f98ad321760d542a6812f010607cc0ee80ed01de03c407992c7040a04cc1c797eb0f060d9c4a84355825e1354579418383de262c0c1412f810607cc56981170e42020c2228d7102820cbc223812f067e392c51c835516322c7c99e8b1c86ab0db427e8af31d1a54140b48a92825f020c390815502b20d14b01800703e627c456980f301e204bc26c92d109523c7c1c288a10fa646ac386835505591c860f98721159e020c0f992d102aa2b4c26c8451025a04bc078838f0f0a1e0c196941129e91c864b38344853f045cbe896cc810707cc39087b3071e0114041804b067e27c4419805100a6004c00882ad12de0a7c2bf870d0dca1f4a390c083008a012c66981f322e21f64090883300a2014c009844705660ab44b7927f068a0e141ba939d2b32277410d872081070114025883300a2004c996808324c64ebc4b74ceda65a1b1c0414ccb88e659da149c613052532be6e78dc8853f187414f97a68f8b16fc03087c4969b2d348714bfd8b7e37d21aac2b306aa5ed25eac7872e592d365a6948321212f0e33b91372e612d3620a84131c752c6ea0a8d6c962704dcae0455f8a4e11849df855f0f16514a57fc27104fa0c9256fc033267d2b568498fa520fe1f6c7b74ad19a2653f48544aa99f8a358412f8ee0950f03848d34a53863a08da0dcc1e9019206e223ec47d149f465c7fb49dd863a33b242fd2d70cba5aea41bcaff16262b7c4578b1a8fcf10248068fbf27d23e423e3d0e51e791486bed8265049a350a21ad32d01050bfe04291f9280104ee2308aba811f1e14b07408381060564047813b19a645c40f981e301da20cc19e83db2356386c13a823f02020acc156896f070a5ef4bae83d70996127c09484348277023c041823f02760acc875821502b247a4a1791bf0df20abc09984d908fe0bfc82d8cd3020207cc1c788330f06478c1b38f79157604a4a948d011ea50bfe157905b249e56c455d906b236a56c455d83d10f06533471b82ff2a4a54a209dc08302b21be4041808f29f204ec15191e902660144136844508fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a5c6eb81b51d7d033671d80cd110643420afc83f1c3a057a41fce891bae042448c415fa0de057c41f4883a37e27920afc15f13c240740848e40907f3914812810913c10dc611187f9054616c4a2e8d991a3e370467d83711b6a58540af8dc686e316c4a2e82231a0a00dc3fc82a31b32032c6e1812706e229ec6e343718b6251743fc82a31b320d1c729834329ca1b146bf867d06e11ff61bb8e531bca088c2d8945d198e1284256917119a61fe4151805503fe48bc3ff94e52c8d1fe61118375055d1f5655d8dc086c712b4363422385520a941b1822301964352111c2a50552394c02a8223067a035c9ef80af0e71088e61085b128ba0aa415293dd1ca608fc6f28cc70942405c3ea87f91b763e047d890b9218e00c402e85bd04451fe668f8e771cda2d0475647d5887a46723adc3d10ba11d3e9ab80152879158e5148a8d010227821b9c8a3055d032e13d8e53019642420afc74f1565032e108827b24b2032c6828b950eb637ec01680110b5635cc0af82a31abe027c1b987130faa23846e0841526e220fc3f18563222a0a4415a927526450dce108827b24b2032c682815f0546357c04f8b950eb6371c2d08493107e4bf415182111ae61d6c6fd80130ff24c8cb048a9c82bf08440658d7304f649645ca875b06e6371c24987f9151a057c3fe89e105be0b9454e8aaf0cee19e4af447fd888e03c455782e11539057e0af87ff13c1057e16f82e5153a057c55747f9972a1d6c6fd802d002208442bd941d06162b246bf437384f6032c1088d99172a1d6c6fd802d002a16ac38987d511d235fc09281510ffa220c1b9871304f649641578dfb0026394c8d585ab245a1e545f1437386e61d0c44047d588fe122436486931b69032e5ca875b01961fe4485902f0faa4362485c90b0e2609ec8d582110b56394c6fd801324b20abc5f187950f6e1d6c0ff838f068a0754b7c86230042405cacf8a8e97c747545ea91c12eb652d45f147f984f637ec00a85ab0ff24364474c735287a0ddca7747f98ff2032c1088b950b42124c80b81091f02567c88047f984f6496471d40cb84f6496471d8dfb00225074016827b0eb62e5481785ab2356394c2bd80cb24b21fe415787d504f649647298b4d21b223863b388e88ff337ec008857b061609ec93a941d172a1d6c0168e53235616ac470867d17f21fe48174bf997f257e2065d275019603360849016819703343f48893056a032c1d38fb12bf2563c34988e097f31a4cac74b95a3563ae23cac5ab04f607fc38987948eb746ac3ad8eb893e70424125854b17f23a623cacd110f2a566458f490b86f623a6389827b11024c02453c5cd1121220633c86772ddd1cd639a869529de5454a1e87630eba1e5c8b396f08eb746ac13d82111bf6005400892591ca636ec8488e3b035e06c483790d1202e04243ad902f27fe3e04acf805d11024364afc88a7278522063b394ee8eb709ec92c8e3b035e41bc1518fb1013e07ec1088dbb202e04240d890d11bf600b472985d3065e220486c87670e264c042238a0f0eb601fa440c1252122229c249874907ae42aa43ec4930b424fca307c59b0696183c59a47498726017cbb84745972a27ca055c3a122ba02aa072c59b0d0600c45fd8d9121061d243a2888901ca222a43cc42b22991eee208910c8c9703fcbf2460d807e124c5fd454b80be16fc1259434858303fc22441d185ca242a072c7d50a96079c8d68cbb032232d4341812503fa124c01f839301ca0d44309882300b622042db91a680b7016c05187ba81cb1b5c1bf8167024a07f401f839310f621f443c886d124a07444748c1f282e03942db86630c1a0b043254f5384da024a752c669203d02ae1a480ab052538b612995de9c3b38740d981af1c81387670e81b120e52b2634187f8925b38b47b4979715912206ad7892d282d0dc644083709ae3430c24884852191336ebc196a7091e434a403c8070ada3ce210cc2191fb5026e04c809a990b5c4c7a94bfb990a301217fc05f05fd24be26f834f1ae124666eb8e971d763afc3b7874f2a75201e2cd86b324ba24ba3c9cebd04ca346a3b6c3952ae9071e0e388d9231a267a36dc0312835122e32987b72eb64b74adf424f849e398223cc0071a1d1176137800687d3462c3b643bf8d2a1e4a1dcd78d09360ecc0098015255d0e7e85b8411045238e2182cac51d4908a685b8409014a423a0aecac521cd02a6aed80d6814b246402780a502ba3ada052c56b12324de486b804f040e07dc85b8397007a504c413882f223620043ef839f218a126c11483dd228a15d41e88db92152017c05280a90f7602ac1f48faf22920ef47bf84b923fa11e456e801d14e604dc81693f1059a0c2c11e40a99b7242a401e8207028a2b749da40a58ad642a402f90c5223600f466d8cdd03ee42dc1cb80a50f76048c09291fd205a2f3418240a580be003405283e901522fec1de83bf02f605e436d88070fd50e7e2b590b72216122c1f58681024e00f40fb839728260e7c41388b50f7611741dc83d1215115ae2b58919a16e1034867456b8ad6246485b5183868e08e2425c1250d06212a48cc409211d15ae2b583dd1b7115ae85b84111c72013c2b5815d89522b140ae456ba16e3adc2b585b11e4d15ae2088e391e4e0f448549379009e08a4862805f00620e5c09390d71232446c45a958507d6) (ReplayFast.packedGroup 6 0x19240f0cae9000e1edc22182b90ca6111c18986f503c256b41c881d710320a2c1538473118656ac15196ef1eee33e41ed84550212285c50d89e310fe284222acd291b1e36144b4847f08a911ce15c87b703c20e440eb88192b5a0db4003860283c31edc15c9265065e1edc22182b90ca6111c33083130dea39442398e53068a03e424596ef07ae10ec1608bcd172a2af456089e31456078455c447385721edc221865306261bd41ed847306da0decb77832f088e03fc865447386261bd41a282b90ca6474c46180071ca2122ca948940887f5ccc90c431380fe10fc300951d08e601fc21f82b901e202643d994c303e620ccb11832f0e1a0e3c3798baf0f2e18f446182a705aa08745d58b79088e2d1c5b783130f3e1e742228bd886270c4c3958b5888e701fc21f82b92b561c4c52695ab1ca211cc38a443f80fe10fc32b80070cb6225433a88a902b214e44aa8abd156e144ca65879292ab14e448087931796144c5ee48a9857229e45158a751066230c5399529018206fa44ac4450cad19d632b800705725a8407887ff057219d4933465b8cae111432b8a3b05722a3c0f38b0f1612146c44a865b16064bc40a488d9231a261c4618afc912b0ae4078926724fa0a2cb5f465bad420ae232bcae90c922a0c15c443f887e5b8c37c951c8c9327fc1728b748c074c6c1518d96887f0ae4329843f17be2c3417286f9143110fe15c86570cb63944b8242b997c20ae43db86030572034421f8661138618142f78b788c070d0c30188a90e3d10fe15c844712aa2f844ff8b2714b22dcc0f6949d237e2254551807f06ea2d1c3cd8b590dae059c21f872b032219245b5495592aa2f8615c844713fe5f9c574495592aa0ae403f8b3586865c1a4aac2b9088e19844aa89ff132e26641ba8aa3254e2d624aac2b9088e1984ad6833d13fe2a8c5938a59132e26645a380df07024a9c438816716b20bbc4aa92c516e11c9e19e95aa857358bc551979b14b24cb403f8b75088a2dcc37c8b7903ce07cc080851b25e22c9c4cc88d711b221dc8c68183168e0cf41c4837516b20ae453395bd130e058c0b2977283074bc446d89250c8a237c46b851b0a7a1e8419a88710dae059ca19941726a6441407d81830b7a176c3938b34972b0564539896923ad2b1e1318ae894e72964480c14916d911be87e846f099917be9a185ee900f18149a145ef8f5217bc33d42f9802a0be4bbb47c7882611522a3ce591a39148611f800715b910be70181af1fb5098e11f80070435093620b874d100d086e94b821b04ca092c7bf421b9b724a5c1268d4a820f10bc94b821b047e041c2908547049a098c6798493009a4d5c6e445478a4210bc083847f252e086c11f8d03009a4d5c6e4815909263472290c42f020e11fc94b821b047e4794132824b009a4d5c6e48159092639aa217d297043608fc21782650496394c7b8442fa52e086c11f842f049a394c6a2442f843608fc7298da0820f4a5c10d823f085e151c290810704c6340c68e8ef90f8e3724152942f1afa3572131d2970a8e086c0ff823f04c609347698cf31a1654bca1780d31201151e94b821b0a8e09341548cf28a8f086c1548d02820f10bc94b821b047e151c0838d03009a1f1c9ab8dc9054a1d3478a8d5c820f10bc94b821b0b2e09346728cf3111a464415287c7020e34ea2a3c42f252e086c11f8a73049a33cc02682a511461f1c9ab8d3b0aee19a420484131b92184caa78d471a9a1d342a380b318263522539c42f252e086c11f8d4f1a0601343e393570452104c6e482a5114602cc6a6874d1aba15dcb0482b722722cdc2958b2a885f4a5c10d823f23ca0994125804d05523dac7c4911926ae0a942bb85791b923cec3a693e90c263d64a178e6b1e7208a48a69139085e4f745638a73060d2d06101829b00552ac69c38e4b22112856558822d14292b262ce8409277a244253dc48d1d75287e138922c942b0a7414d978e9427288450f862f142503ee1c080fa93cb57fc780498b84523cca48cc04f257d242eaed8a850565240601391b5068a1e1479e48e98b3e166481048e18fe62374997488385c6037c088483f8ca6451a3fececd14711fe62d890e88fab1b5c380475b8b2e4a7a357d1910b05151e48088ed11f6165434085470bb21aba1b8c75d0ec648221b1c5c517c1088e37d82672801057e50a94de819b088c06686b9198d033611186930d221a542c395b502be308402a80cd198e12b41b182a9054a405c6ca84d5087a45341b84363998e12b42d8945d00aa07fc66991712e92382a066c2230d261a547298c2100aa0d0c1b180cd05460e146ca96db01a2405a066c75b04461a4c34886952b6a308415780cd20b613ca0dad5dd2af503362d8945d1ca60d0cada83630eb606d426a80cd0fa91d6e11186930d221a54ada815f1842015415482a52a5e36548df90172ace0dc6279906f15763e1c7da8fc52061088e72985b104460dc4ada8ad686e31e3461080cb0f1607fc2d883710eb6462a1b8ce530b62088e1a186c482bf1fe4151815f1ca616c49178223094e1b1c97b94b48447057c729898b0ff20a8c11185b128ba379471d8eb91b7641bc80b8109035e27820afc7f90546057c1b8938d266e46fc55d90d086e301543b784ad174a3c0c901415f86ee088c3fc82a3036a1ff41b8815f2c2a4cdc06641b59c3a)) (q (ReplayFast.packedGroup 6 0x326a042c525048e097444f8831010a32b212eca7b13c6316c73d8c08810b149404283e11811021629283ad005e017c4f1889f0fc231d40849447010a313c11f8ef8848f14942d08cad19560eec88d88ef113e20c42dd85930d4e313c01c82471906316c12e8ae319151a9e65583ad1846285c63a45a187c6149669383ac891b0eec4f18c16890f28ac63d43ad875a121c24683ad07a232cc2dd8ce30a86502488d88ef192631f2246c3dd1821121e1d683db19b90eb6651848719ce55941d6848719ad0eb667383ad007e14921d6c3ad156e54bc624848d187114962d08ce2875b0eb424388990a4a30a461e811d022e012c56945258a4a338a2d0c5a111a1149666b8c7d091b104c0f043ad8d4e121c65183ad19c6104c66b43ad8062339c0a0848d19c6339c2d083ad111e234c2928cd68d4f05042438ce70d4e123401f8ac10236301c55c81e09583339c2d08899186630bc468c41311a2149255ccc1508263062353c8991852046c604448799462adc6738487182200d45608c4115721a9c6c88cc91112137c88d919d13c610ac6594ac1982200d467386a71c5e332255ec035007e300255ccce719c6310465e803f09262ae2243cab719ce2af42438493199238bc6204abd99c62adc08d8abd188200fc55c8b2119792af60218155958a055255cc3ef22be4f8a55bc8991855118629f85410a7a2f3c2308bd0951f150429e8bce94f7150c2a093e69133338c44c83d107b60f746598a8f19b92266651889907ae32cc01d8a111112446c44c83e113c6304244cccdd194600ec44c8a7a951f3044ac48c7c94f732cc5158a1094f3150c29f854117722eec2308bb6913329e467385a1113229ec67385430a7e55946718cbd09be105c2158bba94f7339c2d088990076150c29f8c05111e338c65e88d3082e14942158cd709be2eea53ccce700761a9c6644a738776278c66883e1181929b60f08c749463102c0f08c7c945f102c65e4a2ba3360eea246c48d0926311250dc40903c122e645c9558943300ec5084a178b26098c9cd4a118b3a4fea4f1c5430a8255521f7c40907dd0f0e12b820c848f16ec2a18541048e01841068c3707851c4679a87112121270e680908c937f027c0508faa8ad715ac9c8448ba6021d94245443f87b652e4a4c843e9347017c75047b58f6a19ea4cbc1e92595265687483e292ab174c13149419b8228c46b7490182520782207d49903c10fb620b81e081f32cac0f98a5d088e260c07883ed01f24cb43d99175000e0e3c09082a90182230c37c82a71c0e3c2400e840f2c222a9c5c68b5d27b226fc5b644c18f3a4c92207c007088a2f2c29c8e851d7e346c72b859f04ae3a7a1fbd63b2d790fb65ff80450096048207cc0f103e629744c183ed0132048407c83f727e903e60f980f10242034c06a86f919da0d1476680f921f620542078537088a2f2cb9f8dfb2ed50fb622286f9088e14e45e593d91d7d07be1f38ea881cf07bc0b486d50f425094260929b11b6235c02f8925115a05a436a81ef0982039c3d0930928aa2f5c94d86810bb600c41f692da8ba34adc2e883e8915308cc99844839ae2430c75d84831d5d225675d86fb1d0d21ee351876e8f2706dc23092e68e6f477c729801120991a6e4da959b02fa48022f4c2cf0bd119fe1018bc48ceb146c0f592f1231e56f232dc48f14f5195e7248e7f1d0e343c47489a2816b02d41504139827248da324d1ed24cd180e6c6824b1ec5093e301824f1a1d180e13082491a15144e0f3942289175bc43af930088ab0cf45a343518026008c11842b9802611520f0c48b05721be40f0912f11864cb452c8b4700fe2de45ac872b088e2dd43ce851305162a8c1a8887f237e2dca289c6d706fe0ae40788ddb24ce0b545b5863d043a150c920435189160ae44618b590df22de4551819103c244bc9968a5903ce54a45a3807f066a1cac0b381f301e20a2c15383510242468443d448b8572230c0f0851306f629644ff860306864a4c245460396f22d643958aa3032207a40f082b9225e2d1c34d807f066a1b5c3cd860308862dd426a852716e210e429f8a2f16d5180e03f8b7916b226644cb8aa316e6276c95385550cd25162289ca590a262dd48df81e1245e0ae489786530f6e57a410e8b4716e650cc03f4513a37e2dcc0f082b9118644bc29e81ef0a264b5ca1288d7154627fc5a38b5916d606441bf867e8a270784917807f03c2087415c912f28662d1a245c48b0f66144a245c48b0a27296471381e1057244bc03f8b73097e2d1a245ca5909162a8a239c60708e5122e7138b7303c2181c1c881d72b56389c0f082b908e6056448085390a263afc6748ebc88e7265438e4455804653b2189c21504e2493c1f14231af2a491a0f0c2b9118607841458473000e115411883132b5629b4b5f833715f60a8c81a41e188aa08c40f082b91bb64fd4224447386da078418986f50572180c239848b052a0aac2d5873689170db4118848a8c070db411882b9055e0a54245d5512a5111ce1b6800704620ae4b05836d08aa08c415c828b052a0a9462895512d7d1156713823184620ae44618b58846308c422a86f916f108c61898347000e0ae422a8833018207cc07886f5068a39443a180d501a603e4a948aa321f620542078b71183a11145b940f983e603e411887871c0e0a9c1c7445595d2) (q (ReplayFast.packedGroup 6 0x5424221853924d64b0c6908e4b03b6545491a48b7888e4e0244fc447244e521c3df489bad3e21e23b4ce5509263caa256c4a9095a1da20d5c797268e06aa26ec0e109b922668639367205d225e1c9839520f520767c096532155206e79484191bc515262c38548901b00cc75847cf8f9e0ab2230c92508c11fae4f397e91496288a3e7d2130c465ae435047ab83c23f423c9c14d03c11e065a681e08efb01fcb0d96b32e4221fcb584777888e4e0411e865327be5e22390c9a50e42378c6988f0d1e523c5c3b2c10913451c865bb8d9f21224c0c83d859f00be096a353d3ef2a89153617287a301020cdc2a692fa88e32bcc57a8adb151a25744f584710df22be2238caf515e62b6c546895d13d61d0c317835d06ea009a120c4712e3e095c12084131aa1168612b824b1c8d165e30e87968acb0cf40034453a11a2ddc792425184a2114a2afd20922fd150e5bb8ef08807100c0104541888e489c919453f838600549e4453d80da57da1abc2b5130647b207dc3572e95000e00180fa81cb000c072452580065fc227bc0030f5513d600195368987000cad7448d8006469a243c003294d121600193528903000c40d41038006040a230c0030fd5116e001881c88b3000c3e7441580062032205c0030f010fee00188ea87df000c47243bf8eca1d7c3cb43bd877a5c0477243bd808200f473e43bb9cfa3a042048e8887670814bbb43ad923a3a0a1b5d78319b6196c75a4305aa060a22158c5bb1e8906ee3d2944b1d25053638889c2810b1ebc35d8447244e2c2a004cd9f1b6e123c68c40058b4e59a2001c00507ae000a002c36b077a001400483ad19ba31540a68cc907763104b1b84810109053600483ad029a0ecc620414dac6e11fc24783050376338a001c003196500161b583bd056200241d682a919ba325c647800518820eec0a68cc919ae0e2c24e916e829b165c0be848f036605321dec00319660f6460842b1875a57d46088009075a0a940268c2706d6337462f8c7d18d20ac467143bb8912556c493436b800632cc1e88ca28563165c334906483770e848af83ee800b2b3c0044003800a332415883bd077e06ec27e800283770eec1588abd0376123488d888907f6165c1d5836b18810fee0dd8cdc877f0eec1588abd0376123488d888908fe0eac2cb8cdc877b0eb41d9800887770eec0048043000a0eb4664936518810eee15881bb000a332466e848708fe123c001c3050006338a1d9c04b26c906ee67183e103760ecc651847f000a16741dd8413074a222488d8a7308c210e453c43bb88fe00141d683bb157a0eac444911b13c6303424e8c1487770eb425584a519990ece1588c11000616744f1911b1112244c209800519920c160048cd708f632f2158c1bb1945000e2a185410b3a10241f78003223a0ef4444935e83770eb42d68005001243a42508cc8800b00241d6844b000a4de466b8d2718820f7424283fb182100166518009075a00142448481188202161828cd6800b0014444911b0109001629f85410376116c22c80050aca0eaa0ddc8b7112e02164f183bb18220f8466e4009875a0ac41d981bb0ab60efc6648085001230ac6208ce3082e55721dfc4df016e2c4a1d9c4d503750dae2478cd6856332f46158a310011091e1518dda837714f45b980090d4e30aa0dbc4c32e5d02160ac81bb056202141d685410a7a12ac252824709e613d43c581db036e2f3a0ddc53f0a7a0ac404281bb17a10ac61d6872102b1091e0048c2b0816105466041bb801228bc615408582b202143c983ad0a7e14f425281bb048e0ac421584c909961e2c0ed84f717a10ac60428793075a12940dd889b048f150c29f81c508562eec0e5c55f0f0a14920e2c4c91676132a0ddc5430a822a3c21c8bb8810b021421c80091856150429e8899010a10ac1df83ad18c205040048c2b0d4607143bb853d1196338c20b8a7517622e845ed4085985600242a1853d039605041d983ad095631840dd80852252232c265966303be091c15841bb810a57146f0836b0ab615640dd80b7069e131a1b5c0091856150c29e81cb8d4e2ef20ddc3ad1bc244a4ae2836b001230ac351877d0a86072c0e287770a52338c20b8bb7156a2ed45e0836f03750efe1d68c61077e392c042cc2b010a2b621dfc3ad18c210ac98680091856150429e843911310ece0048c2b075a150429e90f728be0ecc2d08c61174a004c1df842b08724c3444ccbcf0d4f105c67143bf9bc210048948577077e26c22d0c3ad21ee517c1d98ba500261a5435392050de222642d088990f26226e2a1853d177922661d690f70d2a517c1d986a72a3e48123c9c0091856105c20a8cea8d4f14fc2a0853d266e1a9c21584390f250ece1d685430a7e150429e84ab094a4cdc72583b317e91e4e9868bf48d4f150c29f85411c962f922d0c40100c65a7a292c7830f2502162a18541088a10e45618bb901922872004cca3010a0eb41ee83d107b6002423f84a10a4a30046058c0d271e1232292cc4119660fee4f1889b11723322004c3db07a230ac00483fb196630ac4f1889f1062450466e43fb998e3152004ccc707b60f441ee8c171806302c1dd889f1062002460343b388722f9212ec3fb0765091e02884ab0ab62ffa042cc2b010a09741e88ca71856091c656425d9e3e0eb2123c41914d902161d680851a4e) (ReplayFast.packedGroup 6 0x18042f885fd014210e40529227047e001c3d983db01720e440eb95ab046a5f1c11b8249048647d4af6836b096e584a11bc7092d3e001211ac0b9047e001cad580a50f660f6c30085fd014210e40f092270f22195432c842d0cba3b1489686950a725f0c0ac8363049e101a05cc3db0bfa028421c81e1014a489c11f8007067e1c4c05c8659085a2934035823719aa08d4a978428846f46ac92c8429025102e6389870d067e0f6c1eb86010be217f40508439014a489c11f80070e2a46c49a3942923ee14d455d90992356032c478836b14260b7c59540a5887a028611f824d067e02e422287b303e60e3c05085f10e260294202423584823c2a052c1f31b7e47dcb6382b513960f6c1bd97252ce20dac07c40a18f6602e40f9838f049a0cfc050823f000e098c04989f10de6006c0f082a707c608d4bd79379046e029412c8d372cae103469640a5814a4c8211bc25704ca262a11ac71721f2499c52940b9814208fc003890d0f66093419f84930892078426a81f5014208fc00380b91b7e0f6ca898de12702335205cc23f0f660284126833f092611240fa84d5237e02e40499227000e0f8c11a91eb2d8e08ec0f189190022007496889052a8e151c1ad97c30a4e31fa11ac5750afe417c2538370817308dcb6882352e5615fc1af80b92ef1124e11f86010b0a499411b8262880b08fc00380a112190fb601d8035008233c2126c0a1047e001c3d992551c4e3144300844884931ecc92a922712b61c6c76291f71ba20a6498240a1847e001c3d9891d0c02477c00a80a1281a4d3cb27824d0196180c12482611aa1093611f940d23be004c92c85f10bfa394c202824d0e0e361438681e1119a368a126c23f23ea496412683ed19dd093611f940d23be00b492c81ff0dea09346a5824909260fb468344938c025ec438487130cfe52946ac969f056e2b246c3424d9b22124c2c1888919ee34fc88a824d2b6e35e41518d56880b08fca0691df002647d430085f10bfa394c0ff86f50496098420291812c9a1c5489b8e631eaa3d947ad85838d06420a202c261049608fca0691df005a47d492c8e530dea10142ce85e70e26160c5e48dcb0b96399a2f3cdeb1eba38542e545838b3a092c2c189a71ef637e42e5c10911cd160e2ce8d9109262224449888f111a44543f488ed232226c42c18c7905ca0b843a6940b134637b41518de8880b092c6f781e0814308fc48e91df005a005400980110f6647d492c86010bfa394c0ff80070dea0ad441985e7269e172c22b964f0f221e348f6867d124e1c4c06586a1130611fc23184670dc610144ca89130142092c7b740a1a0f235146cd8da51b3a35ec67e81f90b7e01842cd8611024a02848d449958b3a0eac44489951386278c0fc90831b6236ac308876c93c7420c6a949c38b3a0eac44788ed11261fa412589b119320b94a058df293633d5c9ae8f7a934724446218df0932b16741d58889222a3aec97c874d1d2a0a8c4ca824b1cbe244473349959a2a345c6858e6f1a19260e11f80072f863aecb09924304963462493c3910716075c44d45e7847e247446191df002215ecb1585e712b5247611f8e53000e098c48e892728ce5b12493ce53000e16bc88c88c30022179cb158f04923b394c003962492275d0c73245479a12151a379d6bd0de608d22e5c2d7054657a21e7d16b079e172c82048eb82d25142472c75d0ec61e5a469c6011505109630296e3084a438a22dcba908b523467fb91111fd922e668c92071b650dc61b895a4916f1814142489f9e12098a44dc2a305a903ce22380f301e244923c9c47f2d5225b23bbc02103c10c5e30d8028820f33140d540858eee18140428317020e1a7218bc7770c0a111c91385850d3a5d7c32690f9270a5f943bb86050f2609e434e83dd0ca253741398661062d1e4eb838776862f1e4c18b4107888e489c87c92d9020d1dde3d786010cf619349a18585010a111c913977d0e2e4e14083421b954a2a7455588af1541041e1f185ad132902ae05584472702041c1eb83d9010a086cb45957b06ea450c1a2932b2ba90c1e77a8ff084370f5c05583d904365a2c8a1421b87ae0f6418392f304350c1e223810707ae4e0421d8085060e16041e7968b0af2161c2c0931329220d12183c44707a202ac155937f2bb6035c1eb94712702110c21d83b5060e1edcb4592a92af6157c0ea95d526861334225844703b25a2c3518661062e07840a68711093a2bcc2a888db11ae23044568a8b15da538c0a48a38862f274465b43078b663164abd40ab888e4f7c9c083d1020e10ec1eb83d9010a0a9402682a901ae51c405680af016620641b48317060e02aa18bc26d262502ae1a28301036a3f847f88d6d202e3f047c980ab200d0c1e9a183072fa655ea183c239060e0c5c26696ea8dbf07844d2410788760f441eb83d9064a5f8488486df002602b405880b328e21ddc40c916b1c962d0c34f810705111b7e1e883d9064a0f5c22380d7009a0a249794107842a5ada042c4472a5e02143d78447244e0f5c96c867a810b021422393de810b0f5c3d7867b087622dcafb86df010a56941e784430a72533c3d7889b07b2499445c83d101821e34468943d2c62041c4698693113e2ba43fe8a8691a714e4279834312a123468ed8375055522e63d78447244e02c49bf92650cf617ac32690f92baa)))) (q (q (ReplayFast.packedGroup 6 0x784209840920a641246f0914d22524674b66860b1f3a137c02b81fb209e3d7caf1824b0a9616fc44e93c3106a113c412405b81323624080905500d208fc21e805b20ae047408b8fd105120a1c0f0804d025a0f8c81e85cf082610248299049054a33140598de105b259e2096c66907a2411c037c5c729e101a602d809920aa362403484470202111421e811720ae3f44334826503c22a645228b1d162a079c28c855120a6235c456806f07a2493c82396751d2101be6c490551fa2099433483e3207a0ed4204927b20922b84662937f05b1016e04c90551b12386402d903d20ae32747e8405b9c32415404c8d89005e04041e89057208e45547e8405780ae076c0ea96e90c76077c10d806f00ae544c84f857b080d015e10482f3064618ec0968e9100de077c0ea8201061605b41908057047e09c413b8227094a24cc02d89f900fe0524713838912fe2acc1b687c31559015e0b6817500ae08241798323025a01bc31d85d324ea3b2c66c82b51a8203e45c48a5d14062bb45c2857300fd0bce03785cc84130c8c4ad81d500de4c74a89405780de18ec104927505e6015c2d58297143d015e03792750c760a5c0ea81df00de171411d816d24ea18ec765839104361e1c02b42f380de08242e2823b064258aa104c43f08fe016c1388e7b0c76077c0ea83be80b709c4302823f1cf60c8c31d812d1d2201bc0ef81d503b6171410090ed061605b4190807f126612944fc838921ea016c15382dc80b700f41048827105e46b4400805b1b1e32d46bb405b807a07dc0b085d302f6409c8d68125196a0bcc17a8151192a3e7c381856f0322016c23044a59ac63ee47718b5f1fb10c8e1ed863b00de077c0ea81db0646544c2bd909f2dd20efe10d82dc86470c8c3c385e886470c8c2f486990dc61714387806f0c76077c15582d9077e45fc11f84a50d8d1b8e0b6863b03aa015c153838880af39ec096806f0c76171402b86cd05ba45fa34cc5a70e1e01bc31d8271143e19fe14b92748bd318ecabb45cd8c0a49d431d8296887f075498e412d80de04b493a863b052e18ec037812d0b8a08ec190820100d258ac5f6412d87b610fc138823f025a18ec87384a588fe57f221fc27704e2101e31d82dc8793205490842dd847e10fa10dc39107121e1c74641cb8b4e17a435b835705b1071622181cb087207141e483d104361114a5487b10d7e1adc3729227093a1c1c2c784cd07b20f5c72581df0dc6574c4a4834301260b74bd989d0843707141e883d9080e086c2e684a5093a2a1c37145cd880e1a640e283d108fe392c26a84ab1c4e0d1411f954c898f08a4761421ba98e072c21c821a880f07140e584390282101ca3a9747262e02dc26381e30ab2131433f4407838a0f5c1ec869907a217343ba847f029a4c6c24e95fd080e2f4c78744079e1a421c6cf8407211d1dd63ba85cd038a0f641e886990dda0f5c22284b908fe135424e93df1c965454788889b0756223c4448893116a20c444c822908124e6478d489b9e1a421c814916527164d9a447cf2d2e6a2f4a2e6c5cd03891dd60e283d907a200843714707ab8a5d1c98b80b7098d1bce0208c2c8ddb00fc01e91b28d33531c0e283d1088610e43dc84d51c4e46fc24e82a907b2392c3718f530d32472c9f297b103be226a34cc7b903961b945e3802089933f7c7ed84091fcd086e9d783fc838b1bcc2648791038a13f446586ed03be11149dc86a3298e072c21c869923961c1c3ba890b111e0dd410d477592160db41ba88610eea223e71392bd000d21860f381e913ad1dd603f979901921dd45ce8b69166e22bc5c147758f36565c9658b608e0f1bcc46593b9298e472c0e2869909921b3c27e84450d46110c21c8aa312160dd45bc8b7516d62d643ce94888de7127426a46ed8996133c24e963e8dc7531c26a85cd0d33127425393b9119621841f145cd89aa12743768e4b088a489c25381f5298e11fc1eb8699263a173456346999c4e4ebc22187b903c210e41a2823f1fe22f4c77585af23963d4c10993e1224a0ae41e5467f838a0f4425841cb8a4e072a31cd4692961180e07084588bcf34946ba92691ac1172e2af82628b134ecc7984547aace13ca290c03305fd124e1cf90da889b2acc0a48a68880f049c648440582da27b21b8c04f015100e6309859f007218e49368e1f11f601ecac54363a242554a1afc043008e0aca14bc7b7052e0d7c15195ac852f0f84302837106c6234c22383db08760c94202829705320b348948407250200847bb440787b60c942f685f90c0a101c037844d03aa3232226cafb087d101e9688b18880b111c40c82ad03ae077c83f4371aade0d8c1ed83e10ca6206493e8297053231b419285c50c0a111c91381d303aa0f5c2fc843b0eea163cb7e84012a465b9ca608afb08990d8e3298699088e489c2fc85ed0b1e0a641afd56f10310d6e63f823a84af29943178a68849f037c0898e2325550936334839e849314d4a389774848f1624913843d2299090615c9608846f4b34b7e42358c322ff20ddc59f25dd02e629c8eb4814b11649e340a1829214540dd406b814a08fc003806b28ce0cfcb15924d18a20dd43a7406b814a098c050823f00d602e41238c6e80d702840528263047e024c03587b3000e46d411a82b32ace0f8a11ac0a504c608fc04980071ca60f8a05cc521014b) (q (ReplayFast.packedGroup 6 0x16362d58a1e8af31634760446d8af211b22e6d7b10b1d171e10090708b4342ec74d459783fe2a5223ac47f08e915ce3d68fe48adf02643e9456783fe2c1a2a5c9670f2d13de33384f68a1b07cc4f844278a1a109a0d1c01b034513c62d38b1e89d307cc4e544cb8cf22f0a260c5a12331127e834912c853f012c14f440793aa032451344038ed61ae4bb043278a2e54820e3c5151d26071c2a84303a5a2014c83541b187b607841ee83d1080e0c0c663805508fe0c9c69392f509422e4402d900f202640546b68e8326963ffc7048127239206c43fd432787ba100c0f08b4f064e07845a783dd0606331c23f83d1094612a402d900f202640546b69019202e3ffc2c982230d0250c43f2430388060784181920f0981101e1ee840303c2101c6938b4f093e1306144931b1619127e4d6952e880f013c1e883dd080607845c8830314ee2d3c9bc82a909aa0e2cad6957113761e1c9a6844886070784144931b0605100e1ed871d07ba349c0f08b9114b10d661ab929c864f2e4453b4303972228ea114c1e12fe9046e31784c080af01a41f0800700ae046c1ee8a850162027411f830304e60c9c1149021217e3edc7c4861917fa0f64854432783c22ddc7fa4303a0ba08a40f08fd480af001c1ee8057047e3fc44e88b7680af026454280b107ba001c02b952f04e608fc1ec85990ba654ac568820d104e20a4431910f142e207202bc3dd000e08fc103805685bb544480b4295856a49d20eccadd2749069e33f8324817f1874310871480a7012c028801700a65f2a041c445087a14e405f82ac808b1814144401783b2005c19f805100960764022805324c605640418653080e03fa041c1d90096005c02280530026020c18e856681070764028804b05660e0c02282ad052a005c02980150026020c3c6835905ba0b6c27481a709e2240216ec1df2d810b6e16d831b03c5020e0ec804b00a20acc00b8385008a217c028804b008a0564156829900a6004c04184d50a4e100c0f0408383b2020c224404583b20144025801305660ab46fb804512de0e142cb40bfa2522402022c053009601440ec82ad002e011418e86eb0dde02fc14285ff24261dda05fc1d9017e020cbd940bf80a2014c02582ad087602fa0ecc1d90096014400b804500a600542c086ef251a0c9c2e297de83b3014402282dd18a2012c02882ad05160acc0ec95ab1c4e0dd491542dd80960144156828b03b2005c0228053002a004c00882dd12de0a54ad58e2715f648aa16ec2ad0b0e0a64946917f064a255cacc41d9802e014402280530096004c1408227055a25bc3118776802f005c0ac805100a6012c15684d50a4e0506a078776817f5a0c0f040178096014c02882dd03b2056423f82ad008a005c24f828505660dd41bd828b043a020c11f8141017e5f645e984ca817f282418180bf00fe202c4fd44cb9e4e34c47948c9d1bc5127e0ec80170c0a020c13a97a103b2012c0288053002e181415982ad05ba020c068854b0c4624041eb83852eba056424f84cb03be59b22a5c04b00a23d0a16ec1d90686005a0ecc0510096498c008804500a2005c14482810b8a08f402582ad052a0a2c16e81d9043a1df20ecc04500a2005c3038288802f0144022804b0022005c2a582b3055a0dd414595ab1c4e48aa098c11f00b5005e028804b05660d140ac806b0ade0ab4145838506ea498c041832f008a014c00b801102823c142e380ff2652535445084572f7e27d40988a3703c20764b9192c90ae5171e035828b1e3e13549154573952e2a4c8218a9a8adf014402582b306ea0ab4009856f1bee542438a83448adf0044a89804b00a6004c2b3d6090eed152e87f8c508a1717b4ba04365853a0d921f6c3ed18ce34ac0178dde80e317cc03844a59b9e377c01b8e4e8923194c32786512eda539a230c79723ce251438d416d82da208a227d2310e01006686e8018811b448c646808d024110fe21a805a881f1e1c94a4407910255ea1dfc9391276249448487050efe5ee2191c4131ae50bce3a584911719086e36395311d750826442893d0a1504b6ab8858b141a274a034c11b1641016e02d8d890f5601a41ee811b293101a602d8d8907ba40f482b87ab29321024590904880b704b4034804d05520bcc82b8fd100b6286c81e412d80b601a403b8afb00ad016e02d83db20a9015e81e90572bfa486423f84090826015c104904880d3016c82a83db081e3f4202dc5d300b648547e8405b8ba6016c82b80771fa20994096874522b601a40968fd120ae086c7af85d300ee40f41f185670812104c989904920a602cc9bf95c709be229a096cfd10ba6016c82b8077051204b410983d1207a159c20494992abe4122179d04904ef02cc4dd412da0ae174c03b904707c656240968e1884a702ac1f1421b8b7a0174129821d0ba601dc7e89057242a164c649911711ee23e4af187df10624bbc78082a51c32456c5c04209a0a611ec842959a80d304b4034416d8da21c94352879b07de32c2096d05507a2411c1528f9d0c26164c15490351fa219a4a7888f32322553c31990590ea24de48294069a0aa362478093991052443c1e8904729e23f4202bc05b01323624080843d07b6415c81e803500ae3864a4c8a1111261fa49d0940b230a3e7202bc05b07b640f482b859d013236241eb904700be225c21e81011fa2) (ReplayFast.packedGroup 6 0x585c30485c3294603cc85d8d1126da13c4b978acf1d6612c2033c0f30e26169cab5827b23564d5c0338345002a59cc30494a32b321e54688936d2c2e170cb978c46837b14d4bee40f38e2603cc13d82d1091503ce38985a707060dec1c2857d06661b1436393af2dde1a4434781bd088e0264079844509d2182409083db087a3314a6d8275054e03542e68f792dfd06f60de871305a30dec44041bd87b61c4c2d3837b0666182413a83852dde1b1434993af0afa0dd41b6832f0d46174c18b81dd0c3610cca6085cd08920b4426a80c109fa01fc1f9870310c224ac40b950703790c5e38985a706f60ccc3048275047e0e14b7786c708fe5dbc12082d5054e1ddc18b89a485b7014c56942cd8dda393a11dc6f929dd069e24e847a8337111c9c081a6823b0dec08e82752aa10476aa885ab05661dbc1558577280a4e8c16682b52bb625943b585a90b8a080431d819b04760cdc08e93df05b6156c00284492f8e10c4b97853085b71dac2b982da823b16ac15985a9023a205409b971b12da03e219bc29f2a5d066e95d938082d304042038a271482137451e4119866e2e1c553819b1406056452e922f15da001c5c4806b010205a46b281af0231066e5018375154e2d745c487a506da06440cd4337866e1ba45b643379c4e0d0c0ac89cd1712176451089ef00d60cda2ecc34302b229740b48aec866f4f34744416980d6020423c40a583220df419b80810f3607a436a816924e244cc8b48a7f014a20142ec85df0d4a03740708877090a4f0430a8a668a33146465f46ef8dae0cd4380468d82b25844748419b83362db233fc22b25ad19e62de875a8cef392412f8e868c6f44ac3fe8eba8c632c047b0460b996a2aa210dc74304350cc64fd833113ad17e60ac965f1d2117de10e89548aff2e545514553894a4534a6c450b8f661bba273c5af1145134e02d817d21ea2f4c6cf44a5894a26f2265c58119b245b46618428894b40dc46840b98ffa129428f80b8894b110c57a445f86f6332a217c6e10d410e9e8c587ad222500e68df85ed00ce576c1598039000a1814223867911020f6c1f080ff27d614749c0917f21324a041b2c36b15d9019e00286052356394c92c8601055e220421d80ff225214e4480892c807319e401c8653088e489c21d83db0582019c15982ab053244a42859523088e54bc9f5896d019705345b64067887600e41ed8447058219e432992270c0a46ac92c82af053244a4285952312da019a01cc0050ca6234c3db96ee800b111c91387a90bda5a0406582ab0072194c14c8004807300e422380cb056618147c140fb8aa61c0a01cd6810bda1ea401c8447244e115c32980048073111c91392dd0f5219dc3cb86cf019617b4b40800514e210ec159890b0ba603ec1b8803903c213f435185f7065e1814265852b121a01fc41b87a30dfe24ac46f921b03ca4aa2065c447244e03ec96e96810bf217b43d487430c0a198406582111bf6394c92c8011002a00b401c82af0e6a19dc21d84cb000a1e5c0f0912908fe14ac305873106ca264c6d192491bde092c4a8403980720c26223922701f500e601c860524b21ea43ae8baf088e489c33b84cb08760f84221938105561e5c002852b10260a64538929912a100e6273842f056610bc3a186610b4e1c4c3b385e929b200e4252857f06120e9c30586311dca45ec70143a78f521d7c5d78447244e19dc00243099fee383c7e38e891de2407409285a5061100e680b842f280e1c4ca5087670b4e17a43a1866107da3e5ca6c863711f6240c45a91cf074e3fcc7728e031f7a3fbc6b383990d1a04ac607845f00723fb4269940f1f1d10be1bd842e8aff11fc9b79010885f2bfc6e680cb0f521d0c22392270b4e0abc33b94ff0afe170c2c792130c1600a46508aa3085e39f22bfc447244e23fc27894d92fe9139e38988808473001c11c821121b209e4ba7805b2032435c334935088834d4402d4239800e09e4137912f239a4e54a17844103aa19fc3c2823907151106003827904de4734a179395225e0e2411cc2a306ea08e41ee953d096a2cac4ec901882b711fc0ad90668503167c691425181a61c9422095ef0132034c39284410a6a139c23f82a70b0e15dc2f982a901aa1d44b0e81f3275e09441408c652c760ecc25a42518afe026422381012b325d1439e82508ea3161c2bb8099070a5a7c3a886c508691d461a2831f2d991cf69428281023d110629384408e4b111429c444188820ffa383d2d525f5144e19a85128e0b0dec5ea465b8cb63afa377d3050e3d1ba60fa89cd0dd24c7400384450ffa01acb2f8d6d202e020412b46e9ac2246fc1ba89cd0dd229745538b5d171a079c08d80c9088a597a374c9cd0d8e58444e686e900fd1bae0f480c902351ba6a46844c8dcb20fc06845ef8c0a57742f746e3969a4d540a641898dc6062457946e38a322a32163c91f254a0b1a34cc79f0ef646520c0c181039a09aa284c5090ef223aa33fd535000d199e11f889e84b33a3c13282591a6d1926a8f84488aa748c42a94633a27a016a310d1c923f24f2a201d0bb0805006610180188c3b1cf4b2d46198f422fc22f9ce510c91165601a8e2c8447165411141a383f21db2012c02503450f2e37483ca894b32bc25243658e7a0d9229fc4a10a7d0f0e01983c28bd30dec61d40418082203217cc02305f1))) (q (ReplayFast.packedGroup 6 0x38e48548117233a02cc30f824700be5884b2e81db00ea309c56e92210f9101be080809907b60f4400080cd1a4e0fcc0f08419087a11142238669033a01bc67f8da71a32045c059861f048e5884b2e81db00ea309c56e8e3f1a6101be04c8d2702020f6c1e88001019a111c0f083f3088a19a40ce8593083210f48948265031201bc7d48e2b0f9a02cc1238f732c4209b40cf8e9f1e2d01be1328669020201ba066c0cd2e290f4e0f0839f081a3aa46d6967521410c36080809907b60f4469384a707e616b422286f9045f1b142bc8aba81774ebc19983fd017613ba0a5cee904be35aa05ec0d301da1ffa000c1b11a4e16b41e883db088a026408080bd03fe331c02a847f094e12841e9823f050e016c1f994c3045a2c6c0a58b911d06403c0008031024e1f7489d814e8297527c0be8031229e1f7489d814b218e049c0a7414b883219a471c90c50552049c83681b3029508b62238441033a08b4117830c87e736dc75a90cf21a2429cb3a901287a7394c05ec1b10b5a0f4421e83db0132111c08097e30c7e2bd405e90e9055a44a47b6824d2e2902f60d897e307b618fc0c483d1094e026405e43a1aeb25c5420c881b1c7233fc9e98e2a827704ec28e425984b24c8205bd5c51bc20ffc1a780b703c6006c011854a87370e7c9c84373a0a23b921acc39f21a9023604680f886731e94a3c4337813210d218bc8270c2655fa186d3472cb90bf64d9879685a3027c9508c42840b014c102427796ca2abc5d38675173d09ae1718b3684af5394ad1937284531814129422181be0b8c13541fd96ca21145cc4137813e06ea046c2030056023409b896c8377105caf94129825208a20d5c1ab08fe05640fe912f0376470c1c583892aa21e140ea832904423bfc29c848284430f4c1ea914283fb4edc0dd41ab80b606ac8e195ab08fe01fcb5996b10a7259120ddc47f02b20dac8e1847f2aa214e20d5c0bf0e39069e186805a817f162c013c7b3236a17f41a18027017d042e4b684b5023102fe1b982aa804f069c08580270c0206ac1a190bb017e52948df84ca835712dc1b58118804f009c8d5858a804f009ca9782b2834f48bc72987b3236a065e1b882b282a7095c52c412b82b218da08ac5e92aa230ea043c93505ad01861ed83e107ae019c0308087022a1c3c38485f102562bec39082ad00424304230412b80ce016c30386010e1e04ac16894c3124e28e4bd98b908257181c2d3810b22320044384870f0af658ac88c801500221a541ac973c8217019c2c5408780c20f6c1f083d700ce016c04386070011021e77c8afb0e423c7c5a6406187b60f841eb806700b6169c08a87090be2181c095820715f6065c0308d9f1b762f4ca0c8413081211fc6db8dad02ba069c45c4061832e081c57d805b159e06aca0c8959031220bc3ef91cf010e042c1d080611d4e42840a981a7214901864ac882f0fbe16945e9805b00be546c61881011d52489c0d380608357424483d947f1d39065e1038afb1ffe405c6b693a500be167c56f847f02ba2e42095c1150c0e04ac92c8eea825704543039259022a0f6c7868f2903c2104c2048f251e36331405995c9226d0456033800900b5042e8538c311d69021e8558c311d71018623f8adf27621a6c754916f198a02cc0d54009801208741ed83e107ae019c2d3806115f6021c91695ab0d8a30ec363869308fe4e9408a8d3118a63c5c7948f0d1dee3c8c01a805f0b3a4f0c0fe812b0756042c08287491112224c04e88b50fc24d9c9f68c31097612f40cb954d082a005c25582fd1e4a4d4426b86650cd60fea08acbd32122367c83d9029210e167c02f951900fe1a9c9d88adf0216202a043c0672b562202030c0670b1a0a5c710400987b60f841eb8067064a0b44030830b022a5f2404382211ffe3d2c7f880091d05045603395ab1a21021e03383d707c20f6c03081bb06160b441108115010e00246a582771861021e01f8da72a2e05f404382778fba21cc19c4009807e25d441d87df239e30c46dd859d1432579c1d58cff081211fc00488b908f636b208ac06700c208841eb83e107b606ec18582d11cd2346475c8ea712ea00d441d8115239e04241d08dd31d520134154827683770c2c16890911b3e41ec7b789751076218c3ef8827186206ec74e8f0d044350bc8e6406187c20b4403383db064a0f5c44b85a7023e4d44be495ab0d8a30ec363867d08fe0c3409696f70546018483d8f6f2fb21f147d2406180c23dcc6a58f810eca37ca030c0612156369c2ce9517044101862df80611b76356c67f859d23f5018603082210b3a38ec4f98fb0844300d41d593c311120b8c4318220861b0b447ff90171e9635b47e08ff100c216fc2ce8035061a1f42168d6d7199d08861109393061a40aa11dca6302922ab20eec6b506ae46c2079ce491d123a141cd8e7c80cf019c07991be80cf0f6c1eb82d104ea181411f80f300ce576c15982ab0e2608ec19e844927be4b5ca8a905b081e10dc36f81dd03ae053432f897f275e0a8211dc2d104ea08fc079806705561c4c19786a30ba6040411d843d20b601fc36f87030e2224ac49488df121227047838b7d0f42190c336862f0df22e8a168c0f30e2600e407980672bb60acc85d87130b4e59cc30485c305a2013c1a28de704760dc2168c713068a019c07982b304f7169c38996732b32) (q (ReplayFast.packedGroup 6 0x45d404c800107c6024c131844715ea0ed421e832f088a018402980c104c62bcc51c80a11519018600b86a3265a111c00481f322ea026400083e30126098c57a87b3071e0db422286bd15f22ba457983df1519014e2238af5088a2db407c8a3f16222c5c0c4864501d20ce200bd4c3265a00240f99175013200041f1809304c604bc21e87b30e2e57ec37095f70a7a004400e815b0d962bb2004c0092986005c567932d24b2019c000844500a6078403586f900c20624214959280c3002405f8017265a014c153806b03c217f422284470be611c2029c0092986005c567932d24b2019c000977a802f0024a61843d0e1a019c99687b303e645d40008099088e040409088330a1a03b434b806f002e405c6e28e091fe246ac4df8f4f0375005e00494c30f661c340f9809902421a5c00087768013002403081f30132014c669800910662ecc223843d2b32170409095e522e2005caca83d700022f34b0f8067010637ec8d585ab002a5c3cb64838500420784bcf8aa2810707cc04c812101da20cc4b74053802e0024000844700a6020c13d89891a21020e223800907ae005c0298bcd022e565466c81f300025c6c8bc86cb2d9a05c440a4053a4b20d1408f8ec8802f111c004843d07ae3364acc936d002e045c8a68053179a01861a2813080a705640f98001088e1e4c07c8b8916da274417086f90255005e223800926da56640f98001013204046698121106657945d9802103c22db47a58ff11ada522cb8c91f51dd5002604c80170bfe002200bc0670869002600084451312020c00b80090a6a01842574009802e020c92a8783013252fc4c4843d0002002425780bb09e5002692a801701061e0cab881f3013200248b88cd3126e13ec00b80010106262421e8401275e12d404c88332ae25ef40f9812101de0f5c92a878508fe1e0c2fa844700a61f3c10283132eee1104045805b011218bcb58807e811707840d3408980b60b74a68400980020aa45678ec9001212d200bc08324aa1e1c3c18099297e2624ab8823f011211a42339075002e138c26f86252c820a9c92a8785013252fc0f99171024220cc194808d258d005e0f980010132536c56781211952014400b94d91349022604c94bf131207cc00084450112536c567813302424b1c00b81bc8113262422285348107020c2c38989087a0004222808b00461004044852f029a15fa045c0830b0e262436392550f0a0264a5f83d70bea10f40f9808b027e1a2445e808f080a08da047c587000211140478321019624dc20085392cb1032e29a83fd175a032a09fc9890d8e55c492a813f011e0dd4180413f93121b1c04c957103e600042228477027e03bc9d681212dee087429c836b2d5d04fe04c94bf03e605dc49b802b01aa334c419808d84263192045c1f30132133c0ef81731265020e04589890d8e49543c38785013252fc1eb85f5047e000404692c1179a1a2445e82710106005401183b32eee3bfca9e96ed09a65532041d2550f061e144c4800123fa04fc00980d50f9e020c5c7413f83e602649638932811b0264a5f907513121b1c92a878507ae17d40008445027e087404681c10022006c98a819e838308f414c93f4833f056cb57408d83e60054011801d047a0ad4078808d27e904fe4c492550f0e55c422297c92ba2534415185390a3a04fa0ced4cb14b1049e04c8e9f163503360008f1101323c9c6dc8e9f0381022e04c8061087d01be101806f184901d63178aa280df5bcc4d9400da93e3a0a000c3db0132003456e809907b60f44000800d00de01d4223808b1e4e279419b8af50cd23baa045c00107b6003404c83d100ea290c080808b1b7242a402f825b2029022e00083db013201bc223808b1b7a1bec02d833716362bd2045c09907b60f44000800d00de01d4223810127a642b437d805b066e2bd43348ffe80eb0404b8a406f801a0f441ed809902025c5400083db07a20034037805b066e0264223810114862b7457a8b1b00ea40547ff85211dd501d68e88669042e096a037c32f121d0036000806f00b616c402a8cc707a210f41ed8099020206c403a80cd0c66003425484a301160e7c86784191c724674059946f2fd5022e319809900b6022c38e81ff088a111c33486fb15ea434c1168286801b022c00686690b261bec6de8ebb0db642b2006ccc708fe36e475b839f0062453c0be91290fae1f747d791152276053c0068125024e0a4c8169183218903361ed800100de243a045c261211501d602d847f202e406480a8d6d1ffe2d3c2cd826704460bfc47a803111da3a0c25484a32026403c34087e480df0cdc729400187a20f6c04c81011a4e000406680750dea022c7298cc7047e01bc80a8d6d1d063ffc2c9819c811701d437a810101320f6c1e88001019a349c56e9221011601bc80a8d6d1d063ffc0cec03105fd01be080809907b60f4469384a707e612841d88001019a01bc1e9408b800201d4080809907b60f440668d270b5a10f422281c321d2004c66991712f5e022cb8883d30a7e38a4bac40758b5a0f441ed84450132040403a90e9198e5c440f083a1291e4aec29c4075820202641ed83d1000203342d6843d0762129c250830d00de40546b68fff0b26017c03a81ff0df202ea03acd6d15ba5464775406f820202641ed83d11a4e0fcc00080cd087a078420c806f1b72) (ReplayFast.packedGroup 6 0x6960008a04833f0004504419d8002275a015c12f005505ce00089ea82e304bc2c7416d800227da0b2c0011441058e0008a0082b70004505414b800227fa09fc00113c104de00089de826b0004503413380021122098c28506665b72097c001244d049e34189471969048e0ce8b6c82432bd45748af913d62a343758ae6823f4c3c27c41179c021d9c7084101946a17ba07cd1fd0002564422440f18d3e482a05cc393242e2862002c661000a056405c4019ab56001600280d5088e489c033968b06f64aa44e681d328e25b8c93182af15ae1944327864d080616bc00c858f25ee1a4ca1f8e2881df111c91385ea81a702040694005800a117a06ac0d5000b0decad591bf0009035622f80ef2dc63314327880711fe111c9c093df28e2110c3d4926501aa489c3b392e90a6203c410a82130f7e1a4c2e440f1888e242caed82ab116e01141508c3f258903be07780d526f2117a077c00704a503b6a3885ca81d316cc2d040d586f60c22069d29111ba1fcc38340cd82ce1b641f7868b0621032e313816c817b126c9bb40bb8422181439b40b59736159a04dc0130036026a04cc0c916a9020e3209156807737fc7e5803b0105023e71996290bc623dc47c91cf10620eac1078ee4811b3bb46b7901b1ce64002044c605050d020e7e68fd52cde3f2a037c5a3050101b60b181650f950166ad5837b23720abc0eb82ab05b20134613878e80a74c7c6cf40318ed23c3200fc1e114b235940be8fc8803b0ff41ff85772b41005e11d8b86802335bc1918d66801336949d98da080030044ab892550f0a00c400b800903e6000404c8447003a045c56780d501a60aa41448f1115ea28e487a813129565ddc09a8126803b0044ab8837524aa1e1400b800903e6000404c917119a620cc3ec83e301120a1c195813080231be400b800903e6000404c8011086a33b419e8333003e472c10980590ade03bc09082a9002e4ebc21e8333001200042b7801b080200748e5844500a64b442bc95ca80a707cc1c787990132005c1998009000215bc077812101824ebc21e8053003610041f1806d0d460cbc22284fd0a6a069403790392a16153c03f8a51089d01be0298009000242441cf806f0cd22742037c445088e09da02cd3e50796034c8b8401f8132000400483e300220cf437c8ced086a10f40f98445050a450c100910924a203c41e4846505b65eec0b795812ead004622280010012014c37c843d0062111c57a8017068a062403786c7275e020c23f83330132040458d856f0022016400f801d26ae03340ec95a71f09020e378817510de56ec2a9406f8062111437c806f06ea005c09580010012014c097844715ea10f40f980990106081c154812101da51242b580290cd20d72041c08301321be401880bd00de0e1400b812b025e0d1421e81f3000244a420083ff055a5a7c1288117063e12cc27681e28107026437c8031017a111400b812b00020024097805303e60f8cb928021096a045c06a897b223d01be01886f9002e014c0978345087a07cc0008445013242ec037812101aa034c87d96cd011a0aac8948082811b42ec2228031002e07cc04c843d00de048406a80d3068a43ecb6686f9000204bc02988a30aee4534041d671029901be0298001022e5a0c15740538062005c0f9809900a6334c037838923720e3c3c182b3011a0d9ca728082811b01bc02982af03e646e41c48099106645c40188017016a4ebc041c43515d101be0f0810101320004004803100a6020c1ba94f900de26240f9917119a61f644198121002e2a8c5748b9505120a1c23f82a304264b1c0918089011a359c67a81371aa90236046808f1fd62e2c801408f805e0e5402f96511d423e3a046ce032d0a3812044d45b270d020e7fb8d7320422e2c707406f870a07cc04c8053024203b48b88cd30fb220cc0188017088e1be45748435275e5ec48e5896e80a700c4000805303c20aa44d2405383e60e2408b80310132014c09a8ae9086a0cf4a8a405383c207cc8dc83890062005c0048001013204045518b9508fe014c15290b315d254a41368c8480a7078400097868063005c0048001088a0264223823f04c6014c23f843d00de0d1418a831b01065b3414f818b0df2035401881e115460224047808d054a01fcb938b74811f03041b68b7312a62de2046c1e1055642cc9ab95291f4208647f48e9501ca3eea044c25905520a9485985548063030411f808905520a9488c9357216615dc8a6808d212200c4047931920ed023e0478d1f1abe371c6d7884b1afd023e132803521c2131c43e9032806313247d083bb204a3f1c018887c811b0e7c04584c90fce0862045c66904ed02265828259082610243188de101120e7c70b82651e5902260a5839e80df0024131823f03e6026492a95710c7e1e14154917119a620cc28683292e8a15d42c08375288a4462029c00904c608fc000809900a655c431f82a900dd014e222808300a61be428e40838012098c11f8001013201be419962480c314c4b97853880a70024131823f002e0d1418d829f062a10f40f98001088a026422386f90a7218c415488a3054a0e3c85997690aee1e1ca94914d0aa6499c543948105c2584200bc09900024cb400481f322ea0f8c049826315d2530c3d980170e1607cc04c805302421a5c000802080a7530c996800903e6))))) (q (q (q (ReplayFast.packedGroup 6 0x834415885b07060cf4a7097a302c2059411a825d1bb6091412fc4d50265097612f83ff04b9097e09f82e31539097612e81bd023606ea12ec2e3164a046c59b42359c36010411f80c105da4f141c080df155e08d41ff825c846b13f411a425d88b606445b2424586a209143c8878d0d4211b42318536848b0ae465282750b6508d625b836b171103e6019834301f2059630281b481f3035c01980ad07060e1415481e1017a02cc78584fd0686027411f8acf054e03e403382750bfe4bfc16a825b08720f5c068816509c24ccc18982350c5e09aa07cc0b30552078405e8f0b0706538401980ad159e1dcc1a1809d054e03044c580f900624bfc122822d2c224f6452e8b8d03da245c14a4245887253ec78584fd047e4ccc25a923f098a32941f18ae302ca19a411acb3316fe2d944578b9881f31b1c0e280e5826610141e2934c817b00cc56782a9054e081c218804f07060e141bd8375067a0d0ca70969301f2174c05e80d101ca0f7414241659dbe3c8478c82351da903969c3823d0e4615d412e91c6817b174c218809d0432078411f82b5057209cc07280bc81f308640f083db06b103960728f290b32320441391151f62244485c40e581f23b6407282911db5039633480e481f319a401e883c817b086426380bd0cd239d4309829101cb212442c82e8817b347c72d8ead1cee4e5c9cc4033854e0804103803301ca089403380f9086216a405e80ad048a0b5413280d50bda009491c40f986f6089403380330c9608041ba8225159e039412f803305a6336403381e109fa03041a28bcd20ce000407c81651712564413b416585ca18bc3ce819d027e49e40de40f984022b3c072822500ce0dd4153825f05a633641a28bcd0002419c1508ddb026603e4ac896ed17122fcc0b2963917d50b4e0358000852b3cdc7898edf1e4246246c840f984be08940338acf0402336495c80f884bf0f5c112c225000e0aa456e4225844a02ac1bd825e849310ec221824907c508961bd822500660964221825e84b310c405780ad0432092429a84eb086d089600383e28243376c09940e5800e096414a83e301ca048412c8acf05520a540198007054e08041038225132622442e79313012647ac1b088a704a6127496184e3080645bc2ad82d2844b23a41b08ff10d460c6c6878e61044a3a1a18dcbd308fe3b346b688871e95092621880af04320924099429586f610c4057821904b200cc14a844304910a56072825f86ea000212cc3db01ca2b3c154812f80ce0d82090c2a91dd503961548eeb0066001c56782a9054e080410380e5024210c412f812f1a1e130412c867684bf34e4ba88259817a0912097c0ad2826209c8d6812f017a4a64122c5a9009e49d4a0e951315964a2489f878d085e3b2a097c2630cce0c2c18a860a82430aa456780072ef603960338adc8067001c56782a9054e081c0728121025e086421880ad1dd600cc03382630cce0c6c1c183c8806700cc0c4825f048a0a5412c8e88852b0f6c1cf4189a8e635ca019cd35154600cc6b78d731a1e00f40c440339a6a00cc12282951d12062474242959a6a09640c48f950c6242648048295203d09668128f9904b2402c7a88295852a23520c4d165104e44740c4874b0a1e3e6c9bd900c831345944159191270656347c8412f9dd60c1c0978b052e3e019ca0e84b700222db2097d013060e1f1c80b412181ca404c0c48ae881cb001c56782a9054e07840728121025e086421880ad06ca0f6c24995bb15ea206485a8fad1b6e3ad479290d30fb639cc7be9313214d0d961ed8630825f04840728007159e0aa4b9f84b706c90486072800705520a9c03386310242049eadd825315e90486567800700ce18c40f08207043210c424980ad0242049c4a08d1b15ea38fc0558da8824f16641e18829221e43443348c9329e22bd443385b5103202ac8bf8f7482433cbc76e8d330b2619a48328af51da2021406a8819066645fa072c4d506f6276a008c36d002203948128ff71d124fe477840e5a8fa04840728e491d0a1f1c73e41219ff2104c80f40e582423fcc0728fc282430624209894b160a3ef4a89830b024d00060008120820304bc08041dd825e07720cbc001032d02a600080a88217000408544318002560a214c0012345108e097850a866300041984407800217e208cc0010231101600086e482af00040ab43a7825e0e9a201c0010c9101c6097807086e300041b843ff800221821fdc0010a8d041e097810687e704bc2a4425d825e09721f4c12f0ba10f7e000890a87a704bc50a43cb825e11ba1e4c00112310ece0008744876304bc83a43a1825e0fa2160c00105810e4e000856286bb04bc2784339825e3aaa19bc0011a5d0ca60009456864700043f54321825e127a18fc12f2d450c4e0009798862300044e9430d80025ce2184c0012f2503de00080f685ff000495f42e1800227e216dc0012e750a8600089f4853f04bc9f04281825e417a13dc12f25d109c6000961284cb0004bd94261825e5b2212dc12f2669094609784da848f04bc96c422d8002597a111c12f270908660009566842f04bc9a3420f825e108a103c001270108160978658840700049ad420180024f7a0ffc12f25a507ce097918a81af000406b41e38002253a0edc001129907060008a02837b00044fe41bb8002283a0d3c00113f5) (ReplayFast.packedGroup 6 0xa34434406b84ca000403f837506f62a74592898102da2cdc52380a5165a001c1ba932b068a2d0c13180bb0485009e395838110ee0fbc15d8a66800302f413280f901e6230c013837b00d602f400040f981e6001c07c83e3067e024c96b80bd02660f8c04982b9237e58240f082250041046e729810780160dc207cc06b11860f44729810701f2376c3b8828b0432498c9154107817a01ac46189cd000103e605e813281e756ac461806b1c4e496c71380bd0241032e5738af9151a19d457940bd8c021ebc33d90f90b0a1ebc33d864d044601ac0029762814f088c9a240a3833e42f40d3408fa8c62992046c38101be1052031c44309aa149c21c816302b6052c1b682090269015e3b391be8083104c5b6403d80160f7a019c6f300820b32018c00b006200cc02682a5040e0682019c0d500620de4019800b17aa29c410090e528065452019c2010062002c1bb90e511ca0c64a8a403180620804a1e820700ce035400587ad237e00cc19e803d2bea0134152826d042a035c059805717aa4de403183b707c5018e32a813280af015c3c58625053d015e06a88e507d20e841e68132807b0f7caed82ab1ece0a12019c4e72bf6576c155840f05f900c6018820100ce002c4e687ad237207540eb8033212a0f7c1b882ab2c0e0a14167822b04f600f2029d1050e022e7a01ec00b237207540e9820100ce0f8c01e84cd256e21e4714403d836e4b0a019c0672bf60d14a36872f0d76133c46281dc80630804a1e86f118ae05d411987ad00b20a64167827b2e5e55b4266400b806200cc11f8acf0552002c09783db001700c4019823f159e0aa4005866101aa0214a388443015600f410c843107ba096405784f91576023201ec661077a00f4363847f2c52023c2dd977e807b110c33080ff0a3a14e4a3e80f320360914776400b8016081c10082a705522b3c0198031043210c404e805307ba0a1408d8e8305523bac218809d047e0f446b6803d1f8252b47ff4053847e0ad4029805700c639246878e711d0e0c5c9cc40639dd623a401e820d104e445460d8f9280af3e647448ef1201623a401e93d4801700c4019820100ae014c80b82b5054e376c15480311dd6030415382a9159e00cc11f80310196081c5bb8bd30812104c23f81332916018c0058f951f22523c05997ae80171a8c71983bd041a209c88a8bd308fe2ddc209832f0c260a44147800b013a029c051837d017a3a1432b83bb2f5657dca4740bd9ada02f4a8c40cb9c660ef46398ee51f1e359c73e8ff5041a184c41391150522002c05380a3248a02f656f817b02f2120202bc2a9006238cc56783bd006608fc1538201040e0cbc07c810702360a140348057017a04c476c8ee9189a3b5c7248eef1dca3b1c31a8397159207ecaf385bd0cf20afc0658888823750848304107847e08041978ff71de22f4c02b8a4f187e0a1207cc031202e041c08d80f90d460aa40188e33159e0ef4019823f06da0cbc3178aaf1666056c2918699173e04c4142821d038a08344138829235a443c0ef8e7d1fea3ef42f18561024a15a42dc85b70f36121c17b41df8812525421c8b7e838b3b9420494951dd2344c5bf413180d2015c1b940f98236041c1bd8031006608fc15480f915461a8c154803100660a9c103836d01822c9c5ba814b0f3a265c5b8873f06862d64098838303221f04a70815302c2149208dc107006200cc11f8acf05520a9c10380c1065e11f408d828500d2015c76b8e491dde3b947638ee11dd23b6477981fb0b7a160c20489c4823708fc23e83bd06da087419e823d0b6a046c317948b011d046e5518fe3164e2dd40a5874b01be191416487f510a9041e1548031159e0ef401982a7017a57c207cc5431fed02f6197806900ae3bc476b8ee51dd2184c929403186f600c2029c273012d00c601882a901f2010c0198053050a0dd419e834302ca0e0c05e8acf054e0f8c8a185cf056a376c8cf8133020e078403f811b21263e9478695791d3900c61538033017a03e4021833d0686014c154828506ea05941c1802d047e2b3c1f191430b9e0ad46ed919f026600c4083c1c50d8d00c678881e100fe046c1ac81072d3a55f4018410797a64744a424053806617d42ff82a705522b3c05e80f90026010c1c28375005a014c12e827500ce174c1a18165067a08fc19783d7020e096c26781df05aa03441f98797042e11d4135425d84ea0cf41a181650bfe17d403385d3065e09dc083c07f03c2090408382e10d9e046c4ed945902ad046e060843909aa467426f852712da046a029c053065e0cf41a181650ba6019c12f82750bfe17d421c825d04ef3c3456a8e9c8237046c1864053867a0d0c0b280530ba60cbc12fc1331bb6055c03f89db14a20ca2029c27500ce0cf41a181e1047e17fc2fa843907ae0974029825f04d72f4c7678f171e36441c76d425f9c365a740188e4d1f66102402e82b7275616fc850411b94ba2e245ae8b8d154e07b408d425d919a5a6c8a640539e5a014c4d742459c7e41f49fc90b0846b3c2c5438c811c7e20ac83e90a30d5e42ba07cc37501ae00cc07c8383067a5a4ca7040f980660d0c06b80b3015e02b415482a7040e0cbc07c8057046a019c36381311032376c1a883830f1a047c12f81c50a6908d61978057017a2b3c0208033068602b40f0823f05520a9c1b680c11c36)) (q (ReplayFast.packedGroup 6 0x28cc540813712d64a9c54440098c0a50ac080818700d208fc3309703007637340ca856111ee23e48e7887507560cec8c38008832b225437d8d750c4240120c6c43b225204040c384430cc2331c29c818b8a3a15c2053c0a729c904060c386052686059434e85850ca2193400c8343263a5b84a3080890202091c0ea8401268a510a080c16512ee04042c2869d0c9a088c0c584430a7224020c5c605036a0e740c5418787ba01a411f866107b204f47ff85bb1fe25ea4b44413d966a059201dc605047e198499c803a82773d2c7f88dcd2bbd01a6302823f0cc201a421d880702760d043d788d3010a02f40c5818d030e09e409e901517ee0e6cbd59129125e45440e2819521363edc7c48ec3219a0adc0dc41c59c4a37546fe8e35037312245954195882e3dc46d082eb1f4d061e034813b031a0d040c580850876181415688b722520e6c0f08186831b0d040c5858511a61814b6f418b8b0a02f4469869d0c0a0f7466390f9116e16b45f3413b8c0a06d409d4187847e09e49b1416fad324eba034c605027a061c0c58419219e01a4b83843b0c0a04f40c3839f2252062c06082af2b7206d4b854069ae0e04f40c3818b082e18141cf8069008a084c4038443087602247fa8b9707c64944b558101080a57bc558816f0d99062e302813d030e0e7c0348045042638e4059c0b301ad061e3029021030e390c04281b4830f1814810810100d2370c22181090c0a408419190db0a7202f40da40698c0a4d0c09e83dd299e06d48108ff5073e105c0348e0c827b078409dc605202903c61ec83d1262610acb1e8e4b027a1bc411380f108861574187920d2c0103c6215912901e258f472583d724a20f3c09e86f10266198412981c502764834b0095dd0e0a0a24a6c857129ca3e8c7458b6c827710ac0998661225258f472587a902761e042b840f1885658f472583d724a20f3c34f813d0de25714ae780f12b82137c90683fd0ab215dc0998b93152101c6038871c8223191406f838103e250940978b3f2076044446b88e300f201f442991bd123e184c04f806d032a0604a5e406d89861164635806d1075060606f8191031a0b1a0b1ce5d284a1dfc84b41618552084c87780d6811b146c8ec88d9120e463446b887711c61e7c1be875918c60644ade872b10fe030c3ab8683133a023422c80dd05a104e6040814a813301c4b3b80bf220501c603880672b5501c604c816300e2072409c86bd068605820b1d1e715ad05860008add0ffa3a0a09cc6bb02722bdc88c413980a2015404c81c7060e084c000407180e25d941f092ce80e31af49b0807102725a6435e81592bea1c2c3998099038e1af43d3820f0a0e58144da86e3144a317442140718d7a01c400341398132071c35a86bd2c1a2bdc00093611f2e481418340f980023a0a04cc6b50d76077c2a08357040a18f427e81c70dea03e4514819d05c229945238a5b03d2037c04c8a630f4a50dc11086172562297c53e8593102102660ce852914b2298404c8e2318ed03e635a86bb03be15041ab82050ece13f407c813f155e2a7455281ed05c60584556852915462aac45783e71542093c66f83930516061c09c4161827e13f41108af7072503e635e81590d6a1aec0ef8541040a071c0a480f90266058c294814b262e07bc09a40f983ce071c0a486b50d76077c2a08357040a13f407c85290412037c0c082e302c22dec5b58193019249cc0dc41618d761ad40ef820506ae071c0a48529041215040c080df07021e443ae876709fa1a8c0c58b7102c2268457b820c82c3064c0f381490fe21fb446388c1115a232422c84970a7614240b0844b076a13445b7418b85c6109c04c87ed0fde214c8c691bd03720a2c0c5819106d22d820c0cb7f16ea109c5cc40f983ce1ad435d81df0a820d5c27e80f9173e2ccc2a880df11ba1fcc57b816b80022d9c57a40f983be2bdc35d86b5040a071c1ab863d0ece13f435186f5000205ac0f381490aa21e94a1d818111ae03e424c807d0102214c0648adb0cf2247a0b5c001166205ac579895f13422d443f6833f10a647fc48f81d5043a2722106caf115d6109c5744209965e2ca42138b2683bf1d9c3ae96990f4e0e2a0eec34b07dd072635e8158838f1af400c8118838b234cb33409983d202620dbc47f0435061e1a08354823b169c08e40d181a2009a0bdc1eb038d05be0b783ca82f30e8cb8e417585ca19ba098c2ad2a6619ea088c8e1022104be134932e81f344d40e48cbe81e72e9c4d489ab155e4a9c5b240bd8f5e1804123867a814b098c7f890152f0a3d2a013c265014a04bc05e80f9000e00640798027000204c4a728253056504c600c80ff0255029607c8265017a55ec3268027255207540e987b700020d149a19471065a02942af412f84ca02f407c957b0c9a009c95481d30f6e00041a2947104c603b418a80a481f3099405e8027000200e2079c0271ca6065a05ec0272b5a0992052c01b040e53d2035c5e12262092ca194027804e2b6c05e80a5004e01ac1bd8af8817b009c54640a5804e0dd4573406b80d6009c1718af5000201fc4bc897d1472191c2218af280d705cc013c36d00020dec1ba826500fe198403582df037a06ec09f81db03c60674459802708863c1a013c1e70f36146c52488db11ae4b7c9ba818710ee009c35286a90286299c63186d305ea) (q (ReplayFast.packedGroup 6 0xfec89c822f202501a6259815f2f010196002815680c3009401c82a9237e48bc026800501a2086410080f68073009415282a90079009601c80248053001409940259ca6139c3de9017004611fc152804d159e009475d874d00d202cc1dd402589ce1ef480b8023054a00947fc803f08fe0134014891b111a464444491150b3a3e6c028900d27ae2a8a028c04d016500a620480b3201900967f8804d0f7a405c3a680251e7202cc4e840258ada1832011c02500a216bc152804d0552035c05980af0046026436486930d2247048df8e28804700148df8539004600a2012c2a900a2019404c950d0b5e013436485450d2600942988060804b009406b406580a201341549357245e1b1a030c065159e0182034ce7d1ce216741d291932b190186663830680a301440308065809a1fe405989d116d901866638acf2916014603082a9054a00e402891bf03560014567804d018237ec663853900ca2294840808b212205e432d406185521dbc3b58965237e0182028c005171200f459582e3038100f636e826d2c1500e600282a5004e0aa48df8120805304840134023a45e1b1c3d68596803b2cdc0dd82e3174d00660dd819f027e21fc0de4011a9fe02d404c94e8801304e4574400580720014008801d00420f6c00880090052394c15983d1088651c400287b700320dd4b4581312eea14d455d8661004500a600e80050022002401e8028806b07844b486c70a72147480f401d83c20014330801d1fe235b48039017006a184431a401d801229640f080051ca60044330801d1ada401c7048eeb202e45dc2cf80811f1500764ee8eea800b10ec002912900220ab2002c009000a1244abd8009000a124403991291c42374407a831d0f6e5a7a002c00900e6021400e8e5322520904013800500260144a7384010e7600640b7844301fe57b4034400580e600248ef93571ca6098c22182c100090216a2e857701361002039c0730072002419284912af60a5c05d40738012394a034c0110cc2062a020c0dd0225004600880398012001a008c0110016010404280390021010602082528047008c86740418022002408d4011810a0024008819b0022094a01ed68b004d0046004804f0022009c3298acb01ad00460048207086202c4056881907b600443db80ec802300441ed9471086202bc10c81b107460024330807f07662d3c08f8d27172210ec0b44011807a0044027937703865c2a008c0d52fca00f40ae804100d21294059804d198a080410380d500121edcabd838b06ea1b0c40f801080d300247bb40419f963f5c7488fd3091e010201ec009004e0a5c00480270ca62b2c02d80d7007a1ed406a88bb0a3e013c29c8126807b002401386531596013406b401b94d206ec0408af880130024330801b01aa110c29c851d015600f404280690c0a08fc3db81b5071605747e990011d0a0aa43638e3f0b1100f600d80090c0a00f413c8cc704a500f601e8009159e002c00d80d500d2181411f86610876110c055851d06e209241558f1108a644a411a403d807a002200dc01b027a11fc03983dd047e4e92039c009055209e4ad64023a14e36dc7398f248037002404281650012006c02780d50c0a51c4011820704320c7c22197dc808b35b47758e731ffd008e00480d50c0a02ac124401b8452002600486052d15002608090170046006c004810100d201142dd807307a23812039c0690b7608fc33083d100aa3fec136841122ee3b9a022c0690046006c0048101030e19841e880451c1208fc2c985e311e6464447c883111de446c9d38eeb0b2609b43dd8d6b1ff63d1ca048cdf222d01160808e09047e01a43308023020223f420890068047006c004810100d208fc33083d1087644a4011826d00aa011479f8e09202e3e4c809841911f901562de82b0808b040400d83d11ffa0024011826d0cc2061c302843b225201a411f8e091ada3ffc80b8f9315a2403c0178593013e178c29988ee8077184ca1c4023830e181421d803a8037061c30283e3228618140c380090cc20404011801900d25c0c11f826d008a006c26c818d1b9a11fc05e80ff06665394a9c9159097201541d58ff080ab222444588b5221e219c7a44045804610ec30294e72af500eeabd8e130609008e00481010052008c35180ff16da0564a4540238046006422181870012198430283e3020200ec21d802900d208fcbe080ff093a12ac558813a8077181434e824701de14e2011c0190cc2061c302810107c600a4004844300d20d0c19e9143270e008c28e80ff0b5e08ba011cff31ade16547a64009887600240c380450202110c302934328e201a411f8661284e008c1f185b10362331c23f803b169e158447a88ed00e601543a187a91726458c66584ad0cfa0db45c890f31466045c064813680e73f5c6ff84111f9d015655f9525249e2e4409b8a8114662a2459e91948077061c022860500460f8c66381b100aa0024080844328e2349c25092f51722549427984251459008e3029343284e10ec004818701120874022810128e20ed41e8938700e62ac41e780290d3e008c5a794e50b5e2e4a011cbbf167217ec42040098876061c02280890202110c302934328e219843db8019072255ec904969f03aa539c00d80232cca38c48f4830b01e2029ca15818d08fe00242d882370b8e2e445a78ffd14de) (ReplayFast.packedGroup 6 0x2ac1518086803b0034afa827d00e24b3c13785af0d4648bc1b682a305ae389c211931d06ea418c0f280170122007403285030f3a46dc46c89070eae1cac3948b6081230fe40144017800a0132006c00f01da0abc108809701220f7403b80bb06f611740038df5010e5d3c71380c5239a4e54a9e80d11656003416e822d002e0bcc11040c5818a03d4a458b4f03822cac42e822117dd03b61518211012211740038df5141a5d3c0d5838907162cacb8580d103aa1e14171953501d9025e0ac8091808e024422880f7012211746fa82110e3a0a8c84e80ff23d1024607b82a301220844003845d1bea5d3c84e807f012e03fe9758a0d01e9025e1088df5000e117404b80fe812303dc1ee804712c2001c0488b41285903de6fa80f707ba003c0238101096a211c003845d042a4e5481f8338820303dc023845081ef03dc6fa8211121d03de0038df5020208445a786f504de011c10a89311bea03da080cdf507ba011c25a83e1000e09bc10a846b01ff2d3c37a80f7a39a03d6055805a81e71eb48e1946a81e30d0c1434005800a0122077c71b0e3e1adc35f81cb2c9102d605a81b7008903b61018406818b02140624005800a03ca029c00500a50396002816a811f001404740dd800a042a06bc00508510356002811881a300145c440c5800a1a3205ec00515e902ee0028238816b0014b0840b3800a18e2058c005025902be00293d8815b00149b640ab800a0c42054c0050c35029e00282e0813b0014825409b800a09c2045c0052f1502260029598810b00149a84061800a2aba02fc00516a5015e0028b6480a30014599404f800a2dfa026c00502b5012e0028a64809300145cf4045800a2e9a021c005135100fe00289aa807b00145ba403b800a2e62008c00500ae04cc2158011005e1d9c0cb82ab07be188c1ae83e2802301440088767055d004601787630ece503c2958010805f0014216834f0a5204ca012d01707b6010c84e8025007a00fc2c980450822401c80c83b907a23ff48078fff0d0216ec025802f00be012477585b11842493c7a58e83075a07e41518f93013e00ea025c3dd1ad901260fb85bb0b264e6473993a9104d011601283db007a3822021c02507b600f4704802525ea00b42538cc700920f6c01f859308220f447758add1ada01148038fff03ee4e9c31483b9072a16ec9e988271046403c06283c0807b4de401e403f87b64052012c3db202a009400783d11ffe3bac01283dd04320624060901327a638dc7398d43081a07b44018b54804b0094704403da13a003c0834039801646fa012c4192025008e1bd8014803f003c1554015802a1ccc29591c0802b56ac00f804f001e00542bb86c10b6604743b5800f280a5d6c9b54015800a007c025804f008600548df809908fe04cc03087ad068a100c62380232dce45f2011c00f00ce1d744728d1304c2094414c802703b1007e054800f85520134011801f001e0094296800f040200f40028207114649642ba917f04c62bd4546817315e62ba44ae8ada804b4d5c3b7400f80720aa48df82a90046007c0128215001e001402680b31546035c056813300c20c244e8400f81822b3c154804d054a008c00f8025042a02cc10080d7013a02bc10381a1010a405c04c800f1ce201fc01f8b632b560cf41a483011cf100fe00287a3007e2d645b28b2512ba06f201fc34d069244d473c84fd22961402007c005013211fc0d681b3011201fc0998421001e3e4480486130a56022c3d1921b11ae236446488ab03fa106c316803f0756222488a829105262574422813481172d8cad5833d06920c047df400f813201fc0d481ad001e067c5318b312b560cf4b4884f4801f00140d9800f14ca291c30b819c801f00140d981ad0f46486c46d886d11ae050c0a395ab067a37ec1cf800f02b605b40d381bd0cc60e0436b81dd279d003e00287a30c2232fc06f80dd16662c8c5928981001e198c77d4089800a06cc5b98b750296185c5934085800a3e347ef81fb072e46fc0428a5916e62dd40a58111164d021600284c901ee00a4030d5010409009615491bf000a0aa400f8099040200f40688027009a0a9406b80b3004604cc9a683c7004900f600f8023054a0134aa381ff0f1d009604c8215004a44fca808230804b034401286b9074d00960f9862502e10076002801c803f007c030802500460a94154922f010a001402680d7003e0aa41528025007a48bc068838b0f0649840b0838903aa46fc030821500462b3c045808902660f649a6408b800a0aa400f82a5004a00f491780d1237e013406b80ad016610a2044c201050e0014099934d285a5bf49c34085800a00f406891bf009a035c1038201067a02141c382ff01ca05da042c04d237e035c1008acf2db600a4002934d01ca12d4b878d80803f0094152804d0552021400f820101ae54a4057816114d61ce200fc085202e0184012802308fe0a941548acf1d2a3e347ed803f1236222488d911d237e001474a81330842362c7ef842b1fba45247a0826d04de007a042c2a91fc2405c03082a5009a0aa406080b3094a543400284fd026614d40398ddb27ba412c31781bb0c2e2cda039c005174618bc5cf4061aa1a0f441ed825900c101a6002815280c30094154922f07a20184011847f054a0aa45678069004a085401180612a1a12848e593af0d22)))) (q (q (ReplayFast.packedGroup 6 0x28201ac0130dea145423f80050a7200d402386f508fe004c01a8539005e145400281bb16ae257459b912f0095011e3178046809700140258af903760b94809404b8dea11fc3639645002500be00986f5000a145423f802f00961b1c29c80510df63a9486f40518096004c0f592e316f206ec064817b14d1012e00981eb000a14548db88db124a00fc3ea86a308fe1eb4021c37b28d500fe19795aa805f001400981eb0a2a46dc46d89250dae0c2c23f87a51e3a1bf419786a30d565ac41bd80f2800b004c002837b007e0112002c0050026010c03f87a3005e007c025828b2522235c038821d00c201340f8805300a2230c89792d700ae017c027837d0322059c301405380a60132038d29111ae214c026943300be44bc02880df058500be009804300fe0014026802f0095014e06f803d01921462021c04d245e015405e804b0102001c6c9804301be0144461809c8087004c02a8045009648bc02681f101ca1fcc46e97f2800b004c0298045011600fc917800500fd00fe021803f009a0dd404440058026014c026804b252223743f9800500e2021404740718026014c02280710116012c026800500c24a4446c918d047e00fc03b810900fa01e460e81bf191200ec0be8143031e4b149c482ef10e2017c19e8efd001e360a045c043007e013401388c30113015c953806080e30db4043807f00e2012a043d22f000101c61b6801f00a6004c02681f12522236c4718809010e01dc04080bd00c2027403888c3053a0e241c584bf03a607543c2878300be0d9c45e832b05f20bec2e383b12a85021e009929111ba1fcc1b68053011e0274042c01f009a230c028802701be0cf4086838b01821e1415988bd05f201ce1098b4080a7004c02681f12b560154197807f009601843d1929111b6237447188090fe6014c038929b030a07340d7810c80e301340828081017a0cf402f85130352130a029c0610096015403f837b009a004c05980530212307401d80658e6614ac56b405380aa01fc1bd95ab1b2615940474049819200f2017c0bd03e2022c069401380260cbc01795ab174500be5568b730092067c8b086eb1662230c5b140138026067c5b980c91559004e5b98029005e01cc1bd801f05162ab40cf8a6303da0124029802500262cc406f928e8027004c1bd801f0f5a012402d834300fe1e8419e8b5114c60a6496b867f04ea09b491286a304f6312c5c34053805e01cc1bd804900b6004c038806525ae09d413682b3049a0dc4689402f955a016c009833d16a20d0c03f86d714c601240cf901700ca230c5b186eb17461eb41bd808516fa4b5c33f821d04ea09b4159931106e221ac91289210d46014a009c049033e2bcc1729017005e2dcc579804900fe17840438e53001e067c172805b00e63db47518011155a03247068e03011237ec8fa8e3d002637745c3402f810e394c0078049033e2bcc172807100b602145be8b7300e63db475180990ec200bc38a8d12810f01240cf8af305ca298c0408b7300e2405c01280732112498c11d8acf1a1d0216210802880e3016c003827300e2019496b802880e3001c531805b067a2d440b3834300fe1b5c02487a1033e07b4139827f047e003403b901707ba0f644d293d100e61a8c3d68a4d06f603a2037c069202d019e037901708fe056437a806680df11fc01cc1590071019e0db862f024500e64e6802d08fe00e411681b7037500e64e6802d0072389c8df847f06ea0db403f832f05ca04ac19e80672a6229a45598b6916ae059c0a4810280cf273401c87a106da0cbc23f8ebb00ce01bc36b86ff1242248c483808500e21132042ca5702922a82038c72b090a19943aa406fa8ca2952033c9cd012a00e623f80b4805b07d43dc8391005a0564016803902460d0c07c402d83ea203ca5487b9068610e405b8039067e00b41ed84a7075e43e445082810c3a0d6c563402d83ea203ca5487b9068610e405b803914b211fc00086f500ce0cdc25592d1114201bc8d58303005a00242f3406f87e25efa033c343000e29641a18001067e1bd4037806707ae17c405f80dd0016405c6e68ff106ea211c2ce83a906b6411444482a3168e00245ac87411a7a35a46b082f1034501be1f18093014900e601c8343000200941a184d5087200040fa87b900de01c405b8f6c80e3149c0ac406f8686135421c833f03ea1ee44e6806f016e137c2728de10a4e0374b4c83f72b4a02a2037c34300023db202ac37b013100ce1598cc71df204a200fc01f055d00b601683ed02aa00ca023c6c72a62437a00ec64505c6146ca1b4017a13a003400b89e5121d005e00b801d07ba5e94334969c803b005c38e807f00de016c12a820b1052443c1ee97a527961bec1ec90ac802f016c12a806f041620b44768829221e576400b83dd211d005e00b86fb224e327a00bd0d90cd24f2c85683d52125003600695f500b6007400b86f5001a57d461191cd0406389c03880ab29a2037c37a8203010a01dc09796b2803b005c37a800d0b5e57d4a7285e92aa1005e00695f5002e4d6413e85af2b5604544e38256802f00340239357003a09f4137823f001e00342d795f507ba389cad5807f0b16108c15183752ae6418c23f8087002e0f6404885352036408c02a8ea323e1021e00695f52b56389c4ed4071af8a021a00ec26f001a57d400e91cd0162) (q (ReplayFast.packedGroup 6 0xe2414d829d0f0a1e0c0e981d5117a0be41b3832b0056000c878835f0762273a019c0050026010c94888d710a6010400d90170c5e00d428d8033164d010e0208743003600140098a47014e27a48ec88d710a600ca020c74300360cf402080a700dd0106009929111ba242446b8853003601040178517164d0106002801305c646f4a6981fb13320442017c01b00020014009802f164500d600d8005002625cc4b88a9d05c6044200dc01b004713f44ed85010e662b5a00dc01b0082008c3d986e722ea0cfc0eb80ee8047230c0118035008628e457c8ae712f225f4009800523b223648c681f101962a34063898706de050c046404380fe008c009800523b22374484854d00d205d2020c023006a000404d80af202d008e01a8001000a004c0118aed00aa01fc2a68a5c804700d4011801b11860dec3d69263003e46e4729829903aa00241658141000d002613d874f1151001e002837b2372075c003801f0f5a008c1658a4d281e3db406b8a5900122c6a01ad12f0037000400d8b4b006a2d5c02a837b0f5a56ac8dc834503ae00fc526975b045609b413a90eb06e2489201fc6c10d72329201ac013000a476400d899111b2241c8c688d7056a07c43d28a55006a01fc4618b450e5622fc54f80412b7a1d6443f86d30da2455a01ac01b153e004c00291d9003600d44c8898f11b246340f888c3245e2d141b689870286011a01ac8dd0fe6004c0f8800515ca0b9452a80811342073c06c8b49118619745a282d92c6a2a7a00dc035007e006c02a83452b55006e0028af905ca2acc0098b79003658ca01fc035000a00fc54682e500ea405a01fc0351186004c00282b5000200fc57382e5202e18bc5ac403fa3b22364483918d11ae21dc0f887a50e5656f43ac898710fe318c1b7917323c2031c0928c4305e2213c426880111da053c358802f805e50ca01ac013000a476446d886d007e07c446b88d9231a241c01a804300fe000406a8343263a075c2394047a3b223648c681f1011a051c4c3404380261b5ca198963000a000437a96af1186586c11582b500265c8402096ad06f61eb4ad5805904da09d414c827b032e4892020c8770f4a56f43958c630eb212141b7887f117e47843418082806b00fc009800523b2235c000803500fe010406a403586fe004c36b94330069010622b87b3008100fe000821d08ae00fc3d980d500830d0c190403f843a0dfc009800523b2235c15a800100fe1b5c0178035a5ae230c0008013000a1e9452b8a5d14b6190c24283ef14d21cb41bd975b29ee2982017c6d706fe476446c890711b62494436880911ae1e9419a93cf261624fc37794170d06049403e85db197220ec41c880111da21940a886b305ee13dc3ac401798c6261c09295bd006e0232001c01f00e60aca000c013007e0014001813f23b223743f981f112e625c423f81591452010403f80551566005c54680010726001c01a89a1202e043c23c80db0c5e37640a280ce802f000c0178a9d11862a84020807f00aa2acc395801308fe0564002813f245e4c741a1836d03ae4b843518607002e1c6461a82888083004c0018a29007e001409f91d911b624940178a9d0a9a2a348978a9f2e42266c19a87d5043a2acc3518a4d2eb500fe009851100062a8a017c003002600bc27e84ff007e2b5c3998aaa807f00bc23f851c805f0014017807f0026507c46e89090c32235c4298003027e2a3417191bd051600cc00f832f06da0dec0bf8ab2805f000c09f80050c8a004c3d281f123b20b8c11092a311ae50dc03b88530ba6247c10e80f11519000e017807f00aa004c28a802f00fe00fc002864503d646dc46e890911ae214c3d2804305c6088448f92a3295e01dc10e85d3000603c457c4003807e004c28a80050086088401781eb0f4a46dc951864511ba242417194af12ba235c429891f0b7a2fa4001807f00820db41b7922f15cd010628a822103d646dc46e87f31106031c48487a525da235c42991bd0c26027c0fd92a305c6191446d88c10082052451c82e3068600ca021c003002614540f58005236e23648c6847f037606f411689868007004c28a802f00fe00fc002864503d646dc46e890911b2463446d88c111be11fc3d2804303b606ec1ba922f010e05640ce822d02e652bc3388e950bba175c31387470e9a000c24b84990d0a02e40bd899f04ce590a021c34700261454017803f000a19140f591b711ba24243f988d710a61e9417191bd1106247c95192ed295e46ec2de85931092443c2f240418a2a48f424a8399030100fe009851508fe00140ac80410a7200fc5939481166e18bc75f4041805e015403f403f807e11fc00981eb000a14548db88d91156463429c80430192010453488c3133e06445b4404382b207840918e8480830324317841f083a0e8c1f2814c807f00bc03f80050296015446181bb0c5e0b6a01ac07b008100ce32282212076497c48f40318baa1904a1d402f806a00fc01a802f002607ac002803103c2052c5a381630bc21c9c5744031806a00bc00981eb000a14548db88db118211fc023803108fe14c439987ad06f60e3ca3581d30d46004427d80fb089617843fe94e280631eb437a801303d6016c021837b15ae007ca358597000e1ccca0786a3006618c41c6803115dd010e3d686f5015a010a023c727000a004c52a81a70192) (ReplayFast.packedGroup 5 0x3040f18005002606ec00388c306ea05b4013922f003e0acc10a821300fe067414d8183034e0cf41e980fc800f00340dd8005002604fc97888d710ee146c0f5800303c6076c3d281bd0e5600640c8836f2e9a184c91e83270c561994242803718c61a1c9d081250fc646b494188228007005c03f800d027e00040e081e3002600143d280030376019409a850503261e2489a88db11ae236446e886d124a463448483f5001e00c4003816d0702191430c95c302e61c9c0ce81a70dae4f3c377860f07dd001e007800d000606ec1bd801700fe004c00081c103c6076c00295ab23720cbc0ce81d503ae001c11f803f01ce00a44b286ad0349001e1bd801f053246e40ea95ab1186000400681c1002a0d149318009000d003e00980050f4a003409f80010382000c0dd8065026a1e2446b88c910ee14141bd801700fe07acad5801f033a0cbc145800f118606f4396819906a6006c0b9806b0bc251541b1401b801a00040e080030376019409a8013000a1e9409f878911ae2324282800f118606f442282b5033a238c0c9801700fe07ac11f912f05ce069c051814b10ae50cc261805d18e20fac075400f801a000c0dd819d002600143d2813f0002070403281350f12238c0c9801700fe07ac0b680270e4e069ca1982bd0985000e00b807f0026003409f81eb03c60014978867511ba06f448488c306ea05b4322861902e6007c14d819d0306069c19e838b0f0a0be445e80030056003c1af96d90296174ca7940178026003409f81eb03c6076c00287a500aa06ec28d92f10cea236c46b88dd037a21b44298909033a230c1ba922f010e05b405f8173070219148a98c870b26175c31395a3034e0cc4066821f1286208416280e310a20a4a006c017000a0b8c006801300360dec55989b9136e29a44ae81108037005c0028013003e0a2c8de802310a9005e006801b000a004c59b805506f601fc523854d25222b6c46d8727124a2c8c01786ef09fa21ea006c01b001a009c00981f1000a1e9480b8627002e0e0432280df0066146c978801d0c2e088446b88e32546031c061885312fa25e40c0891f00da28e2019c005002e191400d800d004e004c3d28a8d0066215448a891f0bee19ca00bc00500360034013952d202d003600d8013000a1e9400b807f245e0db41ba800d130226145238a9d164a146c0c88047028648f2006c01700fe0d0c00980050f4a00cc171864510aa245448f8673043a174c141800d050d00ce00280130047237c01191d8802f006c00981f1000a01040219291097e235c46c8877231a00cc1718981130a2c8c54e851b006a2c941b78016806b006c1ba801f0716))) (q (ReplayFast.packedGroup 4 0x2c00386eb0012000426a8527237e0db4937837516c1002e004800109aa149c21c802d00fe001c3cd800315462a94555862f0c861d4c3948557288222c437b8ce108150026002800116da001c00191bf154e0dd43758b5c800f00044e6800715f200145c68045005a01fc00184d50872149c5bc8b8303a22e72003c001139a46fc1ba8b691c4e00145c68045005a01fc19e8b570dae135421c84fd0a4e2de45c1898d1739001600089cd000a001c016847f0d8e01fc0ac8067291600945bc400780c200044e68045005a54c4002847f0d8e000c8df8e27001601247084005800200b44e6847f0d8e00e2001c001005a000c27e84d50001000e00091bf00fe013400281730bc2000c00089cd037600241978375037a052c31783bf1599001603f8007000a00044e681bb00c60c32004ce270001001e000833d1c4d00168df80008007535c000c00700aa01fc0068007027e000c00081c1002600143d295ab06f601941978008800f00340028007202e06ec317814a800f003c19795ab000d003e0018001001a070400980050f4a04fc003805506f6019403f8009803e04d40ce828b0a0a1e2446d88d7101221dc4648009037a1cb493b8353033206bc2898bd706c5002600180c1000200340e0940506ee004425380210295001e006813f0006) (q (ReplayFast.packedGroup 2 0x1c000800309aa018427e8527007616440c988cf2476535c9a44009800200b403f8003087200345b5800915d21fdc52c40098002003400180070016002426a852716e2064c394843916d6190c07081e9005a01fc3cd8a591c4e123422a400d8016000421c800700064584375800d1652230c5ad400d8006) (ReplayFast.packedGroup 0 0x90002000c21c804e8007002401e800501a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37045 : (runProg 6 (evenMask 217) (s37045,get4 s37045 0) p37045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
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
  intro h26 h44 h76 h78 h86 h88 h90 h96 h100 h102 h104 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s37045 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R Z7535 u88 88),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4818 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u102 102),Z5959,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u100 Z2690 100),(R Z6948 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z158,Z3598,Z7744,Z158⟩,⟨(R Z1017 u88 88),(R Z5052 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2141,(R Z6388 u88 88),Z2141,Z2141⟩,⟨(R u49 Z2920 49),(R Z7087 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z3814,Z353,Z353⟩,⟨(R Z1282 u90 90),Z5255,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2350,Z6727,Z2350,Z2350⟩,⟨(R Z3094 u44 44),(R (R Z7233 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4313 u26 26) u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5564 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6817,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3247 63),(R (R (R Z7390 u44 44) u108 108) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3464,(R (R Z7564 u88 88) u118 118),(R u65 Z27 65)⟩,⟨Z938,Z4888,Z938,Z938⟩,⟨Z1977,Z6040,Z1977,Z1977⟩,⟨(R u113 Z2744 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3661,(R (R Z7771 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z1075,(R (R (R Z5103 u26 26) u78 78) u90 90),Z1075,Z1075⟩,⟨Z2170,Z6548,Z2170,Z2170⟩,⟨Z2961,Z7134,Z2961,Z2961⟩⟩,⟨⟨(R Z400 u88 88),Z3858,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1381,Z5311,Z1381,Z1381⟩,⟨Z2367,Z6747,Z2367,Z2367⟩,⟨(R Z3123 u108 108),(R Z7270 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4392 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5582 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),Z6845,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),(R (R Z7439 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3509,Z7649,(R u1 Z45 1)⟩,⟨Z971,(R Z4932 u76 76),Z971,Z971⟩,⟨(R u104 Z2065 104),(R (R Z6151 u44 44) u108 108),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2811 63),(R Z7032 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z247,Z3710,(R Z7817 u118 118),Z247⟩,⟨Z1148,(R (R Z5164 u78 78) u102 102),Z1148,Z1148⟩,⟨(R Z2214 u44 44),Z6615,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3008,Z7169,Z3008,Z3008⟩⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨Z1429,Z5503,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6767,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3175,(R Z7309 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z727 15),(R Z4608 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1789 u36 36),(R Z5795 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2621 113),(R Z6879 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3320,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3553,Z7693,(R u1 Z104 1)⟩,⟨Z987,(R (R (R Z4974 u26 26) u76 76) u90 90),Z987,Z987⟩,⟨Z2110,(R (R Z6276 u44 44) u108 108),Z2110,Z2110⟩,⟨Z2859,(R Z7054 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R Z7852 u118 118),(R u15 Z309 15)⟩,⟨Z1189,Z5219,Z1189,Z1189⟩,⟨Z2327,(R (R (R Z6681 u44 44) u108 108) u118 118),Z2327,Z2327⟩,⟨(R u127 Z3045 127),(R Z7202 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,(R (R (R Z4065 u26 26) u76 76) u90 90),Z512,Z512⟩,⟨Z1490,(R (R Z5527 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u49 Z2509 49),(R Z6793 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3213,Z7340,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4754 u26 26) u78 78) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5815 u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2665,Z6909,Z2665,Z2665⟩,⟨Z3359,(R (R (R Z7517 u44 44) u88 88) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3434,(R Z7542 u88 88),(R u1 Z7 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4822 u26 26) u90 90),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1930,Z5991,Z1930,Z1930⟩,⟨Z2695,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2695,Z2695⟩⟩,⟨⟨(R Z166 u36 36),Z3632,Z7755,(R Z166 u36 36)⟩,⟨(R Z1022 u88 88),(R Z5056 u76 76),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2145,(R Z6444 u118 118),Z2145,Z2145⟩,⟨(R u49 Z2929 49),(R (R Z7093 u88 88) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z365,Z3823,Z365,Z365⟩,⟨Z1287,(R Z5281 u102 102),Z1287,Z1287⟩,⟨Z2355,Z6731,Z2355,Z2355⟩,⟨Z3099,Z7247,Z3099,Z3099⟩⟩,⟨⟨(R Z591 u44 44),(R Z4336 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z5569 u26 26) u90 90),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 Z2536 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),(R Z7395 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R (R Z7592 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z949,(R (R (R (R Z4907 u26 26) u76 76) u78 78) u90 90),Z949,Z949⟩,⟨(R Z2002 u40 40),Z6063,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2756,Z7000,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z212 1),Z3671,(R (R Z7788 u44 44) u108 108),(R u1 Z212 1)⟩,⟨(R u86 Z1119 86),(R (R (R Z5109 u26 26) u78 78) u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2180,Z6556,Z2180,Z2180⟩,⟨Z2976,(R (R Z7147 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z423 1),Z3862,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1390 u95 95),(R (R Z5423 u26 26) u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2377,Z6752,Z2377,Z2377⟩,⟨(R u63 Z3127 63),(R (R (R Z7285 u44 44) u108 108) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z677,(R (R Z4409 u26 26) u90 90),Z677,Z677⟩,⟨(R Z1735 u36 36),(R (R Z5586 u26 26) u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2570 113),Z6852,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3292 127),(R (R Z7456 u44 44) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3519,(R (R Z7662 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z975,(R Z4953 u76 76),Z975,Z975⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6163 u118 118),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z2826 63),(R Z7039 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z262,Z3733,(R (R Z7836 u44 44) u108 108),Z262⟩,⟨Z1154,(R Z5177 u78 78),Z1154,Z1154⟩,⟨(R Z2236 u108 108),(R (R Z6655 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3015 u90 90),Z7176,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z472,Z3885,Z472,Z472⟩,⟨Z1452,(R (R Z5513 u26 26) u90 90),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6773,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3188,(R Z7314 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z732 15),Z4696,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1799 100),(R Z5800 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2633 113),Z6884,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,(R Z7501 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3561,Z7719,(R u65 Z118 65)⟩,⟨Z991,(R (R (R Z4978 u26 26) u76 76) u90 90),Z991,Z991⟩,⟨Z2116,(R (R Z6331 u44 44) u108 108),Z2116,Z2116⟩,⟨Z2872,(R (R Z7063 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R u15 Z320 15),Z3769,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R (R Z5226 u26 26) u90 90) u102 102),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2331,(R (R Z6688 u44 44) u108 108),Z2331,Z2331⟩,⟨(R u127 Z3056 127),(R Z7207 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4088 u76 76) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1497 u95 95),(R (R Z5531 u26 26) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2515 49),(R Z6797 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3224 u118 118),Z7349,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4767 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1875,Z5840,Z1875,Z1875⟩,⟨(R Z2673 u36 36),Z6917,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3380,(R Z7521 u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R Z7553 u88 88),(R u65 Z19 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4840 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1934,(R (R Z6011 u44 44) u108 108),Z1934,Z1934⟩,⟨(R u49 Z2706 49),(R Z6958 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3639,(R (R (R Z7761 u44 44) u108 108) u118 118),(R u100 Z177 100)⟩,⟨(R Z1046 u22 22),(R Z5065 u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2155,(R (R Z6476 u44 44) u108 108),Z2155,Z2155⟩,⟨(R u113 Z2943 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z377 u40 40),Z3829,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1364,Z5285,Z1364,Z1364⟩,⟨Z2359,Z6737,Z2359,Z2359⟩,⟨Z3110,Z7254,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4371 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z5574 u26 26) u90 90),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2541,Z6829,Z2541,Z2541⟩,⟨(R u127 Z3257 127),(R Z7403 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R Z7628 u118 118),(R u1 Z37 1)⟩,⟨Z960,(R (R Z4918 u76 76) u78 78),Z960,Z960⟩,⟨(R u104 Z2009 104),Z6088,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2774,(R Z7014 u118 118),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z226 65),Z3684,Z7793,(R u65 Z226 65)⟩,⟨(R (R u86 Z1127 86) u118 118),(R (R (R Z5113 u26 26) u78 78) u90 90),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R Z2184 u108 108),Z6568,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2989 u26 26),Z7159,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,(R (R Z5427 u26 26) u90 90),Z1402,Z1402⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z6759 u44 44) u108 108),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3152 127),Z7289,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z689,(R (R Z4414 u26 26) u90 90),Z689,Z689⟩,⟨(R u100 Z1753 100),(R Z5621 u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2577 113),Z6862,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z7481 u44 44) u108 108) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,Z7677,(R u65 Z69 65)⟩,⟨Z979,(R Z4964 u76 76),Z979,Z979⟩,⟨Z2089,Z6212,Z2089,Z2089⟩,⟨(R u127 Z2840 127),Z7045,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z273 u22 22),Z3745,(R (R (R Z7844 u44 44) u108 108) u118 118),(R Z273 u22 22)⟩,⟨Z1171,(R Z5184 u78 78),Z1171,Z1171⟩,⟨Z2241,Z6663,Z2241,Z2241⟩,⟨(R u63 Z3019 63),Z7184,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z3996 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1471,(R (R Z5517 u26 26) u90 90),Z1471,Z1471⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6777 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3197,(R (R Z7318 u88 88) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z741 15),Z4724,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5807 u102 102),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2645,Z6893,Z2645,Z2645⟩,⟨Z3328,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,Z7727,(R u65 Z129 65)⟩,⟨Z1000,(R (R Z5022 u76 76) u102 102),Z1000,Z1000⟩,⟨Z2125,(R Z6360 u88 88),Z2125,Z2125⟩,⟨(R Z2883 u40 40),(R Z7068 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1248,(R (R Z5230 u26 26) u90 90),Z1248,Z1248⟩,⟨Z2341,Z6714,Z2341,Z2341⟩,⟨(R u127 Z3063 127),(R (R Z7213 u88 88) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4133 u26 26) u78 78) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z5554 u26 26) u90 90) u102 102),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2522 49),(R Z6803 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R Z3229 u118 118),Z7359,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z767 15),Z4780,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1893,Z5849,Z1893,Z1893⟩,⟨(R u100 Z2681 100),Z6924,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3394,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u65 Z23 65)⟩,⟨(R u86 Z909 86),(R Z4874 u102 102),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1944,(R Z6023 u118 118),Z1944,Z1944⟩,⟨(R u49 Z2719 49),(R (R Z6977 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3645,Z7765,(R u100 Z186 100)⟩,⟨(R u86 Z1053 86),(R Z5070 u78 78),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2162 u44 44),(R Z6528 u118 118),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2953 113),Z7129,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3842,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1371,Z5300,Z1371,Z1371⟩,⟨Z2363,(R (R Z6743 u44 44) u108 108),Z2363,Z2363⟩,⟨Z3119,(R Z7263 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4387 u26 26) u90 90) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5578 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6837 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3264,(R (R Z7409 u88 88) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,Z7644,(R u1 Z41 1)⟩,⟨Z966,(R (R (R Z4923 u26 26) u76 76) u90 90),Z966,Z966⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6115 u88 88),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2778 u22 22),(R (R Z7028 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3703,(R (R (R Z7810 u44 44) u108 108) u118 118),(R u65 Z237 65)⟩,⟨Z1132,(R (R Z5159 u78 78) u102 102),Z1132,Z1132⟩,⟨Z2189,(R Z6596 u118 118),Z2189,Z2189⟩,⟨Z2997,(R (R (R Z7165 u44 44) u108 108) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z449 65),Z3876,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5479 u102 102),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R (R Z2400 u78 78) u102 102),Z6763,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3163 127),(R Z7293 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z693,(R (R Z4419 u26 26) u90 90),Z693,Z693⟩,⟨Z1785,(R Z5790 u102 102),Z1785,Z1785⟩,⟨(R u49 Z2596 49),(R (R Z6875 u44 44) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7489 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3546,(R (R Z7681 u44 44) u108 108),Z88⟩,⟨Z983,(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),Z983,Z983⟩,⟨Z2104,(R Z6228 u118 118),Z2104,Z2104⟩,⟨(R u127 Z2849 127),Z7050,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,Z3759,(R (R (R Z7848 u44 44) u108 108) u118 118),Z300⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5192 u78 78),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2313,(R (R Z6676 u44 44) u108 108),Z2313,Z2313⟩,⟨(R u63 Z3031 63),Z7194,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4036,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1480,(R (R (R Z5523 u26 26) u90 90) u102 102),Z1480,Z1480⟩,⟨(R u104 Z2494 104),Z6781,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3201,Z7329,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z746 79),(R Z4738 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5811 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2656,Z6901,Z2656,Z2656⟩,⟨Z3352,(R Z7511 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z146,Z3591,Z7733,Z146⟩,⟨Z1010,(R (R Z5028 u76 76) u102 102),Z1010,Z1010⟩,⟨Z2133,(R Z6372 u88 88),Z2133,Z2133⟩,⟨(R u104 Z2902 104),(R Z7082 u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3800,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,(R (R Z5234 u26 26) u90 90),Z1273,Z1273⟩,⟨Z2345,Z6719,Z2345,Z2345⟩,⟨Z3082,Z7223,Z3082,Z3082⟩⟩,⟨⟨Z567,(R (R Z4197 u26 26) u90 90),Z567,Z567⟩,⟨(R u86 Z1535 86),(R (R (R Z5558 u26 26) u90 90) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2527 113),Z6807,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),Z7374,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4812,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,Z5867,Z1911,Z1911⟩,⟨(R u100 Z2685 100),Z6931,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3412,(R Z7530 u88 88),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R Z7536 u88 88),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4819 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u102 102),Z5963,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2691,(R Z6949 u88 88),Z2691,Z2691⟩⟩,⟨⟨Z162,Z3601,(R Z7746 u118 118),Z162⟩,⟨(R Z1018 u88 88),(R Z5053 u76 76),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2142,(R (R Z6396 u88 88) u118 118),Z2142,Z2142⟩,⟨(R u49 Z2921 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z356,Z3816,Z356,Z356⟩,⟨(R Z1283 u90 90),(R Z5278 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2351,Z6728,Z2351,Z2351⟩,⟨(R Z3095 u44 44),Z7235,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4314 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1644 96),(R (R Z5565 u26 26) u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2532 113),Z6818,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3248 127),(R (R Z7391 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,(R Z7565 u88 88),(R u65 Z28 65)⟩,⟨Z940,Z4900,Z940,Z940⟩,⟨Z1989,Z6044,Z1989,Z1989⟩,⟨(R u113 Z2745 113),Z6997,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3665,Z7772,(R u1 Z206 1)⟩,⟨(R u86 Z1107 86),(R (R (R (R Z5106 u26 26) u78 78) u90 90) u102 102),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2171,(R (R Z6551 u44 44) u108 108),Z2171,Z2171⟩,⟨Z2965,(R Z7135 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨Z1387,(R (R Z5418 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2368,Z6748,Z2368,Z2368⟩,⟨Z3124,(R (R Z7278 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4396 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,(R (R Z5583 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R Z6846 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3270 63),Z7440,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3510,(R Z7650 u118 118),(R u65 Z62 65)⟩,⟨Z972,(R Z4933 u76 76),Z972,Z972⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z6152 u44 44) u108 108),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u63 Z2814 63),(R Z7034 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z249,Z3716,(R (R Z7833 u44 44) u108 108),Z249⟩,⟨Z1150,(R Z5166 u78 78),Z1150,Z1150⟩,⟨Z2229,Z6616,Z2229,Z2229⟩,⟨Z3012,(R Z7170 u118 118),Z3012,Z3012⟩⟩,⟨⟨Z460,Z3881,Z460,Z460⟩,⟨(R u96 Z1438 96),Z5507,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6768,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3177,(R Z7310 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z728 15),(R Z4610 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,(R Z5797 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2622 113),(R Z6881 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3321,(R Z7497 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3557,(R (R Z7700 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z988,(R (R (R Z4975 u26 26) u76 76) u90 90),Z988,Z988⟩,⟨Z2112,Z6280,Z2112,Z2112⟩,⟨Z2860,Z7056,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z314 15),Z3764,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1192,Z5221,Z1192,Z1192⟩,⟨Z2328,(R (R (R Z6683 u44 44) u108 108) u118 118),Z2328,Z2328⟩,⟨(R u127 Z3049 127),(R Z7203 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4067 u26 26) u76 76) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1494 u95 95),(R (R Z5528 u26 26) u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2510 49),(R Z6794 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3215,(R Z7341 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4759 u78 78) u102 102),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5816 u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2670 u36 36),(R (R Z6912 u44 44) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3372,(R Z7518 u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3437,(R (R Z7544 u88 88) u118 118),(R u1 Z8 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4823 u26 26) u90 90),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1931,Z5995,Z1931,Z1931⟩,⟨Z2700,(R Z6955 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R Z167 u36 36),Z3633,Z7758,(R Z167 u36 36)⟩,⟨Z1023,(R Z5058 u78 78),Z1023,Z1023⟩,⟨Z2146,Z6455,Z2146,Z2146⟩,⟨(R u49 Z2930 49),(R Z7094 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z370,Z3826,Z370,Z370⟩,⟨Z1341,(R Z5282 u102 102),Z1341,Z1341⟩,⟨Z2356,Z6732,Z2356,Z2356⟩,⟨Z3101,Z7249,Z3101,Z3101⟩⟩,⟨⟨Z618,Z4356,Z618,Z618⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R (R Z5570 u26 26) u90 90),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2537 113),Z6826,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),Z7396,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R (R Z7600 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z950,(R (R (R Z4912 u76 76) u78 78) u102 102),Z950,Z950⟩,⟨(R u104 Z2004 104),(R (R Z6083 u44 44) u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2764,(R (R Z7004 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),Z3672,(R (R (R Z7789 u44 44) u108 108) u118 118),(R u1 Z213 1)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R Z5110 u26 26) u78 78) u90 90),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2181,Z6559,Z2181,Z2181⟩,⟨Z2977,Z7148,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1392 u95 95),(R (R Z5424 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2380,Z6754,Z2380,Z2380⟩,⟨(R u63 Z3128 63),(R (R Z7286 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z679,(R (R Z4411 u26 26) u90 90),Z679,Z679⟩,⟨(R Z1736 u36 36),(R Z5618 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2571 113),Z6855,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3293 127),(R (R Z7463 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,Z7663,(R u65 Z66 65)⟩,⟨Z976,(R Z4958 u76 76),Z976,Z976⟩,⟨Z2083,(R Z6164 u118 118),Z2083,Z2083⟩,⟨Z2829,Z7040,Z2829,Z2829⟩⟩,⟨⟨(R Z270 u22 22),Z3735,Z7839,(R Z270 u22 22)⟩,⟨Z1155,(R Z5178 u78 78),Z1155,Z1155⟩,⟨(R Z2237 u108 108),(R (R Z6656 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3016 u90 90),Z7178,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z481,Z3886,Z481,Z481⟩,⟨Z1454,(R (R Z5514 u26 26) u90 90),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6774 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z734 15),Z4712,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1800 100),(R Z5801 u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2634 113),Z6885,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,(R Z7502 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R (R Z7723 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z994,(R Z4988 u76 76),Z994,Z994⟩,⟨Z2119,(R (R Z6332 u44 44) u108 108),Z2119,Z2119⟩,⟨Z2874,Z7065,Z2874,Z2874⟩⟩,⟨⟨Z323,Z3773,Z323,Z323⟩,⟨(R Z1205 u22 22),(R (R Z5227 u26 26) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2338,(R Z6695 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3057 127),(R (R (R Z7210 u44 44) u88 88) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4113 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1499 u95 95),(R (R (R Z5551 u26 26) u90 90) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2517 49),(R Z6798 u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R Z3225 u118 118),Z7350,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4770 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1880,Z5842,Z1880,Z1880⟩,⟨Z2678,Z6920,Z2678,Z2678⟩,⟨Z3382,(R Z7522 u88 88),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u65 Z20 65)⟩,⟨(R u86 Z902 86),(R Z4869 u102 102),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1941,(R (R Z6012 u44 44) u108 108),Z1941,Z1941⟩,⟨(R u49 Z2707 49),Z6971,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z179,Z3641,(R (R Z7762 u44 44) u108 108),Z179⟩,⟨(R Z1048 u22 22),(R Z5067 u78 78),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2156,(R Z6488 u118 118),Z2156,Z2156⟩,⟨(R u113 Z2946 113),Z7117,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z378 u40 40),Z3830,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1366,Z5288,Z1366,Z1366⟩,⟨Z2360,Z6738,Z2360,Z2360⟩,⟨Z3112,(R Z7255 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4372 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5575 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),(R (R Z6834 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R Z7630 u118 118),(R u1 Z38 1)⟩,⟨Z961,(R (R Z4919 u76 76) u78 78),Z961,Z961⟩,⟨(R u104 Z2013 104),(R Z6095 u118 118),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2775 u22 22),Z7015,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3686,(R (R Z7803 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R Z5114 u26 26) u78 78) u90 90),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R Z2185 u108 108),(R (R Z6583 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2990 u26 26),Z7162,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,(R (R Z5428 u26 26) u90 90),Z1403,Z1403⟩,⟨(R Z2397 u78 78),Z6760,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u127 Z3153 127),(R Z7290 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z690,(R (R Z4415 u26 26) u90 90),Z690,Z690⟩,⟨(R Z1763 u102 102),Z5642,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2593 u118 118),(R (R Z6869 u44 44) u108 108),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7482 u44 44) u108 108),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,(R (R Z7678 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z980,(R Z4965 u76 76),Z980,Z980⟩,⟨Z2095,(R (R Z6213 u44 44) u108 108),Z2095,Z2095⟩,⟨(R u127 Z2841 127),Z7047,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3746,(R (R Z7845 u44 44) u108 108),(R u86 Z276 86)⟩,⟨Z1174,(R Z5186 u78 78),Z1174,Z1174⟩,⟨Z2295,(R Z6668 u118 118),Z2295,Z2295⟩,⟨(R u63 Z3023 63),Z7185,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4016 u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1473,(R (R Z5518 u26 26) u90 90),Z1473,Z1473⟩,⟨(R Z2477 u44 44),Z6778,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3198,(R Z7319 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4733 u76 76) u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1847 100),(R Z5808 u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2647,(R (R Z6896 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3331,(R Z7508 u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3585,(R Z7728 u118 118),(R u65 Z130 65)⟩,⟨Z1004,(R (R Z5024 u76 76) u102 102),Z1004,Z1004⟩,⟨Z2128,(R Z6361 u88 88),Z2128,Z2128⟩,⟨(R Z2884 u40 40),Z7072,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3795,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1256 u26 26),(R (R Z5231 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2342,Z6715,Z2342,Z2342⟩,⟨Z3068,(R Z7214 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4135 u26 26) u78 78) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z5555 u26 26) u90 90) u102 102),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2524 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3233 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4781,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1894,Z5852,Z1894,Z1894⟩,⟨Z2682,(R (R Z6927 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3395,(R Z7527 u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R Z7561 u88 88),(R u65 Z24 65)⟩,⟨(R Z914 u90 90),(R Z4875 u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1946 u40 40),(R Z6024 u118 118),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2738 113),(R Z6980 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3647,(R Z7766 u118 118),(R Z188 u76 76)⟩,⟨(R u86 Z1057 86),(R Z5072 u78 78),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2167,Z6535,Z2167,Z2167⟩,⟨(R u113 Z2955 113),Z7131,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3847,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1375,Z5303,Z1375,Z1375⟩,⟨Z2364,Z6744,Z2364,Z2364⟩,⟨(R Z3120 u108 108),(R (R Z7267 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z643,(R (R (R Z4388 u26 26) u90 90) u102 102),Z643,Z643⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5579 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),Z6839,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),(R Z7410 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z7646,(R u1 Z42 1)⟩,⟨Z967,(R (R Z4928 u76 76) u102 102),Z967,Z967⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6116 u88 88),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2779 u22 22),(R (R (R Z7029 u44 44) u108 108) u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3704,(R (R Z7811 u44 44) u108 108),(R u65 Z238 65)⟩,⟨Z1133,(R (R Z5160 u78 78) u102 102),Z1133,Z1133⟩,⟨Z2203,Z6608,Z2203,Z2203⟩,⟨Z3002,(R (R Z7166 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),Z3877,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1419 u32 32),Z5484,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2401,Z6764,Z2401,Z2401⟩,⟨(R u127 Z3164 127),Z7304,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z694,(R (R Z4420 u26 26) u90 90),Z694,Z694⟩,⟨(R Z1786 u36 36),(R Z5791 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,(R Z7490 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,(R Z7683 u118 118),(R u1 Z89 1)⟩,⟨Z984,(R (R (R Z4971 u26 26) u76 76) u90 90),Z984,Z984⟩,⟨Z2105,Z6255,Z2105,Z2105⟩,⟨(R u127 Z2850 127),(R Z7051 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3760,(R Z7849 u118 118),(R u15 Z302 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5208 u26 26) u90 90),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2318,(R (R Z6677 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u63 Z3035 63),(R (R Z7197 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4044,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1481,(R (R Z5524 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u104 Z2495 104),(R (R Z6788 u44 44) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3203,Z7333,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4742 u76 76) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5812 u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2658,(R Z6903 u88 88),Z2658,Z2658⟩,⟨Z3353,(R Z7512 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z147,Z3593,(R (R Z7736 u44 44) u108 108),Z147⟩,⟨Z1011,(R Z5047 u76 76),Z1011,Z1011⟩,⟨Z2134,(R Z6380 u88 88),Z2134,Z2134⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7084 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R Z5238 u102 102),Z1274,Z1274⟩,⟨Z2347,Z6720,Z2347,Z2347⟩,⟨Z3086,Z7226,Z3086,Z3086⟩⟩,⟨⟨Z576,(R (R Z4198 u26 26) u90 90),Z576,Z576⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z5561 u26 26) u90 90),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u113 Z2528 113),Z6808,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),Z7376,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4813 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1917,Z5870,Z1917,Z1917⟩,⟨Z2686,Z6942,Z2686,Z2686⟩,⟨Z3413,(R Z7531 u88 88),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R Z7538 u88 88),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4820 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z5964,Z1923,Z1923⟩,⟨(R u100 Z2692 100),(R Z6950 u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R Z164 u36 36),Z3613,Z7747,(R Z164 u36 36)⟩,⟨(R Z1019 u88 88),(R Z5054 u76 76),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2143,(R Z6400 u88 88),Z2143,Z2143⟩,⟨(R u49 Z2926 49),(R Z7091 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z359,Z3817,Z359,Z359⟩,⟨(R Z1285 u90 90),(R Z5279 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2352,(R Z6729 u118 118),Z2352,Z2352⟩,⟨(R Z3096 u44 44),Z7238,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4315 u26 26) u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u96 Z1645 96),(R (R Z5566 u26 26) u90 90),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2533 113),Z6819,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3249 127),Z7392,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,(R (R Z7566 u88 88) u118 118),(R u65 Z29 65)⟩,⟨Z941,Z4902,Z941,Z941⟩,⟨Z1990,(R Z6048 u88 88),Z1990,Z1990⟩,⟨(R Z2750 u118 118),Z6998,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z207 1),Z3668,(R (R Z7782 u44 44) u108 108),(R u1 Z207 1)⟩,⟨(R u86 Z1108 86),(R (R (R Z5107 u26 26) u78 78) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2172,(R (R Z6552 u44 44) u108 108),Z2172,Z2172⟩,⟨Z2966,Z7136,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1388 u95 95),(R (R Z5419 u26 26) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2369,(R Z6750 u88 88),Z2369,Z2369⟩,⟨(R u63 Z3125 63),(R (R Z7283 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4400 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1733 u36 36),(R (R Z5584 u26 26) u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2551 49),Z6847,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3514,Z7651,(R u65 Z63 65)⟩,⟨Z973,(R Z4934 u76 76),Z973,Z973⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6155,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u63 Z2815 63),(R Z7036 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z251,Z3718,(R (R Z7834 u44 44) u108 108),Z251⟩,⟨Z1151,(R Z5173 u78 78),Z1151,Z1151⟩,⟨Z2230,(R Z6624 u118 118),Z2230,Z2230⟩,⟨(R Z3013 u90 90),Z7171,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z463,Z3882,Z463,Z463⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5509 u26 26) u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6769,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3182,(R Z7311 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z730 15),Z4636,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1796 100),(R Z5798 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2624 113),Z6882,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3322,(R Z7498 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3559,(R (R Z7707 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z989,(R (R (R Z4976 u26 26) u76 76) u90 90),Z989,Z989⟩,⟨Z2113,(R Z6288 u118 118),Z2113,Z2113⟩,⟨Z2863,Z7058,Z2863,Z2863⟩⟩,⟨⟨(R u15 Z315 15),Z3765,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1201,(R (R Z5222 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2329,(R (R (R Z6684 u44 44) u108 108) u118 118),Z2329,Z2329⟩,⟨(R u127 Z3050 127),(R Z7205 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4068 u26 26) u76 76) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1495 u95 95),(R (R Z5529 u26 26) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2511 49),(R Z6795 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3216,Z7342,Z3216,Z3216⟩⟩,⟨⟨Z758,(R Z4763 u78 78),Z758,Z758⟩,⟨Z1871,Z5823,Z1871,Z1871⟩,⟨(R Z2671 u36 36),Z6914,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3375,(R Z7519 u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3449,(R Z7545 u88 88),(R u1 Z12 1)⟩,⟨(R Z887 u22 22),(R (R Z4824 u26 26) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1932,Z6007,Z1932,Z1932⟩,⟨(R u49 Z2701 49),(R Z6956 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z173,Z3635,(R (R Z7759 u44 44) u108 108),Z173⟩,⟨Z1038,(R (R (R Z5059 u26 26) u78 78) u90 90),Z1038,Z1038⟩,⟨Z2153,(R (R Z6473 u44 44) u108 108),Z2153,Z2153⟩,⟨(R u49 Z2932 49),Z7108,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3827,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1343,(R Z5283 u102 102),Z1343,Z1343⟩,⟨Z2357,Z6733,Z2357,Z2357⟩,⟨Z3106,(R (R Z7252 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z619 15),Z4368,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5571 u26 26) u90 90),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2538 113),(R Z6827 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3254 127),(R Z7400 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3493,(R (R Z7624 u44 44) u108 108),Z35⟩,⟨Z951,(R (R Z4916 u76 76) u78 78),Z951,Z951⟩,⟨(R u104 Z2006 104),(R (R Z6084 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2765,(R (R Z7011 u44 44) u108 108),Z2765,Z2765⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R (R Z7790 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R Z5111 u26 26) u78 78) u90 90),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2182,(R Z6563 u118 118),Z2182,Z2182⟩,⟨Z2982,(R Z7150 u118 118),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1393 u95 95),(R (R Z5425 u26 26) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2386,Z6756,Z2386,Z2386⟩,⟨(R u63 Z3140 63),Z7287,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z683,(R (R Z4412 u26 26) u90 90),Z683,Z683⟩,⟨Z1737,(R Z5619 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2575 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7479 u44 44) u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3522,(R Z7665 u118 118),(R u65 Z67 65)⟩,⟨Z977,(R Z4962 u76 76),Z977,Z977⟩,⟨Z2084,(R Z6177 u88 88),Z2084,Z2084⟩,⟨(R u127 Z2834 127),Z7042,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z271 u22 22),Z3739,(R Z7840 u118 118),(R Z271 u22 22)⟩,⟨Z1167,(R Z5179 u78 78),Z1167,Z1167⟩,⟨(R Z2238 u108 108),Z6659,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3017 u90 90),Z7180,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z3993 u26 26) u90 90),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1455,(R (R Z5515 u26 26) u90 90),Z1455,Z1455⟩,⟨Z2454,Z6775,Z2454,Z2454⟩,⟨Z3195,(R Z7316 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z735 15),Z4716,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R Z5802 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z6887 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,(R Z7503 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R (R Z7724 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z998,(R (R Z4993 u76 76) u102 102),Z998,Z998⟩,⟨Z2121,(R Z6344 u118 118),Z2121,Z2121⟩,⟨(R Z2880 u40 40),(R Z7066 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5228 u26 26) u90 90),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2339,Z6700,Z2339,Z2339⟩,⟨(R u127 Z3061 127),(R Z7211 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4124 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R (R (R Z5552 u26 26) u90 90) u102 102),Z1500,Z1500⟩,⟨(R u49 Z2518 49),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3227 u118 118),Z7354,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z763 15),Z4772,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1885,Z5843,Z1885,Z1885⟩,⟨(R u100 Z2679 100),Z6921,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3392,(R Z7523 u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u65 Z21 65)⟩,⟨(R u86 Z903 86),(R Z4870 u102 102),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1942,Z6015,Z1942,Z1942⟩,⟨(R u49 Z2713 49),Z6972,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3642,Z7763,(R u100 Z180 100)⟩,⟨(R u86 Z1051 86),(R Z5068 u78 78),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2158 u44 44),Z6489,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2947 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z379 u40 40),Z3831,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1369,Z5289,Z1369,Z1369⟩,⟨Z2361,Z6739,Z2361,Z2361⟩,⟨Z3115,Z7256,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4376 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5576 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),Z6835,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),(R Z7407 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R (R Z7638 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z964,(R (R Z4920 u76 76) u78 78),Z964,Z964⟩,⟨Z2015,(R Z6096 u118 118),Z2015,Z2015⟩,⟨(R Z2776 u22 22),Z7024,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3697,(R (R Z7808 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1129,(R (R Z5157 u78 78) u102 102),Z1129,Z1129⟩,⟨(R Z2186 u108 108),(R (R Z6584 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2992,(R (R Z7163 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,(R (R Z5429 u26 26) u90 90),Z1404,Z1404⟩,⟨(R (R Z2398 u78 78) u102 102),Z6761,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3154 127),Z7291,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z691,(R (R Z4416 u26 26) u90 90),Z691,Z691⟩,⟨Z1765,(R Z5672 u102 102),Z1765,Z1765⟩,⟨Z2594,(R Z6872 u118 118),Z2594,Z2594⟩,⟨(R u127 Z3298 127),(R Z7484 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,(R (R Z7679 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z981,(R (R (R Z4966 u26 26) u76 76) u90 90),Z981,Z981⟩,⟨Z2096,(R (R Z6215 u44 44) u108 108),Z2096,Z2096⟩,⟨(R u127 Z2846 127),(R (R Z7048 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3756,(R (R (R Z7846 u44 44) u108 108) u118 118),(R u86 Z285 86)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5187 u78 78),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2300,Z6672,Z2300,Z2300⟩,⟨(R u63 Z3024 63),(R Z7186 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4020,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1478,(R (R Z5519 u26 26) u90 90),Z1478,Z1478⟩,⟨(R Z2478 u40 40),(R Z6779 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3199,Z7320,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z743 79),(R Z4734 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1848 100),(R Z5809 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2652,Z6898,Z2652,Z2652⟩,⟨Z3341,(R Z7509 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z139,Z3587,Z7729,Z139⟩,⟨Z1005,(R (R Z5025 u76 76) u102 102),Z1005,Z1005⟩,⟨Z2130,(R Z6363 u88 88),Z2130,Z2130⟩,⟨(R Z2885 u40 40),(R (R Z7077 u44 44) u108 108),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3797,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),(R (R Z5232 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2343,(R Z6717 u88 88),Z2343,Z2343⟩,⟨Z3071,Z7216,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4136 u26 26) u78 78) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R (R Z5556 u26 26) u90 90) u102 102),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u113 Z2525 113),(R Z6805 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3234 63),Z7366,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4783,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1896,Z5853,Z1896,Z1896⟩,⟨(R u100 Z2683 100),Z6928,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3397,(R Z7528 u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R (R Z7562 u88 88) u118 118),(R u65 Z25 65)⟩,⟨Z917,Z4877,Z917,Z917⟩,⟨(R Z1948 u40 40),Z6028,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2739 113),(R Z6990 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z194,Z3649,Z7767,Z194⟩,⟨(R u86 Z1058 86),(R (R (R Z5088 u26 26) u78 78) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2168,Z6536,Z2168,Z2168⟩,⟨(R u113 Z2956 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3848,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1376,Z5307,Z1376,Z1376⟩,⟨Z2365,Z6745,Z2365,Z2365⟩,⟨(R Z3121 u108 108),Z7268,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4389 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5580 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),Z6840,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),(R (R Z7429 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R (R Z7647 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z969,(R Z4929 u76 76),Z969,Z969⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6131,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2806,(R (R Z7030 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3706,(R Z7813 u118 118),(R u65 Z239 65)⟩,⟨Z1135,(R (R Z5161 u78 78) u102 102),Z1135,Z1135⟩,⟨Z2204,(R (R Z6611 u44 44) u108 108),Z2204,Z2204⟩,⟨Z3003,Z7167,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z452 65),Z3878,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1425 96),Z5486,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6765 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3165 127),(R Z7307 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,Z4500,Z695,Z695⟩,⟨(R Z1787 u36 36),(R Z5792 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),(R (R Z6877 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,(R Z7491 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3550,(R Z7685 u118 118),(R u1 Z91 1)⟩,⟨Z985,(R (R (R Z4972 u26 26) u76 76) u90 90),Z985,Z985⟩,⟨Z2107,Z6256,Z2107,Z2107⟩,⟨(R u127 Z2852 127),Z7052,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3761,Z7850,(R u15 Z305 15)⟩,⟨(R Z1181 u95 95),Z5210,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2319,(R (R Z6679 u44 44) u108 108),Z2319,Z2319⟩,⟨(R u63 Z3036 63),Z7198,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4052 u76 76) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1482,(R (R Z5525 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u104 Z2500 104),Z6790,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3209,Z7335,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z748 79),(R Z4747 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5813 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2660,Z6905,Z2660,Z2660⟩,⟨Z3355,(R Z7513 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z152,Z3595,Z7737,Z152⟩,⟨Z1012,(R Z5050 u76 76),Z1012,Z1012⟩,⟨Z2135,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2135,Z2135⟩,⟨Z2912,(R Z7085 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z3811,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,(R Z5249 u102 102),Z1277,Z1277⟩,⟨Z2348,Z6721,Z2348,Z2348⟩,⟨(R Z3092 u44 44),Z7227,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z579,(R (R Z4199 u26 26) u90 90),Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5562 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6815,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3239 63),(R (R Z7388 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4814 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u102 102),Z5871,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u100 Z2687 100),Z6943,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3415,(R Z7533 u88 88),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u1 Z6 1)⟩,⟨Z864,(R (R Z4821 u26 26) u90 90),Z864,Z864⟩,⟨Z1929,(R Z5975 u88 88),Z1929,Z1929⟩,⟨(R u100 Z2693 100),(R Z6951 u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R Z165 u36 36),Z3620,(R (R Z7754 u44 44) u108 108),(R Z165 u36 36)⟩,⟨(R Z1021 u88 88),(R Z5055 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2144,(R (R Z6432 u44 44) u108 108),Z2144,Z2144⟩,⟨(R u49 Z2927 49),(R Z7092 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z364,Z3820,Z364,Z364⟩,⟨(R Z1286 u90 90),(R Z5280 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2353,Z6730,Z2353,Z2353⟩,⟨(R Z3097 u44 44),(R (R Z7243 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),Z4320,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1651 96),(R (R Z5568 u26 26) u90 90),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2534 113),Z6821,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3250 127),(R Z7393 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R (R Z7573 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z948,(R (R Z4904 u76 76) u78 78),Z948,Z948⟩,⟨(R Z2001 u40 40),Z6060,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2755,(R Z6999 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z211 1),Z3670,(R (R Z7787 u44 44) u108 108),(R u1 Z211 1)⟩,⟨(R u86 Z1110 86),(R (R (R Z5108 u26 26) u78 78) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2179,Z6555,Z2179,Z2179⟩,⟨Z2971,(R (R Z7140 u44 44) u108 108),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z415 1),Z3861,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1389 u95 95),(R (R (R Z5422 u26 26) u90 90) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2375,Z6751,Z2375,Z2375⟩,⟨(R u63 Z3126 63),(R (R Z7284 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4408 u26 26) u90 90),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1734 u36 36),(R (R Z5585 u26 26) u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2569 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3291 127),Z7450,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,(R (R Z7655 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z974,(R (R (R Z4952 u26 26) u76 76) u90 90),Z974,Z974⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6156,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u63 Z2824 63),Z7037,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z258,Z3719,(R (R (R Z7835 u44 44) u108 108) u118 118),Z258⟩,⟨Z1153,(R Z5174 u78 78),Z1153,Z1153⟩,⟨Z2235,Z6628,Z2235,Z2235⟩,⟨(R Z3014 u90 90),(R Z7174 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z470,Z3884,Z470,Z470⟩,⟨Z1447,(R (R (R Z5512 u26 26) u90 90) u102 102),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6771,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3186,(R Z7312 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z731 15),Z4672,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1797 100),(R Z5799 u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2632 113),(R Z6883 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,(R (R Z7499 u88 88) u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3560,Z7708,(R u65 Z117 65)⟩,⟨Z990,(R (R (R Z4977 u26 26) u76 76) u90 90),Z990,Z990⟩,⟨Z2115,(R Z6296 u88 88),Z2115,Z2115⟩,⟨Z2870,Z7060,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z318 15),Z3767,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5223 u26 26) u90 90),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2330,(R (R Z6687 u44 44) u108 108),Z2330,Z2330⟩,⟨(R u127 Z3051 127),(R Z7206 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4086 u76 76) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1496 u95 95),(R (R Z5530 u26 26) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2514 49),(R Z6796 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3222,(R (R Z7348 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z759 15),(R Z4764 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1873,Z5824,Z1873,Z1873⟩,⟨(R Z2672 u36 36),(R Z6915 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3376,(R (R Z7520 u88 88) u118 118),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),(R (R Z4825 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1933,Z6008,Z1933,Z1933⟩,⟨(R u49 Z2705 49),(R (R Z6957 u88 88) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3637,(R (R Z7760 u44 44) u108 108),(R u100 Z174 100)⟩,⟨(R Z1045 u22 22),(R (R Z5064 u78 78) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2154,(R (R Z6475 u44 44) u108 108),Z2154,Z2154⟩,⟨(R u113 Z2940 113),Z7112,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z376 u40 40),Z3828,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1363,(R Z5284 u102 102),Z1363,Z1363⟩,⟨Z2358,(R Z6734 u88 88),Z2358,Z2358⟩,⟨Z3108,Z7253,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4369 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R (R Z5573 u26 26) u90 90),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 Z2540 113),Z6828,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),(R Z7401 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R (R (R Z7625 u44 44) u108 108) u118 118),(R u1 Z36 1)⟩,⟨Z952,(R (R Z4917 u76 76) u78 78),Z952,Z952⟩,⟨(R u104 Z2007 104),Z6087,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2767,Z7012,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z225 65),Z3682,(R Z7792 u118 118),(R u65 Z225 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R Z5112 u26 26) u78 78) u90 90),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R Z2183 u108 108),(R Z6564 u118 118),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2986,(R (R Z7158 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R (R Z5426 u26 26) u90 90),Z1394,Z1394⟩,⟨(R Z2395 u102 102),Z6758,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3151 127),(R Z7288 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z688,(R (R Z4413 u26 26) u90 90),Z688,Z688⟩,⟨(R u100 Z1752 100),(R Z5620 u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2576 113),(R Z6861 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3295 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,(R (R Z7673 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z978,(R Z4963 u76 76),Z978,Z978⟩,⟨Z2086,Z6195,Z2086,Z2086⟩,⟨(R u127 Z2837 127),Z7043,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3741,(R (R Z7843 u44 44) u108 108),(R Z272 u22 22)⟩,⟨Z1168,(R Z5183 u78 78),Z1168,Z1168⟩,⟨(R Z2240 u108 108),Z6660,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,(R (R Z7183 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z3995 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1470,(R (R Z5516 u26 26) u90 90),Z1470,Z1470⟩,⟨(R (R Z2475 u40 40) u44 44),Z6776,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3196,(R Z7317 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z737 15),Z4720,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,(R Z5803 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6891,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,(R Z7504 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R (R (R Z7725 u44 44) u108 108) u118 118),(R u65 Z128 65)⟩,⟨Z999,(R Z5000 u76 76),Z999,Z999⟩,⟨Z2122,(R Z6352 u88 88),Z2122,Z2122⟩,⟨(R Z2882 u40 40),Z7067,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,(R (R Z5229 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2340,Z6713,Z2340,Z2340⟩,⟨(R u127 Z3062 127),(R Z7212 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4132 u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,(R (R (R Z5553 u26 26) u90 90) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2521 49),(R Z6802 u88 88),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R Z3228 u118 118),(R (R Z7357 u44 44) u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z765 15),Z4777,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1892,Z5848,Z1892,Z1892⟩,⟨Z2680,Z6922,Z2680,Z2680⟩,⟨Z3393,(R Z7525 u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),(R u65 Z22 65)⟩,⟨Z906,(R Z4872 u102 102),Z906,Z906⟩,⟨Z1943,Z6019,Z1943,Z1943⟩,⟨(R u49 Z2717 49),Z6974,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3644,(R Z7764 u118 118),(R u100 Z183 100)⟩,⟨(R u86 Z1052 86),(R Z5069 u78 78),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2159 u44 44),(R (R Z6515 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2952 113),(R Z7126 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3832,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1370,Z5294,Z1370,Z1370⟩,⟨Z2362,Z6740,Z2362,Z2362⟩,⟨(R Z3118 u108 108),(R (R Z7260 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4385 u26 26) u90 90) u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5577 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),Z6836,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7408 u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,Z7640,(R u1 Z40 1)⟩,⟨Z965,(R Z4922 u76 76),Z965,Z965⟩,⟨Z2029,Z6100,Z2029,Z2029⟩,⟨(R Z2777 u22 22),(R (R Z7027 u44 44) u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3699,(R (R Z7809 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1130,(R (R Z5158 u78 78) u102 102),Z1130,Z1130⟩,⟨(R Z2188 u108 108),Z6588,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2994,(R (R Z7164 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R (R Z5430 u26 26) u90 90),Z1414,Z1414⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6762 u118 118),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3162 127),(R Z7292 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z692,(R (R Z4417 u26 26) u90 90),Z692,Z692⟩,⟨Z1783,(R Z5789 u102 102),Z1783,Z1783⟩,⟨(R u49 Z2595 49),(R (R Z6874 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7486 u118 118),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3545,(R (R (R Z7680 u44 44) u108 108) u118 118),Z87⟩,⟨Z982,(R (R (R Z4967 u26 26) u76 76) u90 90),Z982,Z982⟩,⟨Z2099,(R (R Z6216 u44 44) u108 108),Z2099,Z2099⟩,⟨(R u127 Z2847 127),Z7049,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3758,(R (R Z7847 u44 44) u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5188 u78 78),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2301,(R (R Z6675 u44 44) u108 108),Z2301,Z2301⟩,⟨(R u63 Z3025 63),(R Z7188 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4028,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1479,(R (R Z5520 u26 26) u90 90),Z1479,Z1479⟩,⟨(R (R Z2479 u40 40) u44 44),Z6780,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3200,Z7324,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5810 u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2654,(R Z6899 u118 118),Z2654,Z2654⟩,⟨Z3351,(R (R Z7510 u88 88) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3589,(R Z7730 u118 118),Z141⟩,⟨Z1006,(R (R Z5027 u76 76) u102 102),Z1006,Z1006⟩,⟨Z2131,(R Z6364 u88 88),Z2131,Z2131⟩,⟨(R u104 Z2891 104),(R Z7080 u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3799,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),(R (R Z5233 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2344,Z6718,Z2344,Z2344⟩,⟨Z3073,(R (R Z7222 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R Z562 u76 76),(R Z4176 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u96 Z1530 96),(R (R (R Z5557 u26 26) u90 90) u102 102),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2526 113),Z6806,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),(R (R Z7372 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4799 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,Z5863,Z1897,Z1897⟩,⟨Z2684,Z6929,Z2684,Z2684⟩,⟨Z3399,(R (R Z7529 u88 88) u118 118),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R Z7563 u88 88),(R u65 Z26 65)⟩,⟨Z922,Z4886,Z922,Z922⟩,⟨(R Z1950 u40 40),Z6032,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2743 113),Z6993,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3651,(R Z7768 u118 118),(R u1 Z200 1)⟩,⟨(R u86 Z1059 86),(R (R (R Z5102 u26 26) u78 78) u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2169,Z6540,Z2169,Z2169⟩,⟨(R u113 Z2958 113),Z7133,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z397 104),Z3854,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1377,Z5310,Z1377,Z1377⟩,⟨Z2366,(R Z6746 u118 118),Z2366,Z2366⟩,⟨(R Z3122 u108 108),Z7269,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4391 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5581 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),(R (R Z6843 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3267 63),Z7433,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3508,Z7648,(R u1 Z44 1)⟩,⟨Z970,(R Z4930 u76 76),Z970,Z970⟩,⟨(R u104 Z2064 104),Z6140,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2808 63),Z7031,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z244,Z3708,(R Z7815 u118 118),Z244⟩,⟨Z1142,(R (R Z5163 u78 78) u102 102),Z1142,Z1142⟩,⟨(R Z2212 u44 44),(R (R Z6612 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3005,(R Z7168 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,⟨(R u96 Z1427 96),Z5500,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6766,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3166 127),(R Z7308 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,(R Z4601 u102 102),Z697,Z697⟩,⟨(R Z1788 u36 36),(R Z5794 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),Z6878,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3319,(R Z7493 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3551,(R (R Z7692 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z986,(R (R (R Z4973 u26 26) u76 76) u90 90),Z986,Z986⟩,⟨Z2108,(R (R Z6275 u44 44) u108 108),Z2108,Z2108⟩,⟨Z2855,Z7053,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),Z3762,(R Z7851 u118 118),(R u15 Z308 15)⟩,⟨Z1188,Z5218,Z1188,Z1188⟩,⟨Z2326,(R (R Z6680 u44 44) u108 108),Z2326,Z2326⟩,⟨(R u63 Z3037 63),(R Z7200 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4064 u76 76),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1483,(R (R Z5526 u26 26) u90 90),Z1483,Z1483⟩,⟨(R Z2503 u108 108),(R Z6791 u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3210,(R (R Z7338 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z751 79),(R Z4749 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1860 100),(R Z5814 u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2662,Z6907,Z2662,Z2662⟩,⟨Z3357,(R Z7514 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z155,Z3596,(R (R Z7743 u44 44) u108 108),Z155⟩,⟨Z1016,(R Z5051 u76 76),Z1016,Z1016⟩,⟨Z2136,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2136,Z2136⟩,⟨(R u49 Z2914 49),(R Z7086 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z349,Z3813,Z349,Z349⟩,⟨Z1280,Z5254,Z1280,Z1280⟩,⟨Z2349,(R (R Z6726 u44 44) u108 108),Z2349,Z2349⟩,⟨Z3093,Z7228,Z3093,Z3093⟩⟩,⟨⟨Z586,(R (R Z4200 u26 26) u90 90),Z586,Z586⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5563 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6816 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3241 63),(R (R Z7389 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4817 u26 26) u90 90) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1919 u102 102),(R (R Z5934 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u100 Z2689 100),(R Z6947 u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3417,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37045 ok37045)
