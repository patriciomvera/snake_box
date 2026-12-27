import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s34146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 7305793440084505690132) (lf 57349)) (node (lf 10805813393) (lf 837748699420622864) (lf 10805813393) (lf 10805813393)) (node (lf 5436416071) (lf 963865985822670894) (lf 5436416071) (lf 5436416071)) (node (lf 131956832239816) (lf 860268902083624972) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 900799099506311300) (lf 3490145) (lf 7453313361573549899818) (lf 900799099506311300)) (node (lf 1974447) (lf 981863889644453904) (lf 1974447) (lf 1974447)) (node (lf 53331750412305) (lf 864791192066850870) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974511) (lf 945860937054306354) (lf 1974511) (lf 1974511))) (node (node (lf 9731956873) (lf 102265520603160) (lf 129749620490300) (lf 9731956873)) (node (lf 135802102669491) (lf 112163608395800) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839069209) (lf 9298122889031309770816) (lf 5839069209) (lf 5839069209)) (node (lf 16846315707) (lf 7231754255613330292744) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 927848738507571264) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810909) (lf 7379562406379015110684) (lf 68723570810909) (lf 68723570810909)) (node (lf 778327) (lf 113257751412814) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 6789149493632830849036) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597575) (lf 3227973) (lf 6567806593440074252326) (lf 1597575)) (node (lf 100617059360903) (lf 702640714760290320) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 7600923348458071916596) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 1098955282677751820) (lf 16846250155) (lf 16846250155))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 882803388063383602) (lf 7453250302387237781643)) (node (lf 11289920815357227327506) (lf 900805692213133336) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 102158438020456222074355730) (lf 918839889582620730) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 107764957872188) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 13087211544) (lf 1062960569982255178) (lf 12013756563)) (node (lf 35737953558553) (lf 981897974504865816) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357961242) (lf 8265069196502723313736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 6789167505832317108232) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 1008916278633300040) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601592) (lf 981896879422521372) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942181) (lf 1135024762163740756) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 8707691942095406694412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 565253) (lf 3408207) (lf 9002812839971183280166) (lf 565253)) (node (lf 1342104577880973322) (lf 7084387473004291375120) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 130305886871749) (lf 1080976072835465268) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177933) (lf 1098983322371915796) (lf 16175177933) (lf 16175177933))) (node (node (lf 10537279629) (lf 3375485) (lf 990893079265771576) (lf 10537279629)) (node (lf 4094074931) (lf 864790088797028376) (lf 4094074931) (lf 4094074931)) (node (lf 64327135158341) (lf 8265105217603160948794) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576181) (lf 990899676537126980) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626117) (lf 95668451049518) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565532897460) (lf 1008926169741606936) (lf 105565532897460) (lf 105565532897460)) (node (lf 68725987057755) (lf 1135017065582624840) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 8707691939896383438856) (lf 1056891) (lf 1056891))) (node (node (lf 270351) (lf 113262784872526) (lf 270351) (lf 270351)) (node (lf 11953940565910847266882) (lf 8265105201110486532124) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1990851) (lf 1135024762164019286) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 7231871355800711905300) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 8117450189224807006246) (lf 13355835527)) (node (lf 25841409253391) (lf 8265042144118633463824) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806791) (lf 8043744285419708792884) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943823) (lf 1098969576328912934) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 89619861536784) (lf 1098979471933440056) (lf 9731956871)) (node (lf 134702591025301) (lf 1080963973643681816) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986667591) (lf 1080976073640771648) (lf 7986667591) (lf 7986667591)) (node (lf 16577650871) (lf 120952655151184) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 1080963977066709046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109979) (lf 7600869292068403839004) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766861) (lf 1080981572004216918) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056431) (lf 9002902895471056437256) (lf 2056431) (lf 2056431))) (node (node (lf 1826971) (lf 119859854639194) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 864786794020339758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 105012487749640) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 7231952420594004721684) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 90119) (lf 3244349) (lf 8117450179329202356244) (lf 90119)) (node (lf 15100813457) (lf 79170474541072) (lf 15100813457) (lf 15100813457)) (node (lf 44535120437257) (lf 6863008549512073887796) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 860288693293219852) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3342691) (lf 93463857561642) (lf 1138699)) (node (lf 1974465) (lf 1134986279256752144) (lf 1974465) (lf 1974465)) (node (lf 62127843385361) (lf 1008918478931623990) (lf 62127843385361) (lf 62127843385361)) (node (lf 1990771) (lf 105015708975160) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 13691543576) (lf 9002902928456405270596) (lf 720655664502898824)) (node (lf 135801968418983) (lf 109959216431128) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510256153) (lf 9298167925027583557696) (lf 6510256153) (lf 6510256153)) (node (lf 9298289549712696230074) (lf 6789068426640514777096) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 963875884313002048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900736126696718364) (lf 8265006121918684200988) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1827031) (lf 9298122896727891165262) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 747674509326467084) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335443) (lf 3162439) (lf 7453250308979743342630) (lf 1335443)) (node (lf 1035927981531652258) (lf 7084360451406527102992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813212455051) (lf 8855301945472603127860) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930667) (lf 860288693830090772) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1206980094371930122) (lf 3277173) (lf 9002893911361545863218) (lf 1206980094371930122)) (node (lf 102816485367955) (lf 1008892084880637976) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970954113218) (lf 8855301948771138011194) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9224480056519836713138) (lf 120959097602108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465171) (lf 837759151358033948) (lf 1062970465587003472) (lf 29139004465171)) (node (lf 66524279136281) (lf 1135020364117164056) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 981894675970031688) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 6789203534629336137736) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230797) (lf 13691543636) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526433) (lf 927827290783072284) (lf 12953526433) (lf 12953526433)) (node (lf 1892581) (lf 123153356161108) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 882782498147827724) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 7748461264554416341030) (lf 10000375941)) (node (lf 12550791339) (lf 7379562399781945344016) (lf 12550791339) (lf 12550791339)) (node (lf 130305886871693) (lf 7896134304032744914996) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484301) (lf 801731999512805414) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758472325) (lf 3539325) (lf 882806687403638840) (lf 13758472325)) (node (lf 7852171315) (lf 98961684070424) (lf 7852171315) (lf 7852171315)) (node (lf 7852499029) (lf 1080966173204283450) (lf 7852499029) (lf 7852499029)) (node (lf 138554908754100) (lf 1098986069003329604) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 98966046916740) (lf 837768497676632116) (lf 98966046916740) (lf 98966046916740)) (node (lf 12886417590) (lf 1135030259721961496) (lf 12886417590) (lf 12886417590)) (node (lf 68725718605853) (lf 1008919579919646798) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 909801896486076424) (lf 1007727) (lf 1007727))) (node (node (lf 778267) (lf 119857706909780) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 1080949680529866780) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 1080983765390327898) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 8707610881700160389140) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3473755) (lf 8707773021182350671910) (lf 7305658333200028598407)) (node (lf 11142328850567594852390) (lf 963882480107700240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 113813078204559) (lf 8265123228703135580212) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 882798991828877354) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 864780748316999696) (lf 9003002001051137835064) (lf 11745222791)) (node (lf 1098979476296319124) (lf 102260219002904) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 999917328870719638) (lf 7896134310629814681664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131065) (lf 990907373118521426) (lf 8121131065) (lf 8121131065))) (node (node (lf 3825410069) (lf 878307492936286266) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078618) (lf 8855247889082935050268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890863261) (lf 1080983771027472474) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023615) (lf 1062924286098538504) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 123158389522528) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 112161863663662) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958119) (lf 891787499385962504) (lf 1958119) (lf 1958119)) (node (lf 3522857) (lf 7748461254658811691028) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 9002920916466635718676) (lf 1106053)) (node (lf 1400995) (lf 1080943082922508304) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 819754096281436212) (lf 110514274869385) (lf 110514274869385)) (node (lf 7181262891) (lf 891789698409218060) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3260781) (lf 9002920928561263624234) (lf 9597722763)) (node (lf 32439284441139) (lf 9298140877041540218896) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396716465226540187664) (lf 1080963973643927606) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7852679219) (lf 909832140437930040) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422740499) (lf 13086916632) (lf 1062957271447371844) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 117661435084824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967241) (lf 927853686846767176) (lf 8120967241) (lf 8120967241)) (node (lf 68727732019261) (lf 7748299118475156291592) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537050976269) (lf 1008913531800387648) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 7600959364060951412764) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 1008919574282502222) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248821441) (lf 7231925394598193938444) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3293511) (lf 8707628905994274553894) (lf 872488965)) (node (lf 466983) (lf 810727103401459728) (lf 466983) (lf 466983)) (node (lf 129207314800843) (lf 900818887158333492) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441399517284) (lf 882786897200971796) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731940491) (lf 3375481) (lf 1098976173398556722) (lf 9731940491)) (node (lf 133603213598867) (lf 810743593928343576) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056095482002) (lf 112162668970042) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867061) (lf 134153237332028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801155093) (lf 89620667334684) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 131948912214040) (lf 3825639449) (lf 3825639449)) (node (lf 120410684874907) (lf 1135017065582329928) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653533) (lf 9002812823478508863496) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572181645) (lf 123158993854560) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 927827293198991388) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 138546787582036) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 9002893890470824935436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3342673) (lf 882796790993616934) (lf 1105927)) (node (lf 15772115115) (lf 8265006115321614434320) (lf 15772115115) (lf 15772115115)) (node (lf 130306960629901) (lf 927840487338524724) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 882796792805621798) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973579) (lf 3473791) (lf 9002893914660080746552) (lf 1140973579)) (node (lf 7852204085) (lf 1080962874132037656) (lf 7852204085) (lf 7852204085)) (node (lf 7852433429) (lf 900825484228100160) (lf 7852433429) (lf 7852433429)) (node (lf 2023543) (lf 945864779774967878) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 107214464286772) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232307) (lf 6641611578635998052380) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725718556701) (lf 117661435084884) (lf 68725718556701) (lf 68725718556701)) (node (lf 909407) (lf 1062924286098374664) (lf 909407) (lf 909407))) (node (node (lf 86441664369572614215221262) (lf 10939727956) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 918844288368394372) (lf 918833291707449390) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 958565) (lf 1135039055815180400) (lf 958565) (lf 958565)) (node (lf 3522845) (lf 765693304540315668) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1677860873) (lf 3244381) (lf 9002956955159259398182) (lf 1677860873)) (node (lf 11745452175) (lf 112159850692624) (lf 11745452175) (lf 11745452175)) (node (lf 999912930287337614) (lf 9298167918430513791028) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242064) (lf 990896932791222314) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 945863679390810172) (lf 1187857)) (node (lf 31339772796967) (lf 112163071459352) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272597) (lf 9298086860234290741312) (lf 6510272597) (lf 6510272597)) (node (lf 8389615707) (lf 1062970465587028060) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 981886984287633466) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 9297978754052024352796) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008927827197264028) (lf 1135030265090900064) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105473) (lf 6124985642184786214924) (lf 2105473) (lf 2105473))) (node (node (lf 4362346525) (lf 131954482544752) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 927837186387722286) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 74773166686216) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 882786895388966932) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 8117513229723985657876) (lf 1597573)) (node (lf 3691372583) (lf 6862891436130552741904) (lf 3691372583) (lf 3691372583)) (node (lf 1663051) (lf 837768494790950964) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 945832893937762316) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3375473) (lf 7231952437086679138354) (lf 11476787339)) (node (lf 11289668611578937106450) (lf 783712100156669976) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 102158438020456222141603906) (lf 1008906380142968886) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 945857083193573432) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 123158389325848) (lf 9003002007648207601732) (lf 12013707411)) (node (lf 3825655861) (lf 13691191320) (lf 3825655861) (lf 3825655861)) (node (lf 12691900407449786155080) (lf 1008918480139583560) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 68727329235005) (lf 7231871349203642138632) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85835946946058649289785356) (lf 1135012670153392192) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 9298059818845317169180) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 981902372551442516) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 7231952416195958210572) (lf 3219847) (lf 3219847)))) (node (node (node (lf 106501) (lf 3244363) (lf 7453286337776762372134) (lf 106501)) (node (lf 162731479318536) (lf 9297969740255699828752) (lf 162731479318536) (lf 162731479318536)) (node (lf 8634004080183119200394) (lf 927853685504589876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980484331) (lf 990873288258060308) (lf 16980484331) (lf 16980484331))) (node (node (lf 13758472331) (lf 3506553) (lf 891813885987225656) (lf 13758472331)) (node (lf 8929061900174174208146) (lf 963865983540641816) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5704933397) (lf 927843785873408058) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187077582258228) (lf 107758515519556) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83418980840614172431630340) (lf 1080953531236483100) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120705081) (lf 1008923970718318616) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029609626) (lf 981894677983346760) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 7453313342881852227592) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084556) (lf 138552156643452) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630403) (lf 1080949679992766492) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 8855446079352376918102) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 1062926485121794060) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 1062940778772791334) (lf 10134560903)) (node (lf 1941675) (lf 7600959357463881646096) (lf 1941675) (lf 1941675)) (node (lf 1062970472097464460) (lf 1008905279020630068) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194347) (lf 945860936248999974) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239499) (lf 89620667195420) (lf 8707773031077955321912) (lf 3154239499)) (node (lf 7852171285) (lf 112162400288792) (lf 7852171285) (lf 7852171285)) (node (lf 64327135043605) (lf 927853686309896256) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 111057050402890) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 112162401181750) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 6862999529118679597084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441811996) (lf 13691191380) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105583) (lf 7748515291257270468616) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 1008923977362178134) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 7084387489496965791790) (lf 1630279) (lf 1630279)) (node (lf 1876165) (lf 860268901815189512) (lf 1876165) (lf 1876165)) (node (lf 3490079) (lf 801722101559345172) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110510650499207) (lf 3318163) (lf 801734197529428010) (lf 110510650499207)) (node (lf 96218744414351) (lf 8265069165716397735952) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412361) (lf 918839889314185270) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657395039200723024) (lf 105015306321970) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10035389081661512728588) (lf 107212852920344) (lf 108857020432444) (lf 10035389081661512728588)) (node (lf 93696104730989123407855638) (lf 1008911876090232856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272585) (lf 105561170018368) (lf 6510272585) (lf 6510272585)) (node (lf 16980599019) (lf 1099008059235991647) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 1135009371618508858) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 8264979100320919928860) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232406172) (lf 963883575726997582) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8658067521) (lf 666609716033650700) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830169) (lf 702640708586242064) (lf 6509830169) (lf 6509830169)) (node (lf 1646665) (lf 1080959575597416494) (lf 1646665) (lf 1646665)) (node (lf 16175128777) (lf 1062954524547579912) (lf 16175128777) (lf 16175128777)) (node (lf 3522863) (lf 945837291111677972) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 7453367392674450538516) (lf 90117)) (node (lf 12953329821) (lf 864770297587499024) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453641) (lf 8265123225404600696878) (lf 44535120453641) (lf 44535120453641)) (node (lf 15436906696) (lf 860278797688422412) (lf 15436906696) (lf 15436906696))) (node (node (lf 109960357789828) (lf 3514795) (lf 828755795293700138) (lf 109960357789828)) (node (lf 12953444497) (lf 1008885487811330064) (lf 12953444497) (lf 12953444497)) (node (lf 62127843434513) (lf 9298023804341949300790) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974509) (lf 990896933328093234) (lf 1974509) (lf 1974509))) (node (node (lf 9731940489) (lf 105564055535640) (lf 134148203872316) (lf 9731940489)) (node (lf 101717107859607) (lf 109956800512024) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885273) (lf 8265123235300205346880) (lf 8120885273) (lf 8120885273)) (node (lf 16846250203) (lf 630578719991365640) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 105564055699520) (lf 12550627467) (lf 12550627467)) (node (lf 11658630518499585720348) (lf 918839887569354780) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 778319) (lf 1135020364117213262) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 747674507984289804) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1204363) (lf 3260741) (lf 6789167522324991524902) (lf 1204363)) (node (lf 127005875364007) (lf 9297861653864642740240) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 864790090139303988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 860278798225293332) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3539313) (lf 97861904072754) (lf 1155085)) (node (lf 102816619602099) (lf 112160655245336) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605361377491) (lf 7600923351756606799930) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 107758515421244) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 138549404860440) (lf 1098989367538090058) (lf 14161240211)) (node (lf 66524816023607) (lf 1008919572671741976) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 927851482454802504) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852565098911132447113276) (lf 765686707470549000) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736230924) (lf 1008916280780783688) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241696) (lf 1008918477186793500) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876647) (lf 1008926169741606996) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 9002839847275296391180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 828753594928267302) (lf 9463472261)) (node (lf 1342130966965370923) (lf 837748701165731856) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 112713566560397) (lf 112162266611764) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 1098959680724262932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479126669) (lf 3391869) (lf 1062950674377441336) (lf 112710479126669)) (node (lf 33538661834773) (lf 900818886352863256) (lf 33538661834773) (lf 33538661834773)) (node (lf 46734814781461) (lf 8265123232001670463546) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 1062957277017636932) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810733704834072708) (lf 1008913530592428078) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 119854821228568) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332555816989) (lf 113263388557390) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 9002839845076273135624) (lf 1056879) (lf 1056879))) (node (node (lf 778273) (lf 1135020366734786638) (lf 778273) (lf 778273)) (node (lf 11953868501719538221060) (lf 9298122869240100470812) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1990819) (lf 8855446081551400173658) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 747678907372978196) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 8707745999584586399782) (lf 11208417415)) (node (lf 61026049810471) (lf 9298059812248247402512) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 8265105214304626065460) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 860288695306485802) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 734172510832263184) (lf 8117513249515194957880) (lf 13892722831)) (node (lf 101167217918100) (lf 100063611633688) (lf 101167217918100) (lf 101167217918100)) (node (lf 135804116164807) (lf 112163071918144) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 129749620613200) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677910037) (lf 107214598504502) (lf 1677910037) (lf 1677910037)) (node (lf 138001260044443) (lf 810733700471226396) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733389981) (lf 117661435363414) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056415) (lf 9002920909869565952008) (lf 2056415) (lf 2056415))) (node (node (lf 1237135) (lf 1135026963804553306) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 9298023799943902789678) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986798631) (lf 882810539452432392) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 7305739396888977145876) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3277117) (lf 8707745989688981749780) (lf 155655)) (node (lf 15101075617) (lf 963849490866044944) (lf 15101075617) (lf 15101075617)) (node (lf 4899512329) (lf 7084369478396991160372) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 105012756185100) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3539303) (lf 990885382684377130) (lf 2885787659)) (node (lf 1974417) (lf 8265105194513416765456) (lf 1974417) (lf 1974417)) (node (lf 62128917192721) (lf 112162400829494) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986913395) (lf 882810542673657912) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 13690757144) (lf 909834882237677636) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1135017065582231576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120868937) (lf 1080969471739166784) (lf 8120868937) (lf 8120868937)) (node (lf 2072701) (lf 666607515668217864) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 981890282822516800) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8855301932278463594524) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 8265123242996786741326) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 8117315066942334484492) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597587) (lf 3211591) (lf 765703201487142950) (lf 1597587)) (node (lf 1035923583015338118) (lf 7379508356586416799760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 864790092555223092) (lf 129207314784459) (lf 129207314784459)) (node (lf 13429788193594314408036) (lf 105013293056020) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206980094170578948) (lf 3309941) (lf 9002902918560800620594) (lf 1206980094170578948)) (node (lf 133603213615283) (lf 1080949679992307736) (lf 133603213615283) (lf 133603213615283)) (node (lf 981902380672499858) (lf 864793391090106426) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 120952655151164) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496389) (lf 864780749122306076) (lf 1098999263142838352) (lf 15944596496389)) (node (lf 4362543157) (lf 117653516222488) (lf 4362543157) (lf 4362543157)) (node (lf 138003542139083) (lf 1008916274136907848) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180253) (lf 801715504489578504) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521223348365) (lf 13691805780) (lf 88521223348365) (lf 88521223348365)) (node (lf 17248559289) (lf 7896134290838605381660) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 1135030259721961556) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 7748515293456293724172) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 8117396146029278461990) (lf 13221601413)) (node (lf 11745452171) (lf 918839886764048400) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 8043708256622689763380) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 860288695038050342) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758603405) (lf 3359103) (lf 7748515317645549535288) (lf 13758603405)) (node (lf 64324987412501) (lf 963869282075574296) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820693) (lf 9298239979323086733370) (lf 6241820693) (lf 6241820693)) (node (lf 134706416615604) (lf 909835982755938374) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810733704834072708) (lf 112162266964020) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12886417588) (lf 131949449314328) (lf 12886417588) (lf 12886417588)) (node (lf 68725987057749) (lf 1080977173957705806) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007711) (lf 74772159889416) (lf 1007711) (lf 1007711))) (node (node (lf 188431) (lf 123156241842260) (lf 188431) (lf 188431)) (node (lf 125907840344261) (lf 9298239962830412316700) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 9298239996915272777818) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 9002758786880050085908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3490139) (lf 9002920926362240368678) (lf 1122313)) (node (lf 11142328850567594852366) (lf 981896878617214992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532717199) (lf 981883682867068980) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 909832139498405930) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 878307490117713936) (lf 891820483057057852) (lf 13892706439)) (node (lf 134152566751380) (lf 102262634922008) (lf 134152566751380) (lf 134152566751380)) (node (lf 1108007568553951382) (lf 8043708263219759530048) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515448) (lf 1062964973599031378) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3825410057) (lf 112162669617210) (lf 3825410057) (lf 3825410057)) (node (lf 1126004372998013082) (lf 810733702887145500) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103322218653) (lf 119860458618970) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 1098953083654373384) (lf 1958111) (lf 1958111))) (node (node (lf 1318945) (lf 1135030262339436640) (lf 1318945) (lf 1318945)) (node (lf 118210990497927) (lf 1008918478394753070) (lf 118210990497927) (lf 118210990497927)) (node (lf 2023655) (lf 909832137216704520) (lf 2023655) (lf 2023655)) (node (lf 3162411) (lf 8117396136133673811988) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 990873288056635412) (lf 1138821)) (node (lf 1466531) (lf 79172890460176) (lf 1466531) (lf 1466531)) (node (lf 13490512009) (lf 9297978767246163886132) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 909832137485139980) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3309933) (lf 1062942977796210730) (lf 10403029131)) (node (lf 32439150206995) (lf 1008885489422041104) (lf 32439150206995) (lf 32439150206995)) (node (lf 12396716473473078722576) (lf 100063611879478) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7718199347) (lf 105015709139000) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 117658683621400) (lf 1098986069003206724) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 119860458373144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510157849) (lf 112163608494152) (lf 6510157849) (lf 6510157849)) (node (lf 70926889492541) (lf 8117233999950018412552) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51129237020685) (lf 1080969474624847936) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 900805693018800156) (lf 516143) (lf 516143)) (node (lf 141302345474209) (lf 9298167932724164952142) (lf 141302345474209) (lf 141302345474209)) (node (lf 1157563658807279808) (lf 801717704855011340) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 73733) (lf 3342663) (lf 9002776811174164250662) (lf 73733)) (node (lf 319497) (lf 8264952072126085890064) (lf 319497) (lf 319497)) (node (lf 129206509461643) (lf 8043681235024925491252) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639378441600868452) (lf 891794096455729172) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 112709673787531) (lf 3424633) (lf 9002956961756329164850) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 819750793317302296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241820755) (lf 1008918479200059450) (lf 6241820755) (lf 6241820755)) (node (lf 66528305913909) (lf 891820484734795844) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801187861) (lf 107212853379100) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 8053751832) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675210) (lf 8265105225299742343240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 828737102253850632) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 720662262378037388) (lf 131955086876784) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 614467) (lf 963856087936303132) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 8265123247394833252438) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 891789697402585100) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 909818389160493094) (lf 4764803079)) (node (lf 15771984011) (lf 864770301345923088) (lf 15771984011) (lf 15771984011)) (node (lf 1062970472097464516) (lf 9298086853637220974644) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449960495) (lf 891817740720455718) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140973575) (lf 3506559) (lf 891813886658396216) (lf 1140973575)) (node (lf 4094074901) (lf 98964099989528) (lf 4094074901) (lf 4094074901)) (node (lf 64327672045637) (lf 8265042170506912530496) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 990900776048754758) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 1135006073083625524) (lf 5838675991) (lf 5838675991)) (node (lf 33539064422427) (lf 7084333436405832597532) (lf 33539064422427) (lf 33539064422427)) (node (lf 12839492374438441861204) (lf 119860458373204) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138689183988937637950) (lf 1098953083654209544) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 13087211604) (lf 1319067) (lf 1319067)) (node (lf 8412634141899923931268) (lf 810743596075876398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827461) (lf 105014501302310) (lf 827461) (lf 827461)) (node (lf 3359007) (lf 765693305882492948) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4899086345) (lf 3277149) (lf 8707854085975643488294) (lf 4899086345)) (node (lf 16040452267) (lf 1135019265948090384) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998050958) (lf 1080962874669400116) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723052) (lf 1062954526829281322) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 44531361882121) (lf 89619862323216) (lf 990899676335603772) (lf 44531361882121)) (node (lf 65424767508531) (lf 927847081589604376) (lf 65424767508531) (lf 65424767508531)) (node (lf 5839167561) (lf 963875879145603136) (lf 5839167561) (lf 5839167561)) (node (lf 8389615675) (lf 1098999268176199772) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 1008908582051905594) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 7084387479601361141788) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 131955086524528) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 6789068428839538032652) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830173) (lf 1135039058432458864) (lf 6509830173) (lf 6509830173)) (node (lf 8486430125394151096454) (lf 963865983540953134) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 945860934235734024) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 891794094777925652) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 9002956945263654748180) (lf 1138823)) (node (lf 3154436103) (lf 7084252365015470014480) (lf 3154436103) (lf 3154436103)) (node (lf 12175328519692063694914) (lf 9297996781644673400884) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 990896930777956364) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3408241) (lf 828760193340211250) (lf 11476885643)) (node (lf 11289920815357227335731) (lf 810733698323546136) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 102157552558725185994768402) (lf 1080963974181027894) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 990896933730746424) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 131952334995480) (lf 9003074065242245660740) (lf 14161191059)) (node (lf 31339772813337) (lf 138552156323864) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792315561036808216) (lf 1080976074177642568) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 68726792364093) (lf 747672310303211528) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127537679366701088780) (lf 1135014321366990912) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 927853683893977116) (lf 1564847) (lf 1564847)) (node (lf 140752589668512) (lf 1008923970718318676) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227907) (lf 828739302619283468) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 801731998506172454) (lf 4630618117)) (node (lf 1400875) (lf 7084369458605781860368) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 112162266316852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726093) (lf 1062954525352886292) (lf 15906726093) (lf 15906726093))) (node (node (lf 86321394720901) (lf 3539321) (lf 909828284765143096) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 1008901980485435416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995625029) (lf 9298086856935755857978) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434528969722038816768052) (lf 945863686705791044) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371454885892) (lf 89620667629596) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023577) (lf 1080981565829988376) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 9298140907827865796680) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910172) (lf 828737103596027912) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990878240020267148) (lf 113260637093966) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 85769960718364) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1008923972329013334) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 1098955282677628940) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3293523) (lf 1098969576328626214) (lf 11208302727)) (node (lf 1941645) (lf 900799095949033488) (lf 1941645) (lf 1941645)) (node (lf 1062970472097415308) (lf 1080962874132299828) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194343) (lf 990896932522786854) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154239495) (lf 105564055560256) (lf 945857082321141816) (lf 3154239495)) (node (lf 101716973740181) (lf 927841584031383576) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 112163071623232) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1098989372571549770) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 107214598209590) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 7084360458003596869660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977997) (lf 138552156323924) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105567) (lf 8707745983091911983112) (lf 2105567) (lf 2105567))) (node (node (lf 1269911) (lf 117660831383638) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 837765193840148526) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443613413) (lf 666607518017028104) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 7231925398996240449556) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110510650499205) (lf 3375457) (lf 9002812842170206535722) (lf 110510650499205)) (node (lf 8781505959233624260750) (lf 927820696129224720) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 7600923349557583544374) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657395039200706640) (lf 882810542271004722) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 10035389081661512728584) (lf 95668450738200) (lf 111056043720764) (lf 10035389081661512728584)) (node (lf 93696104730989123407757334) (lf 1080969471201902616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967255) (lf 1135012667535818816) (lf 8120967255) (lf 8120967255)) (node (lf 16980599003) (lf 5460866824533992112136) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 112163072270400) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 8855274910680699322396) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 981897974504915022) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 9002677717688710758412) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346513) (lf 783705503086870544) (lf 4362346513) (lf 4362346513)) (node (lf 44535120453701) (lf 95665565368366) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175112393) (lf 1062924286098661384) (lf 16175112393) (lf 16175112393)) (node (lf 3162419) (lf 990873288056471572) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 882786896194338836) (lf 155653)) (node (lf 15100813469) (lf 112159849906192) (lf 15100813469) (lf 15100813469)) (node (lf 4899528713) (lf 1008901982096457774) (lf 4899528713) (lf 4899528713)) (node (lf 16108011720) (lf 860280996711710732) (lf 16108011720) (lf 16108011720))) (node (node (lf 109960827576454) (lf 3162467) (lf 8707691958588081111082) (lf 109960827576454)) (node (lf 16174817455) (lf 1080943082922999824) (lf 16174817455) (lf 16174817455)) (node (lf 62128917192777) (lf 900819986669961270) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248952557) (lf 1062954527366152242) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805715085) (lf 107215269134360) (lf 1098993765584617532) (lf 10805715085)) (node (lf 135802102669479) (lf 963880277192015896) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510256201) (lf 981890279936835648) (lf 6510256201) (lf 6510256201)) (node (lf 16846250171) (lf 8117197971152999383048) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 105558753960000) (lf 14698111115) (lf 14698111115)) (node (lf 11658900736126696767540) (lf 7600923335263932383260) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1843423) (lf 8265105228598277226574) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 7231871351402665394188) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335435) (lf 3293509) (lf 765703200144965670) (lf 1335435)) (node (lf 127005338427527) (lf 7379481334988652527632) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416455883) (lf 7896071253637961613364) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444023324234301610) (lf 860280997248581652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 3424627) (lf 1098976173398392882) (lf 9887580933094851559428)) (node (lf 100617462112403) (lf 927827290380009496) (lf 100617462112403) (lf 100617462112403)) (node (lf 133605092909203) (lf 864793388674187322) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 6375997500) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 810737553593761820) (lf 990907372917112912) (lf 14161436819)) (node (lf 3825655833) (lf 1080977167783411736) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825607806998102042) (lf 9298086864632337252424) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792886373586534460) (lf 7231889363602151653384) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86322065875085) (lf 109964249989192) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601568) (lf 112160655999004) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 1080983764853276756) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 882782497342455820) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 7231952430489609371686) (lf 10000343173)) (node (lf 1342130966160039946) (lf 837748703581650960) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 130306960629963) (lf 1135019268364009524) (lf 130306960629963) (lf 130306960629963)) (node (lf 16980484325) (lf 860280998456541222) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758505101) (lf 3416479) (lf 1098979471933276216) (lf 13758505101)) (node (lf 64325524299827) (lf 112162266054680) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158293) (lf 981886981401952314) (lf 64327135158293) (lf 64327135158293)) (node (lf 138554908754148) (lf 1062957271447494724) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771907383428) (lf 95668451344430) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897460) (lf 1080987063388209176) (lf 105565532897460) (lf 105565532897460)) (node (lf 68725718605909) (lf 963883583645859918) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 882780298319200264) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 117658683621460) (lf 221207) (lf 221207)) (node (lf 11953940559313576148996) (lf 8265123215508996046876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 1008926171352268890) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 7748380189865518874644) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 9002893904764476096550) (lf 13355901063)) (node (lf 61026049810447) (lf 927853683088670736) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929432590) (lf 963869284357554228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 105014769451050) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 819744752043212816) (lf 8707809059874974351416) (lf 11745222795)) (node (lf 134152768102578) (lf 864793387331960856) (lf 134152768102578) (lf 134152768102578)) (node (lf 118211661586583) (lf 1135019269169315904) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147509) (lf 134148203995216) (lf 8121147509) (lf 8121147509))) (node (node (lf 1677910025) (lf 1135007172595253302) (lf 1677910025) (lf 1677910025)) (node (lf 855786745484361882) (lf 7896017197248293535772) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103053766813) (lf 1135024767532761174) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 945830694042075144) (lf 2056383) (lf 2056383))) (node (node (lf 1564823) (lf 1080987068958376032) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 900815588623450158) (lf 127007486189767) (lf 127007486189767)) (node (lf 6912794663) (lf 882780300131205128) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 7453313349478921994260) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 9002893894868871446548) (lf 155659)) (node (lf 1008911880453062800) (lf 981863889643962384) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436416009) (lf 918834391621746740) (lf 5436416009) (lf 5436416009)) (node (lf 7315742795) (lf 882810539720867852) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033271307) (lf 3178861) (lf 1062942977796046890) (lf 5033271307)) (node (lf 131954281660560) (lf 8265123208911926280208) (lf 131954281660560) (lf 131954281660560)) (node (lf 12396716473473078771784) (lf 1135019268498227254) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8255348851) (lf 882806688410271800) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422724115) (lf 13691805720) (lf 9002920942854914785348) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 113263388508184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704851481) (lf 9298239982621621616704) (lf 5704851481) (lf 5704851481)) (node (lf 68727732084845) (lf 7231790284410349322248) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944730714125) (lf 981891934036115520) (lf 15944730714125) (lf 15944730714125)) (node (lf 532543) (lf 864776898415689756) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 981897976518230094) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 9002758782482003574796) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7748398214159633039398) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 918833289694183440) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221707) (lf 9298023803242437673012) (lf 120410282221707) (lf 120410282221707)) (node (lf 1639371844329750628) (lf 81370236289044) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1206980094371930116) (lf 3342709) (lf 9002920932959310135346) (lf 1206980094371930116)) (node (lf 102816619585683) (lf 85769960259608) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089988771729391762) (lf 9298023806540972556346) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329415221) (lf 129755190755388) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004497941) (lf 112161126055964) (lf 1099008059235991632) (lf 29139004497941)) (node (lf 35737953542169) (lf 119852807913496) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733373595) (lf 1080973869248577608) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719085) (lf 7231925392399170682888) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506840682645) (lf 117661435715670) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231119008) (lf 8043708243428550230044) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990885) (lf 131949449314388) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 8117450174931155845132) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3260753) (lf 8707691956389057855526) (lf 13221666949)) (node (lf 15772016811) (lf 7600923328666862616592) (lf 15772016811) (lf 15772016811)) (node (lf 121509793800333) (lf 8265069185507607035956) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 105014501015590) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 3383707) (lf 8117450199120411656248) (lf 7526974222789667537028)) (node (lf 4094107701) (lf 981883680853491736) (lf 4094107701) (lf 4094107701)) (node (lf 7852433477) (lf 1135009369001230394) (lf 7852433477) (lf 7852433477)) (node (lf 1135041812513980596) (lf 108864469598278) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966516703364) (lf 98966985932852) (lf 98966516703364) (lf 98966516703364)) (node (lf 1531963) (lf 1135039055815114776) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 113263388852302) (lf 53332555767837) (lf 53332555767837)) (node (lf 974959) (lf 945830694041911304) (lf 974959) (lf 974959))) (node (node (lf 778263) (lf 123158389325908) (lf 778263) (lf 778263)) (node (lf 112713432342661) (lf 1134992876326813724) (lf 112713432342661) (lf 112713432342661)) (node (lf 893029) (lf 1080987063925211232) (lf 893029) (lf 893029)) (node (lf 3473693) (lf 6567806583544469602324) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1140924423) (lf 3539291) (lf 1062940778772955174) (lf 1140924423)) (node (lf 11142328850567594819598) (lf 1008918476381487120) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532684431) (lf 8855446060660679245876) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 93464864358442) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 112161125957648) (lf 909834881834975292) (lf 13892968591)) (node (lf 134152768102548) (lf 1135009369000722456) (lf 134152768102548) (lf 134152768102548)) (node (lf 1108007568553853078) (lf 8265069192104676802624) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 1098993770618060882) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 927843788759089210) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227823600260169882) (lf 9297969746852769595420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053652125) (lf 1080987069562355808) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958079) (lf 9002956938666584981512) (lf 1958079) (lf 1958079))) (node (node (lf 2214830105) (lf 1135030264486920288) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 112161863958574) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892551) (lf 909801897895477256) (lf 1892551) (lf 1892551)) (node (lf 3244331) (lf 8707691946493453205524) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1062930883168305172) (lf 1204357)) (node (lf 160535408967684) (lf 1134986279256260624) (lf 160535408967684) (lf 160535408967684)) (node (lf 13490495625) (lf 7084387492795500675124) (lf 13490495625) (lf 13490495625)) (node (lf 16846266603) (lf 76972189941772) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3342701) (lf 1098971775352045610) (lf 11476770955)) (node (lf 32439284424723) (lf 9298167898639304491024) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728595) (lf 1135007169977679926) (lf 1728595) (lf 1728595)) (node (lf 111830139851395719213236274) (lf 101161445752888) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10134659219) (lf 117660831105048) (lf 8117513256112264724548) (lf 10134659219)) (node (lf 1515577) (lf 123158993305624) (lf 1515577) (lf 1515577)) (node (lf 8120967193) (lf 963882483865796680) (lf 8120967193) (lf 8120967193)) (node (lf 68727329366109) (lf 9002677715489687502856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 1080971125838446656) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581247) (lf 8043681221830785957916) (lf 1581247) (lf 1581247)) (node (lf 140752589668572) (lf 1080977168320561230) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162371) (lf 9002812825677532119052) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 801731997163995174) (lf 4630585349)) (node (lf 3825524745) (lf 8855247882485865283600) (lf 3825524745) (lf 3825524745)) (node (lf 8634058124478226456770) (lf 900818889574252596) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091627) (lf 81370236452884) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537246859) (lf 3449251) (lf 9003074055346641010738) (lf 10537246859)) (node (lf 8929061901273753084066) (lf 112161863352344) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5704933445) (lf 1080976073238118458) (lf 5704933445) (lf 5704933445)) (node (lf 68727329169461) (lf 909834889686761540) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83417800140907063963435012) (lf 981874339434151964) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119897) (lf 138546787287064) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191345281055680184474) (lf 963880279473832008) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 7231952413996934955016) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117288054694580748428) (lf 13691543672) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 981870486714220572) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 981902374564741206) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 909804095912099852) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3195219) (lf 91264834306086) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 9298023783451228373008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 990904631520952460) (lf 963869282075836468) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449927727) (lf 909832139229970470) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154255887) (lf 3539327) (lf 8707755016679445807160) (lf 3154255887)) (node (lf 7852236853) (lf 1135006070465789976) (lf 7852236853) (lf 7852236853)) (node (lf 51132995510293) (lf 900825486644019264) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 1062958370959122502) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838659591) (lf 837769597188259894) (lf 5838659591) (lf 5838659591)) (node (lf 32439015923739) (lf 783712102706954268) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839366271999406669852) (lf 123158993305684) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105595) (lf 7305793433487435923464) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 138549404860500) (lf 1319063) (lf 1319063)) (node (lf 1026930679425286276) (lf 810743598491795502) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941733) (lf 120959097626716) (lf 1941733) (lf 1941733)) (node (lf 3408159) (lf 9002776801278559600660) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4899151881) (lf 3293533) (lf 9003001991155533185062) (lf 4899151881)) (node (lf 11745419407) (lf 927820693713305616) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998018190) (lf 1135006070466347060) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657386792662171728) (lf 1098983323848310826) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10035172900632860393480) (lf 1134996725959720976) (lf 1062957271447273532) (lf 10035172900632860393480)) (node (lf 65424633258007) (lf 105558753935384) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120885333) (lf 1008911876090396736) (lf 8120885333) (lf 8120885333)) (node (lf 8255135803) (lf 1098999263142862940) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 1080966176089964602) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 7379535384781250838556) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811278492) (lf 1135039061183922288) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658067569) (lf 666609714691473420) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214797329) (lf 138549404860536) (lf 2214797329) (lf 2214797329)) (node (lf 8486466154191170060422) (lf 981880382318870574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 945830694914506760) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 909808493555843092) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 9003001981259928535060) (lf 1204359)) (node (lf 30239724199943) (lf 7379400270195359711248) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175256455500754599946) (lf 7379562419573154644020) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 1062954524816015372) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 3457393) (lf 8707691962986127622194) (lf 13624369291)) (node (lf 11289920813158069854226) (lf 837755296490422296) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 102158438002440724053245970) (lf 1135007169977974838) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 1062954527768805432) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 131954482479128) (lf 1062958370958999622) (lf 12013723795)) (node (lf 66524279136309) (lf 113255335444504) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 112163608789064) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 8707610875103090622472) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280084) (lf 112163609141320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 112160655704092) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1080981565829988436) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 7748461250260765179916) (lf 3252619) (lf 3252619)))) (node (node (node (lf 172037) (lf 3342667) (lf 8117369124431514189862) (lf 172037)) (node (lf 32438747488267) (lf 819734302656217104) (lf 32438747488267) (lf 32438747488267)) (node (lf 8634058124478159274122) (lf 963882482523619380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091597) (lf 1062930883168428052) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731940485) (lf 3187075) (lf 101160438956088) (lf 9731940485)) (node (lf 1482805) (lf 95665565057048) (lf 1482805) (lf 1482805)) (node (lf 64327672045651) (lf 102262635135034) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676543674628493180980) (lf 945863680263340100) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371656237060) (lf 107212853674012) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120639513) (lf 117655797940248) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 1008916275747618888) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 7748461248061741924360) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990879889489035404) (lf 1008919577168183374) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1728707) (lf 1134992876326518812) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 9298167937122211463254) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 6789149498030877360148) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3342675) (lf 882796791798988838) (lf 13355786375)) (node (lf 15839084684) (lf 7896107262643771342864) (lf 15839084684) (lf 15839084684)) (node (lf 1695823) (lf 98964100251700) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 1062954526560845862) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 13691543619) (lf 990893079265935416) (lf 5301985295)) (node (lf 134702591025331) (lf 100061195714584) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839151175) (lf 963882483328925760) (lf 5839151175) (lf 5839151175)) (node (lf 16577781975) (lf 1098989367538212938) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 981884785264377910) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 7379508363183486566428) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 981902380201885782) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105535) (lf 9002893888271801679880) (lf 2105535) (lf 2105535))) (node (node (lf 1269903) (lf 1008926174237950042) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 918839888777314350) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676933) (lf 860278797419986952) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 9002812830075578630164) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79174032212100) (lf 3408225) (lf 828755793951522858) (lf 79174032212100)) (node (lf 1581231) (lf 9298086833846011674640) (lf 1581231) (lf 1581231)) (node (lf 44535523123217) (lf 864791189650931766) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194349) (lf 882803389875388466) (lf 16175194349) (lf 16175194349))) (node (node (lf 10035389081661512712200) (lf 100066497314840) (lf 990902974870536252) (lf 10035389081661512712200)) (node (lf 101717107957927) (lf 105561169854488) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510272537) (lf 8265105220901695832128) (lf 6510272537) (lf 6510272537)) (node (lf 16980598971) (lf 6789032397843495747592) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 112163273834560) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 837755300651417628) (lf 68723839311925) (lf 68723839311925)) (node (lf 794719) (lf 1008919572671791182) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 6272640659568023879692) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830161) (lf 810727101253746704) (lf 6509830161) (lf 6509830161)) (node (lf 4899528773) (lf 1135002771931168814) (lf 4899528773) (lf 4899528773)) (node (lf 131956832239816) (lf 1098983321566609416) (lf 131956832239816) (lf 131956832239816)) (node (lf 3227955) (lf 1062930883168141332) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 7748515297854340235284) (lf 548869)) (node (lf 12953329809) (lf 927820693310210064) (lf 12953329809) (lf 12953329809)) (node (lf 5436416069) (lf 1135002771931463726) (lf 5436416069) (lf 5436416069)) (node (lf 16107995336) (lf 860285394758287372) (lf 16107995336) (lf 16107995336))) (node (node (lf 109960827576452) (lf 3309923) (lf 882798990016872490) (lf 109960827576452)) (node (lf 1581201) (lf 79172890951696) (lf 1581201) (lf 1581201)) (node (lf 53331750363153) (lf 112162400534582) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105585) (lf 1098983324385181746) (lf 2105585) (lf 2105585))) (node (node (lf 10805715081) (lf 109964249595928) (lf 891820483728162884) (lf 10805715081)) (node (lf 100617327796375) (lf 1008916274136809496) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967253) (lf 1008911877701107776) (lf 8120967253) (lf 8120967253)) (node (lf 16846119099) (lf 9002641686692668473352) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 107215269298240) (lf 14698373275) (lf 14698373275)) (node (lf 11658900734477227950108) (lf 864776895999770652) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827035) (lf 963883578008715342) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 7453232280287582666764) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597579) (lf 3342661) (lf 7231889380094826070054) (lf 1597579)) (node (lf 819750800901554310) (lf 783705505637187600) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509478091) (lf 8265006135112823734324) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941613) (lf 860285395295158292) (lf 1941613) (lf 1941613))) (node (node (lf 1206973497100812292) (lf 3178869) (lf 882803388868755506) (lf 1206973497100812292)) (node (lf 133602945179827) (lf 85767544340504) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605361344659) (lf 8265006138411358617658) (lf 133605361344659) (lf 133605361344659)) (node (lf 16309182643) (lf 115461539381308) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 819744752848519196) (lf 1098993765584617552) (lf 1220629)) (node (lf 8120639543) (lf 113257751363608) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 963880277192114248) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245805) (lf 765686708812726280) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572230805) (lf 113263389204558) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 1135019266753396764) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13060808272824844976194) (lf 1080987063388209236) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3293449) (lf 76971183144972) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 828753596270444582) (lf 13221568645)) (node (lf 1342130966965346314) (lf 9297996761853464100880) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 121509793849485) (lf 927840484922605620) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 860285396503117862) (lf 15906676941) (lf 15906676941))) (node (node (lf 10537246853) (lf 3506557) (lf 7305793459875714990136) (lf 10537246853)) (node (lf 3557187605) (lf 927840484519739416) (lf 3557187605) (lf 3557187605)) (node (lf 6241820741) (lf 9298167921729048674362) (lf 6241820741) (lf 6241820741)) (node (lf 1135041812513980596) (lf 1098986074036666436) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966516703378) (lf 107214061633582) (lf 98966516703378) (lf 98966516703378)) (node (lf 12416630964) (lf 123153356161048) (lf 12416630964) (lf 12416630964)) (node (lf 51133398294557) (lf 981897982155374670) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 891787497708158984) (lf 1007735) (lf 1007735))) (node (node (lf 221199) (lf 117660831105108) (lf 221199) (lf 221199)) (node (lf 97926681115941660810297348) (lf 9298167905236374257692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 9298167939321234718810) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 8117315071340380995604) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 7748542329347709157414) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 112159850397712) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131405532717255) (lf 9298122882434240004148) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 882810541734133802) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 837759150552727568) (lf 9002956965054864048184) (lf 13892706443)) (node (lf 1098979476296319124) (lf 112162668757016) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108007568553951430) (lf 927847081992372288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034805) (lf 990907379560972370) (lf 8658034805) (lf 8658034805))) (node (node (lf 1677893641) (lf 864793393975787578) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998078634) (lf 8264952078723155656732) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103322218701) (lf 1008926176989413466) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023663) (lf 990866690986868744) (lf 2023663) (lf 2023663))) (node (node (lf 1564815) (lf 123156242038880) (lf 1564815) (lf 1564815)) (node (lf 113812943986823) (lf 9298059828740921819182) (lf 113812943986823) (lf 113812943986823)) (node (lf 13208400242012120989734) (lf 891817738707189768) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424553) (lf 828743700665794580) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 9518817189505810874372) (lf 3375425) (lf 9002902902068126203924) (lf 9518817189505810874372)) (node (lf 1368227) (lf 1008885487810838544) (lf 1368227) (lf 1368227)) (node (lf 13490512069) (lf 819754093865517108) (lf 13490512069) (lf 13490512069)) (node (lf 7315742763) (lf 882782499154460684) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3244397) (lf 882798990822244394) (lf 5033517067)) (node (lf 1466419) (lf 981863891657768976) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502259728) (lf 927841586850152502) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7852679251) (lf 891817741928415288) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 113262784528408) (lf 945863679390908484) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 13690896408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120868889) (lf 1135012667536113728) (lf 8120868889) (lf 8120868889)) (node (lf 68727732019293) (lf 666607517010395144) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 33537319477269) (lf 1008911880586788928) (lf 33537319477269) (lf 33537319477269)) (node (lf 516155) (lf 9298023790048298139676) (lf 516155) (lf 516155)) (node (lf 6510321745) (lf 9298140911126400680014) (lf 6510321745) (lf 6510321745)) (node (lf 17248952513) (lf 7231889365801174908940) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3260743) (lf 8117333095634495160358) (lf 1089541)) (node (lf 8486322024707295297670) (lf 7600869285471334072336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243915) (lf 918844287226544180) (lf 129206375243915) (lf 129206375243915)) (node (lf 1639378441600868458) (lf 882810540257738772) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 86321394720907) (lf 3252619) (lf 1062947375842721842) (lf 86321394720907)) (node (lf 133603213631667) (lf 1134992876326060056) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970752647314) (lf 9298059835337991585850) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867093) (lf 129749620613180) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 927831143905607708) (lf 9003002015344788996178) (lf 46731190542357)) (node (lf 66524816023605) (lf 123151745450008) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407855819) (lf 109959216529480) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719069) (lf 801715505831755784) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682637) (lf 119860458971226) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 8265069172313467502620) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1135039055815114836) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 8707745985290935238668) (lf 3293453) (lf 3293453)))) (node (node (node (lf 882786900221427845) (lf 3293521) (lf 9002839861568947552294) (lf 882786900221427845)) (node (lf 12550758539) (lf 864770298930003984) (lf 12550758539) (lf 12550758539)) (node (lf 130305886822541) (lf 8855364995867386429492) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 882810541465698342) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3441023) (lf 8707746009480191049784) (lf 1171471)) (node (lf 3825639445) (lf 1008905279020367896) (lf 3825639445) (lf 3825639445)) (node (lf 5704818709) (lf 7600959383852160712768) (lf 5704818709) (lf 5704818709)) (node (lf 138554908639412) (lf 108858027147334) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1237015) (lf 98966986227764) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 138546787581976) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 1135020369486250062) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 990866690986704904) (lf 974943) (lf 974943))) (node (node (lf 778255) (lf 131948912214083) (lf 778255) (lf 778255)) (node (lf 1026932878649893058) (lf 6862999539014284247086) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564549) (lf 1135030259722158176) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 6789167512429386874900) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1140924421) (lf 3178845) (lf 1098969576328790054) (lf 1140924421)) (node (lf 11745452199) (lf 1080976070419546128) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998051014) (lf 1008905280631341108) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946257) (lf 945860936517435434) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7600842263877932630150) (lf 1008895936393117712) (lf 107757508788284) (lf 7600842263877932630150)) (node (lf 1499191) (lf 900825483422728216) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 927847084408291392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 1098993765584724050) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269787) (lf 102265520816186) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 7084369465202851627036) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520908) (lf 123158993502304) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9445859000902036996286) (lf 9003074032256896827400) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830097) (lf 131952335061104) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 1135019267961356334) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892519) (lf 105012487913480) (lf 1892519) (lf 1892519)) (node (lf 3260715) (lf 9002839851673342902292) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 1098959680724140052) (lf 1335429)) (node (lf 1368103) (lf 6641530507245635469328) (lf 1368103) (lf 1368103)) (node (lf 110514207752328) (lf 837768492375031860) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906726091) (lf 945860934504169484) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3285391) (lf 828760191998033970) (lf 13624254603)) (node (lf 63225878470707) (lf 1080943083460100112) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618231379) (lf 8265123229802647207990) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 945860937456959544) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 123156241842200) (lf 9002956971651933814852) (lf 10403094675)) (node (lf 35737953558581) (lf 131955086458904) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120770585) (lf 981896882375311432) (lf 8120770585) (lf 8120770585)) (node (lf 68727329366077) (lf 747672308961034248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 105564055994432) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 8265042150715703230492) (lf 1564859) (lf 1564859)) (node (lf 123709958095008) (lf 1135020364117508174) (lf 123709958095008) (lf 123709958095008)) (node (lf 3187075) (lf 828739301277106188) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 7231925408891845099558) (lf 1409392645)) (node (lf 466953) (lf 810727105817378832) (lf 466953) (lf 466953)) (node (lf 8043708269824413548682) (lf 9298059832039456702516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104127639757) (lf 945837291984273428) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112710479093899) (lf 3473785) (lf 882806686598266936) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 95663149137944) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433491) (lf 112162669264954) (lf 7852433491) (lf 7852433491)) (node (lf 112434676557187077582389300) (lf 909834883244310596) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83418980840616371656237074) (lf 1008895937198424092) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362543129) (lf 981902372551442456) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 8265123239698251857992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975724) (lf 7305739390291907379208) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990879889489084564) (lf 13691805816) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1614019) (lf 1008892084881096732) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 9298140915524447191126) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 990868890010124300) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 990883183661121574) (lf 9597689991)) (node (lf 1400973) (lf 918844284810625040) (lf 1400973) (lf 1400973)) (node (lf 1062962225558880396) (lf 981883680853753908) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 105014501179430) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 89619861889040) (lf 9002902921859335503928) (lf 5301739535)) (node (lf 64325524299797) (lf 864791188308672536) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045589) (lf 9298059838636526469184) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 1098987168514957382) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 6715425576528734748700) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441861148) (lf 131955086458964) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105591) (lf 882780299124572168) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 1008923975214694486) (lf 1319055) (lf 1319055)) (node (lf 1026932878448541828) (lf 9297969756748374245422) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007269) (lf 860264503768612872) (lf 2007269) (lf 2007269)) (node (lf 3440927) (lf 6789203541226405904404) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760533807327459983364) (lf 3342685) (lf 9003074048749571244070) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 7896134284241535614992) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092016033906830) (lf 7084387493895012302902) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242064) (lf 860288695843356722) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389073414974177288) (lf 89620666875928) (lf 1098986069003108412) (lf 10035389073414974177288)) (node (lf 93696104730989123407855654) (lf 963875879145439256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167513) (lf 1080969471202066496) (lf 5839167513) (lf 5839167513)) (node (lf 16980599027) (lf 1099008064269221996) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 102265521111098) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 837755298235498524) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135028616763637916) (lf 138552156323960) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067553) (lf 7231790286609372577804) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346521) (lf 138551552344184) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 1008901980485746734) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 990866691188293640) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 81369229656084) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 9003074038853966594068) (lf 1335431)) (node (lf 56628540203047) (lf 702640712344371216) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 918839889179967540) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 1098983321835044876) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624500363) (lf 3482023) (lf 9002839868166017318962) (lf 13624500363)) (node (lf 11289920815357093109778) (lf 864776894657298456) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 102158438020455122562727954) (lf 7379562422871689527354) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 1098983324787834936) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 10939727896) (lf 1098987168514834502) (lf 14161207443)) (node (lf 4362543159) (lf 963883575726948376) (lf 4362543159) (lf 4362543159)) (node (lf 51133398278219) (lf 927851480038883400) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 9002758780282980319240) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 981894680869027912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 963882480913006620) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876645) (lf 117655797940308) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 8117396131735627300876) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 8707664934791293583398) (lf 4630683653)) (node (lf 58827831894059) (lf 819734305072136208) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793849541) (lf 1008918478797406260) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980517101) (lf 1098959680724000788) (lf 16980517101) (lf 16980517101))) (node (node (lf 112709673787525) (lf 3219847) (lf 945857082320977976) (lf 112709673787525)) (node (lf 3825639475) (lf 819754091852234776) (lf 3825639475) (lf 3825639475)) (node (lf 51132995624981) (lf 1135009369000935482) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187076642734132) (lf 990899682979577924) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 99516339626131) (lf 1134996726765027356) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 1135024762163740696) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332555817045) (lf 9298167929425630068808) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609204256988) (lf 8117396129536604045320) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 270363) (lf 1008919579315667022) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 8043744272225569259548) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1080981566367072342) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 747678906030800916) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 7748515307749944885286) (lf 11208351879)) (node (lf 1433647) (lf 8043681215233716191248) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 1135006070466052148) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194287) (lf 1098983323579875366) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 123156241842243) (lf 1062950674377605176) (lf 9731956875)) (node (lf 134702322573461) (lf 1008906378532012056) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839151127) (lf 1008918479602712640) (lf 5839151127) (lf 5839151127)) (node (lf 16577781943) (lf 115455096930384) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 1008906383028650038) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 918833290499489820) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890977949) (lf 1008923977966157910) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 891787498379329544) (lf 2056439) (lf 2056439))) (node (node (lf 1564827) (lf 1008926176385433690) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 864786791604420654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 860288693024784392) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 828743699323617300) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900799099506311300) (lf 3473761) (lf 7231952432688632627242) (lf 900799099506311300)) (node (lf 1433745) (lf 963849490866536464) (lf 1433745) (lf 1433745)) (node (lf 62128917192783) (lf 8265006136212335362102) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194349) (lf 97862910869554) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956877) (lf 107214597963800) (lf 120952453726268) (lf 9731956877)) (node (lf 101717107957911) (lf 1135012667535654936) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120885321) (lf 963875881427320896) (lf 8120885321) (lf 8120885321)) (node (lf 16846315739) (lf 630578718649188360) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 927847087293972544) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 9297996768450533867548) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 1080977167783460942) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 6567788564747913576460) (lf 8658034753) (lf 8658034753))) (node (node (lf 6510092321) (lf 819734300642705424) (lf 6510092321) (lf 6510092321)) (node (lf 40136939708425) (lf 8265105211006091182126) (lf 40136939708425) (lf 40136939708425)) (node (lf 16108011748) (lf 1098953083654496264) (lf 16108011748) (lf 16108011748)) (node (lf 3277107) (lf 1098959680723976212) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p34146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c4e2f786028cb7143c28384f51671196632d86590b8922ce45a88b295af0cf4193833915ad3c1606081ba9df749ec7828195032e3bea782cf1303223c1293ec5ef0bfd49ee7858eff03263d3a93cc05b24ef011403e5275a01a12e488b5267a03a4464261912e895b1a9c2564c819902499a939c179016a06ca938c7870c7e1cda937c5890dba0fa427650719f9641c42619064895b0494256526d966601c4543526b8776188c2e25269968e01c454951938096464a1b4c39706d10f5e21f83d699030cdc1928c80a4cf2b8c18f8afca4cb046c25752638032008403e5261808a051492fc01d00f9497602d822ca4b717d42f9876e997b2eec65e837119f149661de811b0959495e37e8368a4ab338c5d28371196d47363c391cc875b1e2c1d65253877a12b23d3c8790f4d49460228082a21b4424886845f2225493e10785ef045145de06a83910ca21e0424591e10cf21fce8bb87f2a49b0354136436b872e0daa925c3970dfa0daa924c17b0371491e3b986b10e3d491691c9240a487199c33185c487870ebc1e152418116091a2cdc78d0b3548fe28b8d32a47b140c27e85011a7948ee307808b22da091c91cd1710f510c5e18b92392476302c19d8c10a4770c841948c2aa4730c5c5698abf06462b0291bc7750e3d45961d9861122ca48ca91ac3970d321a741b35233811e091a918c5cb0791209643c8824a317043c01e82d9098a463c8c581388f8321e43e0522f8d0e1a043b7522d8b6616d438451518bee45423b1c7610ec60f8c237522b82660672112c7650ec2089413d44738b0a038c2395229872a1e4410583aca44f1e442cc52258f161cea911c65107260354135489b9186231444d52218ef20e8a90fc57d0f02122c2c8473f8196030405a873f00be00b290ec3af0b960f1290dc5c9006646b28b6c08b2375223e2e487170c611fae2e6888d111e22f445787eb0fbe45b48d652198b9a183c04591b1048a485e8b887dca42b1a44268810d02720a743fd87bca4231e449085213811e09123fdc8bd0ff548462c2820b0b35483e0718108a41b08dc1199044a41717442e6911aa413482488885cf225948262e485cb22250be61c882f8a40f13c427e8b0ea3ab0e348ea5205806a0f12901c3b900c203b41fb422b841e019c13b822aa4030bf48a851ff82fa05e421b51fd8b124564016817703d147ee245847f14c947e640791f7919a1fca8fac1d903ce04223e5c8c50f95474e36a91d2907f19e48bb883ea3e71be437b85c4a3e3083c11551ef812e10e28a8c20f22a147b61ca83aca3d7175c2ff51e9838e03e28f3c6fb0aca1cea8f2c1730a45478e3288678a3c3194410c826ca2ff162c076917ea3bf025c21d51dd8aca1cf28edc57d03fe47542c891d9902e22064418880a3af0e4418f91d583fe0e9a8e9c3910432194413681cb05f5474637a817506b1473e1cb8705239b19643b751cb8b0e0e5c383876ea3931a9c09282b6837b1a5c36541bb8376074c0de51b58b4e46d431851c78bca01541f051c5813616e42db85b304aa05fc01651c38dfa1dba8e0c62f237f468c3ef51bd8e2a18c28ddc03101e6029a3cec79d111e18b28dcc797103946de2d391b5911a22f444251b38e2a135c35e51b1807208528d7c60d0c5946b616a8214a357183c31651a98e2e18ba8d3c3c50c62469641091a3915e223a8d0c2d5233f1c5c35e519ba3361faa8cec6e102be0c3a41ac835233722f440e51998036004c0405197836205128cac5cf007e13641e45193889a0f5a8c8c4c5021e04ea8c7c5d105b208528c6c6e102be13aa8c5c7e10f7f225c3df414d906a22f43d4414780960f4a043c14d002a051a042c087002202128c4c5850b35460e1dd91828c6717bc1818063045918be319859f0c5d461e8c08142a30b183431851838c46027c21c5181822e04540f4517f8cd211ca89cc58b0cd211da1e8c3b707a11cfe0d281ab016a07a408a91388e7b1cf43aa873ea273083c066802d034a06ac89c514b84260b7c8a55169800e000c8b4517d8d220a728bdc58b08e520c643c8830a2f31d4c33c88cb22ef233444c5175917a20d2414c3b707ad1e5e3cb8828a2e704640a4482b800a0b14415515d876e45728b8c8bd0fd545be3cc8836a2db000c42cc60f04891e7e3cf8858a2d7112c1eb482b869e1a4414f47ff8f3e1ffa3ccc799105545a6306841ea2cf0edc1ea5165883e458e3d187f0a2c318c48afc835117a22328aec5df07ad20ee08c814a8f471e8c41d47fd8ffa1fb645787eca2b721fc3dbc89f0f6d45660ac815d0059455e0ad81570059455637d817d0a6d454e06a80faa2a3019c11643a5871a0e92367c09904e20952364c2db02320ada18dc6cf0b5a1b2218bc31706360cd418e8ad686370c5c640831b15f90c5e1978317065a2b8a8a7c5090a0e13c459e514d8966131c865514b82321a7415b514983aa076c0dc5147963235bc27e8d62a28b05e40be843aa287075c0ee81b8a27b134c25d90e6a12f44f48a19096a137426c16682bf2145450e16882bf214945063ae8755049e0daa89ec2cd227944fe3ae875502f60da284bd097227b0b54160909ea12f425c16490c4a27734642458a5688f7121423d8d48a137426c16090bca273018c0f45131809644c289bc049029544d61d784cf078544ce019803d00723bea898c44307ad) (ReplayFast.packedGroup 6 0x220c63552fd8bde4bee02d91f0a3d347a40cf52b384164aca97cc5ef23e14bde2ee83cea5eb1de41d252f38a7a156c6358c5d02e61bc4290819d098a1c7a978c17d0a714bbe3278462a5db01cc07d52eb83ba0422974c1730a924b9e3788522a5cb2dac6158ad30696021c62e8337025e15447f552b9a5724762971c4250a714b862e692dfa5424b768df8630a36746cc8ec52db884a45fa96cc06b07b2105a96bc2050ad2166296ac42525a7061c3838538a5a30f8c23852cf825e0672966c3e308ea19ee3b384ec8ceb19ec3a18674a59707c4964c78307494b1e0388ad2837b06f43b752c58f72205a961c56b25594b063c283a4a3b31e141d291d909394afe06b8462a57b175c30152bb913a19e295cc54d18b94ade32480c508b5228e40c88a2a56b08242cc52b38b324ac62b38c42a55f0cdc1cf52ad840a16623e3c7c7102d4aae0b986f1092e1482954c88111414a9e1438084a54b154462e529d8cae09b2949c5ef24b94a0e07d87bb0cf149d63cf8822a49b1bc42905231a4421662913c205231148862b48c4298cb116c22b84250ae513c62788c64a42705f4635520580ae01640f451e58f421f628edc5d50bfd13c62788c5ca3af074444451d381f219dc3ddc7bb1145473632e8474a37b175493e51b38a9631728d6c3e309d9220e3788882a34f035c07d51a1824a1a9c15c414b802200740a5518f8e3e1724390473f80921cfa8b2c3af234d454e107929ca26b0c9c8e94c81a51649d256bc5c9236523562e891a091a717248de48d1871a476a467c397252523362c3928291971be48e648c5811e45921ebc3bb07ad230e1c9924c917f2b5c64048bd8b0a489a45ac38d244122be1d7923091530ebc902489f8c22484a441c57f23c921e601e918e90d717448d6481b8f0a475a1d3c38d074d09ae1c9826a88470ecc211459183f6454a24ec57d0b210f6e1d883da87c30ec41f042fb87220bea136c39304d9099e1c98266883f0ecc20f42f787220bda134c39304d10e8e1c683a287430e341d0439f871a0e7a1e2c3af078900fe01f913487830ebc1e043c9875e0f221dac3b509390f761d883dc87bf0ec41ef4499876a1262250c3b50941126e1da849a8a4715fc29144638b06118a3ebc81b0fad206640d88188ff3206c3fc47e990361fa23ddc81b0f75074644181d08f9f220c3e748439106210a406c88310d51ee644187b88f8f220c3e3400f901a003a3f2c80d0fc91ec640687b08f4321e43d0487590f221d2427c879109d1ebe43c87ae90b721e442d489d913e22723fac89f0fe91a5645a8694914b23144614867918a219a442c8cd11091e9646687a490cb23344324807919a201a400c8cd1001225e44b88a890e7225c4394863912e218a405c897101521c64578870909722bc4254839915e20e2404c8af10111eae45787aa90c322fc4304849917e21222d3c8bd0b4d1e5645e879490a722f4429475391a21d4a445c8d50ea522264698752910f233c3a9488591961d4a34ac8a50d29179e44585e68b4f22142d347db9112169a3ecc8870b4d07463ec81d08faf1f6c0e847d38fae07423d2c7d303a1003e3d2800e8f431e84007479b8f36003a3cac795001d4a8e2e491aca4f701344144359871e0d621adc38f06b514962bf85248a4315fc29044658b06119220ec3b3083910861d9842088370ecc20d449f876a127a8b5c3b722d549ae1cb927a87ab0edc1ea459b8b0a166a1d6c39507594976107925ca3270edc8c95265842249aa92bc39724ad48ce1de9264a40317dc900521f83fa487a8eac78523a90896308923281d303a411251ff877647fa8efc3bb23bd46561d79194a54317348d851d1871e47428f7c3bb23dd471e1d891c6828f0edc0a351558aca455213dc39b04f511de2c58476a2630eec89843d3876e0f4a299c5870a650f3e1db83ce887b0eec21e4437877610da21ac3bb08691b2610986c888e3162c238446f8b1611ba23ac58b08e90c361cc830c86230e64188431387320c4a254c3bd09510db61cb836c86cf0e5c1b34365872e0d92116c20f045908a61078228845f083c11746cf84221b3a159c21305650ade10982b689630ef425844ab877a12aa113c20f044d0fd61dc83f489df162427744ed8b1213b2275c58909d50c2e1cc830a861f0e6418742bb84260aea15ac21305690ae610982b884ab084412a43f787720fda1f9c3b907e50fc61dc83f088730eec21c443b877610ea257c3bd095d139e2c484e689d31624274453b8b0e14ea29bc5870a6d14d62c385348a73161c29c5145877645122cbc5850b2d16562c285948b3316142cc528f87724a3a8c6c5892319472610991c8a33b0e648ce4633841e18ca94fc04d22b9050e022925f02851f1645a87c4a53b17bc116422b8bee08aa3eac7d503a14a6e9448fcb099e419294cc5d70bfe16d436347e7916a1f9a94bc54518b9200e45a8802a52b1c1c635529384920d92948c17b036541c61e3882511553f167e29070a2d717748b5528f80ce17dc1fb528d84261bf437b82ba81cb03a4072802c878f0ebc1e3514183064502945c4b709a2133480344ad877a12b2944c4d1099a3f027e2d2891f8a136482f5289898a13047e0528783e20dc40b8819ca50b131488a5283830a037c0f452818baa180a93fc19d0fa3206c3e8527b8dfa0d9a1eac04707a9)) (q (ReplayFast.packedGroup 6 0x8d423f8c4318de4ad406185850eba06ec8a19181021201140a451b38eb606f411a848b18de31d610285968eb71d6c6214c5d8e0a09441b54c2b808a4814016475b837a15a45b5463d808a13c6902807c837b1d6c0de84f10c7a31bc10485990f124b9463a4c19808e0f42278cc4309e2159c5b5cc6f0c7b4c0c62e44f198862dac3ad8c2b03e231d497a8817101a0dfc0de923118de13c4639828b037913c629e8235090a11fc61a8c5101c64bfc2788470837b30640de8c43146e4a5463987870c7a46ca94ac235091631bc608c7890b292f5637d92e2837b306451b875b188630ac11a856718de122c2438c73186a1e1c0de839b073217e45ea8c11068608a418f82191c95306663a8c43146e4bcc9638c6f183231cc87ec78d0b2930669798b6b0eb630ac0f892f5102e1f3c40682350906314487e80a3254a0dfc0f892ff033e4cf40b99323252a306287ecb6b254a08d42418c5125e62dac3ad8c2b03e24bd440791f7102e20343bc837f25fe45fc87e845917aa189c91193290de62312979d2c718de2dac3ad8c2b03e24bd440888a5102e1f3c406877906fe4bcc62152c796d61d6c61581f125ea205c40682350916121c240854f18e64c0461a5213901a05cc37881d109be1482782c3e708e12b4e7a8887b846641623adc2870eb628da2c5c7cb033d06f611a8951129e121c2408c3518a2310c2c5865d0c7a17e42fd91f3037a1cda3adc75b051231ca3adc23509164dca11ac23515a608044a8894f01820a1c615887b24264b0c637875b0a7a3c140dc8c43008a05dc0bc8649256e00b439e85df00f2459a909cc752426310a959c045252f46040a4522182fa157c0dc5213a42631bc11a828718562b4c0609296a42708d41438c2b15a6030410092130eb521ee11a828718562b4c06082010212450c29e887b046a2b4c0608201021248848a14ad3846a0a1c62e8c2b16d62b4c1a58087066e04bc7f352b18b5616ec3655231a5ea1de440b8811101a1f3c45292f2a3671cec39e86f718d7175c36545918ace1662156c89d0ce908d611a9231146e08d41568591188521ee637875b8f0a21ea2c8d2c318de19242b6873d08b611642ef841918ba1b2c37b869d0d361cec3ad8787227e45546398c1918d61bd40ba853f0a46487c433887c855b28dc1568c2b03f631d43bc91b318e60a045ea92c70b221edc40a936b074d4abe1028569265946ce1568c2b046a19b48d98c6f18864a5e1028569037249240be8c1918d60dcc94b90fea3670ab46158779146e07ec11a935523660dcc60c817b04920dac3838c6b0a8221ea156c235055a48c60658c42855b09f45ea828918e608d41018a37055a31d4961878b18de1e04999921f0a7a4d6462142ad851209f411a820326aa31bc3c89230846b28dc5b581ef256630ac9ba8c75046a028c12d82ad18e61e1c1408bd526761edc43f8815266231bc95881ef0e761bf460c8ad306e24aba998c78526621272156c2ad188548d61d2819f23b31f3c40b42ada5664dd411a825726f6096c63a8c2b16d6032405c82ad18de1e242b3873b0dfa3064569834b06e20cdc85e42ad8f06028c51b81ef12a2253c9bc873d23b20dc460c86fd249649ac91a873b03ba05fc15b8759055a09ea8ecca3703de4c248ec80d70a864ddc6285379814628dc29e8447243e45fc43f8c510f6e4ae606b80f8846b310c9ba8c75256630ac51b8b6b03de19249bc8c6f25720dc460c823526fb092412e487ba6d6234211ad37518ea4acc6158b6b146e07bc324937918de4ae41b88c190dfa1e145ea80d526f631cc3c393310e761274468856110f621fc63591f710ca1edc0b98591046a230c13387490cae2314291537b8cda0a329bcc7890ace1cf422d873b0bbe1bdc3655375a56630ac9ba8b6aa6ef4b6c6355375946e07bc97a881711024cd46378811114a1f3c406877906fe310c97992a521fd4ace5b5828904fa31cc5ea937518ea1e2c9bb92b318dd4dde51b87812666310c90f864926614dd651b827d17aa0a246398b6b03de1dd4999933526e748446375371a6360f1a961c78925850ab611082ad00594dbe124924aa65f05c4997536d82ee05e4016532f86f24cba991c16f02e64c8a9b5c33715a54da60be81b8a6cf1a6c92c536583d20c1c13d536380e64a0a9b0c17b24954d7e2f685c4a6bb1d5c3af873aa6b71ec444a53598196192492481b90e7605e437c935784aa09729aacc73146e2f5414687810406484c9a9d333243d4d4636c876ea69f195c231534d8d421dba9a5c65704d51f6610192488f471e8c3ec5349807602aa9a3c05d00fd4d163108254a6871c141b552138a7a150490981b8a6831bec2ae873aa67f1f7410a51d381aa19448e9533d82e20dc40cf52f586fe4bd299dc0d501f14ce61108311266f1d9c13d53358a9e1ddc24e533390fe22748f1531786fe4c5a998c53d0a861cec37d8c6aa65f1bcc1ad532d8f1a1662995c77926530e94993c721264b229440853238a7231aa990c17d25c54c7e0ff91d8a63b1e242b392b4a6371f944135319a2ae0c4298bc1f10a9e4c3a98ac7070a754c4e05e80b100594c462bc8538a61f122c8ec52bf8c9e4afa986c0d526114c2e02480cca6130e9496280f8a60f1f44464530582ea148a981c50915a54c066218c510cba4bfc23784f187c613c297fc419084a) (q (ReplayFast.packedGroup 6 0xe641cd8395027204ec0f68ca517be31f44c2817102a233e417d880503a2036c06c87a0a7831c2c9e093cb9c8e397c2eb939f057a0bcc01e82150fc61f049e293d51c9e132c9d78e5b026a464c9e553d58bae130c72c93d38d361b129d7c167099e4ebc6ee53cb9c064f2c17953c1a73e0af4179803d042a1f8c3e093c5278204ea9e7ce032797064472653c1872e0e5465283791c99391e33a939f057a0bcc01e82150fc2225c3f187c109a24f0233ac6910cea391a9e0c2f3278a0e641ca93c118f94f16087810d1cb231dc72353c1a73e0af435d803d027239141948e4aa6bf17641e74e4587320e541a44c77872e0e645ecc1250d4e0aea4b4c6170c950f4e20a804707a51c4e2ec8711809620a233ac39707321a2434782bb024a3962179ce23273e0af41cb839905e6391c16d82df0232392c72f82bb0ba21a2433a896917b208543f088970e221c4c35d4bd9805e00e401980411c0637749ea8e4e92d30e5c1cc811905761a9c72c939f05be12dc72f471387320e543578c7d06522bd2388c3970732046415d8689273e0b7c72f85d105b6392c15e86e90d6d19d61798e47273e0b7c16d93ca85e739349cf82bd1ba60e5c1c5839907360e5433a8e5d0b9a25a4701803925421f743ef91712346328431893c10c5a223c38887131c8a19b472f828d05c203c472593d318ee2f6417993ce9943183c9e28e4492d3393433a939f072e0e641ca82571c8a0d3c63b896905c2392c1928ae492d339747268765072e1d741ca8e5f0e6e1c5c656479da34618aa33ac2591c9a175433a8045273e0af41cb81e7072a39141a7896712d21e7465093d51c9e174c02082150fba1f848b887fb1016089412383851caa003438584490c2e47bc14f864b0d124d7c8e653d58baa105422783d2a7a3000c00282470ffa0a7a650c34f072e0e543088e55089232823cece45273e0af41cd83951c0600e40458683051a03c49e892410b3e08543ce87e2a7a3022c01c87f10f3b1ebc05346759bba00cc726939f057a19d412b825b1c8a39741a785cd0c1e08543ee87e122e21fec4058225048e0e0c1c28e55001a062c385871b053e396c34984471cb2149c2bb46759bba39349cf82bd1ba60e5c1c5839907360e54701879d18ee2f6433a8e5d04ba4a849e2823b0fc21f7c9e8880b23460e1444787110e26397c9e782e105e6392a33ac39b072e0e545ec8e031bba189c3418ca90ca247d452080f311861fcc33a479d806639341a78e450f3a03c49e982591cb94f4e9cf82bd0b9a4a849e287e30fbe1ebc8d180ad06f218c29e8d39f057a4a843ef91a30b9a18b23cece4d069e39149cf82bd07360e5412c8e5d0b9a4f14950828d0fbe19b43ce53cf8ca209a49e6c7f911154f2e7268e4b1cbe1d943ae8399072a397439b871719060c9457f53c98d3a0ad260dc37118354f1e04580aaa78b0e5c1cd86090c1a095404f8e54a7871c2c36653c1869e4efe3079240a77b1eac3ef53bb836244da9dcc73306354ede34d87330d992d665ad8b5906e62db29dac5df07a94ece2f683f4a74b1a4c08983b4a74701149d0c11b02914e7e1cb8399072a4e949d18e47056a4724963939f0d3a39647118c0b1cbe462c19b93a0a763225c3f053a387320e549d193a51c9a0e641ca8c0b072e30243b2875d069e0dcc1b88e4518262d5c12c873b0ada30329d7ce4f275b10549d653a587320e541a093a4a7531f9410a53a5a74a0e549d48e4aa75b17641ea53ab8d3648ca9d4c31f064a2b029d3c399072a0d029d2d39f1c8e0e641ca93a3857e4e861a08e4aa73f0e5c1cc82b5258e1a7471182d91cbd4e761be88b4a7371e0c984c1fb26114e6625284eea69b1a949a653978de61c829cacfe705b243829c9c78d25694e4632884890cf14e3e104859aa71b076c29d534f81ba4d3a9c5c0c3040206e206fc0df01c200b22c8c7890b214e2696283a6a70f05c49c2c6f306b122f610588bca7071b7c18953818eee150424e537f8412462295cc1fd09024ae29bdc54f033d4dde28a84fd1b814d5615483689b5715242a38daa85f70ca40a886d505f548fe281850f1b3548f691e8b47160e13fc59c523da47a48fc6dd4505a6aa2ccc2828b0889f34ddc28984f8a6f3057c2775377a6ee34d428a8b04a6ef13ec27e8b0889f3144427c8b3ca6eb05dc0d953738a2a451a08fc123023e07a29b7cb1b0a9e2a8a9b5c5130a1234ba9aac5110a0e2c0a6cac39702f607a254bc17b06d52a4e0be842b0a7129ee53d8dcd152e12046ca4a7b94f6122c2418d9094f72a4c23f8a7aa6a719a40768474a6630af49639096a65b01340a452c183fe4b02991c17b24ad181e34e86ca8c0b18142d48606a6071dd4245854b26a547a60f787b90f9e47a2980c48b0f0215349a952ffa2b603e2979c17b26dd4b963e987c502d91b1e2ed86c6a5c7011403f52c782320aca952c15f09d94a5621681850a7131ce2128c72a4631f5c42251b385720c3a639c7550eb214e4637c1dd22f53146983819e98874c1c38f4c3583ba14e25b5c0a7146f1ec4413475b8f421fc211ac1bb228606e494a8108837b06f43ad823516d62546102932c846b31cc3ad81bd236628dc10082350b2e31ba4a7c05d24a108d69188c51037a08043ad823512a2253c2428c43186a030c90781bb03724a56022807926d948c60de82010eb6) (ReplayFast.packedGroup 6 0x38a63bf83a69bfb16ac2dd86c49be70e5c1cc83951812302c1b88b56994b0de46524de3a346223a63bc28f026a31dc2e985d11d7d31de09a8ee71bc637cc7148c771c3e37f49cf4c779bc63b9c6f98e291c02010416c8c771d6a385a714ce971c513aee3f288789d2f31dc09a8ebb098613647768dfd04623a5a75dce451d754f0602193d6a58f005401180cc9d8f0fe40424ebb808204d41cd83950462096c1468e9d04ae19b4731860f079246943164e299cae39147144df39cae378c7738135046637cc70081031bb137ce0208c771be6385c7048dfd1c3e0b6475acec710f137f61cb83991d6937ce09a82331bfa0b646f94dfd820637f275ac69d05ba0ad26fec399072a377c6fe82dd068537ce09a8233008231dc10a81031d8e37ca6f1cee7051e04d47068e2f1d763ad41198de29d8f1a3c262810f0fba1f8c3f088530f82225c1da81390a061aea75fd3c11d8e0b747454de38206378a75dc2bd05b24f0275ac25b1d863a8401e8c771d760e5c1cc82150fba1f8c3f087df22e21f0444b91a3233e3b1c34e82bb002a008c963818b032a033475f84471d6a501c733c2571ccd501e307863106f20892963c10f097204ea8cfc4c50d1e467a773c135072e0e6496382db1dce3a2e1188e8aa7c3087c11f85a69dcf0e641cb92c705b604d4773939f84623822773c399072e4b1c16d93e10232452c63b828f1dce4e7c1cc8395280e22fc7445407808221ac3f18825078e0fe49f5c5ad0b6a180a9cfc13504624faa8cbc39707364e7a779c049232d3b9e0248ef30092130426991971dcd3bce77684bb232e3bcaa02c4c11d2d500e021810300fd50061cb839b0c324e7a9ffc39b27fb0e5414653fba37e18b29fcc0c505194f461a793d09c27381472e8e12a7ef45bc20f53f58022459a9f9c39b072a47d414653f18d36494a9f7c10f02714fb638d93daa7d70e6474f914b1ced3b361ff84091d994fa62dd8254a337466c1e247d390061f4a9f3c5b30c954f9617693e105c94f8e1a482e2a7c30e5c1cc93df82320aea649c31f19254f762ed87330d894f66008801d02914f261cb83990736089c00e82bb0b6a08a29e2c2b5056616d400e822ea7830e5c1cc8ec7279239ea9cfc09504a9451e04580a69d371e5c40e88a89cbb0e5c1cd8e5b8c46027c12a4e599c9e357c9b98b10826b328409a4e5787320e5445f4e558c22107a729c0151051393e26d914709f6140c58a4e4d8f3e20ba711c9ff0646280a701c85b0fc537762fb8067045d29de26e845f14ed32861cc839b249d19d677986e91d3504d609a8e23278a393c33a804d10524f142ec8e4e8ceb4f1472786750072380c2278e5d0b9a32847269161278a393c33a80391c06113c72e8ca103be4f043b284430a7239540198ddd0006395c72d81351c46107c210845f0a3e394c72c8411246616b41ea4675a78a393c9cf8e5d089e4f1472785dd07360e54341828d0cea47d29cfd3c51c9e4e7c15e93d91c06110c72a8e4d27b7173410a91bf230939369e08e4d1cb54f6665085cd2782396c9cf82bd25421f7c8d186311c9b1c6c72653d780fe4f5600d80cca79f0f249d48826a78304d4711939f057a395c9e793c11c9d4f3e09a8e231c96395c09a8e23273e0af49e28e4f009a45ac21f844d1cba395470185cd194200e4950808d27971f743f187df22ea1ebc8d1841f014e120c31653c59cae04d4711939f057a4f062e98041042a1f8c41283c507f20fec2048e53129e377272fd1d90339392e2ec927a87171f8c3d780aa836b149c8ef4135836a04d42688e5e826b06d409a838a930b01741fa42f3811e18442104135a78a4e7c15e82f3007a26143f187c1026a06d42678e4f1ba64f3a33ac41507a90f4e04680aa85e739140b48e4a836b4f140da8e5b130a1f8444b939f057a00f43f187c102760f4c33a8e5f2782397465087df23460bcc726837f0c6119d6179939f057a19d435e837f1c994f0601e93c5273e0af40da8e5b130a1f8c3e0813b05e60e5c3998e4d275f0dc41bf8cbe87a700f49e2939f057a06d472d89850fc61f0409c85c70ba617347278e5d08960f4c0b38ddc930b00f49cf82bd042a171c2e985cd1c9e39749d7844b07a506d60da8e5f10f24f1401e939f057a26120dac1b5275d26163f187c1130a04ea9d7cddd07320e5411b83491c95391e15e8214836b00f49cf82bd036a393c2e98e470fc60852723c5d3007a20941e441b58bbe011c29e81270eda079c3ae81d903be0f5441484110b32394c72b84750b1e35f422f8e550886380c0da8193176d374e2ef9192900b111c06647a18fc2225c35b42fb889e20a2179c2f3024e0e5417d85c70ba6393c3d088051ba62e1c0ec81df036d374e0ec81df072a464c0d98b86900b1e8417d85cd1cba174c72782f3072a261472d844b19b51e8617d85cd1cba174472f82f30f4220143998e5b130b065472648058316173472e85d31c9e0bcc3ae81d9100a396c22591890af120162e68e5d0ba6393c1ca81930aa233942278e028f430bec2e98e4f0b8e0bcc09387a103b2077c0d99193036d1e861798395275e2a7a1c5c4cb1cb50bee179803d273e0af410a87e30fc2202c7238e5f27820bec9e5838b071239321c5d39f057a00f410a87df234639340ca8e5b0e663974650863085f71f049e2803d273e0af46e983970716)))) (q (q (ReplayFast.packedGroup 6 0x515e2e185c122b200b41f584ec846b080411a54558852039c23852a58dc24a92a29c5e90bd61dbaa28c69d05ba1b2a738c5ef1ce1051e2ec814685f31b5417c544f84923ac2a26c55f12a1512e0be8536a8931d9c3b086a90cb1511e30985d50b8951162b184aea88701840f45441a88229b423e8d48a883121c23c8a64a87f50fc243848514dd50fe53684891ad933b6676847d19a550f61cf91f9118550ee10080e103d124569a682b89227244c48a85c4a87307c40fd81f713f150de43888569b7715f42c08dba96b72d6ca1b8c23025a2bd2a1bc133025e2b025adca9f16b604c45c3514fa29e2d1c8a784f71b7550d633085c4a867156c2128c730b32074c0eb85390ec245ea97fc0d509164bfc90f48d18f0a2342232c0d70906193c23254318d3a1b12a17c09d0a5a10eaa16c2010186483aa15c20323d950a6327918aa84b05cca12542783e60672a12c1f3033d4cf60f8933ca8470c8c1908b46a843150458d541f896636625dacbb5176d505e0219416a83b35fc6d384811509506e00083c6913f21e490b889e906320c43f1541987f2459a35dc4c50d75505e02d9406a82b0bf415b801d1c75504e01e8138a8231e74410540f85c206c4043540d85b645caa05c2db023250260248148a80f040c03e4c63a80e318c567540789f6145456554018096459a9f1c19701554f86051825ca7af117c9db4a37879228dc0555231808a497c0a442998d3a0b7c14c4463a462118a9e7c11905714f2e0518454a7871a7408c82df05714ede02a85e507bd0bee02585dd05f54e7e41c841ea47f145491f53798c1a147c20d534b889e4a7a994c44b25d7177493d52a98b7612c291ac09f0c4610f28e1c47f162d465e06e934aa2c307cc8b0849c90c3146c430881ea3231e0c32781fb09063bde77b83a6a3171e04245921f22c34aa433c4f01814e1eac3cd4ef7a5762052776c1ff0f0a1bc42a0837d273a3bae992871e98c7140c6314ec3823612aa75fc61708693aee3bb8724976b2ef42a08bb49d631c1c0c3836a95cb0dfc1bc8ae49d5b1de437893289d531e1c8e14e8383a64baa42dc7c110b63a0a753c5ef1c753a86046860d27951efe2f683f28f5b1efc3d64e978ba23a1616c84c50d1e043c75d885d115a0ed435d850323153a0e09c850307693a0630b84389cf72c3c73cc5151aa939de311843a9ce309bc8f84e6f811a029a735c56f02fa15e2733c56f0af239960be853a883f0234306841e91570b5c8cf819111561f048c84e3b85fa08b2717c6fd0e6d38ae0b3918a9c07380c43c4e278ebe1d5c712c6c30e6d387604e809f06d5386e3709378901302343069161083d0e1e10a838710121f7a70bc03900663c02709c24f03060d92706c11305820a7c36382149c0b00f41a7810d048e1fbc8b887ff0fba0a7c2d082149c030b7c3034c17981e4e7c09a4c0f85c24e9a5f1c69b17a7149c9194b538082174c1e447db8ba6010410a46c78ff61f72120d2f50f4a203a10fc1f12469087663b821d1cf23a847158e0b0082174c16382150fc6209410f8ead115e090412b8e64848338ac26c8eb109863a9c34d821f1d5a01042e98e79058e08543ef91a30c1e1f6c318421f8082174c73c8e2b058e08543ee83af2802399410f82410986135426c8ea71d523bb475842998e661b1a120c135072e0e641cd8c0f182e2f4c14b93e0843f0e641ca93e2843b31dc0ec81df048238347038e01036601042e982c1021a08543ee87e30fc21f7c3f287fb0f82202c8d1821f05d6087414f8689053238742ed93dd0d8a386c3858195070d0a663fd810d053e1a248b882991c2646143edc70b068b175c362421d821a0ebc1cc839b072a0d3c7028e13068a04ec26184d51c2e386c34d93dd1c3a46141b98b53043a2dba1a2c34f1c26381408683af07320e6c1ca819506f20dc470d91851c3a1ccc6418be3043b0a5c09a83970736087210fc1351be60bc49d38e08843b087c10e87db0f2a18240448254848331dc1208e2f007a39ec160825b1d86173410a87dd22e21fec7338299821a04d41a7860f1cde0a62120c0410ba60d1415e82eb042a1f8c3ef8825234609047138e250792130c26a8e811d061a6c2eb8e850d89389602085d3057a08543f188251cd60f22120c0410ba60af410a87dd0ff645c473b8e710482095c7124241869e38ec12182410b4a39ce006829e9c770d3c12d8e3b0c1e3a5c123800d053139c602085d3057a08543ee87fb22e204d40868e6b069e0a6414f85a51cdf08641214e6b8082174c15e82150fbe468c12b84d50986174c7378e710d36175c362870b0e6639cc31886090c1a06d47354e77857a395e2e98bcf80824f3a1a2c397068a2f3c71382c1182e0d3c75f4bcf872e0e541698c1718460dc45b180cb18750d161cc8395179e395c1a28e769d0b1c2c3998e851dcf183c3184bcf85822f3c75f84c309b2135477b85d300824f0c77582150fbe468c7734ef7a80239d47378e711ddb176c9db4eeb9dee3bac739869b1dda465a773c60d1dcd4f0e9e18e5d232e4ac476d53c39cea39bc7388e6b0d3606d4776c5ab0d953b9e318870b04ae0c6c73a4ebf8ba601047129401232e38ec30485ab0b7608543ef91a3111e18c49e18e40979f0b0409a839707320e6c5e74eb5903222ea5e7c34f179e086460441b5888e06d274bc2190269) (ReplayFast.packedGroup 6 0x51e2823c9b1090a26ca78dd047046e3c6a823d04704663cea78dc2311e352b6ea938d1c938b453c4e249d186462b6a4e2c9d1139613ec4e246a78d4e5432aa0c03d1e1954fe2e5920aaa7b344c580850f1a3913fe2608e5689e713cc27f4d27811e0b0a663ccc71a4d54d63b087590e7553b62a18d52a8f305c410f4c7b865231ea582cb051add34d637a852299eb51e467a95349a4f349ca764b05962a143c6aa44ff89fe2c1469784f71a69508e0ff936b83ee245a967d423259e0cec56f5019a032130480445058a0a4dac5838b2f0a162d1aa9dc783074d54d6a9a8af8aa7311fc68846778f0619daa9bc119028954d62838af4aa67453c67c8cf515e954c63c18672aa5f059c7ef4d9f9b3e13f4599552d8f0619cc45192c8aa57005c01482132a29196e91f865b16572cac597552983aa078c08455278a2a2c02663cd2703ee07c45544b79998e0dcc1bf8b78998f331c1b88bc6aa4b031422b548b8de205cc2a48520a6230aec17552cfa846326291ec1812621333691e8d7296fb33341b9837f16f933365e683711999333e2f8948a9953286452a476b8eda1dac30e8255195202640f441c585f207141ac4a418902333a50dc551259d286650c8a1b06f22902a91d26f0b8954861f184ee971f0dd41bb8b8eaa3f157c978551d8086033250cc37306fe2862a8dc2d3202d54660fb81ed1435545e309864aaa2b051417155138c924892a88c6450b89543e452871ca98719841f194c2aa1b049425747358aba1cd2a85d113223e0ffc7b55509a882295aa6ec2a329ba0da2712ce252311388e021807e94775424711833b065228eaa84ca5314260c8451f55078ec21d6439b4a7d88f229f2676cced14a14dae282936b0a2e143c6954c0189fa30025ffc5150a062ffaa82c017004a0332a81c3e700d14f5600893d4a2cb183c8b2550183aa0c42a7fc13f036552ae3b08767295553f636082a705c952263b6876b023a5222a7dc24f014153e63c183a29953026c65454f78efe0e8a653cb89194e0de46844cbb86e232eaa7ac2c1216153ce85182c9220531b608d814496eb0dcc5ba4b3b98da53cc59d8b44a9e714542818db8967713ec59d54f18d3a0adaa77c0e308e148f623f8d4c81c303840344d2783fe07cc0fc8a9e960b143c2818d2689ff2c0c58284f5161113ce27985010a2e14346cf44f389fe2ccc2798b3c9953187412a44f9a54a13e25c5cd0d17160de465444f989f248f2a5bd4bd296d2dfe1b7837b06fa2dfaa76caf903da2e22a75c01b04a953a66708cdf08fe3362a73c5d5298d33160b98171198951ae1be946a845f1db43b0876b0eb208baa72c093012207a2117d25b045d2cae27d8b2aa9c7170c25754e1955204cc56754df851e4742a6ec1db061d4dae9b58da90a1a34f2a6dc15f29760c4aa6cc023028933d628a850f19e94eee08c93baa9af3ac42b854d58b6a16ec33554d3865a06f20adc30f061a056c8f853078aa24c1a915c17106ea48aaa68c17b299f0a8c1b454cd841e084c18654cb91821c7aa64c5e90bfd531e2f485fca86b1994a1a54c585560da2a61d4bb1c3553060248144a97f13ac273815d07e552f61de83b909cd52ee10983bd0d4e1712a5cc2a7061d52de8ac84eca96b0dcc37994b38d5e1c7aa58c5610a715266276949909cd52be6a08d310d6630daa56cd770d663112a55c53b03b613ba5a8c131025e2d42a54c6af0d622b22983c71f260e0672a53c6b50379529609781a0a947159497854a182be0c4a5b4d4a329422da2a51c12d025e316aa50c1311771527e9528348a93b0a8c175549b83a614daa4cc159095d525e1519256a92b0a8c92b949383b60c4aa48c15105f1523e29c85330302494aa46c55d0a71447688e8f68a9170f8c3355489824207a2a43c5d70bb23d72a42c18702fe12baa41c15f0621520600e807e8f3b1e743ef511da2220ffc88e4e2583aa13b245ac1d52311219e0f8837f116906fe4338810834704b40b641a1834206fc0d14dcd8ec21d647124dbf85b2136472b400180020f12636cdcd169613f46df4c4f989e28d42408c6ca8ff04b47f7547d80c608b227fc4ff0a162caaa3dd1a1062551d6a3a8b4b1b5a14246e6547995fa341c2848cf8a8ef019c8f85475a8ea2d142838b30a8eb14542878da68a0b4dac28254738026006c04151d78daa05448eb547180b60164189546fa34a22ba056c119056d02a60568003015151b6209805d0f7d19c643f889d0ce151ae358832f218951a610081b2a8cf01741f954658d22043414f546382760034055517d821a45f2a30c5ad0b520bf471d8e0d803a0aea39fc20f0e7d38163498e0c85870b0c70253738b1a4dca8b2c5cb22c9515e36c9456a87b07eca1e53e381164f8a8cfc2d7233d22ae2e488aaa6f707cc9bd530d83f64c3290ac2cb2429511e2f49446a29f196c8a752ff83fa4bfaa12c54328493aa61cb8ea8a8bf00ec1e4545d8b9646126d5c5431b554dae28a936aa67707ec99d530f83fa4c3a955c547255547861c991e0a733174ca2e4e178082385a9c3c6d927314cd61bc93869527158c54952f583e24bd2910c20524414c860f9933497ab15845ea51558ac64c822c3c58722a9517602083c4a8b7516ca2e897906e224faa2ec37306fe24a2a2dc96713320de44954bcf8ba613545e7485981162162a2cc5270875)) (q (ReplayFast.packedGroup 6 0x3b2c7698bd31c653b2615e82d9274638ca6ffc57f0afa37fc457881d104645d4439848d1d9606d47698e618e2a154a6ffc4d309b23b4caa38e32937b49d424c484b8b0215f40b384b90a363b74429885e8fd3024404b917a891b160c2bf860d083500fe01f8ec90bb21fa46ff8ef50b0615f44de882d10961234336927d046639824dec7e91bfe00fc7648ef50b061604a4d803f1d92176477a85811e26180c73085ed238e3b5a3f4c03f275a3b2228cc047082a020201fcef5137a390c2c0857d2832507c267803f103a208c3cb88630a3614640b38dff0e9e1d142c084130dd63b5c45d91c70fd208e2a0fc9bd1c863bd42c0857d099e00fc0b48860a8333bd44de8e430b0616042be84cf007e208c40f88631092146c247816701e202146ff4ef9811a107277acef5080e3b2277ad3ad081a37fa76ec57f0b02043c24d4e21a2ea21ba4ded5d91d9201342ec94192bb23b244de8edd283e211c2c1857d091e3bd477c95d91d924eb417d8dff01e6388277ad5d91d9217644de8edd009a160c2bf85810c1a106c41b87991dea4eb4aef9166a937103caee4ef5abb23b242ec8ef4a83f160c2bf917508361074306808d1df20bec7104ef5809a50624ded5d91d9226f4777c43f1c9526f6aec8ec9009a26f46c2c5d9105126f677a95d91d9201341db85830b0215f4a0f842d08561094a4d89bd1afa36148ac84b31dde128cace9523876e0f2ca91549babb23b24026859518ea165c3aa8c6d2935507e77a95d91d9201342bf85812bc2165463a85970eae31b40ea8eef09d6507aaf0cef52bb23b242c1857f0b0215f46d98d8b1b4610a402684b31dde046c91985ad28ae459aaefc40f1bfe577676b95db80a60f72aecc5830b02174caec8dff081a576c76b80531d360f72aedd5d91bfe08cc73080670772083c20685830afe15f49cc881d103e45d44298849091e03cc71080492bb600b40448097083a3b72aedc57f0b02042c08d8eef096a126aaecc407008a160c2be9399103a207c3cb8849091e03c403e85830b02014402e83dd1dad575e34984a0853b1a4c14e55d58ada5632210c60d0841574e207843f29dd57463c0849cab9f1c5c2e4862aab9b122c2418c4caa13542468c84811a2139de04f8e7687e7019c1f955cb8eb211d2ae4c2d905923f6a515cac300e228aa1f9c5f707e5571e03a807313f9571636e84ecab8716cc2d58602a95f4d3415a4d2fa95e529c61886b11a5d529e35794a68d3f1a8c34f876eab831b643b786a309dd356e6ad8c3b0d623562adfc1ed03de2812adecb0100e2295aaddc84b104156e634c86970edd56de382862306d54bb60fd847d25d956d609f814101c94a7606e929cab67086446155118c725442ad4c1fb2b5156c61f191ad2b5f078c23a55ad9cde053420f55ab83f601c4ad4d38901f5569e1f193528fe71dec06a91e30fe64782ad2c0250875568e1bf821eab43194406a9362ab3f012cacec5d922cd566e30b843cab33514c2fe5337a66e0c4aacbc56918e956560fd83a4a79b160c1c98657279a09b2ac9d38901f156462da85fcab1f17b42fe539b89064e6a1f8c3f107ea01848bd558d8c921cf2ac5c1d703ba0304a3494ff0282037a1e8c04d07a156262fc85fb23e551ee0af92a5231a51dca3d413d803610ea09bc13d000a04daac3c5ed082618029aac5d50b6617fa8b0c78122c1329e2ee844b0c9517c61dc85f09947027c72d935500592e165c28ca306f233c25e5c37317952de65bc8ca6ab0b13649b8519f8b92467a455c0371155551e0d89546aa7f189ca9f551983ea5462a46c6fb291952e636d94b8a9230ca4a4854a38df6528aa41c6e1290551de2fb9476a70f05649c34a938e062a4a909c57f2425118e2c1846290b7043c42d536389124d8a9b2c39b26c94d662b69358ab031d843ac85e929ce560439b5583ab0a560c6715585863e0ce46455583864e31e2ac0c6c30c05539e33e94e6aaff0cdc19c8b328be317c42e24da9aafe36a4671557f86720cf4578557da34a0f0291fc4cd26e136a619b8b189b3f453c5958d9f1b512cae91f8b2aaaf7084412e5579847255de3f38812a9b7536c8c6556fa586141227cc4f9069111eeab7847b08f2352aabac47f1b02145458e466b8bd219aa945c3e325493206640928b099e12d480d5573a4661594636557183ee2c52ab7c47b1ad91f1e3e3839eaadb154c438882097b72f6c5ef837116a955ae19c8b46aad3143c58a55678a0e2c9a2f9c5f30451228e451953aaacb410c1198f32aabb5574a9d5563854649aa338c7810ce21272840c60d0c1e4202ab0c2dd06253c76ab0823704623c72ab0cf4104664132836d06d04663da2a98d16d24722162451c8a32a614b26aae92c8aabf134c1e45539aa72346aaaec8a30ced39560478e549e1b13447865527802e549a103c2070759413e11b8233209d4dc63ed85d300824dc2aaad5550691553e145954eaab73f847f784c11fd1553eaa794c8a6371f6c98d9398aab30bb4a9b82e4aaaf0bb4aaac2fd05d5554e2f991f0aaa317cc13b91f0aa9f19146e6554d89ca14eaaa5d54b09b2130c873554ba1a213148654f6d8ac20622788cf6d1e1a3c442608f149edb552c26c84c31ed9552e7ae84c51eb1552634886bcaa8f012463655458d1e1af2aa1c5d50c01549e01482132a1b0514175547986e2) (q (ReplayFast.packedGroup 6 0x45140f44593845e57640da857b0b264dfc9c782090eba047cac884ae8b2708bc01f857f0b261654547c78d0f1234e45478dcb09123722823c04518d9372e8238d288b2708bc2c9918903b2159caec81b5007e15fc2bd8d3915222a3c24495df0cba372aaefc3bd0d3e11d48bd84a9095e0fb421380290b89164e11785672bb206d401f857b0eb21d742c9878d1522047c23a84ab2bbb0fb42fe55d9807e15fc0eb91890f1a1e2469c8a9101c62a3c2448dcb9b4a37266e486af1b952a462c1857f1b1e35ea547ca81151e1abc548422f8afa15fc1178c039a6e2d042868da2845f15f42bf8da30afa15fc0da803f1ace15f42bf85831b1637ec9a98c030b0236cc9528c9713ba0ef4a2a95d903c645640ae8475079a08bc20b804504324a22aecd5c5235a1d9c36c846f2b77109c2e24e319c623af426c8e369c63130471854d988de11c43b394c783c613baa55c5810afa50dc61a549b9b7a1abc6dd4e31898a38c2a1bc5611abd31be23794ef0cba2a2c2448db8986b11bc2388761186914d629985350ec231baa0fcea125414c560c39314a83315fc2be8da2a7df16042be8d9aa7473624a198d649b1f160c2bf8d8ea5bb47cc3b74d239a461abc6925251a95611ba823ca810912369237fc6ff0e06171277cc65d22f53bce2e884bd0e320b54aa24ef181c611d276bc04d22cd3b4e72683dc9da315fc2c08d5c9d971604762c57d1abd3ade6a88d650d5e358a69dc329233a325a69ccd291a761abc69c4eaf8cba531a354ceab1cd245640a284ef023217b435485c49d57005c01481449d47004ca6c4e8da08e2682734c5eb0db21712728c57d1aa9363e6c686af1b1d38f613794769c7309fca3b4e338e2a18ba6edc5830afe376a716c04d18d9388643985549c23353c3578d4c9c1f134471c4e038076207c41a83c49bff00e44354dfb8b0615fc2c0857d1b660f8c6c54df78f124dfa0dac5d90369253e2468e211da921264248836909b00740a24847808e10449a34809809a20ea3dec57f0afa158c2b48d368aa722348c241b58baa21342a9803f129e160c2be8ec5101237dc423888d091e06d42238dfa836b37dc453888d0f7a06d46fdceb70c1a223c75141b581e216ac04b81b51d7a3bcc06680431dae01c46f24df78b5645d4429848d1d6e06d47468ebc9013154c762884d007e383c40485c71bee38c475188790fc2225c16c871709a238426fbc94f0afe15f46fb80f101e6379493085630ad215b475187171b8d37de01c85830afa123c42887e51c6520262a98ec5007e253c2c1857d1012123c42887e51ca120262a98ec5109a00fc0798de501e2021401c8e3301e6379440484131d6600e4078894f0b56171c2c185810fba3a843cb88531d6e0f7496f80511d7a5164438c01300f9202601c85ad0b8e160c26884b71c623af491985271d6e3a8440486b5254121362a9803f0afe15f476085d51d8a1c546fb8e0f109a224c44a88750fca155c950887903160af40438e30909b1754762894f0e2a171c2c1857d0c62168c438848f109a21cc2648ed490e3160c2c080f101e6379404284131d6613241ed8ed510e220b26fbc553007e3b042ea8ec51c063af438a85c70afe15f46fb8de50086095c734860f0c62224c44a88750fca155c43c818b18da38c26fbc553007e175476285c700663b0438a82571d4639a4951860f25b937b62c08d509bb720b43cb8839103a107400183c4937b01249638144903f160c2bf8ef88aa700fc4a785ad1bfe17546fb881d104e154c8ba87e5103e37ec2468041137a37b46fa8527246621e46ed481f903e21242c1857d091e208c4318071099a16042be851a826f136416c813685371a44164829a9bef171c4548dfb008248722a9c82310e6154c6fd8df709a63b522a9c4cd006a208c43988270fca154c76a92a31d55154e2bf857d1de2154c38c8eae9bff00fc4a78e3d0b5a171c2c1858124a2014402e8dff07822074411879722ea214c43983dd091a4b7c76a8ed11d963b4c5e98e2c9bff494402e80511c7a160c2c084c1273220743cb83dd1bfe3b42928d25124ee38b276ac57f0afa3982716ce3d00824e6441387e525464e6441387e510f238b271ed2512732207441387e50f2e175476a927710f238f276ac5830b02014402e83dd1da9494626680f10b8e494296fc57f0b021a3c24c52518b0615f424795bb07813bce0d88e31233e3a8a76bc02f009238c426282d927dd3a36347857f0b021284085810f1de638c24a7c407129e10047594e7d80b639c2728c0391c674a8c7514e038afe160434784bd1c0650dc24c4e038afe15f438a84bd0aa5253e2038e331d7a253c71884c51c063b724a7c4071c663af42ea8ec507f2253c6f28e7d1c1e3b5c03382331ca139f6019868f0afe16040798e7d0fba1f8c42987af094200340534e7da5420b4416482331d1a39f49008e509daf1a3c0248ed70fba486c7514ef580ba500a76bc5b10b5e15fc2c0917510a612342508eb702163b2604b802c9c67101c1fc840d1bca017471992511c6138ce43c84070baa3b14268857f0afa1f8c71988751cc23b02719c40705b2175476284d10b56171c3ee87e122ea225c2468eb7036a383c70887171d45384635e85a525bd26f62bf858109821a3c4de88ae9bff01042d685ab0b8e37fc7088ec90fb6395c75084d309b2) (ReplayFast.packedGroup 6 0x26ec1f686a909df1d7c271842887db079c0f1857b0ede13bc1dc83ed007e15f44d885d70dfd2a46a1f8d1889df13bc297846e93772684212846f07c650cc28249a18ece06d40f1846d09d9267e2d885c30d8926162a88c43143517c62ef83ce87df19941f68474836b00fc2bf857d036a267c3b383ef0d361aa427583e303aa462469b850d16810fbe3b394bd0cc200fca4c83e307de26142ef9167002e17c24c2c03f130a175ca1a499f807e11d41f183ed257926162bf857d002e267c4ee8a9126fe01fa117c4451a7106d6117917b08ea10941f183d5079e06d2253d5b90d36129a0dac47507de0fb41f1917b086210941dd803f0af615f423381b50b8a31bc253c69703ca13aa0dac57d002e06d44d8899d271e01fc548446787761a6c29385c50b2a26c21eac5d7007d08be01f85d7007e0f5434d8767297a1984332822f0b890f563b384670d5108be3b0857d045e076c0ea918913621094aa68470845f19743b3857d235a06d4a1989a10afa50cc2868916836b26c44d9899d26fe1224476403f807e06d411783d5094e26148c481d71376347c5ea917b08e20f8c7574d1f93760f544c2918903b2075c0ea822f0b2a156c25381b50af626ac4d48d2118de1d9ca1a84a309d531be37f876f22f61b6421885c493770f5411789850b2a156c2c18d4307aa261411785950aba156c68f4985894e0f5411781b5007e160c3ab8755297a34cc4c28d230b2e074c0ea85390a6e49bc27684a31376103c63749bb937617142158d429a4708bc1ea8d330b06156c6a1822f07aa156c69987891a3f00fc2c18e10930b08bc1ea8d330f1200fc2c18d5d1a3e156c6a18d23130a51b45484d1f9aba08bc1ea8d330f1a1d5401f85830b2e074c104853918de347c6bf848914e9357611783d5094e1d5c69981b5079e459c2ad80110b2e07543df84ec9a67129c6998d3d8eb21d5cad84d33836a08bc2538757297a34841ea8d2b8f1a17f2690c5b50b720fb453544a787aa08bc2c18581094e361c68bd4331ac52a2e0e481c30b0233745cf8b1106fe4bd48ec8a1a894f0f5411781b5007e160c2c084a715161abc68b8595231215740eb8d8917aa45ea68bc03f15161abc1ea822f0b0616043c493a297ab34ac6374a8b8b0616046bc822f07aa275ea198dec894f0f54117803f0b021d642ca855b0aba3ada1eacbd50b0215f41ea84a707c62ce46dd850f13ad129e5ea803f045e129c4eb8c6f07aa16042be846f08e21d9c0f191ad2956526a4ebcbd507aa16042be89d71a2e2f542c0857d1515345e5ea822f036a16042be83bd1a422f541ea85810afa275a253cbd507aa08bc0da85810afa129c68b89d7076e16042be8d219b36128c4e58a6a9a2f16042be8bd507aa129c2078a8b8d52366a4ebc3e31b35129e1ea84a7082a2a2a253c03f036a08bc5ea8d2b07aa103c23784710ece078c07380eb235a2f541db83d5045e06d42c0857d13ae50d4253802d079a357a545c03f036a08bc5ea8d2b07aa16042be8d210a6a464c93d8d17096e37d420795d301e61aa45454d2b884a20a402684c91c1e149c690c4d1096e38da68bc4b71c3106060c0802c98df133426484b71d82149c75e4bd58b0615f44eccd7d164611a62878d9087ab15f42c183d51b2215f42c18d210a1635f21eac22f036a00fc2be89d9077a0f542518469134234aca1a8a6b07da1714218917b03ba34645ea8d3f0d5e34f2535d43508de11d421881e32b8a1712234c9d9045e0f5425183bd036a11a44c283cf22ce109400b943508dd261620084071d6511a623483d5845e16042be8d331d96109453583d50bda26145484a6b8b0215f463743d58b0215f469981b50802103453583d51bd129ae0da85ed27ea0fd24ecc22f0b0215f453589d9180710946af4a91881a101c6f249d9845e06d44ec853b03ba2a3e757917a93b308bc2c0857d14d6275c4ec81b50ec21bfc2f6846e88cf1d84233938d09d529ae354846987da06d4301442983ba11a429d422f8afa10a42bf822f0b0236cc2c18d8b0d5215fc2be8dfb18051aa627484e703c61d9c23a45938402483a214c57f0b02164c2148d171b6d10a62c9822f036a00fc5478a6b0772363c1f183ed2bb217f42cd878d0cba0754102859522f613ac2bb8427085210fc3af8e691c62005c3544a8f951e2a421d1d32707452a4611784eb03aa46243c684e70b2606d401f8a9107c65772547c5830afe1d5c3b3918903ae2a3c8bd8d7a951f08bc3ab918903aa13a41dc8595244e1b7436c8593036a2a3c01f4d47a3b20e8a69cd5a50b892a3e2bf8a910aee2724add4593845e06d401f87890b2a46242b381d51da229ac27586dd0b260f8c30145938b0615fc547422f8afe160411785931a7236dc3c485950ace357269cc5810afe164c68bc03f1b6a1abc6cc4593845e164c01f8a6b07c62a442bf85830b2600fc1178a6b07c61e242ca85671a8d29ae2c1857f14d607540eb84ed0ece11d4547cd7b1b1a143c5904a6ba3121d5c3ac878909da56bc5484593845e576401f857f0b2634e4547922714d615dc2ca4a6b8afe164c01f822f2bb234e45358a8f231207640da8d170b0615fc6a34d17877a15fc2bd865d0d3e11d425484e307da26bc96e4a6b9a2e29ac2448d689a7315ec9bf82090eb21d743c48597023e2a442bb84ab095e11cc23a85bb09ca))))) (q (q (q (ReplayFast.packedGroup 6 0x11ce2af8c750ad208148c4875718d21d649c792c319d6330c2e389690c9611cc2dd946d2931330e961938f18ea15a46758b1f040a46243ab8a8d18d252f43ae80f1031616140528089198533ae01c855f18ea15a410291890eae2a346348c19271e4b0c078818b19d608543f187af015133ae2e385d3241633a636285b50bfd330e8ac94b709d60404660c05d26da13940f4450d8a1a325e2858b189833306441484110b5a5262639c03b2439029601c8215277a0292637c5d516d6192a634cc750ad226125eac039283d2eae5d584f50a1e2cfa5d5cda10a062cd24c2cbab130a358c27b8b18930b13d44c24bab961e2e6e6a885031ab12dae2d985ab0bfd2d062dc85b10bfd2ce608081e8963f16fc2d8864a952316cc2d585fc951f46348a84a8d840a02ec00991890eb231d42b4855f151a11cc21d8e770c2e0972546c2050abe46243ab80bb00f601145468a8f002a519c2da84af151613aa547ca8b09d92a3603d84f29517076c0d94a81a54a51dca4149bb854a0c2a4d0c5d90bda103c30148bba6da06ca438c1351c8a3a2a3d6c037032202aa3c7c39707320b6c159474b83ee07ec50746b1aa221cda34bc08b0f2904e63d681388ccf006c43844a796d622a2234c5dd12d10c76221804b0199071618e82910daa1bcc3b986b1038a22c43754429840a166a0e2c801100e07121f6c39b0cce1dba17cc201018206e20e4c0cb08b506d63a785df0b2e074c9e98468807f00fc2c181b50afe10a49088ceb16420be46c6403f807e175c214855f0e9e48440da803f0e96160c0e481c30e8a16043c784a719d20fb45d5455f8abe31d21f6cd891af21aac1f644a7807e1a5c34d869908521d3c90881b50d561d2c2c181c903861d1427581db0a6e157c2ad84a717351e3e2148a8b0e9f1e242ae859487db0fb458f44a799b2353c58683ed1a8511a629b87550b2910a62be8583036a2c8c2c1857d08d235f21eac561252906060c28180839b010c76441b587aa06d43ab84a7297a34f454081cd08521d642be8d210f1e1d3c74685c5086245ec0718a908e9f06d4214874f007d1e3e0da81cd085222ec01f44a7839a10a40da803f094e1e3c45dcc730e5e1b123c7c58115023b123a7c7870d89129e54085810afa06d401f85db0bbe1d140e181c90e9607346af87550d5631cc21291550a7a1cbc22b8bc11b7a028c5ea8db90f1e568c67e42f986762a3a0e6c1b5134215f42bf89bb039a0be419c8d0285f315f42bf81b51376073417c8a8d1a6d0be62bf857d0b0236cc18a87590eae0f8c2538b410d4e34ea0e6c1b50afe16042be8a811b66073469e8d36839b2a044dd81b50afe15f40e68dc70f162a3c68141cd93761d3c45d88191162200454081b50eaa15fc0e181cd0afa2a3468182f929ed2a360da857f0afa1e3c6e18489050e2a323a7c03f0d561d3c3a286ea85f34e741bf837318d22f14661913f29a20a3c17c8c96951f00fc355874f03861d1468f4a8b8d8a00fa4d0c7890852268401f49bb93762a0621481b5007e1e244d0c3d50d8913be1048596885310a427785810afe36d459b85810afe143c6cc4429950206d43aa8759007e1a6c2148425134214dc0ed87570b0215f42758d5e950306d43aa803f0d36268429b8a6b83a6165a4d0c1b5007e1d543ac869b0852109427789a11d9510a6237842922f52686a1981b5007e1cbc3c884ef0abe37b42c08a8b1ac913be0da803f0d3616b42da87590eae129c1f18d2b0a09129ea638474836b00fc0da84a7134213bc2d686990d3629aca6c83e3283210a45474a6b894e06d42bf857d1502368a2bdc12d18b113be01f85d713422ce453584a7036a15ec2be89cb09dd29ae1de83bb07724942277d4351a4229ac37f85c5086245ec0f384ef0edd2ce625381b528312a0621284a7036a39424d0c4a7036a4fba29ac5db0c95129e29a918903aa075c96684a7036a15fc69494331a25129e8c481d707de07644d081b5007e15ec24484a7286626ac4d48d570cba175c63744a78b2a26841fc80f1036a00fc2bf857b1b96354c32e8567094e0d124d0c1b50afe4dfc4d049d787c61aa24d0ca812866299a29ac1b50afe16046cc89d7036b14d459c9433134206d42c0898498a30c549144b39934206d42bf85811671300e19f92289673143c59b49858a1e2c4229ac1b5007e15fc2c0857d1b66300c4c2853517822ce436285df0bb6357c212845296731a6434d944a8a6b16042be8dbd0af615446ea85350cba56e41a245358b0215f42bf8db30e9607240e18db91abe36f4355842525aa14d4660869b06f21b1459c85df2795261601f85d713092f5629e84250ac6115c5e080a316720de46608187262a12b45ea4b3998a248da4c2c03f180606d42c0857d1b7a15fc6d986ab0e9607240e187450d8a1a6c6af84250ac64c545e08cc106f2261459c4c038afe15f42c081b51b6600fca1b8c029a47348c5e04c038afe15f42c08db30df6300a691c12f1671300e601948f0d3614d268bc18717ab1c1c1b448c9919220641d249a1836a36ec0da857f0b02345c6da43ed86fe26120dac1b503ae0fb44d09189137715fc2be8dc493430fb42bf857d1342143c5a049a1836a119e0eb918887db06d40eb9189036a26844dd83ed17aa13bc23784310dba00fc2be85d708cd347e1d38c439d6a1baa5eac9a1036a) (ReplayFast.packedGroup 6 0x251c2be86f108fe2224440889a8a6707b41dc83bb08ee0e4428a832913be26fc4f289ed0afe05cc32786f123ae221406e880f0a66250a486c9a30a2a2692015c3b707761a0c22b4027876e0eec48c890f03e6115c31380210d062472010c47f0c9e19c200cc02b0042009c00c89db0ace24344e389aa93b7276c48c89331241276e8d689cd9da627324e3c3b9077a13a40ed83bb297a1d7c29d91ad0aed244e28389208b7b16f4289851713d116f648c8511124116de4e385c10b5e16f42db891313b526de88284b521ed24f649e8569136d244628184f51221244e287891293a7274c27b8920a4273b4c4884e5f9cbe56528e1c38d2426205c97a49638a123b4a499c507122123e6a5e8757126600ac0108027003223e42b4890c9267143c4d592d71265256ea5e875707720ef445a84e88a6738a429948ff87720ef470d88ff12c6143c4ad51ad8a1e14244f48567136d466e0f881730339462e37887790e3d459e0468611048d1ff62748757116907860f0876e853f0d3c14f87fd0449456e1fd845f1b9220d420f5155859a1f6a60dc5810afe12825bfcc1b16fd2cae2459332861b0a8c186830b0ebe2caa89cc03b233621624a3c6510c9e270489c8946a27f46e41e34fa38b9618b48d288a8951b07dc19b953a93371d7c39b453384fe14ca4cac47f0ce126466ad8d3a931b1dec06b84830c9e4a0a4c3c305045926068ad921e92fb074c8f64905920a27a43c089f0920b1dec3be89e491d7080c1d6453384fa0a04299487f82661ad49834533a27226044ca864f11d6120c06b853313361dd47d18905250514ce93188eb1f46265489c89810906035c299887f132124160fa890490ff00ac010802700322a342b383b7077a3d5c7b28f670976261a299c533131a07f407d87b710fe487c29f89868a670eec1de86fb0a6615844be51398cd20ee41dd80ed08ed41c60ed81d5036d3e8e475807112093e7632e846e9da714544e94ed181da44e2765c6f125561dcc357886529953b260bb813f036d306e1bf8b5896ff2d645bf8c1a9d8b438416691029d831cc4395876e9d7b0a8c1a54eb7830653ea759c373272d3abe04e843c9d1b184c30a876e9d170fa437094da9997191c31d85c497972da4555813315a12e2e170834a951f45fc5474b7b97162f2c5bd837f19952f2e1b88bca9ce706c463a4e51827e0baa708c1590b12047c70891889c6f368c718c125231938be6d68b310a06367270cc69b095d10ce07384329c231d5c2754e0f9c1e3fc42668ffe9c1f133c26890f6995b0e046564df582b213aa6f6c78b1c5d37a686584b721a1375680684c92011372e26784cd203d372601d83c49b8f41c435e4dc5a47a15d2252c3b907d2056427584a50b89370e3c485670b2936ee05a8ea295eb082c57a485b8972216a6dcc34f1ce6091a219c43322f536de22289688a6b1ccc29a4b2589022c926dac24904f5226e0f9854309391c7611b8f4a8ce71c7444d86729b471b84a504da18a4e1a9a6c7c3e31de13636128870506d92a3e547928e9b13187c295843a9b0f1a7c2574d698b6a16b42fe4d6580a6101426e8ed309351b362ef86cc9ac71a6c6aec527095d356e16482d505b23f6269dcd3b058e0b4c8524d3b9ffe0b047ee418d81ae160c40988170f8a1ee40e8816d031a03d269bd2c501ed1f4e0a887d329212dce0b88379033d2d665ac8b7f171e2dca699c44d24f534ae2c493509a534d3415d4d1f8b5a192a67ec4832591070613a91f081fb038c96683e32a52105c22194ee81ef03dc0e080fc8faf0e440a887d696672c54596d1c316192cae0ed83688fe71de40b98549043d164606b939a88cb1b6c1888313054e0d2a105cb331a3e33f459a820b04fa0a1c5048b2f09161dec5968aa703de2adcad091e316062cac3f988a10dc2057c9528843235a0f642328b1c8417082c2c88b0e99fb33f49088b2e99fb347c5968aa70a9e1dcc1438a09091633f2690c7012989347e1448b3099fb487c999827d156d2cb65998b2d0f224b5c5874b2d9a3e2cb459741c586ee0712596c1fd04060a24598848b19fa2cd43b9827d156e19449998b0f23164e04065853d26d22cb268fc287141133f6101878b04fa4d645874ceb8ada1cf256ec33923a91fce28a8a0915ba2adc24587f2998714a42544bd58b9a2f52660d54b2ab531a62d985bb0572056a60cc331067a06f259ccd5b294e52b258fc2db06952a364be897b00592436486890900590cbe19794d316310cbe197833b15890a76089829c9517044c363829c88e71154acd845a82471a9c9d582e48107157c10291890eae2a34634875d0b0a020c09180c11515048ea5e84eb09da017459c812329c64db2041c4730182157c63a8569040a46243ab8a8d18d230643ae92110b0a069c902808309d62c7c2e192328107078c0af92b3057a020c1a488bf07f23e649b884b5099a3e749d58fa2963f52f427581e90236037a239c20523121d742c28473057a330c58f820523121d5c6348a8d0eba161406094bd04ba51a493982110202076ca5b8cc109d5330e08092b2963f31d496182050182157c2b491890eae2a3463494bd0eba1d649c78b1f19d601746618ebf19f9340eae490a9058e403267ed36d0182040412c80a123f933ae2768ef1296e076c0f18ebf04b20282661cc69151a08148c48d3d0105)) (q (ReplayFast.packedGroup 6 0x8bc014825b042608441b3876106ca05ec769892b0ef210641be892506da07747c2838b11f614941d3880f23ee4a748bd892e8a4b07ec88a88e28717084c1078211207a40bc8258fc90c1e023c38b82c320ea0b847e3402986fa23ec1b689350432096c01487d70a4900a61b6834d0b86084c014820f042241a481490390b9a183c8e984af20cd08be769821304220d940bd83a121ce2724339892b063e23ec1b689350432074c0b783670eaa1bb41a6825d0716106411785258b3224dc2a0881b037e4b9a1c5c92b06fa2494109820f04220e2c7bf8f7d1f0e41847c08611011e1fbc8b882c30ffe1f747b882e11f1a20ac435438b92560df447d89350426083c108886900720e2c8149039011649042cf86531c0a029429288c30ff221b21c5c039041e0844112808d1f0a40bc3e8902707161f6a7c2d107126921a63f887af00723e2c49647d1802e45aa339c8fb1da6084c108836502f60e8487389c904320d9c376836d069a0dfc1c0898b0a921f44839825d10d208bc1c08213041e08443398f7f1efa3e1c8308611011e45c416187dd1ee21f6c9948f848ce70dfc47d803912f619047c589930f5e19443ba87e310d619ca830c20f04223df41128f869f1723ec12f820f0422190414680f1228e029c0469028845f00642e185b10b7e16e4117486984220dfc12e836d131615241c088fb04260d940bd90e7139208641a6820f205e3e2c045803920c21f743f191710f5e459c92088830ca621a43fa88c3014d418610781dd03a623ec12f87db20c21a0c9d68109051941ce12d8fc986da0d3410985b1041e084481f903120e61f5c8348611011e089416191711f921f7469987db20c51f461b68ed306fe262c2a4838121ce084c108836502f62724313871704ba40cc3e88919018a25ea819c36d069a170c1098029041e0844810902f206617346e9902700823814257902c8faf00642e185b10b7e16e43eb47d18032183c108862704ba028c1b6834d0b86084c2d885bf041e16e42e687d1207a41046e990370fb61f748b8822520721f5e2238d388fa30db4769898b0afe084c108836502de0d9c376834d11f6474c290886d0fa2066c16180d90fae240a8e9c69327a238124e4c95706fe249a1d0ced311f6272410c83a09393084c108836502f60d9c37690e706da255c4ae89c9124d0e8610790e71da60e8415e83190682410a4e4c1f10a921fcc7af932a87433b4c1a6836d042608441b2817b041e40940b788fb139224ac49a8779063e0e8440b880f101a47dc94e9107118a4b9a883c545126127261078211204a084c1b386ed069a3b4c88390591392415c8d6897b088a112c8299051044a485c3ed51ad83e24caa4e4c36d1391441e1b69107139315442a489c8a20f3b4c1b6821304220d94313825d014605bc883898b0ef2568a883c20f20ae3b4c1b6821304220d940bd862704ba441c051816f033e246488ac0c50aed441e05187f30422084c1b281dd06ce1d8447d87c923ee219494e888312fe10648bd50e78426083c108836706ca1d7ca4948e191e614544704fcd8196080c9b44f5f8c4e4f827aac20f042208cc8124ef780e2248a775c99f2a4d3b4e1448b409c030c541cf49c58426083c6d189c49bd326c44d3847f136534ee06b95a899fb15344c14ccd926e0dc44b94ba791d2239c1b888e293ef153c98f499583fe26524f8c9f713ba27c449b49f793ee24d429f893093ef150c2a689c893e3151c4e549e98672243247dc9e911f527b6038890293d30a045a049e58ab610f24f0cf8104663bf24efc1e304f5276e00f801700f90eee0fd83ba93a70dccaca49cd866e56aa4e3c0cb0c8255ea4dfc127059626fa4e0c0cb244125162a4918a928307d4038816c91f723ec4a2850f128126fe1098d3a8e83416c1198f5286db061c1b647258426084493546638cc609ea391c7250e821c8a4bec75f0eae25f41b449ab9d0601ac11c49a5999a35ba4d1c1ff08fe193c48649638362025c985495b98b2122c51849438ef23bac1d0493d928624f420383fd1ebd251e1be8ba6928724f47aa84011ead24f6202840d0816441a499c4cd096e4452490c4c9098e12cc88b491d86f230b21b6c21304221c1c1b6491983e207bc47449138a9e1c82488c91106fa0dec5de491198be0dfc5b1490fa8720e7a486c7831ded241e2ea864a920b3a0c0d948f983fa21f624591d28b8307548f645bd8ec21ce2120c38d02e609022dbc6fd0f1215ac991820502f61ce470081b68b5f1bf493843238646475223bcfcd05923f521dec2a305c50ee60e9836a876f032c0dd402baa1e21f200cc019242623e400cc3b9077a0edc27481d5003252f43ab8599123200ac4f443bb8c9e33f200cc019076f11dc2db402786fe1fca00cc0190b8216bc1db83bd077606c42de802725861b1464089aa8b7b0eec2b4802687770ee41de84e903aa52f43ab8019076e0eec8c485bd082e031493143bba97a1d7c1dd83bd077213a40ed853b12b615c22dec5bd121a241a47fcde9099a12d487348f98a12244a299c23b04b9006600c84779222274a00cc5b70032009c47c893c804f009c0158933123100ae28789cc804f27a44b1892080330ee4a5e876707760ef427481e308ee076c3af853b11fe0e44368853d031600644ad8575004e00ac482853313d227844e089f713e2) (q (ReplayFast.packedGroup 6 0x24fc3ff828d138e26e23ffc5b10b7e0844060828b0ffd09863eb82608fff0974acb864a8faf0a2c5a042618ef23b4c47d825f051a098447180d503f6565440b84630f72028c35ac0f500e223da130c01913b6170c2d885bf041e16e44e3944d1a72414c1198f48843700a413086b5043627ac1b9897284371ad4769945b11f6097c10d853d0ffe0a3417c817d10560dcc3eb482b92f215044b847ff9da6516c390c9c706db1ffc4dc421b8d6a3b4ca2d82110e42271c10d825d06da1ffe1b9896a843726e41b9821a8e431ad476988fb04be0a34769945b0b6216fc10880c104ba192c16187ff0e4225ba3ffc37313c60dcc37a930510da206440d89c512c91c8628489008d6b3b4c4c789830a12240a161c17d0ac60be2130c1a100523b4c13089991256259c4c786b511f6097c29e8541131625ec0be89c705851ad676989990eee1bcc47d825f04221c8412e8627272e231c4069305131605f43ff82f90d691ffe769856312f51c86065897a84c30684130893f13d61c840ff88fb042209741b689f30ca2189ca9689f28faf278c29f89d48e43032c4dc426183421de42918811114a098439087d7019626c43f8c54b13511fbe107887a8e4306843bc85231022229413087210faf24dc2a589308e431de42918811114a098429e88130fce1c8417c89c502fa23ec3eb87ef043226aa3f7c95f0a8225723ebc337063e23f2390c21104ba3b4c47d825f0d6b1a0c1464523874a4b049b542618ef2068401482110a461c8438f862704ba098449b80cb13610986108862704ba1de42be81ff2582205c40787b90ce60984062892c84c3028c47d820f11c6541406a80f504c2111c11990528ce715f4108862704ba028c06580c104c21aac10981b105d6252c35a89a884c323ec1c9820f0422415c845826304c208cc44280f50dca23ca2a9c21b1251148e76988fb04be1bc43798971125205f44b589c70ac60b0e9c5828c8437032c4b541a180523b4c47d818b28b60b0c291821b038e05c44b3897325ea153c40b880f10221f3c8fb88a503421d241368219043f27144aa41a18ef2084c10891ad0e3e189c355825d01460684093855284373b4c014818b28b60b0c29182110436205c46392f512ce263c37987770a9e244c313825d11f6083c4e289570432414c82b844712f5086e76980290316516c16185230f9e086c403880f11824bd41088967131e1bcc3bb937b1ebe244a10dc80d0f9e220476980290316516c161852311f6097c2d885bf041e084410f88db12ce263c99a932f0a9e4c849bd823d284e220c0518673006e04344c5825d051a192c4c980f108fe451c4bf87a9084a1e5410d9052843f1f3c109821125ea2044452821f12e6153c9bd94270146049c12e86271d761aac2a9c2eb1ab6252210fc21f0a9e15444e54523858600a42918b408a4b23ec12f821127f20972291ced30316516c291896725ea205c40685530a4a220c4b8855b05161f4610895050741154e2a8896e8a473b4c27f85530ce6148c3e4c5511305148e29185248ce73b4c10880a304ba19044bd45539da60a2c48c4525841e415c9c9823313b63d3a291c17116e61f2443292e713161f343db818b11f6083c2ad828b11d2541406a80f504663e0a27fc1f102e2062c97a8817101e1f3c4039335043e154423180a30332267c77589bf1299118e10883a18d06097210fd2f5102222943bc817104223acc7af821e85873b4c014818b28b625e416189eb124614244ea436d8c8226e2161c17105860db40c583a1051605c476989990b6216fc10889f30f064b2c10f88170146203412e864b286634d44f143a191f63b4c12f828d11ea276c77b82111e923d3c341825d088e54121c5c9e508710db60c5836d11ea276c491807113aa3aac0978f0a86db23ec76989991386195c0f88211051627cc3c1821f014609744fa86270672228a161c1711da626640f8853d058625941c589eb0a86278c4dc83a113860db4240847f11ea0a2c4f943a1884a163c87d438b8426083c2cb81d506261d5c2ca436d91f6037432b83930426083c9a78463108a053c40c8e0106150b0e769899903e223ec1078219063e414c1cf880f23ee4a744e1822f13c610944dc422f8a8e2752014ced3042608441b6836706ca439c376875502de074c0bd8029133225944f1893f063e07c411782c30a4a148a161c86d10320e9c3bf89f4845f23ec01490e712ca08647698999042608441b2817b127e0db44f181d306ce1d541a6822f04ba0e841bd89530a4a3f24109821106da0d342e185b1041e0e2c81790330d560bac6999233204e13fc816422585860892292c53d0a8616644f543a1841e08448129059071708942e682c3a2e2154a117c34d0052439c4b28211083223ec10c8ed3041e096c11790251f06089491c838a845f00a48738965042608441b2817b127e096c20c88fb04323b4c4cc820f06f608bc7be8197071640bc3d787d10fc61f6c813422f80523b4c4cc821304220d940bd893f06f6254c1a690e712ca096c20c88fb04320c7c10782250c22023c3f887af045e0e2c7bf8f811f1a0b0c1708f70871700e47c589b8845f0d3411291710fba1fbc3ff802921ce259412d88fb0432084c107886b105600e47bf4029842608441b2817b03a605bc1b3875521ce3b4c47d83a113920864339892b063e) (ReplayFast.packedGroup 6 0x1924338862b125a065c43e40db81b6001c4958213042200a4935898f0332264c47d821f04ba028c4bd80c5174e33f497f421f8c9225ea06dc00704260844014926b01b60974324892d06e225aa06dc213042200a49358007199a066406c88fb01b60dc44ba8651043e2e9c2458261064625da10fc213042200a493580c512d5036e1098211005249ac0038ccd0332036404089291272036c1a788fb0426083c10c903a83330364003808104260844014926b11f60a2431f828b04ba2e9c0518199199a087c494834f04320c7c40d8813101e200c8fb82f70e9a230a10fc1fb11f603541b884df103506661458211005218fc12e9505051219b406c80070102084c935870b11f60094107898f1256259c1a78375043240fc317888d112a45d43f287db206e0c742269039207a150c17940d981b22d0414489c512ad036e245892d018a2e9a06cc4ff042200a4003821324d60dc410f400784260844014926b138a118c0038955124e03644ab878501b61e1c31f825d014651e429e85430e761bec4ae40db80520e7c4ac40d98052249c0f988fb050e0a24472896109161e04999849d113614f44ae89590df6544a003c46303e602041098211005249ac47d8007125208bc06c8967050e0a24473917712e9036647d821904260844014926b11f64b04292881712d6071c06a80db01b21f3c0cc422f84260844014926b1252118c04088fb041e1d0c328865704c625d44b682890c7e0a2c4b3825d045e028ca8288170f9e2314a129053084a25c2003c46303e615f404080290e1623ec1c98213041e08fc1b6903506aa0a5c148826d0ca2195413282952582205c0e88151123618fc82c85cd0c6246d444a800727510a565a0820f00521c2c144863f11b6148c82c426d8426083c1b69035052202041ab835511f608fc23181f30afa0e4c14a85e704da1fdc17a81d10a320544144890285eb1fdc3fa81d105ea1d4a2f3c02911f603542f386490c5725ec14388ec8bcf083c47d808101ba00a438580250422097482c85cd0c62223444a91750fca39543ed821520a64144019831d02063c5a14ac213041e0db481a8295052e02041ab835511f608f411f84630afa0e4c3c292c10a4a205c40780d501b61f3c44286d70bce41642e6846303e60204014870b236a23640cc88dc8bcf083c014864904b63e0c01c88dd1e01149696091f904d9148e2e691b483e707fc0fe81f312560a1c47145198efa1e044f74463938a257c04088fb04260844014926b12e608f42318519047e237c385801f041e005c12d8219206a416414b82950522148ca038f168a47173447d8219006608543ee87df0f2a169c8d180db00a6195436b862b23c21fe42f3451991f6083c10c8f8288c700a410880a304ba19244d84199841e084c81a80290e160844324825d20b2028c062860f0b9a066446b8631021a00f41d2d1a30f350d4637d89f081033b4c1d28081131e0d44231897a86a3265c1458211005218fc47d88e901aa19b42be88db0e160e4c109820f0efa14644ab82190daa4094810903104ce0d4414b862f0b9a1fd43a9888d0ca619542d345198426083c6d189890a06240a040c3a504260844014926b11f602041b889370a320a2c5d380d512762b7440791f704ce086427f4519874a02041b88463125913fe4e28926810316c42dc80810bfd118e1cf802881030844014870b0cda0a2c31f908d0c5e224c4128211003e005c7aa8f23010214641fc9399210d0e961098211005249ac4b98213042200a493583a512ce23ec12f828d04260844014926b11f6239c06a892903e618fc12e80a308c6137e40b87b901ea01c4480446395ba25da1d2c213042200a4935828b12d60e7e324852486db086447d4261902a227440b87b911f6084433b8f5f267508be960959511dd086e01f8ea480531f5c01441a1a846263c0fc89028053086c0148ed311f6097c108828d138e1904a2d825d01460684495893f11c61de406a81fb074a205c3dc86b4834300a447d825f1da60a3410d89c70422190412e80a328b619b40d0891904c225e447a817101aa08bc1b680f51eaa1fbc179915f0c5d0db6769899904261ed43db87cb102a06641cf8127062a0cac1718952845f23ec13088f501aa00a44bc8ed31332246412f828d04360844320825d01460db407a87b50f9608bc99e436d84c23bdc47a42619da600a410d826111d227b447d88e901aa259c48c825f04220a34320825d014603d43da87cb0f922dca130ced3123200a447d825f051a086c4e382110c820974051945b03424bd43f988170f7213fc47380d501ea3d54308808f05e6458c123421b8436068401482610fae26e4769846306da25ea231c8fb04be0a3420c896b12f623b44d787792b2a05d440888a508c626c43e889510a7a26a4a5a89b488c723ec06a803f03f60e4c3bc9595102e07444068487090215044ce89a70cba11bc92683e309be26b2130c0291da623ec12f87d7051a3b4c47d89b912f60db44768779261a028c231421b9da625ec5a089b900520a2c108877904360974a82818b289a154c1b98523102e203c40887b9114a26c437983730ef207fc3f893970ce61c7a10dc25b08c506860148ed311f6097c0d0821b04c224ac3ff828d0e43271c4bd426184c23b4ca2d87ff11f6097c390828c84c3098476988fb04be)))) (q (q (ReplayFast.packedGroup 6 0x520c256499d859645f24ccc0230291265e02289669327264c4cb901b09a6401a4cbc4bb097a40324c9d0192039263e37e87389317026c0f441a383e20cb40d1498984064a424c1c2d92b091616ac886c480cb161403244f18b0a13c246ec58511b925fe2c294ae92fb1614746497b8b0a361a4bcc5851d8125de2c2929692eb161469443ed8b0a0fb24b9c585256525c62c295c0922b161448a496f8b0a56624b6c58529c91a7e2c2869e92d71614adc49678b0a461a4b2c585287525862c2945292bf1614917495d8b0a3aa24acc5852699255e2c28d94823f161408f473f8b0a1cfa31ec5850c7925562c2936492a7161490248cb8b0a232a4a6c58524b51c862c28720929716148e749498b0a46023b7c5850edd07a62c281e88ee71dcca59494583e20dc46a39286927f010ca03493b8b0a06948c340a7801a001405349398b1e55b41e046bd8b4a1af249acd4d14e212046b7493383220292498c28b09fd24be9eb845f273e20b2460c68f118124b657a8b3506e62ba2495c5ef11e924a620b85ed0bfd249e137825c924b16b42ff4147889a051a491c33916f9247e47a8605123717b420b4919a5f2245e140927c92270a2430249038b6a1b2a480c05b1d4d23f62f683f691f713744798e4d274923e62f7860091ef4aa421e48f58d06476a479c4dd238d23c607984a691df1744164954891db1af42d2888e91c7238c5cc48df8672324a2c4c4171e2516162c285891b3d149646f8d7c866b037432b8524865f0cbc6718af1066a307a474d207162214246a848e7a8422c4a29fc53f0a9a53b229fcba10a7e2e72472c1672429238e5ba8b8091c32b9454e8373153d170619f897d29ba0c3c3aa85c091bf12042418da691bb010c27848db91b62adc28a8bfa91b7141c2848abc91b351dc95248d78a1e14246c848d382320b7c0a448c78d22172438b860f0d7a229c8b887fb1b71231608784c3076923062e980410982371a45dceb105751fe63fc815909d1226e8c7841f22be46ba441c6f10a92250a440c7810cf1206e2a4881a90fb1e4496b487b8ca22432032c065288521b60c38707299d21a615c909690cb03ac01648458fae094471385c4905705cc1bf924d103621b40b4927e903705cc92681bf10cd1ffea3b917f07e51fe627392a50db20ada3fac2811cb516e62dc85ef0bda01a401647f38df61cda3f8c04d2741006600c8ca28fdf006466547d7803254420e6c01903991ac600c86b08dff006437f47d3803239a20c0c01903011f4600c88ba8f9300649b647b58032562a3d9c0192b691e6e00c93188f1f0064ac4477d803250d23a9c019289108d600c82348e970064a2340df8032037a3a1c01924851cfe00c8c2a8e470064989465980321962390c0190e7d1c7e00c91fc8deb00648f946d78032455a35ac01922b100b600c802c8b8b00642e2467786fe219c99287228ce7318c0de46658d4614a425846318d7a169446940db81b6115a29bc53708e507860ef81e08c571de44e945e786fe25122d8c3391345154e26489328a47172c8ad4519873a2dfa27fd4412a11137e06b92ec88d31a8c66144638df652c2219c1ff0e950e960ab89ba873f1104234436f8cc210ca1b6c1190f1d00fe01f8e3486af00fc75c4355807e37c21a9c03f1dc10d4601f8e94864700fc70a431d807e3b8a17cc03f1db10a5e01f8ede84db00fc7724265807e3b3a072c01904be23ec072426183da286a11fc665298506861b78b8e82ef05dca7f417581d6540a06dc45b0ac610f2014d02b04663c9a003c26501b608fc0d0826500522d043c380070c7e479c14582890422097405189af0dea05d42be866d0e1623ec1c988ed12f6237406a81fd2582205c40787b903a2201c07a91d106b601bc03687ef022208f41d2862e83430a5c0d0800704c20304014821104ba1924313828b050e03c4109926b11f625ac31589b306de1944aae826d12950a5e13082970052084400380c104ba19241458287042649ac961897b12d60dbc4a5954f1bd20bd6071917a852f00640148211000e030412e86490b8616c42df85b9228a34e414ac56505f10686003826100520a1c96181a084db001c0148213041e0c541728733117e452418542619da62d04003872104c20cdc19c891e84c308fc13088fb04da4754409880f100647dc14a858d052e09961328b40852f27144ac429581aa086413388c3069e1d3417b429183f61ecc3db91f7102a230c3a183a684db2d0406d8265938e001a06dc0db136109865a08007138e23b211fcb41000e062c1098211005249ac31f855304b908be03880f4843f0a241a441f38f0223e206dc007258600a2003cb410fae0a2401480070b8616c4108863f01b60974a8285670e7a0d24a9586ca83331e249a040db8052001c3c48213041e084431f825d2a0a159c9ae859903aa0c4a06cc03f1cd9020601f8e7e800f084c108802924d623ec1c9820f0102001c06c80db050e06644b9893711de0d4c1a781ef0432035472489e70fa6245a0ccc0db050e066410f848b11c106660f9857d01b60a1c0cc80d9000e02041098211005249ac47d839312ea23c41a9834f01aa27bc3e9891a843f036c143821111f6194410f825d014608bc97f916111c508be06d828704220974a8280290a7a0d44a89421f8f0223ec32881f301b60e7400380290c4e) (ReplayFast.packedGroup 6 0x1b84a3d4235800e08d2525ca4b0902353428a8b0c9497281428a8a70947b292c51e8cdea22f06bc0d488dc98f32f7410c8c789f0b338c67286af19b53d5619e8a5285630b4c16a8fee82ff05fc1584e6d898e39b26eacd551a8612045334d959b2a37524f2c9e508ad3a56944906498fb001c74a48df91be31f41938cf89cdb1334736438b813e0e2a760cec127292f1e7c2845697132f1c5c4837d06fe2d9a75dcebb041e0c2a6f4c4bf1bd2445a684c339066e2c9a683cf55066e0cf46834b89984e0e045c44bc7978e34241bd8c70a3a333ec1c08b868f3753343cd51cf8d3e13aa194d2cf06510ac600382b106d546d609081e8a1a742dc85e83fb21710aae15583669cdf39bc9ad91ae8803100486483fd21a546b600380de874707c41d1519583ee0df41d1c779074532b681682ea982b1cf43f98570856309441588368923b247460a41a1834232b28c3ce5b1a4249928c0c6b509d532be1b88cae9d2b196474a4ddd83f22bc261bc09b04a91dde9338ddd250a264a24ecb5d183a0dfc61b411f823e25ea015c77700561272521ca430edd45f6a4482b2a2ef1e1c39d5167a0aa08cc7a55163936247c28b0c69b05d5456e2fd85c4a2b31c5c7b5515783e20e9a88ac96b18d5441e1958339037941ce10c9072a1f31bec3b750e7827e050401640c38402030c084509da716030c741508da6363d1278bc23704623c5a845cf0b04663efa726c75f1c9941d609a82331bc141ce8fc929c99ab04d41188cd4a0d33d6414e8f2ca0cf172cabe862ca0c3395c8675059912620949cc4cd5826a08cc6ef4b09a41a3cd23cec79d042910062038401218d253609a894c91b323646d14aef99aa2bbc19c8b08a0af47c400d8adca0a70824084504b9b263af26c8c3e907d6364281fc1db01421b5a0c1c1db03061a94189503d85d640e62568c80a0670d8409082ba982f176c3624185982e08720c1c18503061c22818c0dd279940be1759291057535e65f9929d1af123a64748d549acf25240a24c8f92a6323a5d1c219253914fe29f8d671aaa151c5d1502d92d61b12814c9712b8a1712810cc1920420cac1998afca04306f419e8339158140661cb81e89f9301244b34e7b9cf6356275ec3111d7a0c4a7e3c30306913e4e4a494c09f171b5c1a44f878b5216d43624f85887a14b422d4f81a09a435404790d899ab0cf419b8cd4811f1844047845f27ee4f5a7bfca811b3d3df6003802c9ee34a946cf4849873217146c9895902b5124622f841f109212427aad56b15f13c0611b8f689def026c0164eeb8ae21fcc2bc4ee59b460fcc9524adb95b63462771c15f0dc20a8c1894ee18bd61b8a76fc01b0f7d2abe4708aae9db31e1c39b4ed392d625641754ecf8d4a0b92760c2cf05a2405a75dcd93061d3ae622d855b24693ace28a8c589d53364c1894ea589c61dba74ac6250b891296a2b84a5270d3a364b091ea96a32aec5ff8c04956317bc4d88a4c95332d4454c8133156139fe640820a9cdb365480e4e319c62467263fc5ed2b89252e1cb876f129631fa734c76903ca13b2726c6250fa539267248f5b080e3da2724c40b081a444271ace351e6a101c79d4e35881610348644e158ebe3852713cfe721b6438486488c5a32a49d44624e158c4a364a5e5c11d13dd058600d816096d31a7c929471f96d22f2c59840ef81de1c7a1fac06507e938164d882269c03364c3b74d879b0e3fb26f8c3050edd1fe68e487f89bd313544c94ddd932613649334d2b8c2a31fe38085c4948734ac36e85c4947b120466c432998fe0ca468341c5951228c45438a3d038a290a541c1f9140529d653a847f1505371e29392349b2b133c26884cb2231364e36f86db0b89364637f81810a71187e30f876e9b0f0b1c84e4161804605826adc2c91f25351e4ac86c89a731a943844ba1974234e47a383fb1e8934e6201840921d50ca61948af899fb05ac67e4d35800e34a63c3878f0e6d261e2fa898699fb05a47854ccdaa5e3cca526c22d0f921b5c0f4447999da11e45264ccb83ae06da661c1af035207a24adc95b18b5328eaaa834a9927175c34e9264991f05840f44c2ba18a0b647ef4ba7823227ba158c2b10b8927c64f89102974343e47a583ff21dd2e3e396896a96ff11941a44b7585fa37725b9d4d50e952cd62438c2695d304640164105820a03fc0f44a1f943e2ba44fe813313f12ba60978131142d287e5048a31025a287a572d245228d2b7637f89ea953b09443124a95832a1c6c5b64a7d806e1f043d79462864333bc1908c8e8e331c6c38c912c9483180c1a583490bd6558250dc5cd0ba2407a4fac6b509d127ce01c8e6e816702cc01647a9a4ca116234bd1470d2e1ea24f8c2d91fed27be4ac82b693db238459f49eb8c3e10f24f3d579074d26ee18f82191375278e5208a4888fb278c6c9847d1529270e4e184de93c7121c53e49db84ae11624eac6ff0a710d8e1b18254827300dc09c8e6e93a7117cad644b181be00b425880b31397060421680a093933e241188f9a938f060c4e2c17f0059270e18f8219052126fe75886a6937708e4abb91d493731f4ca5b45c18546170230cd2650c32115a4dac7890aba16623b9c5510ee526ce072827a9363018c02f81e8935f07748ff91450cc211d24d6c05b135739c412e49a788fe283a462c68f118923c601a88f09347)) (q (ReplayFast.packedGroup 6 0xa341a582dd13ca0d2412e85db11ea49f4a6489df270527961a48043282e095c7c58cba8307060c1a5499385aa546a0c1c413293e060a3a5c043282e26ca0c1c2bd0306199c003841307f20c5403583490e96105434185f90bf61a1c4f280a30086505c36b84650b8a34a412b899305d6367ca4e83012072489c30d8af714fe2a1c48788a31a6d2a1e9d78b769327264c93049e58e961a1c2fd85f90d0610544f292fd1b3e46240ea834908ca001c5dd85c494ff29fc5048503150d2eee12e8b1f8c322612402c0430cce445c4024a89854e0baa4f2c2810e970d240c192070cce001c20983f9062a01ac1469353082a2dac3a589e50086505c12b8cf30dae039466e933704f60a8c81c864d0eb2373469d82bd0196367c8c4859503d6111c5448af7121a38ba4f2c28d26a62794474ca6925ba35b48c888e893cb199c22d89e51b3d1d2e4928b6b082a104c0c1828d26a60d2400383f9062a01ac47a825b04b217543a585ef19ba0bac13d903903ba075c0d98d3b06920a3412c8cdd05d60a8c81c935304be0af43248b1f0b2e11145448bba99e7505c14692070cce001c02182570dae0394232874304f533769038667000e011493c82db0dae32ee0729336970b25f44834a8991462ddc5bd8a89090632ec5c24a8994322a225ddd31b177532f69308bdb808a06b40d384f091d323a466e4af795ee2f6c27a850315e92f6e57e84f719f12bde67f8af70a1e33ca474caf10a06338a466c47f1a89060e0c1834a8fa3076c189826f238a4bea0c1c183000e01ec03c810702024284016809b03d21f441a4815f0106367a3e8c1070202060c03d80791199060e081825d04b201ec03c8007020e040408181830fa2252401682350f92104c05084450c2e0a2c2ea8907052a052475f92751de1060e12c8182919b001c1a4834b1dee4284a864183800e01ec03c81070202104c1a4834b214200b40c1815f231a386c46686a705d5060e03d8101020e0d2c8508349028a0bac18084ad030624b4933864510521ddc27788e8925b0a2c63741838c9201ec03c80070202041c1a590a1005a0d240a282eb05fe07a404e9557057a104c1fc81831b3e13bc22588a31fee440c4c190ee91474c6c87590ed20a2023c843418386960d2403d8101020e42840a282eb0546555c313828b062a2dec0c1918909de1d64225827b207a2f6c65e8b77125a19444514183820201ec03c8007020e0d2c8508349028a0bac153955705161e4c3a58182a5bb35346a28503161932ee1bf8cbaa5ab04cc0988aa2928f251c60f8b5f06fe3112850c949023a0baa5c1c4cd096e43c24a3c94719ca0e045c1494786f6251a804cdc313093eb6850829d21e134ee69d8d4314ce120c6ab48a383da140c4518cf29eef40247d681951eed4b3e5be8b8ca013065c0c89008a597493410a52c9830215da885c72d0e4e38020c1c2ff023a0c040f4802d12fa060c3b74ef785fe047477b81e89777444c885908f113e4012553cbb31776140c55343e587ca109c2e251f383b647ca962c7f504b94afe1f192b39cf6292cab48d6e8cc311c47788661285d2c964d3848b16494aae9bf8d9ea45b0b4c3ed4a8f951e51da55fcabf037946d615c94d5122937a6916876e823b04748da4993808606940d584f08eef1ddc4c984d71bd12afe19e8abea55351642dd8d5ca3f753c434e90198242047480c82b4a1f3186c21d431986322b8a6b6cb171ac2140c6b94d3b94ce355c66d8d430f0634ea6a5c2d11cad34665818c31025a2e4a30fc78b21f1186e30d861e94df29bc6b644ab8a4e12aa537d1fb14de12046a5447b88f63462627cc39188211fc61f4a2f989e5734517847f14654a5e6238c5908fe316a94ac6511145269e50889a7140d2506238846f26a6075c0f1876a8f8b1f144a0432b86560cc457a4abf864e2afa948ca05162e122c58a528f988228b42458c3ea50f16a49f3502986920bb233dc67b20514936020924ca50b2a4448352839cd2290a700c3991c0149fea4c8d9ea4eb553ca8b4e1b98da386a933d54f12f115962b281baa4c74fa415d525f8b6616ac2dd86189933199ca5b4b47968e0c9464c525b924a0d12928c6df0dc2364c21383f6a49b00e401e8f769adb29b46a484831ad949160bd8c36a483490472d52439cee345c72d51c18e2e47028dcd1b9276d490668b92349a3354e468c4dc788ae371c22d523993ca116a492c5b51249327e1bf8c9e970f4c6c6ca4b7796ee2ef41b98b86a46f07640d947efa8ae49bc3f7452f8efa11d222ac52f0a521152917c2a306d21d7c75e521f83de263290bcd930f3548568c686a711b1484e6bb8ce306fe2e9268fc5bb1a3d29a65028a710a0629a2903c01524bd2c7e00383491b26021458f9205aaae47fe7458d9ea3fb10447b84b1fa4f22c7a8fcc2d526352c7e333804500fa1e6c58f9470a3e707540d948f1881223c2499c2d31265231e16288c6848307c412047d1800e1f428f3c3fb011d2f2e0f28bca96e719f45b951e18b9a3b9a1c5c62307150aae38082aa931f1e2c4c751d780820f0a4b1c44712c540ce24192be8d4b1a9481951c38a4e10fc2d5843b004616b4257494d842e25320c6c1f50319397e0f78e5e9f4715248e144a7806a129a120c57f048121fe1c0887e9d97183c7d149958c9e26522a3c5471d953a2e74592a4a3a7) (q (ReplayFast.packedGroup 6 0xadc84b81bd0a1e2b126c6c78d0d0217648c481d509d2251c24a92270b2a0a242ad86a705ce425c0de850f15362b3456a881b1581251e8c481d91b86251a634d4831b1a40a46344d8d8ab61a9c1738d8d100a425c8854b7d8bb246240ec83450cfe251e3a78829002a25ea232c289050211944a39477082e24f45774947851207142328af5050222fc540878d23120754185894720712bd6abf8af5067a33e24a3c1c50512119481088bf0f1a46240ea94b9068a370c6d44465850211945c09477082e13ca232c4651c6a1c2c3368b7c88cb07143c6922708ca1a048c481d9259e0a2497689471c1e31a659c8b9d161e51fc61d4465838a1e34340918903b24b3c2ca855b1b2a2e9c6608464974f1a7c25444658cda07143c686811b2a13cc2fd83f90b2a31a42fc92ed2312076496781c50f1a46240ec81d5244e1a04144828b1e362c244f08fa114fe03cc2328ba726e136560e2878d2312075463f92ed0d02076496792271c4e1a7c78d8b091b2a3e82713c1c50f1a46240ea8c7f09b64bb434081d9259e489c66084eb1c4e1b647d0c289000e19b45848fa1080e18242e285fb204630c2976c1c50f1a1a048c481d905da4b3e4b583449eab4b3c19b8f54a59f280c19c8a12a57f34245794a0b91c2282c85c84dd217d4ace5ea8f38a3fb0b4415f8f30a1cb426416490d0a1b309442e2506785ca4f7c176502d827e1c8235fd2a50d7d408e5be870b08ee55920e2c1c50a093e865848f1b080e3f1a53bc5f9000e17ec927884912962e623d4d0df1e823e8487290d921aa03cc53b462584a600b230ccf7f117d07160e286190bf217ec34086870c4a408c93287f51cee39744ac8d168c4b18640e2840f0d020a04145846f1b3e2e049598f1a838b18641408d9f17022a040e28d9f079a103c2fc85fb0d021a1c0038cd516f216ec31287a9204744c412e4ed98b9a46aa3d4c4591c9a02e4a5b462584ae1ea20e2c43f1b3e103c2fc85fb0d021a1c0038cd51e362de42dd81c50c4a393437f927e838b0a2c00386870d0217ec2fc840f1b3e2de42dd843f08de0f3412982510c4227d45ec81c51db255cc1718c6a838b09446cf800704a627d45ec902d038a0b9484b8cf3837a141c2878ace96f317143e9869f09cd0716003825304a227d45ec82e5212e0714623848118b1186630c8281082e51dc20b828b1e364afc72c46198502105ca3b85f90bf61a0434382890516001c30c845b08a6032406580b9041a2de445f9021073221243cd83a5061a10ac679925096f3186422d82570502105ca3b85fb07f21a04343866d1e3a408c5848b7d0c1e419c38584c7099a47f487446198502105ca3b85f90bf61a043438289000e2de445f88490b76416430c825ca0b3032412b80b9088e38543cd4b798502105ca3b83f90cda2de43858b7d9e3a2c2482c862e96f319b4343868107f217ec140841728ee31a422b85f916fa4b3a557cb7911c2145458f48e191c22abc57f837115d94b3e20b83f90502001c3368f1d19aa2784584953f1b9220848d191ab0c5a18242e289592046396c68b92cea047408c1198f20a59f48d4172909707c619ca5bec5fb0d021a1c8fe4b1f96fa2c7a8feccd5205931a612b84471e3a3354584908120ce13348168c689b9b00746e651d19e76059c7f351c5962e28142418b0c8e131884384511789ce2612885cccd159143b62ef93d2a1431bfc4bd4f1984623c62824d04f096e08cc82440bf88ea03ac97c40b3817e02ca843cd951fc21344868503da6e22c227e3cf1d20ce2c2277bc9610b893ae62ec927c9cdb364c1884e2f8cd203b413d4e1b80e229b26e7c3ad03a6492a6e6c01b031226c2426c0111099056e0ad924e9b7b246c8ed4d95899a133c7f74d4593462f6269bd0c5099a42da694c9290c0933fe08e82ba99e706240324cdda8ee105a65dc04d2b39263603881f513192b7e1938ade995b373c2818dbc8d7f51f427646b98d7e168435c4ca585aa42f25d3cf4305920b647948ba71e1131a68278f42977726c497c4b99a5f2007463445f5a31a454427384e90bea51f25c0ca81044e51dc114815d2b890cce08e82b886333064199831896ef1df42374b1fa59e32ac1bc8d0e8fa324448e88c2288ef1f4466b83811701060e0c1839906910b1e23b82c705b241ea4f5ce6d1b2914ae22d84570a5627aa0c1c183150f02144f2c28b0c0920165438b77194a33ea3e8c37d06f62e62342ce5b04b9125e24b881a8cff370c1a241838fa2060c20983490cfe4a949d68257000e17e42fd86870d0225ac58f85c48cff060c3e8834b05ba0d241458667000e19fc12e8043282e01f47c5947108ca1d5c3af87670bae3854402873b068919fe2ed863f0cfe1a1481648e99d72115a3e8c18311d20d241a589e500f20b7403d84130fa22eec6fb925a93db2bdc5be8a8709ea143c4f64bbb8202096413f8da323fa001c49285d70a5e4904a928e588fa3041c08083051f8e1f440f449e591d2040c12e81830bb62eec003834b05ba0d24474807b0202040c13f937f09de27946fb87571b6e40fc1894bbb91d2040c12e83490696060c00385db05ba2e2c5b594c922161e4c65649e58bb601e4aa892fb0b6616d488586c491d3060c20980070cce481c146935306960b744f28bbb04b209349d68349254a0c547b8923911d12eee0038667240e) (ReplayFast.packedGroup 6 0x6f4519851513f9332e283850f134d250672d894092df1c9c396896e935f11d44d78cca9d6710ccaae4d9580e236522a7cac50a1e30ea2a6c54d0a9d2e0e75981bc957312a464044fb89f6145455c49b7970626da752c69f1d4930de0dc9249186d473e81f884ca2c302d4063802ca05b085c09a902c995f0bf49e24c9f809244dc41d811706c92d66238846f01d6554a4ead2591d8616d44ea47778fa206845b68776969b07740eb81b291c72ca450a8aff07762d321b0c2ff06020d840f081e88a33238c6578519193d24761ca8397034114661a6837911c5068648e8b590a32068248ec519123a2d625a2c2d526e1269e4d38b2309062d12444c651111140be0bb902e90cb039c432513ba0a208cc7a24d619ed6357e119906e9a3750fc89d8d1a919b35844668d5e8b7b1d642de512f8e661cb488cc5950a09442e143834aa1e74e0c1a4506199a613aa684cd0929e5416613e834aa07f06b40d381e8a07b368c81bce15231940a68e98b6d23193f1616982d520193cb627a8c669333004c4cc4f119f8a08cc7884ebf9e5a08cc81b4e819d7e40a474050398bd625e2814d2211d453a9691985291d4a39ea811d05d04663d5a80cc1a702823f1c0f45009800e08043da81089f8f028435a4f2584663c923d0c5d10f4208527d6c37312851ece3da87b305193e8e4b091da9f4313d42878aca9da3001c32286f50e710d860f4836106653b3e36b83129a7734ec5338071161d248649082149cf71a7c92c49218d8e3eb22a9c9210aa538d6470850f163d32be6578cd6990b4c6c8794c59990a0a322a7cc5916c6153c61d864918bd2c0e13d828c94b72c0c0388a5a9c3b1d5c70e4c71a31a367a61fc2a306912db675886a71c69154e2a99119096a44ba2a6cc3f0a9a152c5af864916d930fe5b3855118e2192461f4e3586ce0d9435194848d4b4f243524e279eba08cc8324e1d8ebe1d9c5214e159c2a1a9a22ac455123d385675891a08d4b08a470286a5129937d690881829b2b28b46208c39243e2d7a6c6c6a7289e468222ac183242211526bcceb10aed34fea6a8ed29a130b54a7a4cd38ebe1d9c3b48a42856f406415b445588aa2e12668c33f0305115622a81829963368c6cf445591fe115413e86470c764bf48ff4c859c5e45447684b85a54e060a22ac18308aa4a9a4dfc9bf17b118f681c899088ab060c1ca83a9050e115431e927724c201740be88f5124a17ac93f445587560a1c1ca825b0826175447a94c90bd625841a39207178e0e544f8845517092f1e2738d9e970b187c5c249f18d4e45842574993932627c255fcd0919de0cf495f462d957e18b229dc6ff0a752e4e5cb848117212df62f692bc96f351bc317498b8132262a48ac11912292d2600a8b68966b2cd45144b43a4a6330259fcd2514c6120469f470986be1c2259ec3fb1ec12c16767906695bb183c53f449d83624c2a23bc4770939278e4f18cd2957f46941e24a7783c640fa505c4571c3a2f1c1b540698d0601a218cc319157d27b6311809f15ba290a4a3c5cb28224872487cb3f169213ec5a748ff9cf62c142848507163121266718cdf0a2a2bc2312c28128ed182e96391368b130aec5ec8df488cb031c05a879a838b001c37a927080d307143c686812312489c0ec8069010e11942ec804d24f6370c9679558811f41f485d9043217a023c85c4465851211946d482810512071423288bf15021e349138069010e46240ea85950d02001c31294b90b12416418884570bd6499412e4465838a1e349138069010e0af414084651c6a182c5c089848f532e7466d83711961182e98d8b0888cb119430586258bf613ca305c1c50f1a1a048c481d91b864b3c2ca855b08ca2e9c47f82810c161626a3b85888c1701a40e2878d244e021c15e8e35207911960e2878d0d0246240ec8dc3259e16542ad828b00d2489c04382bd05120a043368b81150211942d685fb246638d447f8cd120c23f1c6428be514b62e4c698860b04320dfca1e4465838a1e348c481d518fe0a045c0868103b2370c96785950ab601a4003866d0c060fe41eb86090b7648cc47f8fc687af31fc2e283a58fa6473a034c1c50f1a46240eb81d503d6489c2ca868105120a0414584650bb2268423a83d7117e2a0403485ef23e200444148dc30ab62bdc6848f55066e0ce406b8b4f167a2ab47d18b4280d322fc81089a10bb2001c03483a5062217ac3018da91b2610fc1e686251c290f5e34081c50f1a46240eb8465134211d42ca85d92326076491382810516001c33689470bde2e048f8924f1e26004400e884910520f5c5b486090b76370c33f87a9121e27b453b8b790612425a4f6c4c505120a2c17382a313da42f46668f9701e6282a5bcd13314ff17349fd8214921f0a2457b8281249e1a041458a7f121e244485e8b7d1e65243e53f8af7042e0b9c18482a30ede27b4376890f1026203c3f391f7047235e493680710da61dfc58e9031156d251e4a38985038a1e34340918903b211942ec89a1128e402496781d708ea16548c9828b0ab610fc5d387a916f24124262cf431e12131479e4b79851629fc5bc89e11e3603cc634cf4305b23c225bec0f31f2d2de64f08f1b01e64aca4a3c1c50f1a165423285d9134246240ec81d503a6489c3408289000e520c63f84e916f225c45be894718d2363441480152052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a48f981b303760bcc4c48203072a0cfc175902f17b2347c350856b0f1609f469f95211b3d05de12d88ff02f203a40d982e505da08140bb9229000e09643d9828d07360ac432285b70f1215ac2de897485630bb40a092871a3e419c54b89570ec251f44d9417984b603a447f81b305da0b940a0820502ee48a400382590f660a340bc8e810c2e4514334895482f329dc0bc933900590aae26095448553085c09a8720836706cc637423f8fae0ac461541b381d219140d98455148a20a400882f30f160e5412d81bb0e5615ac101937523e609649b0827d0c8a18e400383471b263804aa98313236a08fc6cf41b381d24b0c15480e911d640841fc81b325d64a3c8648cf326e106ce0d982a901d24bcc84b9331234231c2154c0e903660e6c12d81bb0e620aaa111ca2305a23b120d9c0e911d60a32074cc6f055217740d9825901d2088c3d183ad03a60754925927b0be90aa663784550366096407482230c8a0eb40e981d524960aa42fac5ff24fa24942f58c7f06220ad44c886728553021c0d9c0e9072a088c2fa84550f460cfc1d585dd250e347c325897d0dc606cc53783e312d106ce11185f50f46347c074833f08aa177452282eb04b206cc15445f58bea31ba3a1c84d23e117d607483ad03aa09646e786450bea1d7c582927d062117d6074878b072a3e8a074cc6f051a088c074874305da408412c87ef0bea0fe494781bd204228cc3e2884726a6277a3f7c64504b2088c074874305da408452385f5a12e1fbc6158e2f0bea453c4c745f5a51647242fa4a4785da4a3c93e8f1a9447329476247438e86021a50cc249279d27360a1892891774dc485b474391761d0c63748bb851a088c0749261109a454c12c8e2f113f29bc78d47ef94de3b023ebc2cf059a0b447ff402198420084614463d83421f445b68cc0898b3f7c83e90c5113e42ea111cc6f2422088c3c4828d07360bcc17282ed02321d0c9468fa284470bcc3c4800720420a3445d909704b2191431c8d8d0446334c3f784eb03b607540f18bcb249645f2111c0871856425c6c6839b0c8a263c31e8829002a011c262904904ee25644f782230fad22ee0de89cd2b4e30ec45d89df9b2a2b124e6cfa11875263e57b837b154d22ee28789fc8fdf40dc8ce474385e6191431c80071b260964a7e87d7051a1d0c11189df06211f167f390e1130643223d1c7a30c7211542ee87c51b3e3a2c9528b7511b11f1613e82f28f470d1c1799211148a1e8c179878b1da216d44c7833f08aa17745ac82ea8f470bcc19f8a450f460bac12c89be8f4711542ee8829148a0bac39582f3067e1e2c31c8395002a15c412c827d155622ec4ba86a11b3e333c273466387d2139a179c0e905e6565c07482f304b6096422a85dd25d606ec2b5864b06962d34aaa86630519196e6548a19148e0dc451143bb837a021c3e88c011e5a0eec2a8837f16b6407229fc4f5187911c6633850315a90bce179834a874711bc238875915790bce22a80e904b2196c22a82f301d209642ee864b0a7e0bcc22a85dd0c960e7c07482590c4e0c54146917f25d6555433181d70b2e34ec29e8e3507451ce66ba84831a9d196e22585970b2a075c3ac828d1d7209ea308c9bf05d515d63c183a7139a204c0e587c48a7f3ac49a1857714d50bce07487890c92096422a85dd24f620a4175801505e616f439c928d2aae0a3455e827a85e703a43c4918903b20aae3958fa283670e7c2258ca70aea347c30a923d117503a6302834b154a1e4c0d980e908aa14fc12c82eb079a46f41468349054a26ca074c34b154a1e4c07481b38ec21db47d140e981d2115429f83cd03662a941cf825904b6001c155813f2292450c8bd817914f61fbc32d42ab88aa14fc1e6863b154a17743c98007028a31b408a90611b3d03a616d84550a7e0f3431d81b3154a0e7c12c80070bba184417982ab06ce0d9470985c5022e00b4074828c8c230f3412c825b027e17868a4914302f21fbc6cf417982f20282179cbb10b8a1784179851d155e43fc88184c91b562ed2179caaf2146440c84490fb0766184417985d10d221e8a5d8c5b523b514fe5528c6e85532d6475882a9105212bc29f8047202644ac8928e2b1ecd2d6672982ba83672a9422a844b194e347c3c9839f16b21854994844b04b2096c8b585791cd615bc00a81b31cca07641a3925312fa0c1481e4b59954a11542258ca70c2a4ca43c9839f04b20bac5ac8399060225f25acc5790ade26fc7324aab952e535a552c34b154a18e422a85dd240a0d22552c649148b4bac22a4a21a2fe51dc5ac48e38efa45ea3fec4b909a2441233bc7fd09cd0eee27a8b6487472884471867707761bcc1d18ce291c7238c2878d76877732e46558cc90776291233bc50f0d5e19dc5784a219442143c54f89f9154a0eec5554a2194422e345e483bb17612756761817d13a909e613c8226a5ff046c4fa4969800e347c4b48b7714dd4bb600a9480a57f1d5ca4c52b58a062d92959c6a309cd4a9e4328474a43f3fc416c90f685670e5c15951819d4631b48c04eb3a8ea3acc67a41cd800e4b1c0e64ecd8f124ad26e6cdcd23e1379e4388ecd07f610246f34ecd90e23b346f751ff86be2452600c1bd294e3cb25ffd109238e41925a8c789136a1bec0ec8960957b075c2cc44fb96a22ffc27d8abc97ff2d445ff8c009467) (ReplayFast.packedGroup 6 0xa2c5b58eaf0c0a0fe45a092a5252648d434c84450f4611cc0be93ad020619dc27387570ece1f4c2eb8c810ae61c2c143818311be0bb4925897f08020c341638d87249a4592296c9f51b3d10b6239810702021a649d681030ab615844aa879308ae14b44a9842b085a001c14589731a2e0474016807b0c0925ce081827f26ad1e4e14582870f25255634c855b0ebe14a45e346998f4611cc0be8af9275a040c145845b09de0a1c0c1895504b225cc3c98699182d1e4e3c98fa292e70bb411f87770a9a383c94b90fe92ab4eb4081864908b523ee98d90cc8f470a1c041817d0206060c3d1828b15624a643e247a3830605f40818ab105da0b8c2eb943082fb05f4239c75d1cd24aaa200ce57061b426482290c72196100447d417d850e05f20f0d473152210f20d3cfb10e2e3e920bec17d15f207840038107020609fc97e81830202252402293ad05160c343028b6b00f2069c01682c31cb610b412e85d50c922dcc47a8d930f2637a2161d5250baa09643d141e183c2041c0808949191e07840038045051618144928ee100f2069c0c0927e83c3001c081818302fa011457c93ad0202078412e85d50c7626e43e9801b1396048c27341e184b2371c22b809f13e9069eacb814482fb069c0228af9275a041c0808103000e26640be839507324e9c438831712aa3a4c74783fb2635069e57c93ad020e04040818007133205f41cd876903c105f64a489970e7e05f40d3847283c32ba44cc92fd008a2be49d681070202040c161879b03c20c5ca92825912e604d44388e931cc63a3c8f38e9083c31e6c8fd924104ba566c68b81e085870a2c1d6929883c30c5c0f082c303423a244b34af9a8aa279408084750ece01ec3ac937f05162d04a5b8d9e95d30a1c0c141ff83fe55c466f41ff83fe37724aac2bd12a92b3e145853512f20e649f283168b0b175c2c24abda29a433425a90e29347268c4df42cb85965192558c56d03752abe31f845495570c141144aa79362261a0fcc1f9159e07dc6134a51840206e409f814114a12a961f58e370e452a7e6ac8517161d2a0e227844d0e7929de1f58a76920b080448241f983f207fc5604a7b9a92465c5f54a778d6a0382384c9590e121dba53ac1911f5d29ae4928c6a94a346b481f4a4d896613248934a478dfa1e2439b43639b464e0c1fb41e18ac24ada04dc09b03c218841b14a45a3463b9a520c5d3241528ce10780670059288e39e926b1ed927be2ef8ed693bf501474f49d5869a4f0a481c5a91205274613b8df0939b467c7b248f785820b547984531a76624f204ec09d0a6223da49cc433127125a6219896903ea29424e2c94b1229262697e8cdc92d310cc49c8af88ff34a943fc493b87c62dda49cc1fd15050ace15989ee923f50e454f491d93a22bca2a7c54f037923f63e992b3250505fe011817f04a923860fd938901e921161b28e13138920ae1a480688cb70e6448e83171d1112766dd849c87db23f420b41ad91c201c432d40e98d0603a432481ad1f0e23d2074c68301d231bc47a87270e5a17ac1f693fd1f451f1611f81768beb17d4274433b847e4f3c84b432186760c822dec1df0b79131620384c487d315241f44781a66208fa0e6d3d503991b761459274852b05f414a40eb81d63c1213cc05f04f1198e36e86628c3f0e5430f472584262ba2358c781165519ee1078ab08c8f083c52644a58b5a129231ec5d71481006610880188c2f1d9c72645e1841e415a2dec1d312751316263893887d307dc41543bb8e4a21121dcc0070d610e961969194863328bc15842f3889624a20d6c0e9000e18ec323825b04b206b422a82f3079a11041ca921104fa0eac6cf85f50cf6333c1d29522835b0c6412c825b035a03a400382ed05ca04641dc83cd0882185cacb85e087730c6417680e90c8e18ec00385ff0bda105c3339261008a26e4acb8d9e8633096418c834b068e484413e90291b3d0c660748319079a0ee4043959712d10ee611f83b9242205da1dcc23f01d206b41db831908820f3412c825b0c8e1924003828d2042097c2628969077606842cb85f524de34ac1dc431984b603a432381ad07f2115418c923112510c661db823f170e2b245b18c190b6e4dc47bb41ad81d206b4908839508961114323825904fa115418c82ed0bfe17b465e841686330c64a158755152e05dc11f8f7f26610c664e683f9047e19cc54085bd06321f120d6c0e908961114324828d04b2115412f81ad2b2e0fa4aac82ed008a247a1f4c087204218f426241ad81d21114146917f0896115432381ad13aa55641768011008a105c2ff83e911f906b60748445051a45fc3138d9f19ea26240d6910693ab0fe481089cd0f8b08fc51787c4931326244c7ca7b199614924c4d4751d66193c4c488d7164e141c5914525a83a149453a4989963a35f428a8d8092fb27542d6925892d305dc4aac23f22e6425a423c23f1076425a3f7c23f015a425a3d9ce3510091e8e53b8e6c8e4334ac54b46e38196530219dc33b18f51a861f392a68c2f0f34aac45f583b6078c7e345dd8b6e065c0ca8f728a4b122c29241ad81d2111417980cb05da06b40038259051a1ecc1cd90188b7b4b441f181d708de1d648f645b79fbe43040c98f968ad744f486842b1a63643220d9c0c9009d05e60b4816b1e1d05de6798b83159103a612d8177148a)) (q (ReplayFast.packedGroup 6 0x1dae70e84e68acb24d419c8a3c89bb01a4302437799a2497204ec377208202741198f30813b13743b5804500f242c41bb90411d0e15949cc881d0f2e08c4454909f215649dc9eb93b7238e23cc0c1920700ae0164856845d09b642cc1d4809d03d122a603c8413268d159602290b107f20fec2b2476b9fba1dac4548f31275a133c854476b8ed622a47988079118b104c04248a986ee08cc820476ba1561dac8548377208208cc9d68f308ed742c41fd849193224dc21bbc491050218141bb85ef09220a0413f88a3216a1dac79885cd07f222a475c90a886ef17bc248828104fe228c85a876b1e624294019826f20f6183c2e6825f103a209c41091710fca468c121821506ee4782451c0e92a851dae248827f0ed642d43f6c0e901091dae248827f00b609bc83d825f0ed6427c03e8043008a3e547ee82cf24311dae02d8b8507f2060c143927700fa2644023931b215112463b584911f2a4be400e82eb205a53023b5c4911f2a4be400e876b1d72181485483f90f560aa40a5476b85120d2c810909e89234bf479884910bde1dac47a90b48ed70af495090b10fc620943d785cd25fa3cc4019947721564be400e8011041e100c8b68dc91d4241ec85490ad1d721d8c92044918ed6124411b909e8ed724ac85a825f04de41eca9890b0892324ac051825d28ee42ac97c801d0022442c49590b5041e1dac146866d0ec642c492080f308061244856476ba5f2017c2f78aab0c663a1c1d483ab1776026c340876b0c0a3ae485483f912ae052c3d5c99126351d8e34092a68e6311041e746418c82115233dc5cb081218b22b2d347215513769d690a88157022c3f687ab23464efc05583791dcd1196307860d212110ce046945d26b64d221fbc99924e50c462329149062109ee43292d083bf10cc1d340ef83be096c00381df04f606940d584dd0182031c07793ff016a4b0c06581b12a6a0fdc39f85d724fa4d7453582e111d61e6c2b28a6f0cf51596003886504e90fde09f8a6a84f713740ef80c101de4ffc2eb800716d62494a6485ff12e617ac2f680cb04f626bc8f7427ba586528c93f427584ae2c0a126c757133503be8ee81df019613745b591df09ba55bc0ef873d035206bc06093ff11ba1594a8380b5018e032c1268007258609d43c5827d0e6e03bc3b18d9e81df06bc0d480b5018e030420b85ed00ca03bc1fb4275a7fe0a348bf8a6f04ea26cc13d867b082e17b471b92028cf70d2478d427584ea19ea2b2c25703bd14d61a5949706910a569ff8bda83bf077c2eb95d50961077e26e81df052a14d49ff85650e62228c5ed873c8e6313742b281df008a14d414a825d0bfe17b45b58007258623ac146824b0e5726e46cf456589ba17fc2f684dd0c0a093420b453589ba1814126807912510a5626e85ff0bd618141fc94c9124a2dac0ef824d000e192455780e911d60a5491985650e5614d44bc8731159e38049f287ef10e2277c9b84565846a18120efc1bb0a7a077c5a685651562093426e80072586161c30285ff1236561c03c85ff124a17ac2df852f14ce350c6ab94291aa9077e0ef9236913f03a430245878e5e1ca44b085fe849b176446f824d26be3b5c558424d8bb2237c9d688c511d61374961840f12a609744aa828d049a09bc12593530b0e2ac444f49738e5e1ca44b58ef68b0f176446f800724f601342b695d508b226e491a93670b0d255611a89050ada392a462c4dd0c0a4eb42ec88df118a254e074864925d62412462c5d911be231412e48df8196031c41448c58bb213742ff85eb13424eb449292c304b2095c9f988a323ba49fa451ca6b05c206ec39787291d191e8e2748d9e8f271b846cf475985024be234cccb1069119f63bf86ea8c6b07ec07a44dd896215b426e45bfa9322ae22c4ca67090e35522a7cfc5243d137600387870c7e1cec39e85d70f1e3c4c26e828900d22e2c838863c89bb18fc3c3828b000e137439d878f010913762b684b1a58623fa239c2890695119e145808500d1082e1058d571a8635644c68a66886b4f1c9ad8ee686c3416c1649034856f0d8415b442d8b5a16a4a0a41018f0e175c39386350cfa2e3c77b408381060402186c1b11f250b0e2738e690ede047e294811e820f0a2c042410187c634f4233847481070f8c03dc7590ece389203cc0790826279203cc07911fe0a2c18685ff124a04045a082c3020e040c14381830c0a01ec5b5807926fe020c3ae85eb0a5e165c21686c5130a384421a89b8861b0a2c302807b168201e41868473296e2612239c07905162dac14381830206181403d81070bae0c3408088ff0b2e4dfc3ac8ef1085a020c4928023086b3adc4c28145254a162417487ef0a9d10b621a8527222d0c363ab937f11fd0b1e4d2851516650b0e03c81e19bee23fa0bec69d0b8901e60be93ad020e0404081828b08e61e8c34c81e108ae17540038605124a2dac8de88f529920fe403d80790bd625e422a828704b20b0c45f82c705da08fc15b82b1114621140d042c78baa53244bc8ce883c30b1c0f0931d1b3d078657c842d246a0784163828b124a01ec186807916d610f401184b10d3211143d1817d275a040c2b9834524224dfc640818315ea1d545058805217e43147ef90b9216e1374462430d8b7e009421e41e185160782163caf9085a0a2c4928b6b087a008c2578af9085a) (q (ReplayFast.packedGroup 6 0x45eca3695831d263a744bc85231d1d166610e8871026a0e5c3b681e707320e6c1ca8e450f02166403c8b030d06097472d845722f64c6c63c83f923324bb493182e5187228b460689c317a12c16119813496070e6c1ca8079051910061fc8a86843b028c200821c95f332845dd415b8bde056a574c78322ad2b3e02d8abd80f249da55cc183075213c2558d5bd00e601d45024aaf8a3a12ba555cf4f087e3d224a3c60d011a223c9ad87ac8d7b1af44a34aa780e22c1a234c46919012a461448b6a91db07c4714407d8e2e1724476405180a201f253ac07900f9290e1fc860494371c5c2e4860f1dce22344f6d1710ff627b2505c34f044927b63488db886070c0c70249e184763ac2400d1f7100244d233cc77b0cf1265e003878f24e125d644b88d492d3470c4148013002a4aa24a8c5cd042924e62e693a910b923ee002821491eb1734742429f85ae0434348829e910f12dcaa2485ba7623bca35dc7e1112e1f8c01e82d90d1e216c35d44a58b7612921b6c36d1a8d220600388f48c3b187450546a18b9646ba322c769154d007e00f86a08b7b07742de40fd80f203f2159c7890c89078632481e083831d9c159405f80be070242cc9690b1a24e2061c07901851f6610889ec8f8f2e6492747bb9d564602316c5cb0c5912962e184a48d43004435047358bda0fc2330c1dd0cc11cb62b18fcc8e4f159cac646dd8b8a10ac63e46458df61cd231fc63f033118e60f681ef03e2280a2eecf172ac916de2ee85b71f3e06447f541e18f760784074456b800e1eec074827f04b2096c077828700f2191431c856b2a523a0c9258371105249ec00892f91cda560c666904315b2086455a456b8f7603a413f80ef050e18fc313856b065e021c535823f16be310460f8bd103e24a522b5c6450f7603a436e828700f218fc2ff89251b5249f42f5856b0e4e1cb466a876e8ad71eec074807904b6278415e825901de4f941729267134623ec2b58b9d032e22ea3ddc63f0c09190e32186f51485068e0fb837b0f8e068a07dc0fb0f7622023d5c033007a3c3a377c6ef0f061de46ba46ef99c21dd467245a783220eba210c51d0841053672a814d132d0ebe1d78f150b4e08dc7f745a7875e3c542d382331f951a5614481828b4f169c14086948b4f17bc11482fd013a1eac80f868304b21bbc2d38fd48f571eac2f7822905fa027417792f9003a51dc8078aab041e0ebc78a8e410d021a1c4af90170806264401985cd042a1f743f187fb104a0a7490e901b201a176485046959c8209dc1378fd50dde0d3434a85a701391bbe37791bd203d1bbe37787ab875e3c54a3b900f24fa176496c86048ddf189c1d78f1504be09bc7ea860f0066286c12191710fba085415e927d085a264234ac2fd1d4e518400e89750d0e49f22d3c34f1ffd13862ec9192875f01e446283af08ba4eb480685d30082405c807935307f64bf41e291b91f950ebe9d6900d0ba6010480b946d201e0fec1d7901108be0f1440e879722ea4f5c72a8fcb1cfa3f521d7d017275a4034a36900f07f6174c02083c5103a209c41087970f62468c3ec88590f563f2c9db88f320360ebc80f900d0ba6405c7bd84611faa46ac241899688c3371c8c143afa02e4eb4806946d201e0fec98d88590082174c1e2881d0f2e1f6480f87ab1f96471c27093b708c223cc2f2882123460ebc2d382571fa9169e7218e3f0c1e47848d585a70eea1bbc4438695051e26423d5d3ad201a24043d548598fb2407c9d6900d202e51b480783fb0082174c1e2881d22e229d47e592fd00b639c412f8fd510b2505c7bd47d9a75a01e43ec8fcb12a229d61188fee92a31a0c22a47d98d06175407488f88bfb1754a7385fd20724a1a3b2ce232782015c02c8cc28ceb085c09a93d500be018c661465ba1be3e04842456b8cb615ac874465b8cb6438c26090cc8cb744f425e90ca88030e5c1ca84010182040c062837120e910069ff8401275a16667228cd488031d743b2825b08021cdc336839707320e54051887118ee2904722878105ca1f6c18b865b037a1f7c74e81b10cea468c8d78e3323563b6c72e8e7488030e641ca8349080201e466a44018802303c1584401981e3352158d261052b01e414a8045010a01f4074805d04ba06c40d581a5019623743ae85991cd2396214ac25904ae01e4333829501de097415887d904fa29d2158c25d052a4eb422d804500f201f402e86672292450c1588951239a0a048c18401275613a472c4401a5a64d1497842b184ba0a549d6845b008a01e403e805d010a0fe493c9149051a4d4c12493c30616560c200922114de426c1584401852a4eb422d914900f249e412e828d04924f0c1859583008a01f402e935327562af4200909b18ea29ba14aca9100f20a52548c28b010a199c5ed839b072e03a4077825d14eb37f412a4a3780f203a24b7c03b146d04062ed810112dd28f63fc84ac941709cc33549dfa3a60d1a4e5cf4305923ca24d7cf25204d266e53a900a856f256415b499985824c6a4cbc039228d25fe30791b7235525e672e8e90929b057c6cf48f5938e492a0b0c16113151ea63af8757129a2aaa159c75706020aca35dc68f0d750dc63d4897906e223d4578497991ea2b9a4aac1d503c602c4084495384fe03a23d4cba50f52143c551491b8106261247ad2550a1e1ea246fcb491051) (ReplayFast.packedGroup 6 0x2ada1f4c27f15722fdc13f8bfb09de29e413f8ab70a062fcc03c8df726fe2ff43ab8be9018a565c2ad952916aa2fd4275849507d12ae613f88da8af72cbc2bd8bb694f30a1c13f8bde8c871dfc62188ec8c7329ac3c3863886b305c41ac4135826a190a181c1350605299609a8ab894a304d467f4a19826a359a0b0c13502c11d9609a87648bfb04d42fe430d826a0c3246fc13511bd262e09a898a823f04d408f4973826a25ca2c3c1350b0d1dae09a876a93c704d452842b7826a0ada4e9c1351f25274609a8fc88e1304d438449c5826a27424e1c13522c526c609a89c492f704d46e64979826a39ea4bbc135239d25c609a8ea492db04d481f496b826a3a3248ac13512290f5e09a83d692d304d45d34967826a4b3a4b2c13519851f6609a87d892c304d45b44333826a0cca4afc13517b5256609a90f8823b04d408e461b826a186a4a4c13524cd24c609a8ed287eb04d41fa491f826a381248ec1351361191e09a8646820b04d40824065826a0192278c13509e1237609a88dc91c704d470848cb826a25ea462c13512ed222609a897090e304d44b6469f826a1a7a432c13512d5211609a8966904b04d44b247d1826a25823cac13512bd1e0609a89588e7f04d439f476f826a232a3b6c13512911da609a876e83d304d40f4448781d209720a1c079028511e6243847913c5121e4f1848719d91d7609a81a521ce06ac03247019b4a36bc67b802717711b2616f883a8d8704d44c5825488f7011441d446d926211ea235c6672a390d7638b8ad484e704d416d81190382084429186c305fe262c12c82570d9209cc380892516d64f3c1af835d1d1a1dbc39b873f03d2532433585c70bb21174432846b005e0b6c29186c305fa18141fc8925279e1d74885876908da389c1e2881d22ea08cc83b841f20d51da622b8b388ebb115c59c8f0704663e32380c1350d0247fc4af46c985b6442c34383ab124a286414646c385b61b0c1d583428a470ea41a54273826a0924139891488db04640e086c30c0a0bfc0748f6f08da502412e446d826a2dac12b835f06ba3c1c4b0876f03d217fc335948708d611b47b18f6b0a463d82361c6c906da1a04492469783e22bc2300c6c10d8617122f3c18b010e179459c831b075d17960c585e5161e4b5456245e5825a04bc61d43e587ca238a2ccc4cd099e0eba1c3c2d3007a0e1a1dac73318dd0a8616091b0817f19749a980be83cf0f847f885d903ce50041f08ff103ce3fdc1da8ff5054217642cc8415081e3c2c7f9845f144217942268ffb0b1e179c87e927c8bcf29e40388b228bcb0f847f883b505423fdc7fa84151e1628842078ff308be1664532807116190ed61f08ff103ce0ec62ec913085430f847f893ad2115079e1f08ff11eea079c9d68f0a83cf3fdc1f08ff103ce26847f941e781e60ed47fe82a1046e3f7c035908b254200e41f08ff10bb2079c7e883b113a63fd21d8c5ef0bca49920f3c053076203cc1da8ffd054208dc7ef92a1057a01ac84580390c1e48eca9881e7069a097c6578fd88bcb04d42f7826f249e396c3d482fd0e0226444af91ea854301ac1da8ffd00720f847f885d90b9a1f743f187fb0f5e3fdc0798ea122da029c7fa8fd1211618042f7826f24ca493c72d868905de0bf41a682a11fb10f867fb8407076a3ff42f38f0b07c24bf412f805b1ce23f4424894171ee912462e5913887c33efc3ae8ff30bca015434b8769103a1e5c1f084db11e63fe4256931b09220af434d8c6a8ed301041da921d1ff91d762f38f0b0b32231234bc5e708023c2a0bfc0070b8a0954380817e8c7304d488a45e78bce17b420582331f7e1894300920123d61242300c2371fbd179e0358ff307fe08dc8458fdf0bde4c6c15e834706960bf414491eb132112461df8e0f09211666145828700f23c2c11b908b1fbe17bc8f58ca28a4317642f6840f0c0113de2ec80bd018a20a21dacff7076a096c7ba43b5876a3fc434185d508aa09647ef8fd10116174c4788f0b00f203a447c82311f7d0ed634193ad237a422a0a6c45f0299040609a81010b090e6e120839d037a143c3e8424195aa0dfc54d415582aa0904605837f182509061c0837b190505565b78b5706fa2dc2087d2f51022229440b880d0f9e1de40f88ead0de2466c974948b0bce463c01b83b3011a46bc347810f1cde22348ba8853083e0ed406b824102aa1e521ccc65d0e6a3e7209cc5490de205cc0f8881710221f3c40688a52336067c9738521248e043c09c439785122f7a1cac3931111079695294771dc507660038257019221120c2ce31146504d61ca839923ea0e641ca8185026a16641cb84f7160a375c6fc81d9087e37ac0f28bd483b306140ec935e872f06140ec935f27fe0e6c1cb83950d061a1422c4135826a0e641198dee8b33076465d818489ef1a0c9ff4399a75a06121cac1850bb20764a0043218642247459341e59bb20b4c6f041d9830a07943b4840f09da367c3ae81d923110bc627b8dc0852718e4a8c891e843b10fc4b441e795ca0a4c34b4185843a04d41cb8399072a079c0c28e1f1c1631dc70382c91c8a382417282f11be6302c604837301de304a0f3c399072a0d242cc8b0510e2174c0f38de100d2377c8aa87e3104a175c4388dc907f2563c6f341e7843a21c41cb876d03ce0e641cd839516061a0c12e8e5b08ae)))) (q (q (ReplayFast.packedGroup 6 0x1a0c06c8a37082d03668979284800b001414b80530016029434d835707fa000417c800f00f2073407783450149014e06c800b06ae0d542e58e9b00a50406003935d296d036600583fd080a3792000c5830b02172c2468ddb22ea0f7440e80008017002c01bc0a50bbe5004007400b87f2105400780a50bbe0d5413682fb226220b418e83c905f1001600284b3097200fc08083ff006d001600283570016215c41c80a5001e374c1a985df0b060bec89880d90639040642b8839000a003c052858306ae4d2c6e985df063a0d4c89880d9a6f20be2005c57f0b023b741ff849b0216003c052803f0092052416f8080800b160c2bf8581096a0ff406c849b0932001400540d98b06160442a879f0f32208c1ed83dd0b3a506a01bc00f014a02041a982df2775002e00585a1227e0f72007c0a501b200fc00780810d3a0b7c635400f864604a418e8101014a003c2e581910216044c14b8d6305f200dc7014191864604a418e8101014a036401f821b001e172c15089990fba00dc429819117c60a5a0c8c57f0b02575a094c12903220a5a094c1290201064606c81010436029401f82990102003c2bf858102261a4c250885d0fca4ee4170915506a1040610d810106a6003c191857f0afa065c582855482030d4c263800e81b30c8c007803b0afe15f40da831d01b20d4c26a8445115d03660528101052e0c8c00781b5063a172c34d803b0bae4f4c38587290e5e1f44003821b0b8a064421a843301b2188c17c41b5814a040414b869b27ba02942ed8101052e0c8c007803b0afe15f41a984d503261554439882307860fe489793d2825302942ed873327a5040600784c31dba1e7c4b7400f814a0d5c2ef800f07f20c8c08083cf014a06d44f7843f007e0d4c18e81930c0a19b405285df0afe15f409485550aae12fc0e14129814a177c437887310a62244094862f03870a5c38593d2836b177c3984101801e0fe400381b5014a0c743418100836b003c1918037806e0be2094c4bf1db9011e3e88602806f160c20f9175111a20f43d887510386073c3a285cd13e64d8c8d740179bfa1daa007c5fd064602941ab803f04f6003c1a98193002e17c419183530326005c05285830afe00dc02381b51759011e1918353032616040418b9e806f064c05285df0afa2aa4414804702ce0d5200bc0a50bbe160c2bf85810afa005c1e68037175e24dc5e28bc1084a364461a403786a602942ef85830b02370c9e98297097e2ea40418bb2802f160c2bf857d17222e5ca198b94801f00fc01b80a50b06005c21f844b05f20c741d9808d103e20f43d887e50f7a4ed41aa92a107a656b4094806d001d1ef601f85830afa1ef44178baf0322086a417c43f014a177c41783e308de5364003869b0ef920be01f85810afa348c6cd47bd8afe16042ad87bd010636645df812f166d1ef62c1857f175a35ec0978b20802f02942ef803f0b0645742f88015002e011c1aa816710960a5c34d821d27e224ec586427b814a177c01f85830afa06ec13d915d0be2005400b804706aa059c42582970d36087470c93f10abe24ec591427b814a177c2c1857f0b0215f43de843f0ac615a41e689dd1b1636cc6fd827b270e24ea2fec323014a17f435dc357081e27ba2fec26506ae029494f93ad06aa09b4417882d10e620e435d881f063a0be421f8353043615fc2be81970e36155a1ffc6930226306a1e4c839091909b62c185812bb5029613680a509a200fc1ff8323014a17f413684b72a8e0a5a052c0a506ae17f41ff84e1064502962fe826d014a0c742e483ff064615fc0208939052e0f2440e9175091a0be422388369273010496f893905aa086a2fec26d014a0c741a985fd129e0d5c76a8b0590e625be4118b52929f0d4c2fe80a5063a09b41ff832300963614221894f05f117f6264826c87ff0294136831d07fe0d4c2648ed512de21da1ffc26d014a0c745838357099a00ec2e483c9104e1f9405183ff05f22c1414b92a1059217f2583cb05052e160c10e82f90c1a107c8ba888d111e086a582c4b725be21744b7c7e51bfe086a499c0831aa120de2938d52906b257c93046bb8882207c17c44a78b06160441b91750f322074a0d83dc87ff0c8c1ab85cf099a0ffa222c823032638821ffc81f106a517a052c26d014a096c22284a707fd17f66d08080894f03a42fe44558ba21aea1ffc25901d2096c13692f70646036410d835306ae022c2e883fe888b096419180d9043600e46ff87dd0fc645d43d7881f27c60be42228352814b096c13680a505161154136825b094e2a1c1aa823706a1129e12c80f107f201e419180d906aa022c2e884a706ae029612c80f10646036410d808b0ba20b540528933032e00fc994835287ff134c0cb896e80a7160c2c0805307fe0f72581d5c327d6001c1a285d718d656044b940a19d060282572c0e904a2097255cc26f1cb52ade03c8a79850e40840609008944f1c5426488ee8c7318e418d47fd8ffa079a2fec6830bf90e5e0fd9592821f2ae41cb8ae5157219b453c8bfb07d2289c0fd877f11b62fdc3c68ab7074e01c440b87b90a062fcc0418bf121fa489c06b853d16aa03d45f48dc30ab62ff45fa837f021d2b9655c839706722fea55ccbf9156e2ae446d8bf695732fec53c8ab917e2020c2818bf295730fa4513898d17f529e65fd8be50a2e) (ReplayFast.packedGroup 6 0x23721accd09281a088a005c2bd001608fa17fcd75091635c208ec2ed05d6047417f82ba853f44048579093202a44b414f9120822f051408a8117020a4b1a1aac2d305aa0eba1a9c03d05a64fb2179c2bd10d10ade2ea8683056e03a403c82f309dd0ade15b937f01d10ade341878918dd02de27b80b683fb3d3c11b90c0816f17648c980b71b3e22f487e85971d7253240eb8274816f0bec2ec87112262001cacf840f00964a9405b81fd012a185c2738ea30c2107f6003804b0bb2095c07d40b7816e26e44fa85bb15261a9c91982ea82fb2dac4dc405180a22c620a6cd6d25ba120c5344113949a449425b912a81f7185ca5b40eba3260ada054d3531281029e880871521fd01de0fe80fa80ab0dfc4fb403188ae0d12004cfe700123dcc02a8fe100620ec47f2403180aa3f842ec80091ee6012c20c80311fd60bec38893ad28023fb4784840f0b1e3f8c22f807713b2370c0458715075e50c49e98fd71fd2044c28f84b31ac9022e6c18b290a1e365a03bc0eb28aa11bc1d18007005a1df49c38d9e806301547f085d90012464c7b9400980123c2402a93ad1fc100260458fed029a3f9402a8fe10bb203cc01880a3000e3f7c12e862302fa1f743f188530f4e1ebc42791bb0152029c00485b7043a10fc7f491831cee117428e840d00ee123c27e8509093505f62e6803104664a8c1508fbd075e3f5c2f7817c829b022c7f680f3006201547f085cd1cde56b4336845f0a423f8a045c0551fc21764341835304b23f3c1aa80551fc21a0c079840f1fc60534045435580aa3f8434185d907f20d4e47c82331f79022e7f284410ad60e7a02ac0551fda0d4c784825904b63f3c0458f7280ab015433683551e12102498d8233047e3ef41abc5d724f90d5620080550cda4e6498d881d057a1e5c1aa8fbd06ae3f3c11f85d72b0e3f8c9db845d0c3a18e21abd3991042468c15e80550cda08fc8f0870b25310d5698d85ef23d608fa02ac3551f9e015412b8f7286ab010402a8f7304b63fb43078add0c5a0d5c11f405580aa3c241aa8fcf0117022c2e988f086ab015478480f3081208cc9cc8fbd104e3f7c2f787b1133247e44f98fd7075e324c7f2405580aa08fc203931a80ab0d4c7f685cb0076028c1df83551f7a0d5c6e4862d103a168c306860f0f2e3f947e78a8708263f8c02a83df11e611742308fe886af0fe41fd8b7d1fc50d561a98fed00b64bf4738825f1f9e101c248435380f21fb2190d4bb1d750c763eb8c6882670c740998aa0832306442048b3c85ef17dc0338646851f12041904267a2521c5c895423d8bb224f211cc687062a50ac91382810c3104462408abe80db152c58740518f1a0144913834480a30a2c1408ab5140a07ec1ce8da91c52203c8fb88131166200c3f3877f06a60bdc573817103160e741b8828b140a07ec6d48e29101e201c8fb881311661f9c3bf838d12160354028814f00da086456c81110da21d1c189828f06b104461458a0503f638a440988b30efe1bac87e853d128a1344587406d81aa08e4461826700de01b43a687490ca6195411e86eb06b21744348811123c90d4e55a821728ee02fc94e8b0c85ef0a2c50280d51b5203a4336835315b20d2436a8219209a1bac17b823904ce0b240378adc86a70d4c75e86e113090d4e0af8b1109ea2c3a030c58b00c10d4611d8486868b2a8c5d2850f17390c8e38a84c90c6104ce097813315850c76097813116b90be633680f1113d0ade87e85fe85334a7c026869d0d920b7c2b686cc852f015c02c897684f70b542e8868f1de6147c45388ad10a61f9447d849e84db11d40f184ec84cb52fc27581e31df1086ea9e81d18a1a2a7a0e7c18903d107363b486ff12b1070e2dd88fc836b00ccaa04191a22644242018f5c82d7262c0c441678092046415495368253173caaf410ba34a478206cd19304b902965c98a1c8123001c32c400180020e52040c00122f101fe00092e480c300043ea405380020742028c0010f4900fe000888a806f0004442400f8b12344a005c2b7132100162eb88650b8900060058355000a0004267840b02ce0142005c00b00ba24fc0074001800209941ab8005001e02942c0857d1ba6177c1a984cb006e0fe4208835502ce146c42f82fb226245d418e848d05f1001601f800500161aec052400b80020992002c005007e003c0248053001606ac6364053801e001c08d804900020244016806104c9002e007804900160694636400b801e029434d9259000e01240f48dbb0d69001601f8053081600148eb881d10a645d405285d7001605ac00780490002160c2bf8581000e0a5c1328351093612641ff85ed05c200342d28689010216f421185c5278656dc17c40058016014c0b5800f014a12d4002405386aa01fc00082650826014a03fc07906a9014e1aa800125c60174132400b801e0124000800b07f2102c132835500ba01e403f400b8082002c14b40518b0215f443091d6801716042be84b50a3615fc2c0885f10c6214c41184990b420f1a002c4c71d32503c7744001800a0364005800f0b0616041ab831d0b960ff40298001008601e417c844706a6131c1e0881d0f2e01441ee40d98016003c2c1857f0b021144224835706a60be41fe84c701b2167c2ce841b22de0f6a06cc5830afe16046ed84a707ba002420e400580160f640528005063a)) (q (ReplayFast.packedGroup 6 0x2bc05a838f15e20df41b98ac515ce05ec7588c5d06ca10ec1518c58815f28141c7819b162a00dc58d8051162e2c341d992b90e362602015c19b071e2bc458a80371636014458b802b161a01b44ca402b8146066c58a8051162e00ac55a81f301822812015c0ed0cd238bc0158201017602bc17b8ef0805738bc076802b055b031c81681ab118900ae0cd805125220ec456282ad03360e3c0ff8af1162a00dc58d8b1311ce1bc4468802b062a1aac17642ad833601449488a05071e2bc401b8b1b162e513c573862b055a20521d8c19b00a228141c78af1162a2c5c01b8b1b06fa01b4987438f850e00dc58d819b162a01445028b1704fa2ad49818b0e8337066c6288da903350ace1fd8344833748441598345006e2c3c58d8b190d5e15440cd8b0115e24bd41bf880f12860ec48fb86f315ce2614758944f010608ec55a919716190ace587819b1602014458b82f9071e0acc327891b16190e3e01b8b1b24222bc44848b19071e01e4060844520a61ed4562834b28d50e3e0cd8b0100a2246c8e242f9a42236a2159c03700a22c5c159921115e224241c78445140a07ec17c444580f2030418d87b520a50e3e9088af112120e3c0fd8a0500f2030487090530f6a0d2a1c7d21115e2014458b82f993d22c62159c03716361abc58c4207806e2c6c1b9837f15ce0d140bd82a3119d066e64b8b0e806f066c3558051162e2c6401b8da915e223fc96183450d2e190c3a6821b123627a46fb91c48337078401b8da916322bc40288b170e7a14f40cd9507162a14442d888d116022c3472c8d8f2521066e0cd81e10e7a14f401b8da900a22c5c578878325860acc523834516262b9c1b88ae9128a203c093880729be0baa0cdc0371b520d2c0778081868a021c222403796320204143819b16221b4c01b419b80a22c5c13e8ab50ca2081c1a38a05033622648fb88c32446085c11d903c8337014458b877b23c64844948403780a22c5c040827d156a19441c98287140a0be4562877b0f160e3c45c88b1116e1f3c8fb8037113a488c37691e3272208ec39d92911602121c29e855d2586028c58983450bca05ccadf819a871f014458b877b040e0c5437586b3161d02061438051040e0cfc56c838f010218121c7c051162e1b543bd8207062a1aac37588b110020e3a103d229162a23ac1a28051162e2c3c1038a0526020e3e13e8ab48103014458b8b19140a0be439e853d0f161cdc3768ded15ce0e3c25883450ef62c3c60a845112364714586864f01011146adf80510da611445888083238911460288b170e9a1b5433c8ad91142300c3e7922b15890fee04383fa80a30a2402843dd8d5e0f72028c8ff15e22c640288b010a162c3a171d29f05c5113e0268a1880f726842ec88ff0f1a48448c492271b52392c0ea8345001236144c285e5002a19dc03d888911960bb431f86c4888b179400440df88da3bc468d40a1804a008c00980df00f2028221ac5d10b9a44b2219c10308d510b6267800887c30b3c16683e0884b357422b4205840a15a4924442384ba121c940441d83e207ec50b441ba31a0fb2208cded2296495a204c5f922b5101e6e5900b09a2446a202c25106cd100e34080048803010401c8fa887ff09fc10643fb8bca079a1f9c1fb07b90616a418185296d0f7e68d8f9d09fd0f763bc88c923150f6eacb882887b30bac1a543d383ae572a1e7c37703790d5e02d8a7486471fe46cf42bf884e2dda054c0a904b90a5e14b8a7482f33e5c03c8a87090e08c473e8f8282d310b493e40fb82f24742075cf17046e03ac07d8169057e0f6c795416992563d44191835681f708dc78b80eb0bde3d4c16880fb02d21a0caa180e912a629e43a141699ea205a4191c66d1e8a01048468add174238f4791416987a6181207dcf531e8a079c26c8e571e8903ae07d8f5305a203ac7a985d9062a49ec0f382ed09a205a456440fb81d6176407d915d00220f3c97c8e7112a6097207dcdd304b60f72075c3d901d63bfc07d844b087e0f7c7a840fb8bb217bc30183230bb2103c1ed85ef00be24ac22c825d01f649948e6892481f7116412e826f248103ae19185d90bde0c54003804b0886374c2278f4b1e9228847a782570172163cacf840f1e8e03ac07d83db08be31346be82e309664d9c7a643239ea60b441918eff016e110c227844d15063d2c7a48a211ea23d3c38a8c5308be3d1c20783f286470c8c4958f508647174495087e10fbe225c8d183231e9e10fc1efcf4917aa3d2a1eec5d91ea23d3c18a83dd1ea61cf41688715188a49ec17643dda53e1c4c0dd8efb06890f6e2eb869d0d9624ac16f81e7007a0af42f785d7000e1a742e286091ea247ac3368a7e87b30af416882cf057e3d4c0f38f2b0c72234c008955087a70fe484643c984fa095424343c783aa078c8a48a188787021c0048133826634621e0c08716b60022174c31b294e0eba086c10d0eb508b63138532841f1c8ca94415f964a269a0abc06322a60c1c0ab815f07860f04107822d0c663ae44928b4305d22b2462a850303790f0e03187588783175c0318918841f17bc03192f91ce204540f181d5041e09fc14088a304ba45844e9422d857a018c97c82770c7217bc11683070c66425a1d9caf1162e28142c88b0c87632bc458d8883162506460c8950a87471dfc3bc8dd0873f0a2c29043958206) (q (ReplayFast.packedGroup 6 0x18d408780cf0396035c0d18d7f22fe316c334848f1a5a14040e88d9d01a6109c1f787890ace180409a873c891f2a14038863501ae35fc22080831b3a140c6d6444180e20cdc6d384410f0a238406a80d7021e123c6bf4491950a01c467b833703a236bc0fd8dc30897369c22091d5102e1ee4225828d091f569c59d444b950a35fc29291a68857001c26f8d2d09d6125440d8da50ab6128c22c845b0856548a069ccf70e0218d4a1980d2845f035411744419b4e144c696443985b62452201c1bf2916147c756439f9ab63eea1add04b06910d461d4820c83431a0c0d0889e86570ed404342e98e160ba217cc6870805082e0ee81d30eda048417541e5886215da0e8c0f503a2344a07ac8ff01ea0cac15e802b03ca336c1058a6705f2355c1a5842901010be603881f705f1082e0f28cdb01ea0af4015828b07d2355c6ac834b04be2a3440788010a06321c5408d5083cb07941438a6683cb0a2410540f5805603d4143828914ce082c24740f591fe00ac66d80e9187626a407a8a67051609fc1f480791aae3564546880f1002140c6438d51254a51dc55281e520a609745b586ce81eb00ac66d833703ee356407a88171c5103d666d802b00e203c41cf835b1a86043c06a81f70f7203d405183371ab238a440791f706a2465a1adc35b00550e7e015807103ee0a046ab82f9951a205c3dc82f91a860d6e0418b9a85f3120c8d3420b81e200ac6ac820b0a0624ca17ac66f0e1a00fa039ca5b00ea01cc50442f3800e1022081c103008632620bcc179008623fc9088079240e199c53a828d01ca033402c896518e905e603c866705e626b4543841311fe0bd40bc8345244e157c49292bf13090bd6543841311fe484403c828d26a62dac21c417983160bd454388ff242201e4146841307f20bcc1ad82f902f242e485d90bd218624bc821439b865e02021add37d06e10bd66fa88fe85e701e444f412b8256463c737403782e600da15bc50f1a610ad6008801b04421e6a157c5d70b0e496a05fd477017d08d62dd82af04a903a601080e883f3156c2ca41e199fa33320d0c02113c9042683382b481430af419d40218212008414580a123b617b414383490bd625247668f70814300841459355000e175412c8c6f018a190422083cd01420e7c15b872a8213442c010c28b021200842f591da8213078403c8287046a175412c828b0c4e19343b086132a2e031413f8e830cd60dac907942d034207ac04381e70e3e54b45ad4021846a00849dc80210212112c03c828b1b79042614581e10baa00846db82f504fe08d403c82590c964a1c68f8615056e07e4060890502124f3c0fed09702ed07e603c828b0ae2371475887c705e607e2010c1e10516008431d8c6e83f3313c78d402183c208d4145929900f207841458907213a08d404382b7047e01e484e81e1050e08d4313835b081e153477881fd03f20a2c1cd802117110d6e14383f904b21ddc2a68c84846b078412d85d5051633a4496807906b608d414582ed05ca04640a283cd1b790d6e03c828b09220d6c2258dbc89230a2c03c82ed265236f2247ce791ab112363c48176890b17bc146826f084511be08c932c88d71bcc7d643e587ca14ba228ca99021d111619c89e9074e1d34621443b8756060a0dfd2f5037e4ba2202d21712aa39b2109c50f021d070616d81190382084a053c0a722050fee1a381bd254a318a1dac0491ce6001c0d881a503560ed49d082e1080a025c438897d09ca0e541fd440580920ed49d082e1023639cc00381a503561d7439f83fb876614121dace730a0a0fec0d581a5072a0b8400383b507650fee73983bb98e20d1a1dacdbb0eb90ece05b84168763008c97f43a38516001c2fc86ff01d21024122842b13b50db617e836c871f1c5c1c442c5858a286a0f9c33703e50dce3828a9c86b71a0c1da430383b60c0a08fc755023d0cb636c84a486531c14202430b8f060e8a0dac04103690bde0f68696803f007400f408fa1a6023a147cceb1445091600386dc8427084c4d8420f8b8248ba09ac6370269081e0088a7683e707dc2ba41a3865a068a08fc761023d066e2eb897282bb00d433d415993c651a2086c3f90a610426003872081ef0af43f740ed94760a3c19440d381ae35fa068d021117e0a8c18540bb94a20baa057d5630dbe1b6c1dd4051ab8e28aa01bd2f506fe4764130402b83362c5401b802b26de0e3c5788b1b068a0dfc4848051162e4c5c502931f165a12145808e5900df01e407192cd02b20574107402b83362c54028802b015e2cb2015c03716360e3c578806f00560dcc5738249156a02ec0cd81ff162a014458b88d12ba21ac455b8a04815f066c028806d252101be05d838f15e2066c58a8051162e4c3c98f8a05165a01b610080e3018202ba015c19b162a00dc58d806d01a20804037802b03360e3c5788b1500a22c5c4ca8b0d01c602ba068c06f03360e3c0ff8af1162a00dc58d8051162e281494880bb261e19c4468837d0ca22b1455a82072b0502ee01b8b1b033601b458a40af80f20422037c62704ba00ae1c78af103362c540288b17006e2c6c3ba890b014600ac31480c1140a4a4405780bb25824c349879309102e203c55a88e70e1e033c0e380d301a21ee44038e2f289e03dc1568ae700de079c1ad9385021a091205dc0a3005600dc58d80510182) (ReplayFast.packedGroup 6 0x1e3c8bb414f8cfa3ad471440cd8b9a1e7200bd3d3002d01fe066807f0bae053c2f7927d032a0d2418281a30cbe001c2eb81cb18e24f4c37a87948397370c3c68966834703342eb927d032a0d2416e807f000e23646cf819d9b8602aa0cac33f050a493a0a7c0cd05ba01fc0a781951bfa370c34c41959522053a0b5c5bb084e24ea0a7c14f019a484400385d70156367c30086c10fa617b42f4861f24fd053e00380ab019a01fc00386011b8617b4095d49f1b3d033603f8c6b06361a6c6e183ba80ff03342eb802b068a01fc2f6945111fe0744908850f025e338c09582b306f606f2095c00705c2079c90983710652180203fc0cd068a04ac0a7802b03da068418a88ff03a226146fb81991236143c09792a51a9a35ac5388c8b02e6035c1c8815100e201fa0a7c0070bae4f4c00b8984826b175c30185e92b86066c7c3412b8bae3c4c489812b0c0a1e3445a863c8257244c2eb86030bda13e2090c5d714d6240c36592b10b860be2066c00701de02ae2eb8f871bfa0be42ff409f8c9e19e2046c0d70c9e20fc9774063a6ba1dba01dc4dd0076175c031807b081e17fc49285eb130a198c93793d303aa23fc4da949880c73cd426e83f926360af42eb8f331332181c794403b89ba175c1fc80e91e8202342f6840f1e6a018c22b8f331dfa31cc410803b0b9602ac79092650d3a2664794408d81d23d0479d80cd1e6a0f340468f3f0b1e3ccc38d809f00120edc2658195176e370c5de409f9e7e3d042e6809f0886048479c409f9e82173479f8f330e36001c79d858f0bae3bf422c88d304ba065c7948623013e0a844dc87e326ce21d479e84b30ab102360668f351e6e03a47a08f3b087e374c79c8efd011a117c20f883d0f621f947998dd31dfa1eb400482991e520b0495040cd81d20efc066806308b5048612b8f331e420d4c38d8a0b044a00244ea8f2880c7048422380628243096c22980cd80d20aba031cf3f1e6a11247a080630976135479e800902361b8a031cf350b963cfc5a9882123463ccc38d8ee704ae3c82023c04700c6053c066404780c604842ea85d9008e04ac06480ef2ab104ae12e8ab908ad033603185ef00be175439e804701de18cca3082eb024204ac2b08727041a07a43b6816b04ba02e41474063833a16b402385d52a0e093403185ef00be03bc09a82b90666007406692f90e4e0ffa09ac0470b5a0cec2ea9507049a018c2ec80ef02b60a0413f826f0c0a09741fc813522a6454418b93d526a61c9c18c419d8baa16b40239507049a0d2c031c5ef01de09f430f92f9249e25ec00e8063075246ca0a7c27d027b0cfc927412182420b9417580ef019a175439e80470b5604ac09e826f2982097209ed2f9003619d49ab412b8c6604aa09ac30f2042055a090c5d902420a2413e89890c09048602394610b5a03bc06681090572555c18385d50e7a0484095c5ef00be09fc4bb92f88243011c2ea85ab0242121412e828129d639c2090c0ef137903362ea80150046007497c8e7104fe033412e40478b5e17546f685ef0b5a011c37e812b04ae492c1b381210c0a45042ec80ef131209fc09a80c9110228cc02d8416826b4f5498591531c76555c11f848c825718142ec848504fe2622078cb3b09f621eca9940478dfa0ee2002c3f9000a17bc140947725f608f478940058d0203c402380050d060fe439e8147127a093434187870e7a01a49f595c3051625743b486fb01de0a241a4834b0256075c1a8856727aa477c77c87be825717b4034812b03ba078c1fa831309d638dc21c89f08257274c175811d054a21c40e740bb867e02ea078c047000a0fe4ae1800705f217b4054d59f1279011e1fc8106800b0fe423383f9008e4d7c14583f9010a1a0c1fc800727d6011c00287870fe6093405495c30cda1c2c49e8e490bda17142e3924d0c5e225414487e51c8e0d2a054c3f90d02570c9f58a87246624f42f680a907e204f408640a9927a17b41fc80f104c9001602387870d020fe4ae18007000a17b42f883f9150e24f2023c68101521e1c1fc85d9008e1bec3af89a12b3a005446584e709e5043e8df821481e30a2c08740a98d060fe422d8457051615840788b03015217b4087c5af0fea108a054c6830b5e02a2078c3f92b8610f400d91990f7e24f2069d433188d030e8fb86512b65009e01380c301a633da061c0c32422369a061c58d28e9009e01381d0807f021c38f8008804f0a1c0138daf263a51d2013ccf716620cdc67b8779021e369459881f701e20e9c40b88110f9e203445280271772565c67b80f11662043c6d2877903ee0e9c40b87cf101a204445280271772030c62d837d101e47dc40c86f107d20e4c4e78da7167615047768513074a463c3568d2d01fa35fc32b8135007d030e00387b50185009e378877903ee05cc1bf8549037e009c201812b033904d68cb929d0bc625fa087c10f0ab651d2087c4ef28e9034e59881d1150a01c419b81fb073a112c19b839d2b2e2ee4069810f09221edc40a8866821f028c19b8a8503f60e740e884910ef20dfc433881710222034452810f026a35fca198da5037e1524378889b080504d619b886700e20e340c6814f02a2054c6488d9d0dc210aa087c37f03f6189c07484031a5a369426f94331afd034e19b80d30f6e20544768dac81a72a142208071031607ec1ce8007045e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c361905303d603c20adc01701aa056c1d583a90f52176457c927d0d02026a0adcca301a903ee07d80132b3903ee06a85d9002e180cae1860504aa0a241ec85eb06be1e5206ac7ab000e3c6c73880170342006c00e899305da0364116924f05de17642f780fb01aa056c0cd824d06b9035611a90d9057100b604480d5002e0684116802d048f1c7485e422d9e02437a016c0d905da264c3d585c9045a3c3c793860f10d600b43f08f2f112e38544e6422d81b2264c3d587170b92085411b87df148a420a06ccf6b046e438206ac089000e00340d08017045a41b48b3824701aa1c5c6b040d58342005c4c980d5016e097206ac0d5002e068439e85d901b103560d0831517ae097405180d50a421fe4129c471037903561458289147230b406a83970efe06f2123d167034241b400b89931ac217241238233205640ec307802c848f3c3c7938f2f09a2231a116c00d002e264c2ec87ab0342085c2f792f9249e51dc3d48011003a0bbc17e955724fa3c4c0de87950ec634d437685e1053e066c11683af013a42542328d27224508b637386e50e2e2f5c8188c528337440c7a590a311ca079a09dc2fd07520eac3524089a75a00360449111002e444c006908f04ae43bc7d48dff0fbe468c09d818f8cda46a209dc00d211e43bc00b911304ae3ea46ff87df23461f8444b808922221c5c16a813b0ba224940bc845b08ae01f4443810117a6443a09dcf570112444400b9113001a423c877921b0fba1fec11b9023219209bc738924f0f52006c17782fd214e0a6c1a68255268a1e545b54089801a0964847400d801a44440748605001a1a0c888400d84a643bc00690c9059a04ec30785cd04ca45c41238003042a378c3ef402d8d224f444f6933e801b00b47ab822d001a0ed40cd402d811200cc006860f0b9a43bc01682bd05b60b8410a90a7222627b43ee402d805a04ee00b9112805b00340168fa921de0ed402480330c1e21ac16a87dd13da20ec853402d8066094c9df91710fba005c889886b21dd00360068f57005a022611b90c8805b401418a82530c1e173400b911305b221e43ee87e10fbe45c440591a3048643bc38b95cf070e0e14328818f12190036802803d04a6183c2e6802d062a43bc16982150fba1f8c3f087df22e21f0440591a3048e090c006825f002e4bf4889810120ba1c5cae794130276098c1c281ed121900b6802803d04a6183c2e690c9059e08543ee9171277e091c7d48089002e001c0219005007a432416782150fba1fec88982a10596443c8538125005a016c118905c84a70d3414c801704a60a3c150910f05da4682150d1131d2e4012147c28f1f52012412990c9046e08c47ab835720b9094e14c828f1f52502c00b911305320d34802887905421f743fd8253204633448d08455221d0a8643c87e1112e2f64887919f21dd0a66853834f21dd0a3e11d8f5e84cb2234447425385de0bf44ce90a6833b16541e98596833701144268a74829f4d9c25682e48203166488984d1200902ae2cc8d02812b06d410a4093876a44da031c27304b9005e03f8017012a484403185d7075a17fc0ea8c7f1b3d005e0318605012a053c6fb88ff012a018c0498095029e37dc6cf80e9002e02ac4d083cd020102ae03c80aa829f001c0a78095002e018c03f85d7299217fc5b580ab051a066c2f693531822067494f8a6f01f600aa0cec5d700c617fc2f68b6b0c0a0f34395414f812a018c2eb8a87275a05e407494c916d6066c22d825700c6175ca6480ab00f2481c3a5828c8157018c2eb8d28812b001c05540938e521cbc4b54025849626ca00bc14f00c6175c00b80250c0635a427985850bd62d44a4c4025802e0a140a780250026105c0ce8d84802f094c6cf809701260254142814f004a008c00985d7002e141420b82fb1b0a185c2318e1909cd094e0a780250046004c2eb82651b3e005c1478e190ed610bc12985f4851f1bec1ea42858036004c53a4265829e004c031817922ba068e20b8604829f018c2f691ea826b16542cb87572a01018e34386810516001c43281350812018c0a785d70d0617e403f80690cfe072c0d186230845068e343868110ca04d40a7867f00c601fc00384090bae1a0c2fc80690396111c0d141cb8516481c33380070d02114c22b893f00b2015c4b2825705120dcc63e820d0dfe06241ca414f826a01fc03484130516481c2eb814f11fe26142cd867703a64f4ca468e18829f0a246d48063026a01fc140898905121a1c14580070d022194204861b0da201a4209920700d61aac0e58293029e43f46b1823d8cee26120a7ce591092520c0a78d6f191626ec5f641cb885223fa031c6870d0221942eb86c50d0e072c09a80070d022194204868300c5072e11e807f0d0e1a044328c6b04ca072c1714265847a04d403f828b000e1a1c3408865081202ac194828901de0a4c3b786d10a7a10543558793117e00ec67a814f24d249b446887850a122ab45758a1301e651e211ec1350502001c343868110ca10242eb823d249e0c243b786c4847b04d403f840f0516001c343868110ca102411e8dd3090e2b941298d4500f619fc1e6852c847b175c09a86870d02219400386830347068c3624135800e1a1c09a911880ef194406a848b00ed04c6a70812f02622d9a117c6812991089680091c71f81073e4cd90f48347) (ReplayFast.packedGroup 6 0x1a5400b80410cda395c5bc8d0906da41b2123c0170446131c72b411382260104341866d03ce405438d84c716f1044e0938bcf05a6264c1f0807f2179029e08980a6845b06ac0d28394832b00d40164191a23a51dc8364035877e03c41408035002e3dac0ca819128ee357a0cac195263608b406c4035806a08c62668e56806b0efc01a823105aa03c48b3423181e20a04a3b893c806b08c435585d3006a00e407882810d0619b41e2931b23f2208416491a3048e493c17e90a2848f41b48d5822d005108c603480f185163b1c078422b87fa447a078c0f1275a4c6c00640f1a75a00343418017241210041e28821234608ac33680f1225a46ac116909481e34eb40068683002e482420083c51042468c115866d05b20b2411680f104620114a0642318d0619b480a91ab1fa508b64c982731a1108ae9d6800d002e08ac87091f9217908ae9d6800d04560b4498d422b85024bf400b823120dd0656341866d225a3dac7659094806b065401a86831f7219b401683bf08023e9c8e092a2844b4a8c06687e10b4a25d201ac22504563eec01a802d077e10040d08fb91f4e4a8c38b87e10fbe202c8d1945d1f6a02240d0828d073a0e141a68684844b08ac1128fba845700b41158089045a3edc7d388351ef20b4c2678e56845b3e9c01684c71cae0b34116422b84563c0a01ac017005a091c7d983fd006a3de44c18fba806b005c01a422b846e08b201ac02d048e3ecc1fe8fbb099a475c41387e5045600d4781422b959e3e2411989c91e0601fc1158fba848f091c7cd824d046e3c0a126c2471f3600b42f68413257a3eec2668d4a848f091c0c1824700ba0a0c01692771f4e3de416984cf14864dc2123c02d1e06102c1198f890bee48048f58fbb073e48fa115c02d099a08aa11ac045052d08b603f8f9a806b00b401a81a11f724a8c7d3422b805a2e147d383f91689089616a8fa681370c0c04d81e883471bcc3b9415d94c2296419a8a24823f11f459f40dba4be036a033ca1d1492298c0df8a5e804b008c009802480b7183c0ae402f80b600bc94d8067023e493c14081a2823f27ac18292a508d21e540d14067a2a2019caab83ab0695019e2fb805f0456019c4c39151190227ac3b4811f2aae148a042c5991e1a3d7202dc02f0b323a5448080ab00b6104c5c2405b9d2a02144f5805b0bde261c94992fd0d7e11a434389c4810b01e44f58179010a4a2402d85ef130e4bf41bb892526a604042df855b145d0216832805b0bde261c1bb83cf0d7e3e82017c2170466166484381a113d632042038007045a00bc1d7803d048e08d411280851062254211ac17900f2104c77a92ed1ad21092042c079010a442464089eb042e0fe45ff93b709b608d48864247990219b434086870d3e2a1c20984090c12320411283af007a068453f8406805f085c119822d09a21a540174225857a28f468140cd8e2e0332017c1a1080e27ac5208179049a0894017924d1152111c80081012006117c123915f22d1093616a921e844b06842038c8113d625443ee87e10fbe1e5c44b91a3048e400c6d08fdb0d22383c38b86b70a1613d430284130449091e306888f1c1d08d603c9207095508b67868e2681f708c478f40898516181400b819b00f208b47a58f6b05aa008407d83f9001a260c4608f0f01123d92116c19b04fe00341fc8989002e08cc82a91f920dd022604480c1017a31b20adc0c5005502260cd800d02b60fe4044931a82b7056c15e819b001a07ae1fc931a82b701e413f82872a523a0c0f592f902b507ae412814a83370efc0164195802e3eea0adc34b1e3504c60438009026215ea0abc1d1005604bc1a2414f8e120baa0a4c90f26ee32b20a2cba319110456aac808682271c6413340d58bb2180a016c02d001a044c2f7800701aa01fc2ec81a1022a0b6c05b8cbb081e3ae40ca8349060a4a940a287530d0e1e544a589190502097400d9344828b046c92986a30f29045606a81a127b2021c1da89aa822700b400680d500fe4eb40d0906d22ce044c6b08717022a001c02691732b3a0524684840f0762094a08ace4b19d6021a089c0d5275a459c08992110692001c0268d852b2e370c42681450f66271c08a820e8227268406a82db000e1764026959d1b0a367c1d88da3028a0d2439682890bfe2494919866281ab4eb412393ad1e36068411680d5002e1c5c111811302ae3cec793825704de1ba47818b810072053c3d0868f1ec9055e08993ad01aa3c6c0d0822d046e055a0a7c14f0fe1055e00b82230e2e17242f785d92106055c90d825704de1f847cd924f112e4b8444386090642436a089c01704464eb406a8f1b034208b42f7805f0bb208ec12e80b7055a34cc3f88113118e056c0cd90dd21b6216c90d419b8dd206f20adc8091e5d03ee7b491591e9500b600693ad0059022600b8992805b0684016800d002e10d407d906d01121eac8b38993042a1f843ef88972346066c119815b20dd066e7b5815b89a201f207dc5d9122d03c68578ed920f1035600b80d881133c3c1198fc2805b001c0068089005a035407d815b002e176420780f107520eac14485ff124a1f44908899303364d141af82eb07f5066e04c824f0176277c33940f18bb2005c07886810d0e17e40cd86210f2a0f641808348833717143c083d881e3095c18a8b6b0bfe0a34a94835b18fe)) (q (ReplayFast.packedGroup 6 0xfa07dc31b00c607f206dc079040224141fb846f01b502d603c806f018e025c031839b0b260a2c37781ff065e08ec108827f011253a41d3880f23ee02d453d406f851601bc031808901ee53a459981f701f6031c04b827f000e1bbc1d3880f23ee018c05a8d9f1a922fac5408144820f01e480440fd80420972037c09700de03f40318d9e80df025c031806f1b3e01e4a9480e3259901be04b80c7020e0f8c03c806f133e0eca083c0631cb1031e063902101f703dc6d440c7812e031c07d80631b3e03bc145803f00c604c407e80ea81f7031c07bc0c5002503ae044847f2aea235cab340c780c623fa05ac02b01120a2c9b9806f058d011e00b8046812f1414031c28700c601d606280bd0182005caac839a80c7018c03c820904fe3a0c57c406380f20a2c30280e91e3a37dc025806300ea022e38b85dc80eb2eac5a782f11b61018e03c828b0c0a03a478e804b0bba1c5c031937f0ee224941438df704fe005c5408083117e03dc045809703ee01d41d38c9d20e6301a04bcad502b6031a03ac28b0a1e07dc01383e9192a0e9c400880e80c701e4145860501d23c741438df70096177438b8cfb15fe143c687404b802e413c07d8f4280733d2c01c8f450082174c0d08f5101d63ccc03f8f5300963d3c26981290e2a208c04b88971e4623bc795827303ce0b6456b82ab0d123d340928aaf0989012e01c8f4501d63ccc03f8f530096018c79582c90461018e01c8f45034203ac799807f1ea636fc03181e6809700e47a280eb1e6601fc7a98dbf03ce01240d8804b1cae0af41648106809713046368f4c807300e40d08f508073005c7a980391e96012c2ec927b002e3d4c0f3887905b2044c3f1403980963bfc7a585cd007201d40f3887905b21f8c750810b155501d6313804b1e9603ac79980630d56189c77f8f2b00ea0b2421f92a11e9e02d43f0404b83423d4402585d91e96005c7a988290b9a11342218f4f1e921c548c28893112a21d43f286ab10f202dc0f387f109923d342c7851f1cc1026e13787a9051a0cfc1d483ab04f217cc04d411383ce3bfc5ea8f4902163d3c21f821d03a2005c3fe410b9dfe064c53e84d7002e3d4a083c83b1e5503c6706822681c3005c3418d3501c203c42b3871301de0a2c9ea940305021e1c34192f9258e1574a8388cb093a3c440e840f18d0634d428240e1802e1a0c39e40df837206dc76482a906210366140921481a3278413540cd9e824c6c5ea8f351dde3ce2009c0791d060224145827f0026068412e80c71c72033406885a90b56017c11491f120a60bf400d825506d21d8423a852b082e037a066c0c7019a0346145927c819b031c009807904fe0a1ca948e8302b216a42ef91f1109a328a063c013018e0332011c25500463a8c98840cd834201e414395291d06056415e8349041e01e413f825d1cb60a1c14585ff0c0a17641fc952506e24c6c89d40c78b66004c0d0825d00f209fca9480c70d8608242f680792a5257146cf40c780f254a42d985a9050e001c1ad401380f2004c01084dc8027031c00b80130b5216cc00380792a5217bc73690670bda038417282ed04ba093c392804d00f20a2c6944013802600849404013818e01e413f95291d060564003801318ba1714066822923e221341de40cd850e01e4a94828b057a03442ec860503d62c22009c0cd00f209fc12e85ab04aa004ca948e8302b2005caac40cd851617fa063c0791d0634842dd85b504fe0a1ca9480c70342097412a801b23e22dfa063c5b50516031c12e80212a85031e03c827f1d0634842dd952902b2095400980232a2a1a74aac40b5912e289a04bc10b115d01d67a98f511e563bfc7a482c917a901160228035051603bc918831b0f8901161458007020e481c333828100ea011414a90e705ca017404b800715020cb44fa82bb16da09442044097806a367a047c46d005100d60838289006a36a4957803505120a2c930902100eb005c1764035806a0a2c333946d21fa023c03a84370a4e08f203ac035011e43f41c5844700e9023e3c68683244e0a0497e803528da0a2c90383f9012e02d422b94c104ae023c00440b58f1a489c145809724c2005c84381d0811f023c01e82d30d0619b432d908114fd025e20a810680eb0a2c24340358826166c0eb91cc805300a407880431152005c016869504464c6c72b84cd045500a60168035012e00a403a8086812f0a0400b802d077e1a0c04b9015225a06444c14097805a005c4c987db0fbe468c1df866d0d42025c05a81e722ce260c3128ba0812f0a0400b8113225603648918d610f52025c2238d890f2902d60c7802c8053065412b80b522ce1a0c83682bd002e00b433680410052358430780cc816b0a0497c8075002e17bc114884d2aad01d600b86830472065406380b5019600b4089828b0cda264c3ed87df234601d4895912d035206bc35091231b1213c406c8d610c8a1e5203ac02d047206544c987db0fc61f04065818b02260a2c126824703ce43fc09b898307f201d43b28f4a849b00b43418239032a264c3ed87e30f82032c0c58113051644a480a813713060fe403a87651ed1091e01682391326063e3ed87df2346063a11cc02d006a08e408981b1076a4372089c02d048e1a0c29e8113002e029c0ca8049008219b412b824d09a644b484a835915b9093634386810d06) (q (ReplayFast.packedGroup 6 0x8061da827883cb068491241db8b9e1af209cc37f027104760ea811c839b0af442341cb81ea3baa0e1c2ff00c506ce8fe89ca835f12f413d41858dc206120c9c1af03cd05fe39a893c821f12b492c82ea81eb03a428240ed879a06ca073cd2118ba043a027c087035e0ba200fc069003e0a0454085fb0bf2001c0148683006a0a149d68413008a1a1c34080170512070c076908705e6013c27481ff09ce08a40ed80430ebe14dc92f82450ae5013e34384130bf61a040e182f3000e0a0400f93ad005200d4540828901da005c022908703fa17e4341804f0af2072c3ec8447050d013e2fd8007005212bc1d18228803f01a455e80451099001e003828906924a2c0c9801f1b3e19743f485fb0bf2039c87e84290f1a166c0eb8ef9088e07342bb84310535007e0038289032617ec32e801f009e43f4214859b03aa075c77c80f512322dfa07ac68305e60a0c0f2404f800e0a241a5834900fe039c0278a8905e5013e0bf8683000e01fc144834901ce060c027834b0326197400f85bb06de0a0c7be80f5054a39442bc419380fe265a0bfc00705120d2494589a1053e473207ac9eb01e9001e0bf90fd0bf619746cf89d71a7a1a7c179800711fd05fe32e85fb00d2104c7ce8687006a07f46cf86a903863572073c0e70f1a34f46cf40e781ce197400f8abd00d1039e1408289002e17ec2fc834b04ee064c4d080b7239a3e7411c826b01ce188c0bf419384ee1a0c144865d0bf617e40e082810692236400f8abd1232005c69a8417053e0d2c3418ef904020ed40c9918704b9080677c83491d4628640e3823d02b2094410081e521f909de341828906960af432e85fb0bf20704140834911b2007c55e80171a6a0fe400a8049009a05044b0826b053e3be413b9242853f075c2cd8d9e84ef0bbc00b80290cda09dc63242838bf60bcc14184271342115a14dc5fb05e606dc498834285331a9c0ca879484ef163470b8a4104ee0a6407984932752214214cca41263608547c88a8b1f5509de70b8a4126360854363906881372c2c03880fe80c309dc0ad403d807a0182009c01301350a5e00982b080cf004c03340a5802602920aec01302b9047e009811e852b004c4c7416b80261272003c00702d5014600980508207001c081429380260d42076c01301d90a3e00383b0851b004c20e428b80260f7a143c0130845061600381848507001c15f427f80260f220bec00702f90536009814c8387001c0e142798026182a13ac0131c35073600381cc84d7004c2434073802601ca133c0130525099600390e684c7004c23c425980261592129c0070eb909460038ea8849b004c5324247802609d211ec0071d9d08e600387628463001c3b541df8026077a007c013001d08ae00988588453004c6ea41ad802606b20afc01302bd089e00383d68447004c59a4211800e14ea106c0131269082e009895e8413004c558420780263d52100c00724a107fe00389f483fb004c90341f7800e485a0f8c0131495071e0038f8a8373004c4ad41b7800e364a0d7c013143d067e0098962832b001c37f4181800e06020c9c0070f91064600993d4831f004c918417580264b1a0b2c0070dad056e009828c82b3004c1064155802628220a2c013142104de0098a308263004c51c4129802628a2092c01313f9044e0098a00821f001c2e2410b8026281a083c013142904160098a4881ff004c53140fd8026297a07dc01314ad03de0098a5c81d7004c52740e3802629b206ec01314e103460098a34818f004c4fd40c5802628b2060c013141d02f600989fe816b004c50940b3802627e2058c013143902260098a3e80f3004c50140758026294a037c01314a9018e0098a7280432834009c06f016a0314010807f050e0d2c05a80b70516181413f8989016a001c0108287069601fc05e80b11f160414105872305161814009808900f205d41038b33134a140c0314061821e4782009cdf7050e13bc063802100c20a2c071807516f601e400980a30a7a082403f80b30e823e14377834528f232d2059c02100fe17bc651805f061901d601080e306920a8c68b857680c301d4059806080eb01d4059c3f913c901d629e8021062a030405980d101c6219c1bf88170f9e004c05180750055018606080d10042038c00980070a7a031405e80b101d6336413f8bdd0726037412b8f8b020a05bc0308d7906e1018601582f700f2004c051803902ca0182075c0b1017a00847c581050cc20f9c96440d181c6004c06283448167038c03c80130412001c0688bcd068a11345de84f501fe2f0c471841707d602ca068c0d119ca031e063802081a3038c00980c501c603443c180210026028c29e857728f2036c57640e386960082068c02100260314068857706e2036e61f8d1681a3008400980a303e214f418a94f9102e203c3e791f7267a52940cf81c70aee0fa465f865101a1031e07b834a818354f406280b580420a1c009834a812f143c0e84075a94a0742037c0210182041c885406d80920452031c08905162332010c28700ea008407e8096807f0b64868402180f209fc03780c7012e0084031828b042208ec05a902101b6038c0368cc718ca021c1e0803f079a0f2c004953b07ca114440785bb0ca247dc1348217043210140aa956481b7025c063806f016a40840108063051603ec06d813101d6) (ReplayFast.packedGroup 6 0x7a018c207150e000c00793eb002e50cc9578dc3048a12a401890fd087e0434020c84d190100c608280b101fe03f424b80f6801f13cc018800f134219da007c00f000613cc018921115de43f42ad92af1b861a9c8768ee506920f0c71682e68063000c90890fd150e00443418457003e3684772882a803f4634415400f80061e348c481d5150e004434184f32b8631fc06a893d1dbe48e2002c02b04ea145403880dc8007003c2fd80050006166c0e980a50bf2007c87e86810d0e48441a489a1254a237c108842900fe265c2bb401f803e0014001800f0b36075c0ea9211069243f43438df50bf217ec0038681014a392c0e0841712ee25c45478362801f0014343868100060c5405280110d062a1c02083d1244e48448c4826700620d2c1a4809703ae00ac10482db1df23b941c6817f01f634746888d151c52054c0c64005800611cc144800300fe003c002899715b5003e022800303060b6c0148681014a0d24007828b0ffe368c39a400f808a003c72586870d02000c03f80a50bf617e420b81cb0ade25c40ca8e64801f011472580a50152023c77c8029051601ec02280030d0e1a0403f80110d06003c2a9869f09c648cc3ca92d30e061b3c12e40a980f6011401486870d02000c03f80a5000e08a42a9869f05e648cc381879525e2138c823841680f7011401486870d02000c03f80a5048a08a44bc8552808b367c0018041003e103c952821e80834d7c00fc00300fe088c0e840038512000c1fc806900d6001c01a8259001a00a404b8045198e08349cc8823112e20743cb80410efe279ca3686830022029403d80310cda00ac72c81f11c9e143c00b801f254a038c8e3870b0186435c0ed90d4800700a45438002814b02940038a8700d20a241a580110d0609743fa80db1ced000e1448209012e00ac19b8002814b00448c183a0813723dc01c4091885a003201fc3a100230044543800707f20044021806b012200d40228029002e0a240e6803f26360032048c6950021016e49880ba805f0c043844011851200bc03480110136001c1a4805b009231b4426841a80b700442fd806906960d2403f82eb054e024417982a505460c046518683005e026c2fc802901c219b43438795032a18844658277100a00e402d8ad2805f032c034807f0022026c0038029062a02941da8429005e08a2052c0a500d201fc008809b0bf217ec003817503220d24a6083ed05d646343708298814b0d2c034409b80d201fc05b834a80230334008828128ee02a2008c281051201a418a80cd042e02fc04d80290146004404782630456032c3bc81df052602944f3881715f20dfc3e7816f02ba4dec5534011819a01a43d4879504ae1a1c2f794770d7e493c17e92f9003a004403f80e121fa4624913959d0cca074c1b280f4813700a407080a3023e349407f8be72422035c04d8cd7052218d2066c2890199016e119902500b64142066c50500d201fc070878d21fa4624913814703a60754ae183490696083c34080cd1b460bacaa3819f02fe03d628c8250819b01fc18087951a72156c294837104a100fe10381111a0d00f6282801f1b3d003601d803d0246005c00690d10a0a367c1fc841309b6431c9529293208a471c41987e510f2002411c822d2981003600b80f5001a19b402280cc801b003407a817908b608d40049087007e0bb40dc40cd9f32433c00b90d1019a4a843ef91a3235242da091c03d007600d400b90d10246096c12b90cf20fe42dc914860f111e056c12f87ea8247005c01a81791f322a1c0748413219e4844acb815b04be4d4c474907f2432033615e90e5007e11ec00440638dca0bd201ed3ad00773cec001c03b1e8604b479a81a11e82018c79c860d007a3cfc01c871b06a60b544478009035e4f6c4468f3d000645d43f884210245018e01c812d1e6a03340048063088600f479f8efd032e06847a0871b00763d0c264858f0ab221dc3f28dfe80c700f479f812d1e6a06847a080390e3601ec94f873d00c6070c39c89a10339033601e8f3f025a3cd40d08f4100721c6c01d8f430e7a0b5c0668443016e3112066c0391e860b5c0d08f41007a1cf479f812703760bb454a403d807604b479a84e1007a04b479a804d028606847a08efd17aa033479c83f9087e0f420a1c2bd22e606ca066cefd0342033401ec0091e8604b479a81a11e8200f477e81431e72087479e88ab0071050e77e81a11e82251c01c403d801204b479a81a11e823d0c2e4844d0056095c0f08f21063a1c5c01e412d825a06847a0412d825a00ec0208f4316a6209c3f292a3007104b601d84cd1e85030e15e8331025a0a0c13d814306ea054407a80c3068e00241d681d3082232cc28a8cb6818707d403880c282a30d1c91440c3991a0544144827d02da35d45f780c30f85050e038812d057a062c0f3814300710a0e1c082bd03160aca13dc2bd03160d0404042798f06397a13bc07f1901025e015809719c5088e18a802e82532b0413b8223185204a44c681bc84ef06f413b8ac10a2a309a13bcc21037a09dc56080830a06309213bc1bd183a145c56042238446307c9578dc3010e2d6c61682e91845088e6138223183a00a40948481091630840038c288447088c014425984b200a2128c9b700e600e20c9c0870325068e1bc81a2848b001c1cc403b80fe00ea11cc015051d)))) (q (q (ReplayFast.packedGroup 6 0x8ec0274041807e041c01480b300f24bd402080b4809f02f402880c70ca20864134403f8006007a015c02b007e041c37d856103ca01e40288003016a030496d85b1021500fe015803f018200a4059855b117a01e497a80b50082513c08940419022229401480b30346055201fc58d007e021496d802a807f00a4059805504fa01e2014c029003f007c0aa40298056032c0aa802900f2000c1029221020e044c0108545016a1abc103846a805300ac05a815510fa141c060401f8182141c05a401582ee02fc01f8029033605dc001831b00c200fc014810102ee000c18d8041007e00a400a804f0342205c00f8c5f16c62444053853d0ab647a462b80a300c606fa030c01f010d005601f8a8d0029013e01f80410052005400f815703e500fe00a8061037900560de803f0102005402081fb02ee000c014809118ce020c0278c52812300a40bb80030636007c0208a9b04822b24a5485e70aa20fcc895855b1599020627a8ac8803f01040fd8177000606f40558081003e00fca548090803f05dc00a801f037a020c281850f18a902060bb8015003e06f4041800308e1007e00f8c392b2e05da00fc1bd008207ec00f8029009f193c4f4401f82ee565c00f4015a20e00541ce834a808305dc0208791000604c406292d7009e04da020c129037a05dc001813101020a3409b94a7025201040bb800302621dd4048c029088902060bb95970189018e20c84568013002401d4037807600245434029837a00a409b850f024900a60bb8081017e00a405794330122000c0318037159a090454d8acb0a8e2b5201bc4f516ca319c01b8c6080c7000c0318c5e817f484409440af8122120c6248503158d02462418091188e143c5634091800612240418c2f017e50cc6198091025221f4043813305d230c2048c489000602fc1ce802908ee2d742a48d2f07e5018e24184892b2e0a34069809100c62d745b08a9b01064ad2048cc3318962b34041850318c1018e97a881906fe1e0c1c685491d5a018c1f94081837a120c2448081185d00a624181bd0052565c040cc3903a2020c29f40298912565c61740039b861e248c481d300064b0c608853d0e9e484419780290a6a0202001c1a1000500a60e880d10055000e60880910e52370c0e892c30a7a1d3c3c4802b242203442878029015e525400187688053025c01480dd2b0646444c2821b01063532068c345025e0352048cdc31822074496183450a7a1d3c3c48a470e6e1be437b802b025e02440b580d101ab025c1b8850f00520374662827881a3300c914802304b90246961834503a200ac09787890e6e1bdc37c8a4705d6079c1b88c032452008c946817504b9008e011827d069100360068cab012205c44e08b8c812301d457e800d012200f4a198cef01a240cc42087cb19f2565c06a8d0e81a3034403a8afd0122343ca198cef001a00f420c951f171a2c7c67c84830c9e1dd413092bb0f9903565c68b1f04c103463aa81f8812319240cc400d99c6061c383855b0a7210641b58075007a08ec1248be124461fdc421903319de50cc04b400980d600341fc809123ae209c3f280d1001248b41df88bb002e08fa068c0d107f2024403593710019034615e818e819b02c411a845a812301ac0068091099a131c066823521d1033603582970121030e01a80bd00ee2aca022c33d15bd00c601883250089022605a8325011102fe58582b71a81018628780268007000c03040138006004a05dc0030529009e00180268163000c0bc40ab80060c2a054c00302f90296001814c813b000c123408f800624a2042c00302bd01ee001892480e7000c5b54071800649f2034c0030bfd019e001860480a3000c0a2404580062d2a020c00301a100fe0018ad0807b000c685403580062b82018c003193500be0018afa8053000c6b9401f8006310200ec0031a19006e001815a8023000c0b4400f808610cc0d4824c800f0b0404e40038512003c2fc85fb00620d2c3418003000e166c0e980e700fe0d2414090fd0ab61e340e282bd030600a43368681007e00bc1758ea3109a095497c8609002200cc00d8a7f15a5006e01481ac802300a43d98038800f003c2fc85fb006201fc1a586830692004401a800703ba017c0738b7f258a003c2fc85fb038a00a400180110d06116422b8573081e0844952810e800f00c4007834b006a00a40ac8003000e004434181e900360b6c227801f08ad006e018800f0bf217ec03f834b0502060c1a48029000603b4a4e803d003600740c481950f2a0c04175403d8692060490a8d9e806b25341a44031801e00c401e8017132d00c601a80688053000c957802901de00f2014c00f00064abc014840f051204aa014c00f00061a0c0088457000e116c2b1923504b9007e00886830502490412e400f801e141200aca8700a200ea007c289003e0054543878d0006003ca19865d15ea01cc4b4803b01b20d2200fca87003e13ca00ac015150e1e34001800f002e4abc87e9189003e075c12291cd087e01049d9401580622a1c3c68003001e4fac00b94330cba00a46e180110d0619b44b492330d4e232c00a91892b3a075c2038085239a44cc05580f309c6014456e8599029e3e3a018ca870f1a000c00793eb002e50cc32e8029255e370c0088683006248cc46580152b3a115c20c8067081a0212018c031150e) (ReplayFast.packedGroup 6 0x240d08a41012a1f8444b87dd22e2000412f800d1c4e009446a85a50d1e00a45ec834d0492090c4d7402980123d64119905e801f002400b800b0342290415e82db012a1f7c8d187e1112e015417e802726e20034713807d0049002e000801705da002c033801900f60424124802880170004004827d002e0bb415e82a300ce0fe400c800b003a003c91f804a8017000c004800b046e06b469b88ba801700e4491803a8003000400581a100560464139809304b900ae005801b0276000400a8009002e0d542a7802703ce260c3a0401f8012389c006838f0049000600581a1057a0b7416d802700360e7419f813b00f6002452080950fc2202c44b83a9036a007c1c9805526e2389c006802511aa089438b868d0d161a3c1c283890d720d3402081710ef62f6452880011cfe401c067816300a500960048f5b0466418a006c0092275002e00680250016019a006c02b0036080c006802f005a0bb2017c0090d561a74025891f02f603c2016c01900cd00ae00b80250056006c91481a1001201ec05693cf150237b40a5814925f23c74045804a8057009416f806d0056006c0d0802505be290415e839d0012385c10a87e11016493c03d9067069a002478e804b008e1772015c01b004a170401580492a6d00ae00d806700e63a8c13f402980da09aa012c0170041003e0048b09241a3c62004d3ad001e2a1c07480090199003e0078a870012005c1768025001e005c01482bd150e03a41fc80090056414487a81e71f4a43dc95080b1082623d43ee845721d643c43cb93b704ba1174230402b80122a1c074800f057a00a400b82ed03060e74668805514820bac0fe92cb0fc21f7c44b880b234601ec15d834d070a0e0c0e7807d0b4e069a014c00f057a07ac5434025802609aa007c015001e063c00b8354801f063c00a806b03ce0b3c01b8a870306484400a8017082600b2004c017004a01ac5438009030610ec49f83a900b2015c02e802b086608b40078957255a00a43b381031b3d00ae49f805d00ae00940358a870012060c1d48043019648440158015108a00b61918990805700940358a870012060c065893f00ae0ea412b89d300d600246688183242224fc02e805905d626fc3d14025862a01ac49f941700ae00ac914802d006209f400f8025168e01dc044402d862a24fc02b9417005648a41428043030a367a015c3150006006c04e8339066e0c7c3b382b515c5007e01588db003e3012015c01f11b6084c55d4025808a0cf419380c2803f484400d40198056095c074802b00e600641378e71009e4914101891c8033002c01580e901de01cc03d8005005a175c01f8025003209248338d45003e04d463840198282006c92292292856080c3aa8c3700ca099400c824f08ae35147334025800a03a40128416805b03a40028025011d00ae005814101d201ec00b803f04ba06c46dd825302ce06940d589a303fe00ac9568d9e805700fc3ab875501be2a5c0844025800a02c410581c8801703a403d8121001600fc9e780ad04920036540801b2452367a005c02f04b90016015804d0bb201a42f5807300f608bc0388017001a002c033840f275a00140169211003600940fb88be805b176403485eb045e019c20783bf1b3e00b413680ba800b013401a80051b3e49bc33182390f7651141e34035809a0f6c08a402b802e002c0104005800a00ea006c00d002e02da006c00b002e00bc010400b877e00b403f806701d2176401a8051001a0ea41d5921104ba08bc03480730bd6002c0f182271b3d002e015800b1bda472c0a78014801b0d2c01e8067081e006c9a9805100fe17649d6805b00e208bc034807b0692009400682eb023a0a942dc80ed0149016e033840f293d00f6033801b006a03a401e4051806a019c074805104ba013420785d900c20ea41d5833f045e01a42f5805b013205844c587bb0586452202dc067081e176402d804d0152367a030c067006a03a4028825d00e6004c16d804d0bb2006c1258349036e08f202dc051006a019c074825d00260b6c02685d92422006c1258069038e43ca028c04d0bb201441ed808680a3019c3f8840f0bb201cc1188d9e806b019c207807f275a0ecc1958067081e01fc9d683b3002a26443fc8d9f24220d2a018c031067a0c9c01a40478e2e0e1201ec27104b900be0249173007d009e1fc8066803f050409f80e512da0594125826a8007000c67a401d808e01c2001c00300cd00366da801a8007000c0138003005e143c01e40038006020c57b4003812e565c001877507f200740068d0500ea33bc5c686f103de120c0b9802d19f221fc98d401d812e000c3ba8051003a03ac0018775012e143c00e801e80a3339c2878af2803b03a4acb848301ae00b404f808d077e228420c84570f72028c13380f88007000c687800315fe0144041801c80ab088c010401d803a01bc4c68cf080a32bfc2818d00809f249c00d404183de07b400f403f85ca425c00a402b80420eac1d480298016016c00a4021847e0bb400a401f803e008401f8106804302d403c802900560084059804102724bd2020c029016601e41bf802b004202d413383dd0056008401480b30a8615240608003020d00ae01480b3007e041c01580150702064a015c02b003f484400f402b807e041c01480b3005601e497a880f23ee01040898eb110da)) (q (ReplayFast.packedGroup 3 0x1fc003809b132208cc29183610bde017c4e840138002002c008c06707f2004415e931b0002002412e8013000a385c0128ebf12a201fc03d87dd0fc20bac3fd880b002e0d241778da3053a4964014401780260094006800900fe389c38b807b00e60af41ce833f003e0e140c5834d0045004600a80010012097403f8073000e026c4c8800f8466148c1b085ef124e39c44e192450295002e00b803e800f000416a8006800300140058015002e0004033807b001e09bc00880210032028464f826a801f002c000801520b200242ee82d50095002e005800900ce003c9008416801f0af400b800b05b601540139371001e) (q (ReplayFast.packedGroup 2 0x1fc0398007001e026a002c00100fe2642001c00100160c5400980c9019602e412b806707f200040028017057a4c6c03f82eb1482003410b801d003209f400180ab0692099c177822113ce07647be8033035a046c4904019827a006a006c001001226bc0128ebf001a0b1471340178026032c0008009002a) (ReplayFast.packedGroup 1 0xd080030002002a001c0050022000c1da8015000201fc17540038022001400a8003000201fc1758049022d0016001800100120af4002820104ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34146 : (runProg 6 (evenMask 217) (s34146,get4 s34146 0) p34146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h44 h76 h82 h84 h86 h88 h94 h104 h106 h116 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7128,(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R Z4739 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u44 Z1823 44),(R Z5497 u124 124),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6030,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3762,Z7426,(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4884 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2039,(R Z5606 u124 124),Z2039,Z2039⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6426,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4074 u76 76),(R (R Z7716 u94 94) u104 104),(R u88 Z385 88)⟩,⟨Z1371,(R (R Z5012 u38 38) u76 76),Z1371,Z1371⟩,⟨(R u44 Z2251 44),Z5742,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3163 127),Z6721,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4524,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1519,Z5138,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5821 u106 106) u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z6920,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,Z7294,(R u65 Z27 65)⟩,⟨Z960,(R Z4766 u124 124),Z960,Z960⟩,⟨(R Z1896 u38 38),Z5534,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z6099,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z244,Z3831,(R Z7578 u94 94),Z244⟩,⟨(R Z1261 u17 17),(R Z4911 u76 76),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2109,(R Z5654 u38 38),Z2109,Z2109⟩,⟨(R u113 Z2953 113),(R Z6494 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4116 u76 76) u124 124),(R Z7801 u104 104),(R u65 Z449 65)⟩,⟨Z1400,(R Z5031 u76 76),Z1400,Z1400⟩,⟨Z2318,Z5764,Z2318,Z2318⟩,⟨Z3201,Z6781,Z3201,Z3201⟩⟩,⟨⟨Z696,Z4574,Z696,Z696⟩,⟨(R Z1628 u24 24),(R Z5160 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2511 49),(R Z5842 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,Z6980,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3682,Z7331,(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1044 u17 17) u22 22),Z4838,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z1956,(R Z5556 u38 38),Z1956,Z1956⟩,⟨(R u86 Z2795 86),Z6166,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u86 Z287 86),Z3873,(R Z7639 u94 94),(R u86 Z287 86)⟩,⟨(R u18 Z1293 18),(R Z4968 u76 76),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2144,Z5694,Z2144,Z2144⟩,⟨Z2998,Z6555,Z2998,Z2998⟩⟩,⟨⟨Z502,(R Z4342 u106 106),Z502,Z502⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5047 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2351,(R Z5788 u124 124),Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z6827,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4644 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1733 u38 38),Z5179,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2537 113),(R Z5862 u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,Z7058,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,Z7358,(R u65 Z127 65)⟩,⟨Z1141,Z4864,Z1141,Z1141⟩,⟨Z1983,Z5572,Z1983,Z1983⟩,⟨(R u127 Z2846 127),Z6291,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3974 u76 76),(R Z7672 u104 104),(R u79 Z331 79)⟩,⟨Z1330,(R Z4988 u76 76),Z1330,Z1330⟩,⟨(R u44 Z2197 44),(R Z5722 u38 38),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3063 127),(R Z6639 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4458,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1492,Z5107,Z1492,Z1492⟩,⟨Z2382,(R Z5804 u38 38),Z2382,Z2382⟩,⟨(R u127 Z3254 127),Z6855,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4704 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,(R Z5462 u124 124),Z1789,Z1789⟩,⟨Z2594,(R Z5986 u94 94),Z2594,Z2594⟩,⟨Z3493,Z7108,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3601,Z7133,(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R (R Z4744 u76 76) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1831,Z5509,Z1831,Z1831⟩,⟨Z2700,Z6054,Z2700,Z2700⟩⟩,⟨⟨Z194,Z3774,(R (R Z7437 u94 94) u104 104),Z194⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4888 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2049,(R Z5621 u38 38),Z2049,Z2049⟩,⟨Z2912,(R Z6450 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4086 u38 38) u76 76),Z7740,(R Z401 u104 104)⟩,⟨Z1382,(R (R Z5019 u76 76) u124 124),Z1382,Z1382⟩,⟨(R u44 Z2255 44),Z5749,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3175,Z6736,Z3175,Z3175⟩⟩,⟨⟨Z669,Z4530,Z669,Z669⟩,⟨(R Z1526 u22 22),Z5144,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5827,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6925 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,Z7299,(R u65 Z31 65)⟩,⟨(R Z965 u84 84),Z4815,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1901,Z5539,Z1901,Z1901⟩,⟨Z2755,Z6122,Z2755,Z2755⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3847,Z7596,(R (R Z271 u22 22) u38 38)⟩,⟨Z1267,(R Z4917 u76 76),Z1267,Z1267⟩,⟨(R Z2130 u106 106),Z5660,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2961,(R Z6518 u94 94),Z2961,Z2961⟩⟩,⟨⟨Z465,Z4142,(R Z7828 u104 104),Z465⟩,⟨Z1404,(R Z5035 u76 76),Z1404,Z1404⟩,⟨Z2327,(R Z5769 u106 106),Z2327,Z2327⟩,⟨Z3209,Z6806,Z3209,Z3209⟩⟩,⟨⟨Z706,(R (R Z4594 u38 38) u106 106),Z706,Z706⟩,⟨(R u88 Z1649 88),(R Z5165 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2525 113),(R (R Z5848 u106 106) u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R Z6994 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,Z7337,(R u65 Z66 65)⟩,⟨(R u86 Z1051 86),Z4849,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1960,Z5560,Z1960,Z1960⟩,⟨(R u86 Z2799 86),Z6243,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u86 Z292 86),Z3879,(R Z7645 u104 104),(R u86 Z292 86)⟩,⟨(R u18 Z1297 18),(R (R Z4972 u76 76) u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u44 Z2148 44),(R Z5705 u124 124),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z3014 u106 106) u124 124),Z6567,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4374,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5053 u76 76),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2358,(R Z5792 u38 38),Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z6831 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4654 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1737 u38 38),(R Z5190 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2546 49),(R Z5866 u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z7066,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3738,Z7375,Z139⟩,⟨(R Z1151 u24 24),(R Z4870 u38 38),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2016,Z5577,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z6311,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4006,Z7684,(R u79 Z343 79)⟩,⟨(R Z1338 u82 82),(R (R Z4995 u76 76) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2237 u108 108),Z5726,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3087 44),Z6659,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 Z581 44),Z4472,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1496 u94 94),Z5112,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2389,(R Z5808 u38 38),Z2389,Z2389⟩,⟨(R u127 Z3259 127),(R Z6867 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4716 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1799,(R (R Z5474 u38 38) u106 106),Z1799,Z1799⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5995,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3515,Z7112,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,Z7151,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4748 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1848,(R Z5519 u124 124),Z1848,Z1848⟩,⟨(R u49 Z2719 49),Z6067,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3814,Z7467,(R u65 Z221 65)⟩,⟨Z1236,Z4897,Z1236,Z1236⟩,⟨(R Z2053 u38 38),(R Z5635 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u49 Z2921 49),Z6462,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4096 u76 76) u106 106),(R Z7752 u104 104),(R u1 Z420 1)⟩,⟨Z1392,(R (R Z5023 u38 38) u76 76),Z1392,Z1392⟩,⟨(R u44 Z2259 44),(R Z5753 u38 38),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3186,Z6742,Z3186,Z3186⟩⟩,⟨⟨Z688,Z4540,Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5149,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,(R Z5833 u124 124),Z2478,Z2478⟩,⟨(R u127 Z3300 127),Z6961,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7305,(R u1 Z36 1)⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z4819 u106 106),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1911,(R Z5544 u106 106),Z1911,Z1911⟩,⟨(R (R Z2778 u22 22) u38 38),Z6131,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z276 86),Z3858,(R Z7617 u104 104),(R u86 Z276 86)⟩,⟨Z1280,(R Z4952 u76 76),Z1280,Z1280⟩,⟨Z2135,(R (R Z5673 u38 38) u106 106),Z2135,Z2135⟩,⟨Z2978,(R Z6530 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z475,(R Z4162 u106 106),Z475,Z475⟩,⟨(R u20 Z1408 20),(R (R Z5039 u76 76) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2339,(R Z5773 u106 106),Z2339,Z2339⟩,⟨Z3217,Z6817,Z3217,Z3217⟩⟩,⟨⟨Z715,(R Z4606 u38 38),Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5170 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),(R (R Z5852 u106 106) u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z7000,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3696,(R Z7343 u94 94),Z88⟩,⟨(R u86 Z1058 86),Z4855,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1970,(R Z5564 u124 124),Z1970,Z1970⟩,⟨(R u63 Z2815 63),Z6255,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3884,Z7651,(R u15 Z302 15)⟩,⟨(R u18 Z1303 18),(R Z4976 u76 76),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u44 Z2152 44),(R Z5710 u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3018,Z6579,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z518 15),(R Z4416 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1454,Z5088,Z1454,Z1454⟩,⟨Z2367,(R (R Z5796 u38 38) u106 106),Z2367,Z2367⟩,⟨(R u63 Z3244 63),(R Z6837 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4666 u106 106) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1760 u106 106),(R Z5422 u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5872 u124 124),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3458,(R Z7071 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3745,Z7387,(R u20 Z158 20)⟩,⟨(R u88 Z1158 88),(R (R Z4874 u38 38) u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2025 u104 104),Z5583,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2880 u52 52),Z6334,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z353,Z4038,(R Z7691 u94 94),Z353⟩,⟨Z1343,(R (R Z5003 u38 38) u76 76),Z1343,Z1343⟩,⟨(R u44 Z2243 44),Z5731,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3127 63),Z6695,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4494,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,Z5126,Z1503,Z1503⟩,⟨(R Z2396 u106 106),(R Z5813 u38 38),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3264,Z6885,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z761 15),(R Z4724 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1812,(R Z5481 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2632 113),(R Z6003 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R Z7118 u94 94),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7159,(R u65 Z23 65)⟩,⟨(R u20 Z922 20),Z4756,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1871,(R Z5530 u124 124),Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z6079,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,Z7568,(R u65 Z232 65)⟩,⟨(R Z1256 u17 17),(R Z4906 u76 76),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2104,(R Z5648 u124 124),Z2104,Z2104⟩,⟨(R u113 Z2943 113),Z6471,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4108 u76 76),Z7765,(R u65 Z440 65)⟩,⟨(R u20 Z1396 20),(R (R (R Z5027 u38 38) u76 76) u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u44 Z2263 44),(R Z5757 u38 38),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3196,Z6769,Z3196,Z3196⟩⟩,⟨⟨Z692,Z4550,Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5156,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2504 u104 104),(R Z5838 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3320,Z6972,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3665,Z7324,(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),Z4825,(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨Z1920,(R Z5551 u38 38),Z1920,Z1920⟩,⟨(R u86 Z2788 86),Z6155,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u86 Z283 86),Z3863,(R Z7634 u94 94),(R u86 Z283 86)⟩,⟨Z1286,(R Z4960 u76 76),Z1286,Z1286⟩,⟨(R u44 Z2140 44),(R Z5685 u124 124),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2988,(R Z6543 u104 104),Z2988,Z2988⟩⟩,⟨⟨Z483,Z4178,Z483,Z483⟩,⟨(R u20 Z1412 20),(R Z5043 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2345,(R Z5781 u124 124),Z2345,Z2345⟩,⟨(R Z3226 u94 94),Z6821,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4618 u38 38),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5175 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),Z5857,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R Z7020 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R Z7351 u94 94),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4860,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z1974 u104 104),(R Z5568 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2834 127),Z6270,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3903,Z7665,(R u15 Z314 15)⟩,⟨(R u18 Z1308 18),(R (R Z4982 u38 38) u76 76),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2156,(R Z5717 u38 38),Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R Z6603 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4434 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,Z5103,Z1470,Z1470⟩,⟨(R Z2374 u38 38),(R (R (R Z5800 u38 38) u106 106) u124 124),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3250 127),Z6842,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4680,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,Z5443,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2570 113) 116),Z5958,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3465,(R Z7096 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z174,Z3756,(R Z7416 u104 104),Z174⟩,⟨Z1167,Z4879,Z1167,Z1167⟩,⟨Z2035,(R Z5599 u38 38),Z2035,Z2035⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6406 u94 94),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4052 u76 76),(R (R Z7698 u94 94) u104 104),(R Z377 u24 24)⟩,⟨Z1364,(R Z5008 u76 76),Z1364,Z1364⟩,⟨(R u44 Z2247 44),(R (R Z5736 u106 106) u124 124),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3152 127),Z6711,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4510,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,Z5134,Z1510,Z1510⟩,⟨(R Z2400 u106 106),(R Z5817 u106 106),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3268 63),(R Z6894 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4733 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1818,(R Z5491 u106 106),Z1818,Z1818⟩,⟨(R u116 Z2679 116),Z6022,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3543,(R Z7122 u94 94),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7129,(R u1 Z4 1)⟩,⟨(R u79 Z787 79),(R Z4740 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1825,Z5499,Z1825,Z1825⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),Z6038,(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3763,(R Z7427 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1216 88),(R Z4885 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2040,Z5607,Z2040,Z2040⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6434,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4078 u76 76),(R (R Z7717 u94 94) u104 104),(R u88 Z391 88)⟩,⟨Z1375,(R (R Z5014 u76 76) u106 106),Z1375,Z1375⟩,⟨(R u44 Z2252 44),Z5743,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3164 127),(R Z6724 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4526 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1521 u22 22),(R Z5139 u38 38),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5822 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6921 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,Z7295,(R u65 Z28 65)⟩,⟨Z961,Z4767,Z961,Z961⟩,⟨Z1897,(R Z5535 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6106,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z3832,(R (R Z7581 u94 94) u104 104),Z247⟩,⟨Z1262,(R (R Z4912 u38 38) u76 76),Z1262,Z1262⟩,⟨Z2121,Z5655,Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R Z6495 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4118 u76 76),(R Z7802 u104 104),(R u65 Z450 65)⟩,⟨Z1401,(R Z5032 u76 76),Z1401,Z1401⟩,⟨Z2319,(R Z5766 u124 124),Z2319,Z2319⟩,⟨Z3202,(R Z6782 u94 94),Z3202,Z3202⟩⟩,⟨⟨Z697,Z4576,Z697,Z697⟩,⟨Z1629,(R Z5161 u38 38),Z1629,Z1629⟩,⟨(R u49 Z2514 49),(R Z5843 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z6981,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R Z7332 u94 94),(R u65 Z62 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z4842 u106 106),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1957,(R (R Z5557 u38 38) u124 124),Z1957,Z1957⟩,⟨Z2796,Z6167,Z2796,Z2796⟩⟩,⟨⟨Z288,Z3874,(R Z7641 u94 94),Z288⟩,⟨Z1294,(R Z4969 u76 76),Z1294,Z1294⟩,⟨Z2145,Z5698,Z2145,Z2145⟩,⟨Z3009,Z6562,Z3009,Z3009⟩⟩,⟨⟨(R Z506 u76 76),Z4356,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R Z5049 u76 76) u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2352,(R (R Z5789 u38 38) u106 106),Z2352,Z2352⟩,⟨(R u63 Z3234 63),Z6828,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4646,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1734 u38 38),Z5182,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2538 113),Z5863,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R Z7061 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,Z7360,(R u65 Z128 65)⟩,⟨Z1142,Z4867,Z1142,Z1142⟩,⟨Z2001,Z5573,Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z6302,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3978,Z7674,(R u79 Z335 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z4989 u76 76) u124 124),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2229,(R (R Z5723 u38 38) u124 124),Z2229,Z2229⟩,⟨(R Z3068 u124 124),(R Z6647 u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4464 u124 124),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1493,(R Z5108 u106 106),Z1493,Z1493⟩,⟨Z2383,(R (R Z5805 u38 38) u124 124),Z2383,Z2383⟩,⟨(R u127 Z3255 127),Z6862,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4706,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,Z5463,Z1796,Z1796⟩,⟨(R u49 Z2609 49),Z5990,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3495,Z7109,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3602,Z7135,(R u1 Z9 1)⟩,⟨(R u79 Z794 79),(R Z4745 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u44 Z1833 44),Z5510,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2701 49),(R Z6058 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3792,(R Z7440 u94 94),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4890,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2050,(R (R Z5623 u38 38) u124 124),Z2050,Z2050⟩,⟨(R u49 Z2914 49),Z6454,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z406,(R (R Z4087 u38 38) u76 76),(R Z7741 u104 104),Z406⟩,⟨Z1388,(R Z5020 u76 76),Z1388,Z1388⟩,⟨(R u44 Z2256 44),(R Z5750 u124 124),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3177,(R Z6737 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z671,Z4534,Z671,Z671⟩,⟨Z1553,Z5145,Z1553,Z1553⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5828,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),Z6928,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7300 u104 104),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z4816,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,(R Z5540 u124 124),Z1905,Z1905⟩,⟨(R Z2775 u22 22),(R Z6126 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3848,Z7604,(R (R Z272 u22 22) u38 38)⟩,⟨Z1268,(R Z4918 u76 76),Z1268,Z1268⟩,⟨(R Z2131 u106 106),(R Z5661 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,(R Z6519 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z470,Z4146,(R Z7829 u104 104),Z470⟩,⟨(R u20 Z1405 20),(R (R Z5036 u76 76) u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2329,(R Z5770 u106 106),Z2329,Z2329⟩,⟨Z3211,(R Z6807 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z708,(R (R Z4596 u38 38) u106 106),Z708,Z708⟩,⟨(R u88 Z1650 88),Z5166,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2526 113),(R Z5849 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,Z6995,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,Z7339,(R u65 Z68 65)⟩,⟨(R u86 Z1052 86),(R Z4850 u38 38),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1967,Z5561,Z1967,Z1967⟩,⟨Z2800,Z6246,Z2800,Z2800⟩⟩,⟨⟨(R u86 Z293 86),Z3880,Z7646,(R u86 Z293 86)⟩,⟨Z1298,(R Z4973 u76 76),Z1298,Z1298⟩,⟨(R u44 Z2149 44),Z5706,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3015 u106 106) u124 124),Z6571,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4386 u38 38),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5054 u76 76) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2360,(R Z5793 u38 38),Z2360,Z2360⟩,⟨(R u63 Z3239 63),(R (R Z6832 u94 94) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4658 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1750,Z5191,Z1750,Z1750⟩,⟨(R u49 Z2547 49),Z5867,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,Z7067,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7376,Z141⟩,⟨(R Z1153 u24 24),(R Z4871 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2019,(R Z5579 u124 124),Z2019,Z2019⟩,⟨Z2855,Z6318,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z4008,(R Z7688 u94 94),(R u79 Z344 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5000 u76 76) u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2238 u108 108),Z5727,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3093 u52 52),Z6666,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4478 u38 38),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1497 u94 94),(R Z5113 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2390,(R (R Z5809 u38 38) u124 124),Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R Z6868 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z758,Z4718,Z758,Z758⟩,⟨Z1800,(R Z5477 u38 38),Z1800,Z1800⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5998,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3517,Z7114,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7154 u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4749 u76 76) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u116 Z1854 116),Z5520,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2727 113),Z6070,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3816,(R Z7472 u104 104),(R u65 Z225 65)⟩,⟨Z1241,(R Z4899 u124 124),Z1241,Z1241⟩,⟨(R Z2056 u38 38),(R (R Z5636 u106 106) u124 124),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6466 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4098 u76 76),(R Z7753 u104 104),(R u1 Z426 1)⟩,⟨Z1393,(R (R Z5024 u38 38) u76 76),Z1393,Z1393⟩,⟨(R u44 Z2260 44),(R (R Z5754 u38 38) u106 106),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3192,Z6744,Z3192,Z3192⟩⟩,⟨⟨Z689,Z4542,Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5150 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2496,Z5834,Z2496,Z2496⟩,⟨(R Z3316 u124 124),(R Z6964 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3651,Z7306,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u20 (R u18 Z973 18) 20),Z4822,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1913,Z5546,Z1913,Z1913⟩,⟨(R (R Z2779 u22 22) u38 38),Z6135,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z277,Z3860,Z7622,Z277⟩,⟨Z1282,(R Z4953 u76 76),Z1282,Z1282⟩,⟨(R u44 Z2137 44),(R Z5676 u38 38),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2981,Z6535,Z2981,Z2981⟩⟩,⟨⟨Z478,(R Z4164 u106 106),Z478,Z478⟩,⟨(R u20 Z1409 20),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2342,Z5775,Z2342,Z2342⟩,⟨Z3220,(R Z6818 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R Z718 u94 94),(R Z4610 u38 38),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5172 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z5853,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R Z7002 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R Z7345 u94 94),(R u1 Z92 1)⟩,⟨(R u86 Z1059 86),(R Z4857 u124 124),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z1971 u104 104),Z5565,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2821 63),Z6258,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3885,(R Z7653 u104 104),(R u15 Z305 15)⟩,⟨(R u18 Z1305 18),(R (R Z4977 u76 76) u124 124),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2153,Z5713,Z2153,Z2153⟩,⟨(R u63 Z3024 63),Z6587,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4418,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1455,Z5091,Z1455,Z1455⟩,⟨(R Z2369 u38 38),(R (R Z5797 u38 38) u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3247 63),(R Z6838 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4668 u106 106) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1761,(R Z5424 u106 106),Z1761,Z1761⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5891,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3460,(R Z7075 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3746,Z7393,(R u20 Z160 20)⟩,⟨(R u88 Z1159 88),(R Z4875 u38 38),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2027 u104 104),(R Z5584 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6342,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z366,(R Z4042 u124 124),(R Z7693 u94 94),Z366⟩,⟨Z1345,(R Z5004 u76 76),Z1345,Z1345⟩,⟨(R u44 Z2244 44),(R Z5732 u106 106),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u63 Z3128 63),Z6698,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4498,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,Z5127,Z1504,Z1504⟩,⟨(R Z2397 u106 106),(R (R Z5814 u38 38) u124 124),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3265 63),Z6889,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4726,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1814,(R Z5488 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2633 113),Z6006,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R Z7119 u94 94),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7162,(R u65 Z24 65)⟩,⟨(R u20 Z923 20),Z4757,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R Z1892 u38 38),Z5531,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z6086,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3827,(R Z7571 u104 104),(R u65 Z237 65)⟩,⟨(R Z1257 u17 17),(R Z4907 u76 76),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2105,(R Z5650 u124 124),Z2105,Z2105⟩,⟨(R u113 Z2946 113),Z6478,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4110 u76 76),Z7768,(R u65 Z441 65)⟩,⟨Z1397,(R (R Z5028 u38 38) u76 76),Z1397,Z1397⟩,⟨(R u44 Z2264 44),(R Z5758 u38 38),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3197,(R Z6772 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z693,Z4552,Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5157 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5839 u106 106),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3321,(R Z6975 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R Z7325 u104 104),(R u1 Z42 1)⟩,⟨Z1023,Z4827,Z1023,Z1023⟩,⟨Z1922,(R (R Z5552 u38 38) u106 106),Z1922,Z1922⟩,⟨(R u86 Z2789 86),Z6162,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨Z284,Z3864,(R Z7635 u94 94),Z284⟩,⟨Z1287,(R Z4962 u76 76),Z1287,Z1287⟩,⟨Z2141,Z5686,Z2141,Z2141⟩,⟨Z2989,Z6546,Z2989,Z2989⟩⟩,⟨⟨Z484,(R Z4182 u124 124),Z484,Z484⟩,⟨Z1413,(R Z5044 u76 76),Z1413,Z1413⟩,⟨Z2347,Z5782,Z2347,Z2347⟩,⟨(R Z3227 u94 94),(R Z6822 u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4622 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5176 u106 106) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),(R Z5858 u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R Z7021 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3704,(R Z7352 u94 94),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4861 u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z1976 u104 104),(R Z5569 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2837 127),Z6278,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3931,(R Z7667 u104 104),(R u15 Z317 15)⟩,⟨Z1317,(R Z4983 u76 76),Z1317,Z1317⟩,⟨Z2189,(R (R Z5718 u38 38) u106 106),Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6626,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4444 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,Z5104,Z1471,Z1471⟩,⟨Z2376,(R (R Z5801 u38 38) u106 106),Z2376,Z2376⟩,⟨(R u127 Z3251 127),Z6846,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4688 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1786,(R Z5447 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2572 113),Z5959,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,Z7097,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z180,Z3758,Z7422,Z180⟩,⟨Z1181,(R Z4881 u124 124),Z1181,Z1181⟩,⟨Z2036,Z5600,Z2036,Z2036⟩,⟨(R (R Z2885 u24 24) u52 52),Z6410,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4062 u76 76),(R (R Z7705 u94 94) u104 104),(R Z378 u24 24)⟩,⟨Z1366,(R Z5009 u76 76),Z1366,Z1366⟩,⟨(R u44 Z2248 44),(R Z5737 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3153 127),Z6713,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4518 u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,Z5135,Z1512,Z1512⟩,⟨Z2401,(R Z5818 u106 106),Z2401,Z2401⟩,⟨(R u63 Z3269 63),Z6900,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4736 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1819,(R (R Z5492 u106 106) u124 124),Z1819,Z1819⟩,⟨(R u116 Z2685 116),Z6023,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3553,(R Z7124 u94 94),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R Z7130 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R (R Z4742 u38 38) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u44 Z1827 44),(R Z5504 u124 124),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),Z6042,(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3765,Z7432,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1217 88),(R Z4886 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2047,(R Z5610 u106 106),Z2047,Z2047⟩,⟨(R u88 Z2900 88),Z6442,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4080 u76 76),(R Z7722 u94 94),(R u88 Z393 88)⟩,⟨Z1376,(R Z5015 u76 76),Z1376,Z1376⟩,⟨(R u44 Z2253 44),(R Z5745 u124 124),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u127 Z3165 127),Z6727,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4527 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1522 u22 22),Z5140,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5824,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z6922,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R Z7296 u94 94),(R u65 Z29 65)⟩,⟨Z962,Z4803,Z962,Z962⟩,⟨Z1899,Z5536,Z1899,Z1899⟩,⟨Z2750,Z6110,Z2750,Z2750⟩⟩,⟨⟨(R Z268 u22 22),Z3837,(R Z7587 u94 94),(R Z268 u22 22)⟩,⟨Z1264,(R Z4913 u76 76),Z1264,Z1264⟩,⟨Z2125,(R Z5656 u106 106),Z2125,Z2125⟩,⟨(R u113 Z2956 113),(R (R Z6507 u94 94) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4134,(R Z7819 u104 104),(R u65 Z452 65)⟩,⟨(R u20 Z1402 20),(R Z5033 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2321,Z5767,Z2321,Z2321⟩,⟨Z3203,Z6783,Z3203,Z3203⟩⟩,⟨⟨Z702,(R Z4584 u124 124),Z702,Z702⟩,⟨(R Z1630 u24 24),(R (R Z5163 u38 38) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2518 49),(R Z5844 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z6982 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,Z7333,(R u65 Z63 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4847 u124 124),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1958,(R Z5558 u38 38),Z1958,Z1958⟩,⟨(R u86 Z2797 86),Z6234,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z289 86),Z3875,(R Z7642 u94 94),(R u86 Z289 86)⟩,⟨Z1295,(R (R Z4970 u38 38) u76 76),Z1295,Z1295⟩,⟨Z2146,(R Z5700 u124 124),Z2146,Z2146⟩,⟨(R (R Z3012 u106 106) u124 124),Z6563,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4362 u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5051 u76 76),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2354,(R Z5790 u38 38),Z2354,Z2354⟩,⟨(R u63 Z3235 63),(R Z6829 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4650 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1735 u38 38),Z5183,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2540 113),(R Z5864 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,Z7062,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,Z7361,(R u65 Z129 65)⟩,⟨Z1145,(R Z4868 u38 38),Z1145,Z1145⟩,⟨Z2002,(R Z5575 u124 124),Z2002,Z2002⟩,⟨(R u127 Z2849 127),(R Z6306 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3998,Z7676,(R u79 Z340 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4991 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2230,(R Z5724 u38 38),Z2230,Z2230⟩,⟨(R u44 Z3074 44),(R Z6651 u104 104),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u44 Z574 44),Z4466,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1494 u94 94),Z5109,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2384,(R Z5806 u38 38),Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R Z6863 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4712,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,(R Z5466 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2610 49),Z5991,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,Z7110,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7136,(R u1 Z12 1)⟩,⟨(R Z810 u76 76),(R Z4746 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u44 Z1836 44),(R Z5512 u38 38),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2706 49),Z6062,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3810,(R Z7442 u94 94),(R u1 Z201 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4894,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2051 u38 38),(R Z5624 u38 38),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u49 Z2917 49),Z6455,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4088 u38 38) u76 76),Z7747,(R u1 Z414 1)⟩,⟨Z1389,(R (R Z5021 u38 38) u76 76),Z1389,Z1389⟩,⟨(R u44 Z2257 44),Z5751,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3182,Z6738,Z3182,Z3182⟩⟩,⟨⟨Z676,Z4536,Z676,Z676⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5146 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,(R Z5830 u124 124),Z2454,Z2454⟩,⟨(R u127 Z3298 127),Z6931,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7301,(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z4817 u38 38),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1906,Z5541,Z1906,Z1906⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6127 u94 94),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3849,Z7611,(R (R Z273 u22 22) u38 38)⟩,⟨Z1273,(R (R Z4919 u76 76) u124 124),Z1273,Z1273⟩,⟨(R Z2133 u106 106),Z5662,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2972,(R Z6526 u94 94),Z2972,Z2972⟩⟩,⟨⟨Z471,(R Z4154 u38 38),(R Z7832 u104 104),Z471⟩,⟨Z1406,(R (R Z5037 u76 76) u106 106),Z1406,Z1406⟩,⟨Z2330,(R Z5771 u106 106),Z2330,Z2330⟩,⟨Z3214,Z6808,Z3214,Z3214⟩⟩,⟨⟨Z710,(R Z4598 u38 38),Z710,Z710⟩,⟨(R Z1655 u94 94),Z5167,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2527 113),(R (R Z5850 u106 106) u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,Z6997,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3692,Z7341,(R u65 Z70 65)⟩,⟨(R u86 Z1053 86),Z4851,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1968,Z5562,Z1968,Z1968⟩,⟨Z2806,(R Z6250 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z295,Z3881,Z7648,Z295⟩,⟨(R u18 Z1299 18),(R Z4974 u76 76),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u44 Z2150 44),(R Z5707 u124 124),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3016 u106 106),(R Z6574 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4394 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1447,(R Z5055 u76 76),Z1447,Z1447⟩,⟨Z2361,(R (R Z5794 u38 38) u124 124),Z2361,Z2361⟩,⟨(R u63 Z3241 63),(R Z6833 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4660 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1751,(R Z5192 u124 124),Z1751,Z1751⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z5869 u124 124),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3455,Z7069,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3741,(R Z7381 u104 104),(R u20 Z147 20)⟩,⟨(R Z1154 u24 24),(R Z4872 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2022,Z5581,Z2022,Z2022⟩,⟨Z2859,(R Z6323 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),(R Z4014 u38 38),(R Z7689 u94 94),(R u79 Z346 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5001 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2240 u108 108),Z5728,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,Z6670,Z3124,Z3124⟩⟩,⟨⟨Z586,Z4482,Z586,Z586⟩,⟨Z1499,Z5114,Z1499,Z1499⟩,⟨Z2394,(R Z5811 u38 38),Z2394,Z2394⟩,⟨(R u127 Z3261 127),Z6873,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4720,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,(R (R Z5479 u38 38) u124 124),Z1808,Z1808⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5999,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3521,Z7116,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z7156 u104 104),(R u65 Z21 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z4750 u76 76),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u116 Z1860 116),Z5521,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2731 113),(R Z6075 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3817,(R Z7473 u104 104),(R u65 Z226 65)⟩,⟨Z1247,Z4900,Z1247,Z1247⟩,⟨Z2083,(R Z5637 u106 106),Z2083,Z2083⟩,⟨Z2935,(R Z6467 u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z434 65),(R Z4100 u76 76),Z7755,(R u65 Z434 65)⟩,⟨Z1394,(R (R Z5025 u38 38) u76 76),Z1394,Z1394⟩,⟨(R u44 Z2261 44),(R Z5755 u38 38),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3194,Z6747,Z3194,Z3194⟩⟩,⟨⟨Z690,Z4544,Z690,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5152,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5835 u124 124),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3317,Z6970,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R Z7321 u94 94),(R u1 Z39 1)⟩,⟨(R u20 Z978 20),Z4823,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1918,(R Z5549 u124 124),Z1918,Z1918⟩,⟨Z2781,(R Z6143 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u86 Z281 86),Z3861,Z7632,(R u86 Z281 86)⟩,⟨Z1283,(R (R Z4957 u38 38) u76 76),Z1283,Z1283⟩,⟨(R u44 Z2138 44),(R Z5677 u38 38),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2984,Z6538,Z2984,Z2984⟩⟩,⟨⟨Z480,Z4170,Z480,Z480⟩,⟨Z1410,(R (R Z5041 u76 76) u106 106),Z1410,Z1410⟩,⟨Z2343,(R Z5777 u124 124),Z2343,Z2343⟩,⟨Z3224,Z6819,Z3224,Z3224⟩⟩,⟨⟨Z719,(R (R Z4614 u38 38) u124 124),Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),(R Z5855 u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,(R Z7009 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3699,(R (R Z7346 u94 94) u104 104),(R u1 Z104 1)⟩,⟨Z1075,Z4858,Z1075,Z1075⟩,⟨(R Z1972 u104 104),(R Z5566 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2824 63),Z6262,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3886,Z7658,(R u15 Z308 15)⟩,⟨(R u18 Z1306 18),(R Z4978 u76 76),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2154,(R Z5715 u124 124),Z2154,Z2154⟩,⟨(R u63 Z3025 63),Z6595,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4422,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1464,(R Z5095 u106 106),Z1464,Z1464⟩,⟨(R Z2370 u38 38),(R (R Z5798 u38 38) u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3248 127),Z6839,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4670 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1762 u106 106),(R Z5429 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z5939,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3462,Z7081,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3747,Z7394,(R u20 Z161 20)⟩,⟨(R u88 Z1161 88),(R Z4876 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2028 u104 104),(R Z5586 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2882 u24 24) u52 52),Z6346,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R Z374 u24 24),Z4046,(R Z7695 u94 94),(R Z374 u24 24)⟩,⟨Z1357,(R (R Z5005 u76 76) u106 106),Z1357,Z1357⟩,⟨(R u44 Z2245 44),(R Z5734 u106 106),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3140 63),Z6699,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4502,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,Z5128,Z1506,Z1506⟩,⟨Z2398,(R Z5815 u38 38),Z2398,Z2398⟩,⟨(R u63 Z3266 63),(R Z6890 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4730 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1815,(R Z5489 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2635 113),Z6007,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,(R Z7120 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7169,(R u65 Z25 65)⟩,⟨Z934,Z4758,Z934,Z934⟩,⟨(R Z1893 u38 38),Z5532,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),Z6094,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3829,Z7576,(R u65 Z238 65)⟩,⟨(R Z1259 u17 17),(R Z4909 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2107,(R Z5652 u124 124),Z2107,Z2107⟩,⟨(R u113 Z2947 113),Z6486,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4112 u76 76),(R Z7780 u104 104),(R u65 Z446 65)⟩,⟨Z1398,(R (R Z5029 u76 76) u106 106),Z1398,Z1398⟩,⟨Z2295,(R (R Z5759 u38 38) u124 124),Z2295,Z2295⟩,⟨Z3198,Z6777,Z3198,Z3198⟩⟩,⟨⟨Z694,(R Z4554 u38 38),Z694,Z694⟩,⟨Z1606,(R (R Z5158 u38 38) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2509 49),(R Z5840 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,Z6976,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3670,Z7328,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1037,(R Z4831 u106 106),Z1037,Z1037⟩,⟨Z1923,(R Z5553 u38 38),Z1923,Z1923⟩,⟨Z2793,Z6163,Z2793,Z2793⟩⟩,⟨⟨(R u86 Z285 86),Z3866,(R (R Z7636 u94 94) u104 104),(R u86 Z285 86)⟩,⟨Z1288,(R (R Z4964 u76 76) u124 124),Z1288,Z1288⟩,⟨Z2142,(R (R Z5691 u106 106) u124 124),Z2142,Z2142⟩,⟨Z2990,Z6547,Z2990,Z2990⟩⟩,⟨⟨Z485,(R Z4184 u124 124),Z485,Z485⟩,⟨(R u20 Z1414 20),(R (R Z5045 u76 76) u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2348,(R Z5784 u124 124),Z2348,Z2348⟩,⟨(R Z3228 u94 94),Z6823,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),Z4634,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z5859,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,Z7056,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,(R Z7355 u104 104),(R u65 Z118 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4862,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z1977,(R (R Z5570 u106 106) u124 124),Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6286,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3939 u38 38),(R Z7669 u104 104),(R u15 Z320 15)⟩,⟨Z1318,(R (R Z4984 u76 76) u106 106),Z1318,Z1318⟩,⟨(R u44 Z2191 44),(R Z5719 u38 38),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3061 127),Z6627,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4450,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z5105,Z1490,Z1490⟩,⟨Z2377,(R Z5802 u38 38),Z2377,Z2377⟩,⟨(R u127 Z3252 127),Z6847,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4694,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,(R Z5455 u38 38),Z1787,Z1787⟩,⟨(R u113 Z2573 113),Z5966,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,Z7106,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3759,(R Z7423 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4882,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2037,(R Z5601 u106 106),Z2037,Z2037⟩,⟨(R u116 Z2886 116),Z6411,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4070 u76 76),(R Z7708 u94 94),(R Z379 u24 24)⟩,⟨Z1369,(R (R Z5010 u76 76) u124 124),Z1369,Z1369⟩,⟨(R u44 Z2249 44),Z5739,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3154 127),Z6719,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4520 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,(R Z5136 u124 124),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5819 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),Z6917,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4737 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 Z1820 44),(R Z5493 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R u116 Z2694 116) u124 124),Z6026,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,⟨Z3557,(R Z7126 u94 94),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,Z7131,(R u1 Z7 1)⟩,⟨(R u79 Z792 79),(R Z4743 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 Z1829 44),(R Z5508 u124 124),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),Z6050,(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3773,(R Z7434 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4887 u106 106) u124 124),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2048,(R (R Z5618 u38 38) u106 106),Z2048,Z2048⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6446,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4084 u76 76),(R Z7734 u104 104),(R u88 Z396 88)⟩,⟨Z1381,(R Z5017 u76 76),Z1381,Z1381⟩,⟨(R u44 Z2254 44),(R Z5748 u124 124),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3166 127),Z6730,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4528 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1525 u22 22),(R Z5141 u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5826 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z6924,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,Z7297,(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R Z4806 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1900,Z5538,Z1900,Z1900⟩,⟨Z2753,Z6118,Z2753,Z2753⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3842,(R Z7590 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1265,(R (R Z4914 u76 76) u106 106),Z1265,Z1265⟩,⟨Z2128,Z5659,Z2128,Z2128⟩,⟨(R u113 Z2958 113),(R Z6510 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,Z4138,(R Z7822 u104 104),Z459⟩,⟨(R u20 Z1403 20),(R (R Z5034 u76 76) u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2326,(R Z5768 u106 106),Z2326,Z2326⟩,⟨Z3208,(R Z6786 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z704,(R Z4590 u38 38),Z704,Z704⟩,⟨(R Z1631 u24 24),(R Z5164 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5847 u106 106),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3357,(R (R Z6985 u94 94) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R Z7336 u104 104),(R u65 Z65 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4848,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1959,(R Z5559 u106 106),Z1959,Z1959⟩,⟨(R u86 Z2798 86),Z6242,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u86 Z290 86),Z3878,Z7643,(R u86 Z290 86)⟩,⟨(R u18 Z1296 18),(R Z4971 u76 76),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u44 Z2147 44),Z5704,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3013 u124 124),Z6566,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4364 u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5052 u76 76) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2355,(R Z5791 u38 38),Z2355,Z2355⟩,⟨(R u63 Z3237 63),(R Z6830 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4652 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1736,Z5189,Z1736,Z1736⟩,⟨Z2541,Z5865,Z2541,Z2541⟩,⟨Z3437,Z7064,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7371,(R u65 Z130 65)⟩,⟨(R Z1150 u24 24),(R (R Z4869 u38 38) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2015,Z5576,Z2015,Z2015⟩,⟨(R u127 Z2850 127),Z6310,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4002,Z7677,(R u79 Z341 79)⟩,⟨(R Z1337 u94 94),(R (R Z4993 u38 38) u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2236 u108 108),(R Z5725 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3083 44),Z6658,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u44 Z580 44),Z4470,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1495 u94 94),Z5111,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2388,(R Z5807 u38 38),Z2388,Z2388⟩,⟨(R u127 Z3257 127),(R Z6865 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4714 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1798,Z5472,Z1798,Z1798⟩,⟨(R Z2619 u52 52),Z5994,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3510,(R Z7111 u104 104),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3614,Z7144,(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4747 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u116 Z1847 116),(R Z5514 u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2707 49),Z6063,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3813,(R Z7446 u104 104),(R u1 Z213 1)⟩,⟨Z1235,(R Z4896 u124 124),Z1235,Z1235⟩,⟨(R Z2052 u38 38),(R Z5630 u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u49 Z2920 49),Z6458,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),(R Z7748 u104 104),(R u1 Z415 1)⟩,⟨Z1390,(R (R (R Z5022 u38 38) u76 76) u106 106),Z1390,Z1390⟩,⟨(R u44 Z2258 44),(R Z5752 u124 124),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3185,(R Z6741 u104 104),Z3185,Z3185⟩⟩,⟨⟨Z683,Z4538,Z683,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5147,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u44 Z2465 44),Z5831,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3299 127),Z6936,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z7303,Z35⟩,⟨Z969,Z4818,Z969,Z969⟩,⟨Z1907,(R Z5542 u38 38),Z1907,Z1907⟩,⟨(R (R Z2777 u22 22) u38 38),Z6130,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z275,Z3854,(R Z7616 u104 104),Z275⟩,⟨Z1274,(R Z4920 u76 76),Z1274,Z1274⟩,⟨(R Z2134 u106 106),Z5671,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2977,(R Z6527 u94 94),Z2977,Z2977⟩⟩,⟨⟨Z472,Z4158,Z7839,Z472⟩,⟨Z1407,(R (R Z5038 u76 76) u106 106),Z1407,Z1407⟩,⟨Z2338,(R (R Z5772 u106 106) u124 124),Z2338,Z2338⟩,⟨Z3215,(R Z6811 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z712,(R Z4602 u38 38),Z712,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5168,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),(R Z5851 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z6999,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3694,Z7342,(R Z87 u82 82)⟩,⟨(R u86 Z1057 86),(R Z4852 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1969,Z5563,Z1969,Z1969⟩,⟨(R u63 Z2814 63),Z6254,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z3883,Z7650,Z300⟩,⟨(R u18 Z1302 18),(R Z4975 u76 76),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u44 Z2151 44),Z5709,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6575 u104 104),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z512,(R Z4414 u124 124),Z512,Z512⟩,⟨Z1452,(R (R Z5056 u76 76) u124 124),Z1452,Z1452⟩,⟨Z2364,(R Z5795 u38 38),Z2364,Z2364⟩,⟨(R u63 Z3242 63),(R Z6835 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4663 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1759 u106 106),Z5419,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2549 49),(R Z5871 u124 124),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7070,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3742,(R Z7382 u104 104),(R u20 Z153 20)⟩,⟨(R u88 Z1156 88),(R Z4873 u38 38),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2024 u104 104),(R Z5582 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2862,Z6326,Z2862,Z2862⟩⟩,⟨⟨Z349,Z4034,(R (R Z7690 u94 94) u104 104),Z349⟩,⟨Z1341,(R Z5002 u76 76),Z1341,Z1341⟩,⟨Z2241,(R Z5730 u124 124),Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z6671,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z618,(R Z4486 u106 106),Z618,Z618⟩,⟨Z1501,Z5116,Z1501,Z1501⟩,⟨(R Z2395 u106 106),(R (R Z5812 u38 38) u124 124),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3263 127),Z6883,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4722 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,(R Z5480 u38 38),Z1809,Z1809⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6002 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3522,Z7117,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R Z7157 u104 104),(R u65 Z22 65)⟩,⟨Z917,Z4754,Z917,Z917⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5525 u106 106),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2732 113),Z6078,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R Z7567 u94 94),(R u65 Z227 65)⟩,⟨Z1248,(R Z4901 u124 124),Z1248,Z1248⟩,⟨Z2084,Z5643,Z2084,Z2084⟩,⟨(R u113 Z2940 113),Z6470,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4106 u76 76),Z7758,(R u65 Z437 65)⟩,⟨Z1395,(R (R Z5026 u38 38) u76 76),Z1395,Z1395⟩,⟨(R u44 Z2262 44),(R Z5756 u38 38),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3195,(R Z6768 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z691,(R Z4546 u124 124),Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5153,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5837 u124 124),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3318,(R Z6971 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7322,(R u1 Z40 1)⟩,⟨(R u20 (R u18 Z984 18) 20),(R Z4824 u124 124),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1919,Z5550,Z1919,Z1919⟩,⟨Z2787,Z6147,Z2787,Z2787⟩⟩,⟨⟨Z282,Z3862,(R Z7633 u94 94),Z282⟩,⟨Z1285,(R (R Z4959 u76 76) u106 106),Z1285,Z1285⟩,⟨(R u44 Z2139 44),(R (R Z5678 u38 38) u124 124),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2987,Z6539,Z2987,Z2987⟩⟩,⟨⟨Z482,Z4174,Z482,Z482⟩,⟨(R u20 Z1411 20),(R Z5042 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2344,Z5779,Z2344,Z2344⟩,⟨(R Z3225 u94 94),Z6820,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4616 u38 38) u124 124),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5174 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z5856,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R Z7018 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,(R Z7349 u94 94),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4859 u38 38),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z1973 u104 104),(R Z5567 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2826 63),(R Z6266 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3895,Z7659,(R u15 Z309 15)⟩,⟨Z1307,(R Z4980 u76 76),Z1307,Z1307⟩,⟨Z2155,Z5716,Z2155,Z2155⟩,⟨(R u63 Z3036 63),Z6599,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4426,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,Z5102,Z1465,Z1465⟩,⟨(R Z2372 u38 38),(R (R Z5799 u38 38) u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3249 127),(R Z6841 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4678,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1763 u106 106),Z5430,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5954,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3463,Z7095,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z163,Z3749,Z7397,Z163⟩,⟨(R u88 Z1162 88),Z4877,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2029,Z5587,Z2029,Z2029⟩,⟨(R Z2883 u24 24),Z6402,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4050 u76 76),(R Z7696 u94 94),(R Z376 u24 24)⟩,⟨Z1363,(R Z5006 u76 76),Z1363,Z1363⟩,⟨(R u44 Z2246 44),(R Z5735 u106 106),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3151 127),Z6710,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4506 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,(R Z5131 u106 106),Z1507,Z1507⟩,⟨(R Z2399 u106 106),(R (R Z5816 u38 38) u124 124),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3267 63),Z6891,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4732 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1817,(R Z5490 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6015,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,(R (R Z7121 u94 94) u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,Z7172,(R u65 Z26 65)⟩,⟨Z935,(R Z4761 u106 106),Z935,Z935⟩,⟨(R Z1894 u38 38),(R Z5533 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),Z6098,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,Z7577,(R u65 Z239 65)⟩,⟨(R Z1260 u17 17),(R Z4910 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2108,Z5653,Z2108,Z2108⟩,⟨(R u113 Z2952 113),Z6490,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4114 u76 76) u124 124),(R Z7781 u104 104),(R u65 Z447 65)⟩,⟨(R u20 Z1399 20),(R Z5030 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2300,(R Z5761 u106 106),Z2300,Z2300⟩,⟨Z3200,Z6778,Z3200,Z3200⟩⟩,⟨⟨Z695,Z4570,Z695,Z695⟩,⟨(R Z1627 u24 24),(R Z5159 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2510 49),(R (R Z5841 u106 106) u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,Z6978,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,Z7330,(R u1 Z44 1)⟩,⟨Z1038,(R Z4836 u124 124),Z1038,Z1038⟩,⟨Z1955,(R Z5555 u38 38),Z1955,Z1955⟩,⟨(R u86 Z2794 86),Z6165,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z286,Z3868,(R Z7637 u94 94),Z286⟩,⟨(R u18 Z1290 18),(R Z4966 u76 76),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2143,(R Z5692 u106 106),Z2143,Z2143⟩,⟨Z2991,Z6554,Z2991,Z2991⟩⟩,⟨⟨Z491,Z4186,Z491,Z491⟩,⟨Z1421,(R Z5046 u76 76),Z1421,Z1421⟩,⟨Z2349,Z5785,Z2349,Z2349⟩,⟨(R Z3229 u94 94),Z6825,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4636,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z5178,Z1712,Z1712⟩,⟨(R u113 Z2536 113),(R Z5860 u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R Z7057 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,Z7356,(R u65 Z126 65)⟩,⟨Z1129,Z4863,Z1129,Z1129⟩,⟨Z1978,(R Z5571 u106 106),Z1978,Z1978⟩,⟨(R u127 Z2841 127),Z6290,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3959,(R Z7671 u104 104),(R u79 Z328 79)⟩,⟨Z1324,(R Z4987 u76 76),Z1324,Z1324⟩,⟨(R u44 Z2193 44),(R Z5721 u38 38),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3062 127),(R Z6631 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4454,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R Z5106 u38 38),Z1491,Z1491⟩,⟨Z2378,(R Z5803 u38 38),Z2378,Z2378⟩,⟨(R u127 Z3253 127),(R Z6849 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4696,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,(R Z5457 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2575 113),Z5982,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,(R Z7107 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3761,Z7424,(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4883 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2038,Z5604,Z2038,Z2038⟩,⟨(R u88 Z2889 88),(R Z6423 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4072 u76 76),(R (R Z7714 u94 94) u104 104),(R u88 Z382 88)⟩,⟨Z1370,(R Z5011 u76 76),Z1370,Z1370⟩,⟨(R u44 Z2250 44),(R Z5741 u124 124),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3162 127),(R Z6720 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4522,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,Z5137,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5820 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z6919,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4738 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1822,Z5495,Z1822,Z1822⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),Z6027,(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩,⟨Z3559,(R Z7127 u94 94),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34146 ok34146)
