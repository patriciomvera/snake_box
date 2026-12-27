import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s28079 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 107214061240366) (lf 155655) (lf 155655)) (node (lf 64324987412501) (lf 92363808997416) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040021) (lf 115455096930316) (lf 2040021) (lf 2040021)) (node (lf 1153060609606779068) (lf 103358120001556) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10035389081661512728588) (lf 1080981571400237142) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 68723570810909) (lf 7600878308063751618604) (lf 68723570810909) (lf 68723570810909)) (node (lf 12986944728738600452128) (lf 860285396771553322) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178789) (lf 882795693897973796) (lf 3178789) (lf 3178789))) (node (node (lf 6509830161) (lf 837748699420852240) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 8265096203806836424750) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194667) (lf 108864469827654) (lf 7584194667) (lf 7584194667)) (node (lf 3359063) (lf 9002893911361545863218) (lf 3359063) (lf 3359063))) (node (node (lf 1417261) (lf 774704902646890524) (lf 1417261) (lf 1417261)) (node (lf 132506252353743) (lf 1008923970718318664) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104933028069) (lf 103358120001548) (lf 139104933028069) (lf 139104933028069)) (node (lf 954870333050617872) (lf 990895279363031100) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 2483134469) (lf 123158389325876) (lf 2483134469) (lf 2483134469)) (node (lf 11437512781245968695318) (lf 1008898681950765096) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9224371956933029675162) (lf 14965735444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 945863679390810132) (lf 2105567) (lf 2105567))) (node (node (lf 83418980840616371454885892) (lf 6346382602065745772560) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1441222253529727008) (lf 7896134299634698403884) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1925351) (lf 105015306682418) (lf 1925351) (lf 1925351)) (node (lf 3375413) (lf 9003001990056021557284) (lf 3375413) (lf 3375413))) (node (node (lf 95119098552453) (lf 9297978747454954586128) (lf 95119098552453) (lf 95119098552453)) (node (lf 7315628101) (lf 1008908577555300404) (lf 7315628101) (lf 7315628101)) (node (lf 16175194287) (lf 1004423677276291154) (lf 16175194287) (lf 16175194287)) (node (lf 3539297) (lf 1098981670956531768) (lf 3539297) (lf 3539297))) (node (node (lf 103915460059301) (lf 1008892084880834588) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410819158163) (lf 9298122896727891165262) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130775) (lf 103361341259788) (lf 16712130775) (lf 16712130775)) (node (lf 1080971123422527516) (lf 8117504248913009967172) (lf 1080971123422527516) (lf 1080971123422527516)))) (node (node (node (lf 1384583) (lf 954870335869190202) (lf 1384583) (lf 1384583)) (node (lf 11511308765289750364200) (lf 8855419032465845207080) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8389402717) (lf 1004400584444756004) (lf 8389402717) (lf 8389402717)) (node (lf 1056893) (lf 1098999263142838292) (lf 1056893) (lf 1056893))) (node (node (lf 1286173) (lf 7822176171160722800656) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 9150666019036560490540) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 882808887433527356) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 91266713714726) (lf 3408193) (lf 3408193))) (node (node (lf 100617059360903) (lf 8265069165716397735952) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858267791) (lf 1117010363385823284) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175186128) (lf 134148204101727) (lf 16175186128) (lf 16175186128)) (node (lf 3309941) (lf 990906273405468728) (lf 3309941) (lf 3309941))) (node (node (lf 385069) (lf 8265105201110486532124) (lf 385069) (lf 385069)) (node (lf 51132995510293) (lf 9150593984532266614870) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018101) (lf 111057654333452) (lf 17249018101) (lf 17249018101)) (node (lf 954870334661230632) (lf 936857581124190278) (lf 954870334661230632) (lf 954870334661230632)))) (node (node (node (lf 1171471) (lf 1008919577168183374) (lf 1171471) (lf 1171471)) (node (lf 9224227824150619963546) (lf 8043564137036567134252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520916) (lf 90167202013220) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3219847) (lf 891802890870915108) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 8855211853688846254096) (lf 221207) (lf 221207)) (node (lf 57729796874311) (lf 7600896323561772761134) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 1004423676336767044) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490121) (lf 93465736970282) (lf 3490121) (lf 3490121))) (node (node (lf 11342758052) (lf 9298239956233342550032) (lf 11342758052) (lf 11342758052)) (node (lf 53331750412361) (lf 8855401025763917086774) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 936838887815544844) (lf 16846315699) (lf 16846315699)) (node (lf 3383707) (lf 7748515319844572790844) (lf 3383707) (lf 3383707))) (node (node (lf 92487031319405306755432466) (lf 8855211866882985787432) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1098999269653364932) (lf 105014366601228) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329366077) (lf 882795691481792532) (lf 68727329366077) (lf 68727329366077)) (node (lf 878301994438541356) (lf 990906274479308880) (lf 878301994438541356) (lf 878301994438541356))))) (node (node (node (node (lf 1204357) (lf 981891932828155950) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 1080956277062271016) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626072694859) (lf 12818645004) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056887) (lf 115454224302100) (lf 1056887) (lf 1056887))) (node (node (lf 3422724115) (lf 1008926176385433690) (lf 3422724115) (lf 3422724115)) (node (lf 139100905906333) (lf 8855256905078282829868) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101305041) (lf 1004410480452206634) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 891802893152731172) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 963849490866274320) (lf 352291) (lf 352291)) (node (lf 6241738821) (lf 8855401021365870575662) (lf 6241738821) (lf 6241738821)) (node (lf 8389501029) (lf 1099000917913403462) (lf 8389501029) (lf 8389501029)) (node (lf 3490135) (lf 8117504239017405317170) (lf 3490135) (lf 3490135))) (node (node (lf 7315234859) (lf 8043555121041219354652) (lf 7315234859) (lf 7315234859)) (node (lf 131956429430990) (lf 1080983764853276744) (lf 131956429430990) (lf 131956429430990)) (node (lf 9298276040563618513108) (lf 114354578456588) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 1008913528579162128) (lf 7674737355146901635140) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 4630814725) (lf 131954482479156) (lf 4630814725) (lf 4630814725)) (node (lf 104465887019174) (lf 7822347321140702724136) (lf 104465887019174) (lf 104465887019174)) (node (lf 53332555817045) (lf 107758515421204) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 1098986069003108372) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 702640711539064848) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 9298086849239174463532) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1099000916571226162) (lf 1990891) (lf 1990891)) (node (lf 3408183) (lf 7231925408891845099558) (lf 3408183) (lf 3408183))) (node (node (lf 8412490009117514285188) (lf 8855274904083629555728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124504285802479684) (lf 116553870278708) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040911023) (lf 1099000918718709842) (lf 16040911023) (lf 16040911023)) (node (lf 3309923) (lf 945863679390810168) (lf 3309923) (lf 3309923))) (node (node (lf 12617883818) (lf 837755297430192156) (lf 12617883818) (lf 12617883818)) (node (lf 8043744303020015894674) (lf 8855401042256591503444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 945863679390810124) (lf 16577781975) (lf 16577781975)) (node (lf 878296496611885096) (lf 8117513256112264724548) (lf 878296496611885096) (lf 878296496611885096)))) (node (node (node (lf 92368641507460) (lf 1135014320964337722) (lf 92368641507460) (lf 92368641507460)) (node (lf 11585104750433446281242) (lf 9150593959243499175976) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6241820701) (lf 882810541331480612) (lf 6241820701) (lf 6241820701)) (node (lf 8657969249) (lf 747687701855387684) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127537679366701088780) (lf 8855193839290336739344) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687899719) (lf 95662343880750) (lf 56630687899719) (lf 56630687899719)) (node (lf 134155788124324) (lf 891820484734795844) (lf 134155788124324) (lf 134155788124324)) (node (lf 3547567) (lf 882798990016839722) (lf 3547567) (lf 3547567))) (node (node (lf 8486322021408760414342) (lf 7896161305839299887120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717199) (lf 1117015860944044084) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 107756703088652) (lf 1990771) (lf 1990771)) (node (lf 3424633) (lf 990907372917112888) (lf 3424633) (lf 3424633))) (node (node (lf 925743) (lf 8855419025868775440412) (lf 925743) (lf 925743)) (node (lf 12544200348022960848916) (lf 8855446081551400173658) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8389615675) (lf 990906273405468684) (lf 8389615675) (lf 8389615675)) (node (lf 1008913530189774888) (lf 945864780378947654) (lf 1008913530189774888) (lf 1008913530189774888)))) (node (node (node (lf 9731956875) (lf 1135020368882270286) (lf 9731956875) (lf 9731956875)) (node (lf 4094124077) (lf 9297942734051098345516) (lf 4094124077) (lf 4094124077)) (node (lf 1135030266232471708) (lf 105014500982822) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3457297) (lf 90166933258276) (lf 3457297) (lf 3457297))) (node (node (lf 778263) (lf 6715398548333900709904) (lf 778263) (lf 778263)) (node (lf 1477237857751474244) (lf 954858784151896110) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 108807751488355205487820840) (lf 107764958199876) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440975) (lf 891810587452309554) (lf 3440975) (lf 3440975))) (node (node (lf 102816082665643) (lf 6862945485923151052828) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843434513) (lf 1135009369000837178) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867123) (lf 91263223513100) (lf 68727597867123) (lf 68727597867123)) (node (lf 3539327) (lf 9002893916859104002108) (lf 3539327) (lf 3539327))) (node (node (lf 1089973376620322978) (lf 6715398561528040243240) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12618104422856248573974) (lf 122606686879756) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852565098911132447113276) (lf 990882084149297172) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (node (lf 981891932693938220) (lf 990907373722501202) (lf 981891932693938220) (lf 981891932693938220))))) (node (node (node (node (lf 1204359) (lf 1135014320159031342) (lf 1204359) (lf 1204359)) (node (lf 64325524299813) (lf 8264961092519480180776) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139091) (lf 14966161420) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 134148203675668) (lf 1007727) (lf 1007727))) (node (node (lf 14161240211) (lf 1080987066810892384) (lf 14161240211) (lf 14161240211)) (node (lf 1135011022429847708) (lf 927836086473392172) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 843877) (lf 1004406082942500914) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 909817291930681380) (lf 3309863) (lf 3309863))) (node (node (lf 1400995) (lf 1116971880478572560) (lf 1400995) (lf 1400995)) (node (lf 6241738765) (lf 8855446057362144362542) (lf 6241738765) (lf 6241738765)) (node (lf 7584211023) (lf 111057922941002) (lf 7584211023) (lf 7584211023)) (node (lf 3473755) (lf 990889781536456754) (lf 3473755) (lf 3473755))) (node (node (lf 4094009381) (lf 9297933718055750565916) (lf 4094009381) (lf 4094009381)) (node (lf 1080987069898670224) (lf 1135030259721961544) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1135041812513980628) (lf 7248216076) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 878296495806578716) (lf 9002902928456405270596) (lf 878296495806578716) (lf 878296495806578716)))) (node (node (node (lf 4765048839) (lf 927848737836482614) (lf 4765048839) (lf 4765048839)) (node (lf 3825655861) (lf 8043735271623384268840) (lf 3825655861) (lf 3825655861)) (node (lf 6241869909) (lf 120952655151124) (lf 6241869909) (lf 6241869909)) (node (lf 2023615) (lf 111057922768916) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 9297861653864642740240) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 9150539918246993887276) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 122608834625592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277113) (lf 990883183661088806) (lf 3277113) (lf 3277113))) (node (node (lf 88859811120685952419553314) (lf 981863889644355600) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100949364644900102929465414) (lf 138546787188788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211049) (lf 122610311331932) (lf 7584211049) (lf 7584211049)) (node (lf 3244397) (lf 1098986069003108408) (lf 3244397) (lf 3244397))) (node (node (lf 3154468903) (lf 1008892084880998428) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 9298167936022699835476) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1098986069003108364) (lf 2039929) (lf 2039929)) (node (lf 107213658423336) (lf 990899677141106756) (lf 107213658423336) (lf 107213658423336)))) (node (node (node (lf 11476787339) (lf 123156241842248) (lf 11476787339) (lf 11476787339)) (node (lf 138001394393267) (lf 9298275998224501112872) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218715) (lf 1004411579561197604) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050865) (lf 801730897383931940) (lf 17249050865) (lf 17249050865))) (node (node (lf 12617752730) (lf 774698304234946576) (lf 12617752730) (lf 12617752730)) (node (lf 127008023109831) (lf 1080959575597154350) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 1004413780731969604) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 93465736577066) (lf 3342661) (lf 3342661))) (node (node (lf 3825541159) (lf 8043744265628499492880) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092566125297806) (lf 1135043453861691444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7718199347) (lf 134148203380748) (lf 7718199347) (lf 7718199347)) (node (lf 3539321) (lf 120953259130936) (lf 3539321) (lf 3539321))) (node (node (lf 925741) (lf 6715389554328785485864) (lf 925741) (lf 925741)) (node (lf 14295916741) (lf 9298276025712291807322) (lf 14295916741) (lf 14295916741)) (node (lf 16980599003) (lf 120953259130892) (lf 16980599003) (lf 16980599003)) (node (lf 1116999921246863400) (lf 936859780415881290) (lf 1116999921246863400) (lf 1116999921246863400)))) (node (node (node (lf 11745222795) (lf 1008922875703066708) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860085) (lf 927836086473228332) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 1004410480183771174) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 846766896878944292) (lf 3277077) (lf 3277077))) (node (node (lf 1826971) (lf 7822203192758487072784) (lf 1826971) (lf 1826971)) (node (lf 5302214667) (lf 1116988373153153070) (lf 5302214667) (lf 5302214667)) (node (lf 7315742763) (lf 1098986069003329604) (lf 7315742763) (lf 7315742763)) (node (lf 3162451) (lf 1098976173398360114) (lf 3162451) (lf 3162451))) (node (node (lf 129205167038635) (lf 8264898035527627112476) (lf 129205167038635) (lf 129205167038635)) (node (lf 7584096337) (lf 1008919572671742024) (lf 7584096337) (lf 7584096337)) (node (lf 68727597867093) (lf 93462246801420) (lf 68727597867093) (lf 68727597867093)) (node (lf 774708755769425936) (lf 909830485801779260) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 33538930286643) (lf 7822203205952626606120) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116164807) (lf 107764957872140) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067049149) (lf 97860293378068) (lf 139105067049149) (lf 139105067049149)) (node (lf 1080971124496269356) (lf 120953527664732) (lf 1080971124496269356) (lf 1080971124496269356))))) (node (node (node (node (lf 1597579) (lf 113262784528436) (lf 1597579) (lf 1597579)) (node (lf 93091568025198314593337364) (lf 8264979106917989695528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407855819) (lf 122606552645652) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889000144529899614) (lf 1098981670956531732) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 46731190509573) (lf 1117024662070427760) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564847) (lf 1080958476085690412) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 891817741525762098) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 8117513238520078680100) (lf 3211569) (lf 3211569))) (node (node (lf 88255274414894044227608610) (lf 7822239221555506102288) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5436383245) (lf 100060390408244) (lf 5436383245) (lf 5436383245)) (node (lf 110620845065368920025317422) (lf 990906273606893648) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3440993) (lf 891816085010481208) (lf 3440993) (lf 3440993))) (node (node (lf 7315365933) (lf 8855220867485170778140) (lf 7315365933) (lf 7315365933)) (node (lf 102158438020456222141603906) (lf 8265096221399022469198) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 909830483788398604) (lf 8121147447) (lf 8121147447)) (node (lf 107212853280796) (lf 909834883848290372) (lf 107212853280796) (lf 107212853280796)))) (node (node (node (lf 11208351879) (lf 1080971125167358006) (lf 11208351879) (lf 11208351879)) (node (lf 3825639465) (lf 9298113868637915480104) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605853) (lf 860278799299035172) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 990907372917112852) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 6715371526736136437776) (lf 12550627467) (lf 12550627467)) (node (lf 125358554259650) (lf 9150548925446248644652) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047258149) (lf 12818677816) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 882796793409601574) (lf 3506491) (lf 3506491))) (node (node (lf 96218610196615) (lf 1134986279256653840) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300615) (lf 1080980466318344244) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584161873) (lf 7248609375) (lf 7584161873) (lf 7584161873)) (node (lf 3482023) (lf 1098987168514752568) (lf 3482023) (lf 3482023))) (node (node (lf 855780147877691534) (lf 8265096193911231774748) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 8855419057754612645974) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872496543863466164280) (lf 1098987168514752524) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 878304193193394216) (lf 1098986069003403332) (lf 878304193193394216) (lf 878304193193394216)))) (node (node (node (lf 13624500363) (lf 138551552344136) (lf 13624500363) (lf 13624500363)) (node (lf 138001260044443) (lf 783720897994670124) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053766813) (lf 990882084351082532) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952545) (lf 8117369123332002562084) (lf 17248952545) (lf 17248952545))) (node (node (lf 14765490333) (lf 7822194185559232315408) (lf 14765490333) (lf 14765490333)) (node (lf 1035945575395639430) (lf 7896026214343152943150) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 945863686705791044) (lf 16577781927) (lf 16577781927)) (node (lf 3375433) (lf 9002893906963499352106) (lf 3375433) (lf 3375433))) (node (node (lf 7046766629) (lf 9298122862643030704144) (lf 7046766629) (lf 7046766629)) (node (lf 5436465225) (lf 8855392018564662329398) (lf 5436465225) (lf 5436465225)) (node (lf 16443662515) (lf 846766893925957644) (lf 16443662515) (lf 16443662515)) (node (lf 3416479) (lf 134148204068920) (lf 3416479) (lf 3416479))) (node (node (lf 11216124825265393434640) (lf 7822194198753371848744) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 14832804037) (lf 107764958093380) (lf 14832804037) (lf 14832804037)) (node (lf 16846250171) (lf 134148204101644) (lf 16846250171) (lf 16846250171)) (node (lf 94568939159596) (lf 990902975944425546) (lf 94568939159596) (lf 94568939159596)))) (node (node (node (lf 13892968591) (lf 1135023667417153620) (lf 13892968591) (lf 13892968591)) (node (lf 8389107765) (lf 1080958476085526572) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 105014501408806) (lf 1827031) (lf 1827031)) (node (lf 3440925) (lf 7453367401470543560740) (lf 3440925) (lf 3440925))) (node (node (lf 2214830097) (lf 8855220860888101011472) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 8855364992568851546158) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 945864786217418822) (lf 16846250187) (lf 16846250187)) (node (lf 3342675) (lf 7674728338052042227762) (lf 3342675) (lf 3342675))) (node (node (lf 8633913991695816810658) (lf 6420241642551826022428) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53331750363153) (lf 1080980466318344264) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434528969722038816768052) (lf 93465736462348) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 878301992559493136) (lf 936852083834486844) (lf 878301992559493136) (lf 878301992559493136))) (node (node (lf 33538661834773) (lf 9150368779262130241576) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711950551) (lf 122608834625548) (lf 16711950551) (lf 16711950551)) (node (lf 139104664395965) (lf 936846584397053972) (lf 139104664395965) (lf 139104664395965)) (lf 1135014320024813612))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927848737299611694) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286629) (lf 954855485616848936) (lf 33538930286629) (lf 33538930286629)) (node (lf 2040033) (lf 122609640030220) (lf 2040033) (lf 2040033)) (node (lf 1139548161054572732) (lf 107756703383572) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14026940559) (lf 1117010368419266646) (lf 14026940559) (lf 14026940559)) (node (lf 103916399599773) (lf 7822239236948668891180) (lf 103916399599773) (lf 103916399599773)) (node (lf 12987084341976450695200) (lf 105014769418282) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195173) (lf 882795694166409252) (lf 3195173) (lf 3195173))) (node (node (lf 794657) (lf 79169669464080) (lf 794657) (lf 794657)) (node (lf 5436432453) (lf 8855392014166615818286) (lf 5436432453) (lf 5436432453)) (node (lf 8389501035) (lf 108858899685446) (lf 8389501035) (lf 8389501035)) (node (lf 3408215) (lf 7674737345251296985138) (lf 3408215) (lf 3408215))) (node (node (lf 3020251173) (lf 7600833263271384809500) (lf 3020251173) (lf 3020251173)) (node (lf 123709085573265) (lf 1080981565829988424) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104933028053) (lf 107756703383564) (lf 139104933028053) (lf 139104933028053)) (node (lf 963877532305375248) (lf 9003002003250161090620) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 4630618117) (lf 131948911951907) (lf 4630618117) (lf 4630618117)) (node (lf 11437512781245968597014) (lf 1080956277062434856) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956933029609626) (lf 103360468844564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 990899676335603732) (lf 2105535) (lf 2105535))) (node (node (lf 5838921751) (lf 6420169578360718196752) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 8043708252224643252268) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 97863514972210) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 90167202086948) (lf 3424565) (lf 3424565))) (node (node (lf 125905692598437) (lf 837748700360425488) (lf 125905692598437) (lf 125905692598437)) (node (lf 6241689613) (lf 1080966172666970164) (lf 6241689613) (lf 6241689613)) (node (lf 16040943823) (lf 115461539594322) (lf 16040943823) (lf 16040943823)) (node (lf 3162467) (lf 891820483057057848) (lf 3162467) (lf 3162467))) (node (node (lf 103365704237220) (lf 1080949679992504348) (lf 103365704237220) (lf 103365704237220)) (node (lf 133605361377491) (lf 8265123242996786741326) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 1098981670956531724) (lf 16712130743) (lf 16712130743)) (node (lf 1116999920441557020) (lf 936856481612562500) (lf 1116999920441557020) (lf 1116999920441557020)))) (node (node (node (lf 1187973) (lf 1008913531397734458) (lf 1187973) (lf 1187973)) (node (lf 33539064487979) (lf 9150566937645734903848) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321693) (lf 105014366765092) (lf 6510321693) (lf 6510321693)) (node (lf 8658034801) (lf 7248609300) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537050976269) (lf 7895963147455695224848) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834058006599) (lf 9298239971626505338924) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 990895278490615868) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 7231925411090868355114) (lf 3440961) (lf 3440961))) (node (node (lf 6715398561535624495238) (lf 8855364976076177129488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405666967695) (lf 1008926169741606964) (lf 131405666967695) (lf 131405666967695)) (node (lf 140753663541456) (lf 134155384815724) (lf 140753663541456) (lf 140753663541456)) (node (lf 3252619) (lf 114356189265976) (lf 3252619) (lf 3252619))) (node (node (lf 385065) (lf 8855401011470265925660) (lf 385065) (lf 385065)) (node (lf 64327672045589) (lf 9298167937122211463254) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200477940) (lf 111057922768908) (lf 140754200477940) (lf 140754200477940)) (node (lf 963877533915988008) (lf 936857581392625734) (lf 963877533915988008) (lf 963877533915988008)))) (node (node (node (lf 3154255887) (lf 1008919579315667022) (lf 3154255887) (lf 3154255887)) (node (lf 9224227823600260169882) (lf 8264925065921484406828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008927827197329564) (lf 122606553235492) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3285391) (lf 936838887815708708) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 9150359758868735950864) (lf 221199) (lf 221199)) (node (lf 57729796874309) (lf 7896044228741662457902) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 107764958167108) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539273) (lf 1098971775352242218) (lf 3539273) (lf 3539273))) (node (node (lf 1400875) (lf 6346436651858344083484) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 9150666024534118629430) (lf 62127843434569) (lf 62127843434569)) (node (lf 16309182643) (lf 90166933094412) (lf 16309182643) (lf 16309182643)) (node (lf 3408255) (lf 8117450201319434911804) (lf 3408255) (lf 3408255))) (node (node (lf 102816619585683) (lf 9150359772062875484200) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 90166329114636) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 891802890870751252) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 878304193461829676) (lf 114356457898064) (lf 878304193461829676) (lf 878304193461829676))))) (node (node (node (node (lf 1335429) (lf 1008913530592428078) (lf 1335429) (lf 1335429)) (node (lf 64325255864357) (lf 1116985074618105896) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357961242) (lf 6980100108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 120952453529620) (lf 1056879) (lf 1056879))) (node (node (lf 5570207763) (lf 1080983770423492698) (lf 5570207763) (lf 5570207763)) (node (lf 103916332482716) (lf 9150404810258172526636) (lf 103916332482716) (lf 103916332482716)) (node (lf 17248821469) (lf 891817740988891178) (lf 17248821469) (lf 17248821469)) (node (lf 3326245) (lf 891802893421166628) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 981863889644191760) (lf 417827) (lf 417827)) (node (lf 7315480645) (lf 9150548926545760272430) (lf 7315480645) (lf 7315480645)) (node (lf 8389500973) (lf 945866978798223434) (lf 8389500973) (lf 8389500973)) (node (lf 3539287) (lf 936846586007912498) (lf 3539287) (lf 3539287))) (node (node (lf 59926403964965) (lf 8264916049926136627228) (lf 59926403964965) (lf 59926403964965)) (node (lf 123159329751184) (lf 1117012562409111624) (lf 123159329751184) (lf 123159329751184)) (node (lf 1135043461982863588) (lf 115454224302092) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 1080971122617221136) (lf 8117459212916736180292) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 1351813) (lf 136350381572148) (lf 1351813) (lf 1351813)) (node (lf 135252682399922) (lf 8855364989270316662824) (lf 135252682399922) (lf 135252682399922)) (node (lf 6510321755) (lf 122608834625556) (lf 6510321755) (lf 6510321755)) (node (lf 2056383) (lf 936857579513495572) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 7600761199080276983824) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 8043735273822407524396) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 122608163455032) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 846767993437749286) (lf 3424567) (lf 3424567))) (node (node (lf 1026913085091496068) (lf 927820693310603280) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12249052440094292082700) (lf 123151745351732) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040714415) (lf 120953259155548) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 990899676335603768) (lf 3342691) (lf 3342691))) (node (node (lf 103365704237220) (lf 8264979100320919928860) (lf 103365704237220) (lf 103365704237220)) (node (lf 8929188018558074372242) (lf 8265123246295321624660) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 990899676335603724) (lf 16577781943) (lf 16577781943)) (node (lf 783718705078321192) (lf 945863680867319876) (lf 783718705078321192) (lf 783718705078321192)))) (node (node (node (lf 2885787659) (lf 113262784528456) (lf 2885787659) (lf 2885787659)) (node (lf 11585104750433446215706) (lf 9298167911833444024360) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 68725718556701) (lf 882795693293994020) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056881) (lf 747687705076613156) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736280084) (lf 9150341744470226436112) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768226848834) (lf 927837185984856110) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 1004411581708681284) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 891806189405798442) (lf 3178821) (lf 3178821))) (node (node (lf 8486322024707295297670) (lf 8265096187314162008080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 1135030259721961524) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 111055640625164) (lf 7852679251) (lf 7852679251)) (node (lf 3449251) (lf 115455700910136) (lf 3449251) (lf 3449251))) (node (node (lf 7583686673) (lf 9150666010240467468316) (lf 7583686673) (lf 7583686673)) (node (lf 12544308438262509879316) (lf 9150593986731289870426) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8255135803) (lf 114356189265932) (lf 8255135803) (lf 8255135803)) (node (lf 1080956280485314600) (lf 9003002008747719229510) (lf 1080956280485314600) (lf 1080956280485314600)))) (node (node (node (lf 9731956871) (lf 963886881576763476) (lf 9731956871) (lf 9731956871)) (node (lf 4094124061) (lf 819749693805723692) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 122606687027238) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 90167201693732) (lf 3490065) (lf 3490065))) (node (node (lf 10551960966120767406094) (lf 6862972500923845558288) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1663051) (lf 963865983540854830) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 107759388057668) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457359) (lf 936846584397103154) (lf 3457359) (lf 3457359))) (node (node (lf 96218878664843) (lf 756690504137375772) (lf 96218878664843) (lf 96218878664843)) (node (lf 6510223433) (lf 8043744288718243676218) (lf 6510223433) (lf 6510223433)) (node (lf 66528306159701) (lf 936839987327189004) (lf 66528306159701) (lf 66528306159701)) (node (lf 13086654499) (lf 891816087560699964) (lf 13086654499) (lf 13086654499))) (node (node (lf 1089971177395601554) (lf 6862972514117985091624) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14430134471) (lf 105015306240012) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792886373586534460) (lf 90166933094420) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (node (lf 1008900885470511148) (lf 990907373990936658) (lf 1008900885470511148) (lf 1008900885470511148))))) (node (node (node (node (lf 1335431) (lf 107214597963828) (lf 1335431) (lf 1335431)) (node (lf 64325524299797) (lf 8855256902879259574312) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139083) (lf 134148203995148) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 882808885621522452) (lf 1007711) (lf 1007711))) (node (node (lf 14161436819) (lf 1080987068958376032) (lf 14161436819) (lf 14161436819)) (node (lf 138551150084252) (lf 954857684640268332) (lf 138551150084252) (lf 138551150084252)) (node (lf 942183) (lf 882810542271004722) (lf 942183) (lf 942183)) (node (lf 3162411) (lf 936838889426518052) (lf 3162411) (lf 3162411))) (node (node (lf 1466531) (lf 1134986279256490000) (lf 1466531) (lf 1466531)) (node (lf 7315480589) (lf 9298167915131978907694) (lf 7315480589) (lf 7315480589)) (node (lf 7584210991) (lf 122609103372362) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 9003001997752602951730) (lf 3318163) (lf 3318163))) (node (node (lf 3020201997) (lf 6862972507520915324956) (lf 3020201997) (lf 3020201997)) (node (lf 131956429430928) (lf 1117024657037197384) (lf 131956429430928) (lf 131956429430928)) (node (lf 1135043461982748884) (lf 134148203675660) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 107212853116956) (lf 7674755369545411149892) (lf 107212853116956) (lf 107212853116956)))) (node (node (node (lf 1171591) (lf 954870335600754742) (lf 1171591) (lf 1171591)) (node (lf 66524279136309) (lf 8265096200508301541416) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398294557) (lf 7248535572) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958111) (lf 114356189265940) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 6346436645261274316816) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 9298113870836938735660) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 122609103093816) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 91266444886054) (lf 3359035) (lf 3359035))) (node (node (lf 88859811084653856798556166) (lf 1008885487811231760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100948774286038799349235726) (lf 981897974504865844) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695761) (lf 1098999263142862940) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244399) (lf 936857579513495608) (lf 3244399) (lf 3244399))) (node (node (lf 96218744414351) (lf 1080949679992668188) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 9150666041026793046100) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 936857579513495564) (lf 66528306077753) (lf 66528306077753)) (node (lf 819747502097350696) (lf 990899677409542212) (lf 819747502097350696) (lf 819747502097350696)))) (node (node (node (lf 13624270987) (lf 123158389325896) (lf 13624270987) (lf 13624270987)) (node (lf 103916399583387) (lf 783720896652492844) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890977949) (lf 909817291058266148) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050849) (lf 6936777502612443775012) (lf 17249050849) (lf 17249050849))) (node (node (lf 14765236378) (lf 6715389541134645952528) (lf 14765236378) (lf 14765236378)) (node (lf 1035945575865442498) (lf 1116988373152989230) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 936856487451033668) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 846770195682263082) (lf 3162439) (lf 3162439))) (node (node (lf 7046766631) (lf 8265105194513416765456) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125265038) (lf 1008906378532159542) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 747687700647411724) (lf 16577896691) (lf 16577896691)) (node (lf 3187075) (lf 120953527566392) (lf 3187075) (lf 3187075))) (node (node (lf 335889) (lf 6862963506918730334248) (lf 335889) (lf 335889)) (node (lf 16443416787) (lf 9298276037806919712880) (lf 16443416787) (lf 16443416787)) (node (lf 16980598971) (lf 120953527566348) (lf 16980598971) (lf 16980598971)) (node (lf 783720904101576748) (lf 945866979670638666) (lf 783720904101576748) (lf 783720904101576748)))) (node (node (node (lf 13892706443) (lf 1008922877850550356) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860061) (lf 954857684640104492) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 1004411579695415334) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 846766897147379748) (lf 3293461) (lf 3293461))) (node (node (lf 1564815) (lf 7895990169053459496976) (lf 1564815) (lf 1564815)) (node (lf 7181393995) (lf 1135002771931070510) (lf 7181393995) (lf 7181393995)) (node (lf 7181262891) (lf 1099000917779185732) (lf 7181262891) (lf 7181262891)) (node (lf 3195219) (lf 9002857882564526833714) (lf 3195219) (lf 3195219))) (node (node (lf 102816082649227) (lf 8855193845887406506012) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510223377) (lf 1080977167783411784) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867061) (lf 846770192460890124) (lf 68727597867061) (lf 68727597867061)) (node (lf 878296495001272336) (lf 909830486070214716) (lf 878296495001272336) (lf 878296495001272336))) (node (node (lf 31339638579237) (lf 7895990182247599030312) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951430) (lf 107758515421196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719069) (lf 846774590507466772) (lf 141304224719069) (lf 141304224719069)) (node (lf 1116987276527599660) (lf 1098999263142936668) (lf 1116987276527599660) (lf 1116987276527599660))))) (node (node (node (node (lf 1597587) (lf 116561319460916) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 8855274917277769089064) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 105014500835348) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 891820483057057812) (lf 2105595) (lf 2105595))) (node (node (lf 46732801187861) (lf 1135039060579942512) (lf 46732801187861) (lf 46732801187861)) (node (lf 499769) (lf 1116987273641525292) (lf 499769) (lf 499769)) (node (lf 1990885) (lf 1004411580500721714) (lf 1990885) (lf 1990885)) (node (lf 3162419) (lf 945846088681275428) (lf 3162419) (lf 3162419))) (node (node (lf 88255274378863047984037892) (lf 7896026197850478526480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7315628113) (lf 954863182198259764) (lf 7315628113) (lf 7315628113)) (node (lf 16175194347) (lf 114356457824336) (lf 16175194347) (lf 16175194347)) (node (lf 3473761) (lf 936852081955274808) (lf 3473761) (lf 3473761))) (node (node (lf 7315234829) (lf 9297942725255005323292) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020455122562727954) (lf 8855392031758801862734) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 936852081955274764) (lf 7986667575) (lf 7986667575)) (node (lf 954870333855924252) (lf 909834884116725828) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 13355835527) (lf 1116999922186387510) (lf 13355835527) (lf 13355835527)) (node (lf 8120639541) (lf 8855401018067335692328) (lf 8120639541) (lf 8120639541)) (node (lf 6510321749) (lf 1004393987374891044) (lf 6510321749) (lf 6510321749)) (node (lf 8658067577) (lf 115455700910100) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 6862945479326081286160) (lf 14698111115) (lf 14698111115)) (node (lf 116561454579844) (lf 8265123224305089069100) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852630117) (lf 14966161464) (lf 7852630117) (lf 7852630117)) (node (lf 3522875) (lf 891803992664358950) (lf 3522875) (lf 3522875))) (node (node (lf 127005338443943) (lf 7822347307946563190800) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967755) (lf 1117009263874179124) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991999184976) (lf 14966161512) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3506545) (lf 936859778536783928) (lf 3506545) (lf 3506545))) (node (node (lf 1071961176664260774) (lf 8855392004271011168284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 9150566962934502342742) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 936859778536783884) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 92369916067880) (lf 1098986069003436100) (lf 92369916067880) (lf 92369916067880)))) (node (node (node (lf 1946296333) (lf 954876383787122766) (lf 1946296333) (lf 1946296333)) (node (lf 7010609527555859234970) (lf 7600842279266732589100) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218709) (lf 1004423674189283364) (lf 139103322218709) (lf 139103322218709)) (node (lf 1157563659344281824) (lf 801730900873592868) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 270359) (lf 7895981161854204739600) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 8855256906177794457646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 945863680263340100) (lf 15503777959) (lf 15503777959)) (node (lf 3408201) (lf 7674737340853250474026) (lf 3408201) (lf 3408201))) (node (node (lf 57728185999397) (lf 8265123208911926280208) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510223439) (lf 9150539923744552026166) (lf 6510223439) (lf 6510223439)) (node (lf 16577880275) (lf 882795691481792524) (lf 16577880275) (lf 16577880275)) (node (lf 3506557) (lf 134148204101688) (lf 3506557) (lf 3506557))) (node (node (lf 1466419) (lf 7895981175048344272936) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 12818677855) (lf 16443482325) (lf 16443482325)) (node (lf 16846119099) (lf 801730896981164052) (lf 16846119099) (lf 16846119099)) (node (lf 94562496708652) (lf 111057923014730) (lf 94562496708652) (lf 94562496708652)))) (node (node (node (lf 7600842263877932630150) (lf 981902379597906006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094009373) (lf 1116987273641361452) (lf 4094009373) (lf 4094009373)) (node (lf 1827023) (lf 122606687453222) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 7674728330355460833316) (lf 3490077) (lf 3490077))) (node (node (lf 270365) (lf 9150368766067990708240) (lf 270365) (lf 270365)) (node (lf 981897982089117834) (lf 9150512897748741242926) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 1004418178912763974) (lf 16846250155) (lf 16846250155)) (node (lf 3391829) (lf 8117450195821876772914) (lf 3391829) (lf 3391829))) (node (node (lf 8633859947400709554314) (lf 774704901304713244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843385361) (lf 1117009263874179144) (lf 62127843385361) (lf 62127843385361)) (node (lf 112434676543674628493180980) (lf 882803388063301644) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 878304191582781456) (lf 9002947960054632546364) (lf 878304191582781456) (lf 878304191582781456))) (node (node (lf 64325524299827) (lf 9297942731852075089960) (lf 64325524299827) (lf 64325524299827)) (node (lf 1843415) (lf 111057050353676) (lf 1843415) (lf 1843415)) (node (lf 1153060609606975708) (lf 990889780730806292) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 107214061076526))))) (node (node (node (node (node (lf 1106053) (lf 954870335063883822) (lf 1106053) (lf 1106053)) (node (lf 33538930286613) (lf 963862685005807656) (lf 33538930286613) (lf 33538930286613)) (node (lf 136354475983060) (lf 120952655151116) (lf 136354475983060) (lf 136354475983060)) (node (lf 1153060609204125884) (lf 108856349229076) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 13959831694) (lf 1135024766928781398) (lf 13959831694) (lf 13959831694)) (node (lf 139100906021037) (lf 7896026213243641315372) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471084095471648) (lf 882810541734133802) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227941) (lf 9002893903664964468772) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 927820693310439440) (lf 303139) (lf 303139)) (node (lf 7315529803) (lf 9150539919346505515054) (lf 7315529803) (lf 7315529803)) (node (lf 8389533805) (lf 122608834936902) (lf 8389533805) (lf 8389533805)) (node (lf 3424599) (lf 8117459203021131530290) (lf 3424599) (lf 3424599))) (node (node (lf 4094009387) (lf 7822194192156302082076) (lf 4094009387) (lf 4094009387)) (node (lf 132505178595473) (lf 1117010363385823304) (lf 132505178595473) (lf 132505178595473)) (node (lf 136905641205973) (lf 108856349229068) (lf 136905641205973) (lf 136905641205973)) (node (lf 981891930814890000) (lf 103361341620284) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 2483200005) (lf 131952334995508) (lf 2483200005) (lf 2483200005)) (node (lf 11437512780695877238806) (lf 1116985074618269736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956382669815962) (lf 122608163454996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 107759119400980) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 702640710196887568) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 8265069181109560524844) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 105015306715186) (lf 1892547) (lf 1892547)) (node (lf 3506485) (lf 1098968476817358884) (lf 3506485) (lf 3506485))) (node (node (lf 774711505958748292) (lf 7600896307069098344464) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7315431437) (lf 1116994970222805044) (lf 7315431437) (lf 7315431437)) (node (lf 16040943791) (lf 115455969452114) (lf 16040943791) (lf 16040943791)) (node (lf 3228003) (lf 909834881834975288) (lf 3228003) (lf 3228003))) (node (node (lf 103365704237220) (lf 1116978477548339228) (lf 103365704237220) (lf 103365704237220)) (node (lf 133605092909203) (lf 8855446074954330406990) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 909834881834975244) (lf 16577880279) (lf 16577880279)) (node (lf 1135014318951071772) (lf 936856481880997956) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 1384581) (lf 1080971125435793466) (lf 1384581) (lf 1384581)) (node (lf 11584825526706189451290) (lf 9298140890235679752232) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 68725987057693) (lf 122606552809508) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 134148204068884) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237020685) (lf 8043537100045640073232) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630151028807) (lf 9298276000423524368428) (lf 56630151028807) (lf 56630151028807)) (node (lf 16443547813) (lf 1099000917242314812) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 8117369126630537445418) (lf 3506497) (lf 3506497))) (node (node (lf 8486322024707362447522) (lf 9150512881256066826256) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 1117012562409111604) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541456) (lf 3758260236) (lf 140753663541456) (lf 140753663541456)) (node (lf 3375481) (lf 114356457701432) (lf 3375481) (lf 3375481))) (node (node (lf 7583686697) (lf 9298122869240100470812) (lf 7583686697) (lf 7583686697)) (node (lf 64327135043605) (lf 9150666042126304673878) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 1098989367538040844) (lf 2056315) (lf 2056315)) (node (lf 981891932425502760) (lf 9002947965552190685254) (lf 981891932425502760) (lf 981891932425502760)))) (node (node (node (lf 5301739535) (lf 1080977173353726030) (lf 5301739535) (lf 5301739535)) (node (lf 1548349) (lf 8855220876281263800364) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520860) (lf 1099000915631702052) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293443) (lf 945846087204667428) (lf 3293443) (lf 3293443))) (node (node (lf 778267) (lf 9297933711458680799248) (lf 778267) (lf 778267)) (node (lf 1477224663142154308) (lf 8855274920576303972398) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 62129453998121) (lf 107759119622212) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391821) (lf 846774590507515954) (lf 3391821) (lf 3391821))) (node (node (lf 90068884478223274941366282) (lf 6420223628153316507676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523123217) (lf 1008908577555415098) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 90167201529868) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3441023) (lf 882808888037507132) (lf 3441023) (lf 3441023))) (node (node (lf 133603213631667) (lf 9297933724652820332584) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672326) (lf 122606552645644) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 114852675792889672658288700) (lf 936838887815544852) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 954870334929666092) (lf 1098992666073170000) (lf 954870334929666092) (lf 954870334929666092))))) (node (node (node (node (lf 1597573) (lf 1080971124630487086) (lf 1597573) (lf 1597573)) (node (lf 64325255864341) (lf 819747495990444072) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357895706) (lf 14966128652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 6979780628) (lf 1056863) (lf 1056863))) (node (node (lf 5570453523) (lf 1117012567442522202) (lf 5570453523) (lf 5570453523)) (node (lf 138551150198956) (lf 8855274919476792344620) (lf 138551150198956) (lf 138551150198956)) (node (lf 17248821457) (lf 1099000916034355242) (lf 17248821457) (lf 17248821457)) (node (lf 3162407) (lf 9002902910864219226148) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 1008885487811067920) (lf 1351843) (lf 1351843)) (node (lf 5033730061) (lf 9298122879135705120814) (lf 5033730061) (lf 5033730061)) (node (lf 110016824881924623630630956) (lf 1004423676739420234) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359067) (lf 9002947954557074407474) (lf 3359067) (lf 3359067))) (node (node (lf 59927477723179) (lf 8855211860285916020764) (lf 59927477723179) (lf 59927477723179)) (node (lf 131955422773392) (lf 1080987063388209224) (lf 131955422773392) (lf 131955422773392)) (node (lf 1135043461982863572) (lf 120952453529612) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 1116999919636250640) (lf 891820485338775620) (lf 1116999919636250640) (lf 1116999919636250640)))) (node (node (node (lf 1613957) (lf 136352529055796) (lf 1613957) (lf 1613957)) (node (lf 135252682399910) (lf 9150512894450206359592) (lf 135252682399910) (lf 135252682399910)) (node (lf 68725987057755) (lf 111057050353684) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 990900775847247892) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 7895909104260166680592) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 8265096202707324796972) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 107764957872184) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 882796790993584166) (lf 3506487) (lf 3506487))) (node (node (lf 1026915284114751620) (lf 954842291477479440) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285802430476) (lf 131948912115764) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8855513644349823500462) (lf 122610311299164) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178857) (lf 107759119401016) (lf 3178857) (lf 3178857))) (node (node (lf 12617883812) (lf 8855274910680699322396) (lf 12617883812) (lf 12617883812)) (node (lf 8929206032956583854226) (lf 8855419056655101018196) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 107759119400972) (lf 16577650871) (lf 16577650871)) (node (lf 878297596123529256) (lf 945863681135755332) (lf 878297596123529256) (lf 878297596123529256)))) (node (node (node (lf 5033271307) (lf 117660831105096) (lf 5033271307) (lf 5033271307)) (node (lf 103916399648939) (lf 9150666016837537234984) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369885) (lf 1004410480049553444) (lf 8389369885) (lf 8389369885)) (node (lf 1056865) (lf 747687705345048612) (lf 1056865) (lf 1056865))) (node (node (lf 85837127663781805736280076) (lf 9297915697060171284496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821732469624815622) (lf 954858784151732270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 909834889686761540) (lf 7047274567) (lf 7047274567)) (node (lf 3260741) (lf 936842186350592042) (lf 3260741) (lf 3260741))) (node (node (lf 1384489) (lf 8855391997673941401616) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297862) (lf 1117024657037197364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679219) (lf 114354578161676) (lf 7852679219) (lf 7852679219)) (node (lf 3473785) (lf 115455969345592) (lf 3473785) (lf 3473785))) (node (node (lf 368681) (lf 6420241649148895789096) (lf 368681) (lf 368681)) (node (lf 12544308438262509764628) (lf 9298167939321234718810) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980599027) (lf 114356457701388) (lf 16980599027) (lf 16980599027)) (node (lf 1080971124227833896) (lf 1098987168515031110) (lf 1080971124227833896) (lf 1080971124227833896)))) (node (node (node (lf 11745239183) (lf 981901280086278228) (lf 11745239183) (lf 11745239183)) (node (lf 8389107771) (lf 837764092583641132) (lf 8389107771) (lf 8389107771)) (node (lf 794719) (lf 882810541465698342) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 1098968476816965668) (lf 3522833) (lf 3522833))) (node (node (lf 1269903) (lf 783705504831881232) (lf 1269903) (lf 1269903)) (node (lf 6107553867) (lf 1008901980485648430) (lf 6107553867) (lf 6107553867)) (node (lf 108807751456828358694338600) (lf 122608700719172) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490127) (lf 97863514652722) (lf 3490127) (lf 3490127))) (node (node (lf 129204361732267) (lf 7822176177757792567324) (lf 129204361732267) (lf 129204361732267)) (node (lf 7583965257) (lf 8265105217603160948794) (lf 7583965257) (lf 7583965257)) (node (lf 68727329415253) (lf 91266444738572) (lf 68727329415253) (lf 68727329415253)) (node (lf 878287698908119056) (lf 7674755365147364638780) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 1089973376418857106) (lf 783718698971414568) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16577650899) (lf 12818251788) (lf 16577650899) (lf 16577650899)) (node (lf 139105067245789) (lf 90167201529876) (lf 139105067245789) (lf 139105067245789)) (node (lf 1008913530458210348) (lf 9003002015344788996178) (lf 1008913530458210348) (lf 1008913530458210348))))) (node (node (node (node (lf 1597575) (lf 107214866432052) (lf 1597575) (lf 1597575)) (node (lf 64324987297813) (lf 9150404808059149271080) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733373595) (lf 134155384815628) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 990895278289027092) (lf 974959) (lf 974959))) (node (node (lf 115460667555987) (lf 1117015865977405536) (lf 115460667555987) (lf 115460667555987)) (node (lf 1564859) (lf 963864884029227052) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 882803389875388466) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195179) (lf 936838889694953508) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 819734301850910736) (lf 1351717) (lf 1351717)) (node (lf 6241787973) (lf 9150666020136072118318) (lf 6241787973) (lf 6241787973)) (node (lf 7449927759) (lf 1099000918181838922) (lf 7449927759) (lf 7449927759)) (node (lf 3375457) (lf 1098976173398786098) (lf 3375457) (lf 3375457))) (node (node (lf 7315234853) (lf 7822203199355556839452) (lf 7315234853) (lf 7315234853)) (node (lf 1728595) (lf 1135039055815114824) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 882808885621522444) (lf 2023543) (lf 2023543)) (node (lf 878301993364799516) (lf 7748542345840383574084) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 1368199) (lf 981891933365026870) (lf 1368199) (lf 1368199)) (node (lf 3825655849) (lf 8855392010868080934952) (lf 3825655849) (lf 3825655849)) (node (lf 8389369947) (lf 14966161428) (lf 8389369947) (lf 8389369947)) (node (lf 1958079) (lf 114356457701396) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 6420223621556246741008) (lf 12550627475) (lf 12550627475)) (node (lf 5704851525) (lf 8043744281021662281772) (lf 5704851525) (lf 5704851525)) (node (lf 7315726437) (lf 122609640030264) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 91266713321510) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120682653817520134) (lf 1080943082922901520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465358) (lf 1080977167783411764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194665) (lf 1099000919389798492) (lf 7584194665) (lf 7584194665)) (node (lf 3285391) (lf 108858631045176) (lf 3285391) (lf 3285391))) (node (node (lf 131403384971431) (lf 1134992876326420508) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 9298239993616737894484) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515496) (lf 108858631045132) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 878301994170105896) (lf 9003002007648207601732) (lf 878301994170105896) (lf 878301994170105896)))) (node (node (node (lf 11476885643) (lf 131954482479176) (lf 11476885643) (lf 11476885643)) (node (lf 138001394393259) (lf 6715398563727063498796) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766869) (lf 945860936114782244) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249018097) (lf 7231925407792333471780) (lf 17249018097) (lf 17249018097))) (node (node (lf 120958896808090) (lf 774698305577123856) (lf 120958896808090) (lf 120958896808090)) (node (lf 963883583311200390) (lf 7600878309163263246382) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 936856481008582724) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 9002857878166480322602) (lf 3211591) (lf 3211591))) (node (node (lf 57728185999399) (lf 8855401004873196158992) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 1080963973643829302) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 765702099425329164) (lf 16846332147) (lf 16846332147)) (node (lf 3219847) (lf 1098999263142838328) (lf 3219847) (lf 3219847))) (node (node (lf 925737) (lf 774711499716657192) (lf 925737) (lf 925737)) (node (lf 134705007206611) (lf 12818571284) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315739) (lf 7248609292) (lf 16846315739) (lf 16846315739)) (node (lf 878297596391964716) (lf 9002956974950468698186) (lf 878297596391964716) (lf 878297596391964716)))) (node (node (node (lf 11745222791) (lf 1080980471888609364) (lf 11745222791) (lf 11745222791)) (node (lf 4094074925) (lf 963864884029063212) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 1004417077253636134) (lf 1843423) (lf 1843423)) (node (lf 3326229) (lf 9002857874867945439268) (lf 3326229) (lf 3326229))) (node (node (lf 1826959) (lf 8043564121643404345360) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 7822347324439237607470) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 909835989198389318) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 7305793456577180106802) (lf 3277139) (lf 3277139))) (node (node (lf 129205167055019) (lf 9150341751067296202780) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965201) (lf 963886874261880904) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 882798990016725004) (lf 66528305913909) (lf 66528305913909)) (node (lf 878297594512916496) (lf 9002920938456868274236) (lf 878297594512916496) (lf 878297594512916496))) (node (node (lf 31339638579221) (lf 8264925063722461151272) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101255893) (lf 122608700391436) (lf 15101255893) (lf 15101255893)) (node (lf 141304224719037) (lf 882803388063301652) (lf 141304224719037) (lf 141304224719037)) (node (lf 1116999921515298860) (lf 1098999263142969436) (lf 1116999921515298860) (lf 1116999921515298860))))) (node (node (node (node (lf 7158066364012550996100) (lf 117660831105076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772796967) (lf 9150422822457658785832) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 122606686879764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 909834881834975252) (lf 2105591) (lf 2105591))) (node (node (lf 10182981046450943836164) (lf 1135043458626453624) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 466977) (lf 1135001672419442732) (lf 466977) (lf 466977)) (node (lf 1876163) (lf 1004417078058942514) (lf 1876163) (lf 1876163)) (node (lf 3195187) (lf 9002956954059747770404) (lf 3195187) (lf 3195187))) (node (node (lf 88255274414891845003001860) (lf 8855256889685120040976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241787917) (lf 1080963973643681844) (lf 6241787917) (lf 6241787917)) (node (lf 16175194343) (lf 1099000918584492112) (lf 16175194343) (lf 16175194343)) (node (lf 3490145) (lf 103361072824376) (lf 3490145) (lf 3490145))) (node (node (lf 59926403915789) (lf 837755296490618908) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410953392339) (lf 8043744299713359953998) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130803) (lf 990895278289027084) (lf 16712130803) (lf 16712130803)) (node (lf 963877533110681628) (lf 9002920942854914785348) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 13356032135) (lf 107214866546746) (lf 13356032135) (lf 13356032135)) (node (lf 66524279119913) (lf 9150548923247225389096) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057749) (lf 860280998322323492) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067569) (lf 1098993765584617492) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 756683907067609104) (lf 14698373275) (lf 14698373275)) (node (lf 125357547602052) (lf 8855419034664868462636) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852564549) (lf 134155384815672) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 909818391173873702) (lf 3350935) (lf 3350935))) (node (node (lf 100616656707719) (lf 7896134284241535614992) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858300559) (lf 1008923970718318644) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541456) (lf 134153237332072) (lf 140753663541456) (lf 140753663541456)) (node (lf 3178869) (lf 990902974870536248) (lf 3178869) (lf 3178869))) (node (node (lf 1071961176664260750) (lf 9298113862040845713436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 9298140915524447191126) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710125199416) (lf 945866977925742604) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 107213658587176) (lf 7674755370644922777670) (lf 107213658587176) (lf 107213658587176)))) (node (node (node (lf 3020038157) (lf 963883583041880142) (lf 3020038157) (lf 3020038157)) (node (lf 9224227824150620029098) (lf 7822203208151649861676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218653) (lf 105014367158308) (lf 139103322218653) (lf 139103322218653)) (node (lf 3162371) (lf 846766893926121508) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 8043555114444149587984) (lf 270351) (lf 270351)) (node (lf 44535120453701) (lf 9150404811357684154414) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 1004418178778546244) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424585) (lf 9002902914162754109482) (lf 3424585) (lf 3424585))) (node (node (lf 7046897705) (lf 8855446040869469945872) (lf 7046897705) (lf 7046897705)) (node (lf 7583965263) (lf 8043744286519220420662) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 891802890870751244) (lf 16577880243) (lf 16577880243)) (node (lf 3539325) (lf 7453367414664683094076) (lf 3539325) (lf 3539325))) (node (node (lf 32439284441139) (lf 8043555127638289121320) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443416773) (lf 6375505932) (lf 16443416773) (lf 16443416773)) (node (lf 9298289549712696230074) (lf 90163711868948) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 107213926858796) (lf 1098989367538319434) (lf 107213926858796) (lf 107213926858796)))) (node (node (node (lf 1187857) (lf 1008923975214694486) (lf 1187857) (lf 1187857)) (node (lf 8389107757) (lf 1135001672419278892) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 1098983323579875366) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 7748515306650433257508) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 9297942718657935556624) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576127045770) (lf 9298086850338686091310) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 1004423676470984774) (lf 15772246187) (lf 15772246187)) (node (lf 3424597) (lf 882803390479368242) (lf 3424597) (lf 3424597))) (node (node (lf 8633913990596238000266) (lf 6715389547731715719196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192721) (lf 1135023662652096584) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028083) (lf 936846584397053964) (lf 139104933028083) (lf 139104933028083)) (node (lf 107212047974416) (lf 8117513251714218213436) (lf 107212047974416) (lf 107212047974416))) (node (node (lf 29140480991253) (lf 819747494782468136) (lf 29140480991253) (lf 29140480991253)) (node (lf 2040023) (lf 122609103093772) (lf 2040023) (lf 2040023)) (node (lf 1153060609606975676) (lf 97863514603540) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 878301994572759086))))) (node (node (node (node (node (lf 1138821) (lf 963877534318641198) (lf 1138821) (lf 1138821)) (node (lf 64325524332597) (lf 1008898681950601256) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794139) (lf 122610311200780) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 114354578456596) (lf 1056891) (lf 1056891))) (node (node (lf 1204243) (lf 1008926169741606947) (lf 1204243) (lf 1204243)) (node (lf 139100906021021) (lf 8043600165833586163756) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450596896) (lf 882798991828877354) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260709) (lf 7674737337554715590692) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 954842291477315600) (lf 319523) (lf 319523)) (node (lf 5436432397) (lf 9298113871936450363438) (lf 5436432397) (lf 5436432397)) (node (lf 7584194605) (lf 1098987173548294214) (lf 7584194605) (lf 7584194605)) (node (lf 3473751) (lf 8117477217419641045042) (lf 3473751) (lf 3473751))) (node (node (lf 3020251149) (lf 7895981168451274506268) (lf 3020251149) (lf 3020251149)) (node (lf 132506252353681) (lf 1008926169741606984) (lf 132506252353681) (lf 132506252353681)) (node (lf 139104664461525) (lf 111055640920076) (lf 139104664461525) (lf 139104664461525)) (node (lf 1008895936393117712) (lf 1098981670956924988) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 4630683653) (lf 131948912074804) (lf 4630683653) (lf 4630683653)) (node (lf 135801968418983) (lf 1134999473396187176) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 107764957872148) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 107759387836436) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 6862891436130552741904) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 8855364991469339918380) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 97863783407666) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 1098968476817391652) (lf 3359031) (lf 3359031))) (node (node (lf 1026915284316102818) (lf 7896044212248988041232) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7315628045) (lf 1135009369000722484) (lf 7315628045) (lf 7315628045)) (node (lf 16040911055) (lf 122609640243282) (lf 16040911055) (lf 16040911055)) (node (lf 3260771) (lf 936856480001851448) (lf 3260771) (lf 3260771))) (node (node (lf 11611226276) (lf 1134992876326256668) (lf 11611226276) (lf 11611226276)) (node (lf 8929206034056162730178) (lf 8265105231896812109908) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880247) (lf 936856480001851404) (lf 16577880247) (lf 16577880247)) (node (lf 774711505823563816) (lf 9002947964452679057476) (lf 774711505823563816) (lf 774711505823563816)))) (node (node (node (lf 1384593) (lf 1116999922454822970) (lf 1384593) (lf 1384593)) (node (lf 11585104750433446281258) (lf 8855446054063609479208) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8389369941) (lf 1004406082002976804) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 134148204101652) (lf 1056889) (lf 1056889))) (node (node (lf 85835946946058649289785356) (lf 8264898028930557345808) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 43435608825863) (lf 819750793317351470) (lf 43435608825863) (lf 43435608825863)) (node (lf 15369543845) (lf 891820491177246788) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 846770192461004842) (lf 3522881) (lf 3522881))) (node (node (lf 8486285992611741450374) (lf 9298086833846011674640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 1080987063388209204) (lf 113813078204559) (lf 113813078204559)) (node (lf 17181843664) (lf 103358119706636) (lf 17181843664) (lf 17181843664)) (node (lf 3408249) (lf 1098992666072973368) (lf 3408249) (lf 3408249))) (node (node (lf 385041) (lf 8265123215508996046876) (lf 385041) (lf 385041)) (node (lf 12544308438262509879364) (lf 9298276023513268551766) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389615707) (lf 945870276460675084) (lf 8389615707) (lf 8389615707)) (node (lf 1008898686447255592) (lf 8117513257211776352326) (lf 1008898686447255592) (lf 1008898686447255592)))) (node (node (node (lf 5301985295) (lf 1117005970372755534) (lf 5301985295) (lf 5301985295)) (node (lf 4094124085) (lf 9150368781461153497132) (lf 4094124085) (lf 4094124085)) (node (lf 1135028616763703452) (lf 860285396503117862) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326211) (lf 990882084149461028) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 783705503489703952) (lf 188431) (lf 188431)) (node (lf 1477237857751474246) (lf 927837185985019950) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 66527500509225) (lf 122608700686404) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359055) (lf 882803388063350834) (lf 3359055) (lf 3359055))) (node (node (lf 90068884532266470469812234) (lf 756690502795198492) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412305) (lf 1080966172667084858) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 1098968476816801804) (lf 2007157) (lf 2007157)) (node (lf 3506559) (lf 882808888305942588) (lf 3506559) (lf 3506559))) (node (node (lf 837769598262853778) (lf 783718697629237288) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12618104422856248672278) (lf 91265840758796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672121417788) (lf 945846087204503572) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 963877534184423468) (lf 1098992666073202768) (lf 963877534184423468) (lf 963877534184423468))))) (node (node (node (node (lf 1138823) (lf 1116999921649516590) (lf 1138823) (lf 1138823)) (node (lf 33538661720085) (lf 7822239234749645635624) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439179) (lf 7248535564) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 7248216084) (lf 1007735) (lf 1007735))) (node (node (lf 12013756563) (lf 1135026965952036954) (lf 12013756563) (lf 12013756563)) (node (lf 138551150198940) (lf 9297996777246626889772) (lf 138551150198940) (lf 138551150198940)) (node (lf 1153045214564942032) (lf 122607492333618) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211559) (lf 909817291662245924) (lf 3211559) (lf 3211559))) (node (node (lf 1368227) (lf 1080943082922737680) (lf 1368227) (lf 1368227)) (node (lf 7315628107) (lf 8855419035764380090414) (lf 7315628107) (lf 7315628107)) (node (lf 1957999) (lf 122609103339594) (lf 1957999) (lf 1957999)) (node (lf 3391835) (lf 8117513246216660074546) (lf 3391835) (lf 3391835))) (node (node (lf 59926403964941) (lf 9150359765465805717532) (lf 59926403964941) (lf 59926403964941)) (node (lf 1080987069898670224) (lf 1117015860944044104) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1117027414004498644) (lf 6979780620) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 878294296783290396) (lf 891820485607211076) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 13221798021) (lf 138551552344116) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974220161190) (lf 7896161319033439420456) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332555816989) (lf 122609505796116) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 108858631045140) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 8855139796094808195088) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 8855392013067104190508) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 122608700391480) (lf 1597603) (lf 1597603)) (node (lf 3522871) (lf 936839987327336486) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 963849490866438160) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 136347495497780) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 120953527591004) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 107759387836472) (lf 3211625) (lf 3211625))) (node (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 8855446078252865290324) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 107759387836428) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 92369915904040) (lf 9002956971651933814852) (lf 92369915904040) (lf 92369915904040)))) (node (node (node (lf 5033517067) (lf 119859854393416) (lf 5033517067) (lf 5033517067)) (node (lf 103916399648923) (lf 9298239969427482083368) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890978005) (lf 891817740586237988) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249050873) (lf 765702103854563364) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730843) (lf 6420241635954756255760) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821735768159698950) (lf 963865983540690990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 909834883244310596) (lf 7047274535) (lf 7047274535)) (node (lf 3293509) (lf 93465468141610) (lf 3293509) (lf 3293509))) (node (node (lf 2751782949) (lf 9298113855443775946768) (lf 2751782949) (lf 2751782949)) (node (lf 8191291231262545068174) (lf 1135039055815114804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986896979) (lf 7247921164) (lf 7986896979) (lf 7986896979)) (node (lf 3506553) (lf 1098993765584617528) (lf 3506553) (lf 3506553))) (node (node (lf 368657) (lf 774711498374479912) (lf 368657) (lf 368657)) (node (lf 14832804051) (lf 9150666044325327929434) (lf 14832804051) (lf 14832804051)) (node (lf 16980599019) (lf 1098992666072973324) (lf 16980599019) (lf 16980599019)) (node (lf 1116985077504344104) (lf 936859780147445834) (lf 1116985077504344104) (lf 1116985077504344104)))) (node (node (node (lf 13892722831) (lf 1008922871206674467) (lf 13892722831) (lf 13892722831)) (node (lf 33539064504349) (lf 94562832252972) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 882796792805621798) (lf 778331) (lf 778331)) (node (lf 3178773) (lf 7674692301558441803812) (lf 3178773) (lf 3178773))) (node (node (lf 1564827) (lf 7600842263873569800208) (lf 1564827) (lf 1564827)) (node (lf 7181295691) (lf 1080959575597318190) (lf 7181295691) (lf 7181295691)) (node (lf 7449976939) (lf 1098986074036666436) (lf 7449976939) (lf 7449976939)) (node (lf 3244369) (lf 97863783088178) (lf 3244369) (lf 3244369))) (node (node (lf 102815948431499) (lf 8043537106642709839900) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436416017) (lf 963883575726948424) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867109) (lf 91266713174028) (lf 68727597867109) (lf 68727597867109)) (node (lf 878294295977984016) (lf 8117477222917199183932) (lf 878294295977984016) (lf 878294295977984016))) (node (node (lf 8929061901273685835922) (lf 7600842277067709333544) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650887) (lf 14965735436) (lf 16577650887) (lf 16577650887)) (node (lf 139105067245757) (lf 1098968476816801812) (lf 139105067245757) (lf 139105067245757)) (node (lf 1080958479508570156) (lf 1098993765584830546) (lf 1080958479508570156) (lf 1080958479508570156))))) (node (node (node (node (lf 1204363) (lf 13086818356) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593337380) (lf 837761894499958824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 138003542139035) (lf 105014366601236) (lf 138003542139035) (lf 138003542139035)) (node (lf 974943) (lf 103361341259796) (lf 974943) (lf 974943))) (node (node (lf 46731190509587) (lf 1135030264486920288) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564855) (lf 1008900880974020652) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 1004410480989077554) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 9002947946860493013028) (lf 3326251) (lf 3326251))) (node (node (lf 88253503491431971867082756) (lf 7600878292670588829712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7315529797) (lf 9298239972726016966702) (lf 7315529797) (lf 7315529797)) (node (lf 7449731119) (lf 1004418179583852624) (lf 7449731119) (lf 7449731119)) (node (lf 3408225) (lf 882808885621522488) (lf 3408225) (lf 3408225))) (node (node (lf 4094009357) (lf 7895990175650529263644) (lf 4094009357) (lf 4094009357)) (node (lf 50033618231379) (lf 1135043453861691464) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 891816085010481164) (lf 8121147479) (lf 8121147479)) (node (lf 878304192388087836) (lf 8117477227315245695044) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 1630343) (lf 1008913531129298998) (lf 1630343) (lf 1630343)) (node (lf 8120639543) (lf 9150539916047970631720) (lf 8120639543) (lf 8120639543)) (node (lf 6241869853) (lf 134155384815636) (lf 6241869853) (lf 6241869853)) (node (lf 9445859000902036996286) (lf 1098992666072973332) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 756683905725431824) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115941660810297348) (lf 8855401020266358947884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 12818645048) (lf 7047258181) (lf 7047258181)) (node (lf 3440955) (lf 7674728331454972461094) (lf 3440955) (lf 3440955))) (node (node (lf 100617059377319) (lf 1116971880478736400) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 1117005965339246644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194641) (lf 12818677864) (lf 7584194641) (lf 7584194641)) (node (lf 3441009) (lf 108858899480632) (lf 3441009) (lf 3441009))) (node (node (lf 131403384971407) (lf 8043735265026314502172) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 8265123247394833252438) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259515448) (lf 108858899480588) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 837761900606865448) (lf 107759388131396) (lf 837761900606865448) (lf 837761900606865448)))) (node (node (node (lf 13624369291) (lf 136352529055816) (lf 13624369291) (lf 13624369291)) (node (lf 102816351084699) (lf 6862972516317008347180) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733455517) (lf 1004418176631062564) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018081) (lf 7674647265562168016932) (lf 17249018081) (lf 17249018081))) (node (node (lf 120958896808090) (lf 7600833256674315042832) (lf 120958896808090) (lf 120958896808090)) (node (lf 1035941177349128326) (lf 7822239238048180518958) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 1004417079266902084) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 7674728333653995716650) (lf 3293511) (lf 3293511))) (node (node (lf 3825541157) (lf 9150548910053085855760) (lf 3825541157) (lf 3825541157)) (node (lf 1712209) (lf 1116992771199664182) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 90163711868940) (lf 16443662547) (lf 16443662547)) (node (lf 3391869) (lf 7248609336) (lf 3391869) (lf 3391869))) (node (node (lf 925713) (lf 7600833269868454576168) (lf 925713) (lf 925713)) (node (lf 134704470319301) (lf 105015306608690) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846250203) (lf 134148204068876) (lf 16846250203) (lf 16846250203)) (node (lf 94561490010147) (lf 990902975675990090) (lf 94561490010147) (lf 94561490010147)))) (node (node (node (lf 13892706439) (lf 1117009268907638868) (lf 13892706439) (lf 13892706439)) (node (lf 4094074909) (lf 981879282806980652) (lf 4094074909) (lf 4094074909)) (node (lf 1827035) (lf 105014501376038) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 7305793448880598712356) (lf 3391773) (lf 3391773))) (node (node (lf 122058542629006) (lf 8264925050528321617936) (lf 122058542629006) (lf 122058542629006)) (node (lf 120410416439435) (lf 7896134300734210031662) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 1004417079401119814) (lf 16040943787) (lf 16040943787)) (node (lf 3293523) (lf 7453367409167124955186) (lf 3293523) (lf 3293523))) (node (node (lf 6862972516324592599178) (lf 9297915703657241051164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192777) (lf 1008922871206674504) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727329169461) (lf 93465468026892) (lf 68727329169461) (lf 68727329169461)) (node (lf 107212047810576) (lf 936852083566051388) (lf 107212047810576) (lf 107212047810576))) (node (node (lf 64325255864371) (lf 8855220874082240544808) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761493) (lf 108858027065356) (lf 1761493) (lf 1761493)) (node (lf 141304224522429) (lf 891810587452260372) (lf 141304224522429) (lf 141304224522429)) (node (lf 1135001675037114412) (lf 134148204101736) (lf 1135001675037114412) (lf 1135001675037114412))))) (node (node (node (node (lf 1409392645) (lf 119859854393396) (lf 1409392645) (lf 1409392645)) (node (lf 11437512781245968695334) (lf 954855485617012776) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8191345281055680184474) (lf 12818251796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 936856480001851412) (lf 2105583) (lf 2105583))) (node (node (lf 10182981059645083369476) (lf 6198808649475800924176) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1056825) (lf 7822347323339725979692) (lf 1056825) (lf 1056825)) (node (lf 1876131) (lf 1004423675128807474) (lf 1876131) (lf 1876131)) (node (lf 3277107) (lf 990882084955062308) (lf 3277107) (lf 3277107))) (node (node (lf 88255274414894044026257412) (lf 9150404794865009737744) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315529741) (lf 102259413696564) (lf 7315529741) (lf 7315529741)) (node (lf 16175194319) (lf 990907373118521426) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 103361341259832) (lf 3514795) (lf 3514795))) (node (node (lf 59927477723149) (lf 85766739230748) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605092925651) (lf 8265105228598277226574) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130791) (lf 103361072824332) (lf 16712130791) (lf 16712130791)) (node (lf 1008913529384468508) (lf 7748569367438147846212) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 1187975) (lf 927848738104918074) (lf 1187975) (lf 1187975)) (node (lf 8120639529) (lf 8265123222106065813544) (lf 8120639529) (lf 8120639529)) (node (lf 53332555767837) (lf 860285396368900132) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067553) (lf 120953259130900) (lf 8658067553) (lf 8658067553))) (node (node (lf 8043618171440365453450) (lf 7600815242275805528080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026937276495052932) (lf 8855446056262632734764) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 882810542942093372) (lf 7852564517) (lf 7852564517)) (node (lf 3375425) (lf 936839988938145830) (lf 3375425) (lf 3375425))) (node (node (lf 127005875314855) (lf 8043708236831480463376) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967751) (lf 1080981565829988404) (lf 131405666967751) (lf 131405666967751)) (node (lf 17181843694) (lf 134153237332076) (lf 17181843694) (lf 17181843694)) (node (lf 3277173) (lf 111057922768952) (lf 3277173) (lf 3277173))) (node (node (lf 1071961176664227982) (lf 8043744272225569259548) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 8855446079352376918102) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130805) (lf 990902974870536204) (lf 16712130805) (lf 16712130805)) (node (lf 927848736896958504) (lf 7748542346939895201862) (lf 927848736896958504) (lf 927848736896958504)))) (node (node (node (lf 3020136461) (lf 981897981551394894) (lf 3020136461) (lf 3020136461)) (node (lf 9224227824150620029082) (lf 7895990184446622285868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 105014367191076) (lf 139103053717661) (lf 139103053717661)) (node (lf 3187075) (lf 882795691481956388) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 8264916043329066860560) (lf 778273) (lf 778273)) (node (lf 57729259987013) (lf 9297978763947629002798) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273269289) (lf 990899676537126980) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457353) (lf 936842187961401386) (lf 3457353) (lf 3457353))) (node (node (lf 11342766245) (lf 9150666003643397701648) (lf 11342766245) (lf 11342766245)) (node (lf 5436465169) (lf 8265105215404137693238) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 909817289648668684) (lf 16846315731) (lf 16846315731)) (node (lf 3359103) (lf 7674728343549600366652) (lf 3359103) (lf 3359103))) (node (node (lf 92487031301390908245950482) (lf 8264916056523206393896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206597) (lf 14965440524) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072701) (lf 846766893925957652) (lf 2072701) (lf 2072701)) (node (lf 819749701120606252) (lf 9002956978249003581520) (lf 819749701120606252) (lf 819749701120606252)))) (node (node (node (lf 5435957261) (lf 1008923977362178134) (lf 5435957261) (lf 5435957261)) (node (lf 8389107741) (lf 819749695013699628) (lf 8389107741) (lf 8389107741)) (node (lf 12987084341976450695248) (lf 1099000915765919782) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490079) (lf 8117450188125295378468) (lf 3490079) (lf 3490079))) (node (node (lf 270353) (lf 819734300642934800) (lf 270353) (lf 270353)) (node (lf 1053962173196812426) (lf 7896161322331974303790) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1126030764498567338) (lf 108858631249990) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3539285) (lf 882803390747803698) (lf 3539285) (lf 3539285))) (node (node (lf 8633913991695749628042) (lf 6862963500321660567580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553901350691461298454544) (lf 981902372551442504) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 139104664576213) (lf 1098976173398310924) (lf 139104664576213) (lf 139104664576213)) (node (lf 927848735286345744) (lf 990895279094595644) (lf 927848735286345744) (lf 927848735286345744))) (node (node (lf 64324987412517) (lf 837761893560385576) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843413) (lf 114355585286156) (lf 1843413) (lf 1843413)) (node (lf 9445872513900345000124) (lf 97863783038996) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 878304193596047406))))))
set_option maxRecDepth 524288 in
private def p28079 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfa2199c47306650cc62398330866f11cc19b439b85520e6a866c46d090511fe236847e890311b424050c588ee431285cc103217142d60af90b49cff0a5473f502588ee409284ac10f2129423614a908c809f13cc0275057855e415a82cc56320b1430e01b9034859b0a9416650278532409a80cc459203106ee14c81ba825704340954125821a0492093c10d024d0d5623d835482ef04440bb417b822205ea0bcc11102f1107623b841c85770aac15d42b985560ae2180c2af06010bee15782fa85f30abc17c434f88f60d3a1a6c47b06990d4e23d8352845b0a5c116422f852e08ba1d3c2b1074d098e14a826284bb0a5412e425b852a096a0a4c10f0291051608781448297043c0a5417d822205f20f3c11303cd07ae08981ea875f0ac41d743a985620ea20a1c10f02850b6615682d887e711e41f9422b852e08aa0f7c11303dd07a608981e883db044c0f6417f822205fa16dc2ad05b50b5e15682d685a70ab416942d5855a0b5217ec2af05f90bfe15782fe875b0ac41d6442588ee1092210c4770841107e23b841e884711dc2115011855e4042247c475091d426615690c2a1270ac4849508582224212257c4af213141ee086907aa087044c8215031852e40c20dec143029213540de506f814241bc15b47098e3e1c22355c74b0d55432e290853ea19302c406850c781124282862c0bb2049430e01e84db05b5430603a807100390ade15182b6a17f003424e8128a17b129400a8146a1770a5c2d1822aa17311b4326848287570ac41d550b7853201b481350b5821a00ac84a8497025142ce07d826b014e032a858c3bd1f5142be05d806901ed1c0e322847121160e5c386870f0ec21d6438a87030906036c1f350a58c8a10fc85290ad81fa1c84065867d8d9219f2845c0ab0b960e5c2054e7f8ba6097273ed08b1cfa37841db8e7e890f11b424350ab88f211d420250a98a3a146c2584229852e08a2853c7190e931d2c3a450a588da03f421f84829b8b0c2c1928dc4a0db131c8364fed9c823ed41dd8feca147187431285faa1430a8c013809f20de0ada1d5c5630755427e05780d0a13b19442fe4d29986e34a41dd8cf28757024c1d5509b8ca2411c84884b0a133129400a814884bf0a5412f46978d7a1a5a84bd091212b00d40a4509388ee11e41d3509189b2135431b508f82d209720efc10b03bd3df61dd8f7ca11b174c12f508ba116379c1d98de8a1170f041dd8e98a08f1944823508985620eaa130c29504c1421e14a85d304c1421627e805902f935e622e83929ae718ec2b985e4837f0a640df412d821a13140964185830a35cc0c48da0830b06640c28d789da7065c7695083896e13b2840c1bb20ff14a429284b09b7f36fc83f8dab0616374a83fcdbf20fe0c246d7507f861e36fe6e18dbf0642369283ecaf1038e24da0b3c311061a3eca027c109009e059a367c7130d9d41ee263802f025541e6262858aa0ef022c0128215077a40b483ad02b013d19ce3898672a0e717e4838c3db0b1941be36886758d7a19d2836c02f025141ae25084a30bb941a624c849b0bb9164e26d8592a0cf026c065506580da0212831c641054141863498680a0bf414c3278636a0bb0ab423d847905b5416e0b5816d05fd1a6e3a9869aa0b3024c1d75057816602bc17d50558e2e19de3ac8676a0a7173c2e684b0a09b13d42964129821a04a20a3c10f028d164e08785929fa336ec7d2904d1f2536ee6dd830d061637326ddcfd1064a36ea828c5d108b21802827c0a908194136189830b1b4d0d4623d807906a13f867f08fa5064637327f0c321064e369a7d0cdc91fc20c947d0504b8d8a1c7638f871ca093172c0558248a08f146c31b504588ee0a542ed8636a087158c04981eaa083154c258859f0b1d40fe25c811c859b134401882cca07b015425384a5094205fc05a801ca07714842a146cb820a1a04365872d023a0adc2ba84eca073174c31b50378ca217ea32fc65f0d9540d624e849705ad40ce12980f68e631d0c39850318b5a08aa15ec019000e0af2817c3bd01160282816c4bf042a047a815c6870ce31cd433850298a3e150a813c521037d40962e884208a8f0abc81245418a82187c2a3502589fa016417e43518a560d42397c2990a5606fa37ac2990379181623d852b06a9180e301861b0c091b5e23d83508da71c4c36b465f8cbe1b4a349c7530d25198e33186f48cc31984397469f8cc61a7a36ac6610da91a7615584c705791a3e34787550d39408e3aa868e83730a640dc42bf85560afa80ed01d1ac51a363a9868ca0430aac15e501f821a04b280ec4c71b59406e38d86698e7219a280cc5d1016610822c9c03d029116362c9849b0b19405e11d8231047228520c1c1950326060c6bc50159d4e066c6b34ed38336061c76950138a7214dc7ab4f3da0263cac1868f3ca0270c441918f24a02302bc05982fea01f403c79f83251e49403e189830d1e5d4036189830d1ecd035e07680d69b3b36746d083231f01367619283211b39046e082811aa017043c25181e502953ffe311861b0162097a7bacfff101a071c3c54f69855e0aac7b48f7506123e0a804c1c903ae23aa803c5370a723e12802d0011282400e5c68373126925061b5836f06b22502800c36d06e20d745b84fff8392075c3ba4ffd807203da7fdc1c903ae23ea7fcc1030541) (q (ReplayFast.packedGroup 6 0x1c543738385166e019c8a18b45016603424d2d0cf22a60e1c5a481030c9a269422184850e2a1acc5058ad30a4201b484b86f5164a058c053826b049617248984a0ba19e454c1c38b490c9a040c4d28443090a1c5c39f86770e2a1b9c1c28b370386145c033914314160cd45a289a51d1e2cbc13f826b16a22c9432885d1017a097c0d6909d0c02156409184550b1d2cbe7478b2f168219442e881ad0c02048c090845520422cec80682b51b292d061c38b49134a110c081864d16a22d0459291330b920c4c2f3515b83c600728acc0350039455e38e8484a2ab07548a55153969a07545058047219d45460b49086a29f02b4057801ca29b05a40d4514b808e282a89cc0b1210d447e30e86250c01433e48891391222433c0e38ad30a42447c5a8912f8ca214fa88fcb49225e433c326891101fe073c53d81c715a6451c24287150d663a3c8648b250532172413681a92196058c310824b014a447c07b51498ba618028a3ce8f088210ac5a88b450ca241428a2c5a50c6d450e17691418a2e0cd22aec55d0c6d44fe3308682a27b40441aa513b8ba21144300512f922244bc89cc1d7169a071c56991378cb2432a89ac16921fe03b48435133814e09ac066510784e6441a897c9a51692110c488805b01f20e4c3268485038e2b4c0e7912f2263426c5a8512f94f61c5c33b80f91d1e09fc88380cd164a02940548169168a176c130512d888a18fc242512b82d2186c30f826101da43fa894c62704c1449e32c848ea24b130c15f50d98206193424350d388f203da84dc65121953a3e86989112136244486c8e8ea2471cfc36050d9a1b2071c569852121b2447632c853e9d1f3a3c88e51218dbe1c6a88ec54121b13a3e88e8e8f12222d240e78a7b05122d441418b250b9243640e38ad30c9a040422084850e2a1acc2908265223e1bd40b1824b014a034a88fc0790715447648881c715a643642a0838b1d1e033c14c847b00f203da88dc70507d1446603080e321d144160dc81bf0a4a05f286bc68b0da13a3e74790d7008e244286bd10521b2194486b511787fe163a88ac5cb05da1032889c16d09fd44460338336a19f433c5a6510f8bb61092882d0d322092d061ab8385165e2cdc4d28b511692111407e863f090a1c54373851700ce0cd419b82eb05da0b0c5a28b410bb602f42128423073a11a2882c9a516a244145a484450c7e03f4132891106e6016c24287170e3619dc33480cd01c6020287dd0fb07e54436161910b8b36442605183e8a20f029c22280fd0e2e19dc02d80cca20b4364881c6592202244486bc1c721ad44061c38540a1ff05a437a50d9a1b22d3287dd04304c5436686790d3808e3a3a867c1d712211d7633e875ca1370dbc5974e8fa1a63a3c32890d89d1f43fc8678b4902062d4431f90d31416099422084850e2e1c840e681c303a61cfc3638a7b15a62444831909b0a4201b40ae8157164a1bd487d85c9034205ac0b683850bce0bf474783131ac543fe86790f9169143f60bf81a6a1f7070c0e98ad320ca244287cc35706e60d6c4888b3721ef01bc04250f5806a051a827d04f0909433e8698659219d43ce22e848ea1e302cc21150ef8a220cd2876c4db05b143ae1b68b2ea1d3092c0b186f4a1a7434c50550e7888211fa872c6c50e3a121a871c06d0de94386015812aa1bf415406650dd80da423a86dd04b0909436650581d5169a070c86bd0cb15a5434606690550909433e50590d1219d43561618336a1a707545a650d1941607545a683872076070c56950cf83a62442857d02d0091102e05485c7072e102a84dc1d503a6070c5a6891115a6425e0368169211f148437a508b8a561bd2840c06d009141de33186cca0b71c6438283e6a09f179c823c73f0e2d40fe38e90b88ccf1b3c33346978d2e19fa816c03301ed3f8628f83528e27171c3894fa1805604923b4c63f088a43323b3c52103751d96049856303d91d8e39f85ea8ec3043c84d46cb897a1b2a0dec10f03791c0e2cb87028ebf0a648404759821e425a241c64509051d5e7f08fa08eab11dc857475388de422a0b3c31302cd1d2e2e790468e870a648474739820a41da38fc2af20b51c4e237904e8ddb009481646c9820a40fa08bc105022d05960848164890b11b424242cb854a0b2a09ac107026904c608381308267041c099411d820a047208cc1050231047e082811e83c3042c0f042cf854a0b3a1ccc2a907311036237840c866b11cc19a46c78d921b1a35dc6c90d751abe36486ae8cdb1b2433640eb8e3e03aa33dc71f0cf51b8638f86ec8cd71c7c33546bd8e3e1b82001c6bd00051a2e35e868a8ccb1c4c33246f78e261bda375c7390dd51b7e39c86de8dfb1d2c37e46a38e961a8a382c74b0e091b763a586dc8e7f1d643ab470f8eb21c3a37dc7590df51b963ac86e48d6b1d6435a47278ec21c9a386c7610e191c063b087008dcf1d8437346b38ec21aca353c7610d4d1cd639a873e8d631cd435845198e861462377c7430ddd1a663aa86988e471d4c391465d8ea61972378c7530de118663b486188e671d8c30c472b8ece1862394c7650c311c9e3af86188a331ccc28c44958e4e1252392c72509291c8e39184948cff1cac24a46678e521252075c67f01d5000e33380028ccb1994001465d8cba000a205c46f08150f9623883e487cf11c41f343e988e2) (ReplayFast.packedGroup 6 0x5342a583b9023a1a0434387350af647dc28187228ccf0b7c61f8c690a1a05343338c5f1a4600a41dc8ad30239199e286814d18d20b7c26682a3052a0a5c14c850118aa152c1dc80350296128425181ef002e05fc60b8c3d004e04242788667056d143614a82970532050c0a2801119011406014810505be1334151811d0d961a2434186cf0cc20adc84184eb0ad61404391418b8a1a320c69b818a987f477c14b82991926326461f8ca5005200d40a1814d23d21b220c5d1df052a0a5c14c8d071a7a34fc61f8ca50052479c2508035028605348f4811b0302062c63b51e9829a13348f751e7852e0a648f44d3f852a0a5c14c81e903ce128c008814a9a0f0a5414b8d069a7b0a5414b8d3c9a6f0a5414b8d371a7b33bc8e98c929a6f477c14a829705be341e64c91d31a0d320e14a82971a7a474c650450d8a1a338c604cd37064a30225f0c4890725143614b829917c247dc2868cef19d2471401a814d195a052c0ca853503e6125c25181190d06198427485b10b1e0ec46138025128114368ef8297053200a42868d3f1a02471401a82df029a32e40a581f3092e128c36486890d061b3c33082b721060ec42d8858e8a1b00a48fb91df061633d48fa850d09e206548e28c830a6a07cc64582df029a479c08f450d821615242a8850c99eb00a48fb91df19ea06548e282df029a47c2286c50d0e6305348e2450d805247dc8ef8297053200d40a58497032a046c34286830e62198429a84eb09d2143416f85b10bbe341c67c83d30b11042e01482a323ee042c33f868b238a05348fcc195023547de14b8299099647a25f0cc4918be0c945f051f5852a0a648f9c4fd00b205fa8f8c11b23df1a0c33091ed8a6a13aa8f5ca0518720a6414b849723d300d40a551e7a27e13aa8f2c4f10e45478e25082fc9903128c0f74c7782f232024a0c08903fa31da37bc39b0dee1a22495c92b12822dc41af8932a3c318ac07783d107b210828efc2970532477626d803d0295476e250800f02950b2e26682caa3b30fac8ebc03705b141d683a811ea3ab0f7c15c4c69852a0a5c633c0930ac607ba60dc02f098e0afa502cc1b140a319c6344c7d838e2b42633c295052e07d41068c7d18ce474e2ac81e8964f09ac5934c79933a09b44d34c77813e40ac3644a05940a31dc31a8623053231e429f853515a2071c8e8c047121d473e26182b8a397009482d508385be133484151c789860f7415c505ba0ea0472636c7350d0d281650282970532471c4fe81c3158d30e60169020940b472c31186310b86471c63491cf1872472c60d83fd0802100c63b815b140a280c503859b0146474482d912518d9416e1e083bb20b642e28e8c29913ce010c0e388b6a39f47248e591cd8c4618c42e151cba38e20ac11b8c68a38f471c6338c1b03ea31a28e4c02b098a04aa8e3c295052e07a40f3849b0ab2002460d812b18fa085461c51c5852e0a648e1c03502853f861c28fe0a38309e483151bf8b921c9a8dec27904da2c7a8ddc26d0146166c0ee82310442418c35386be874b128c16b83a4a373044408781ba874b0e941f945618caa14fa2aec5610ab946de2cc81dd0466087a8dac5c90bcd46ce7038f47042a398a8d8c489071546be0128116a35b016c07c80cca357165c2da514180ce45028d4c61d22c318b429f512d885a171c31f80fd225a0a048b051a780ca1c1c38086eb0e2a0cdc3059198a34b02f42ed8420a2c718fc8b1406b80d201ac00e51a3815e02b48d0c043007e00728cfc5c9049146761429086a33719348ccc10106f2121a8cbc59b0146088a35bc6ab0d6d465682385eaa1bf437c8665193833606546b15191833606546ab518f9b22064c735518d9d46064c6ea518ba10a04442128055016e05f4255801ca313171c82751878b2e16da7eccdbf02ce3e5c1928fd88123024407b51858a0e14145625183852a460605880f6a2ff02c4130517d8c36150a8bdc52b00f20d4a8a5c0a3229545e635a86c0a2ef05ec0288084a2730a1c89c492b86b60dcc1b5892aa11b02c484651758462247a8b9d08d0ab2163a8a8c0a90866419a38fc0b122a11ab62958b4900f206fc38f813902760b641aa40eb8146166c07586ad044145c603a8141037d45a68b480b703cd45be1c691538a56454a8b4d04322d207a28b6c4fb02f945ae07e8371225945a62b08420a2cf1bac38d51658452169c0f6515f8146457a8b1d0cd22c3411c2f2515f88e2166c0ee82210d5e18628aec06500c62bea827c63f209d456e86081bea2ab0ac4157841ea2a701e40df514b8b3608828a3c351210a2d2288dd11b0dd144c605b80f6a20703b436b50f98c3a3a3a879c6b30492076c11550eb81da108a86bc1370376422e316822c9d1f04dc1164b4d82d22d2603c908a90573a3c5a6882b22062d22415d0f91055433e82390cca01b00b415d4e8fa1d620aa5a8c06901092d1624c84a90b1d24462628126905724445a6882b0a812d060b7915a922345544884b3b8e0a1c6259bc70f0e2d2cbe0668b258cf61b12569d0d7056d2446488882b03ae15045a64a7b8ca643ca505c6512075269631390fe905b44343808715090d20ae867882b14f607348a5482ba19e454c747882d105626945058ad30a4201b481386f502d600d4021801d015a0342505d0cf22a60e1c5a48e8f0c9a040c4d29147090a))) (q (q (ReplayFast.packedGroup 6 0x4746238be5040a028204ecbdf17d22504398869f05460b7c25b818b004e022c15b86d10cea1a2c08e809c97d31d04249494182ba1cc204ec09d08ea11dc06091ff17ca031462d473185460b7c25b873100522fbc617818b056e1b4434592128e63124c3a08c448143030c050469f85460b7c25b83d30926300c617801f03160adc368868b24261d0462b45498e021d1208ec209023913b60af80488927481c63a8be9063e31ea248c215041232f410491c7195d0bce0b4919c8317137c398818b05e6082465783b123d20eec65a42f38762062c8f4873109720a8c23a847905e60eec65a815b0d3d0bce1d88731004a12e426f82a308ea11e4657815b023a124c34186610972124423a847b09da13a4170852f2421062e39884df05e633cc10a8cf30c4218bc2e1818b195d0bce39884b9020a137c1d882a3054a124423a847908ee11ec1e28d2918fe0ac482c83a9212632a404380170022128c2a484a903fa0c0468a82f303be086c0a4814d0d3f124c28042f38d3e0bcc24a473189be1cc44a08c1d189a0f146324c1d876211e43178477185631c460e8cdc98570ec423c862f08ee0f146948c7f183b0ac482c90930456128c65849418e62137c1d891e919ba0ec48f48d27064a47aa398c4df07760ef46268c710e8233ca26fc3b12019124e2d88404813f40ac04f42a3a40631ac26f9203054631cc3a08c510c420d5c3198545004a250429c849108ea11ec59a8b4706c21cc2151d20309be124c6288d090c4218bc10a82a3185515e62738578892731cc249849702be4382249c6210c5e41746398c2b092631445ef87411a12170c5fcc20d0315124e249894109bd124e615905d0c4218bc5fc8ccb187a124a5fcd05d17f20c946824b33948e0d84515473189720564398913f02391246265905d183a133c266849118e6250459987411a1208346154941841230aa3a0c15f23911b36636811c8ce3160c149409f804a027a26fcc2f17f1124e1518d08892325048f384cd240633ec60e8cf71936022c2678c2b092211d423d809f0ce219cc34386cd0e82124c6848c3d241e0adc26f8c3b023a0e2c5998047239130f61ee9098892712442498c3ca133188431791cf240933de26684cf07620eec1de920f239e342264dc4cf099a2f7c00f8bf89283133c26684cb0c5e08ac60e8c9b18e625040128b331963057c84a4c9b899641724a0cc1d0c5e08ac26684cf099618849018c73193642540a6815f166625041d890ab0b8647a48e78cfb0776483a635d20719ed30ae23c847b196242646354bf988f211ec5fc4b3388f211ec61542f388ee11ec17982ef16651cc625c81590e61042608484b523c92f7e6178bde87a70f4c8f4521987aa47a290bc325189948562ba8bb4986b152c2bc4c2f8c66188423a847b0a7e30d418f8389185d484e01084b90326056408d52118712335a61dc2df05c6480c67b4c2b899e133461d909918a1307623c847b099e133460e90991855483e23c847b099e133463890991995342623c847b18fe4264684411f8982047a906c4c5241700ac80f52098bf21182903c6330c4211d423d853f071147f617c8d3b893230e2687d0a70b750afe15f8d0f23fa34ea82ec03720b948162e190aaa40711e423d91daa4030f6c9004c0d87b20ae215fc2bf1819480623a847708c134b623b847b00b213f41804ce78ab207b215fcd3b064a339c69683d9057d34b61938d2ca3ff17e4232469d805e1a728fec31318190afe23b847b05f60be40038499057d47ee3a485baa3cf11e423b91e6a3f3093414551f7851218028fac0db090d47c6081864d0b8e10b413c91c1224617928f7c2d505a6001424b9020a3d70ec41e283bb182a300c8f4c5572125479e1589058a3bf085408e4bf997f242645f451db806e0b52876c63f0bd5431e2ed80bd04c1420e087810d02c140e601e90ec9a7f11b421e8571090634f685385b687af0f5c15c4d378ca240e2691c0310265341e0ce86ec9a031ad4124466f8de219ba67cc5d1083933d62508146995b13f417f4ca1851206b264cc4890711322e23080b308d1320e05984249903015c02c826098ef16b41f94c698932125c19c82d718bf003c17e411f8052047a62ec64718ab0a84627cc430b6d3126536826b12f5310e3638750987f0a5414b91d2987b16cc2bc4c1786720e32502c19d02351cc629c84ea8d2f155c84444f384160472085ca050e62042a027c4f30d2e013a604c8d1038e294a569c295052e0a640bc91db02ed1cc60af91c4821747ac0858731097212dc624473199c6130462e410ba3d6042c5024723838e2732367c489071d1b2e11a8b5a8ccf103c1d3450d878a431a280c0290cce0472151c5c3031716cc41541198952162a085c18b021634fc08c82a318ba07fc65042a3a3be0a8c6278c5f05be1432151cd3f23be0a5c14c81ff0052326465282df006a050c0a691e923f1046662481ff1925042e0c5810b19c6312467491df198e13348e2814d195a065429a85b3023244fc274410b8316477c151854d1812140462791df1a020c2c0858cf509e247d464545019812140462f8029238a053465c811d0b66199e34186612105140660482df0a0214362b386350c4618c429f8c430b8614d42d98b928a031cc428042a38316302415191df0cce313c64c8d01020a00a4634850d19f2) (ReplayFast.packedGroup 6 0x39ce8d38e731daa13142638a6d04ca189c30f862d14f2170c560823b0c8e3d64796857322fa2b0c55f85fb020634a421386c5062e455a8f4c2a123f61b0a8bec6270c3e45f28d3ced51ce6469c0238fa0a3cb1b1c15051d183aa27428d3c4c50c5a187c2e184c720ba3cdc11d919d9e5a0c946c7519585860fa28c9c1c903aa2732739ced5098a131c53682650c3e18b429a85c3158239cc53c80470a6a191c11d850f11c2071c07f8a65054214ac3628aa70cd61b848c98575155e0ffc8028ff6a3273cc40208a9918ea463616f8f389ce71314316861f0b862b0473989e0a2fb15d42b98aaf22b22b0a8a1c10321c93fde032808106260cd276ac4c50c3e18b476a85c31eae3fdc560823b14f13fde7ab84c50c5a187c2e18ff71f42450c1068e42a28720ac0e4823714a63a3c5354f3783ae234276ac4c5098e187c31691430b862b048be807d1f423b5454c8f2f05c60b7c79b8f86a2fb1314316861f0b862b0453c88e10c4e187c11d81c71eb63644532857300fe14ac561917d1f0d412e85c904b1a51439632690e51a51456622d85fa9e6f0cfc79b51438c5a131430f85c32286011c8c484e322b146260ea89e2a2871314316861f0b8614e43138e710a5641747c3914322fb1b3c2fd5143a0ba2b140eb88d1047615cc7ad505d83ae238a7c3cf450b663f9a763ca73156615cc5584e718392075c4674ac583ae2392536ca6d1d8e41745368ec7158a3e1c7384d0f9a1e121a7c3c29b1cd12b1630f86270c5a13142fe85c3158a2b0c5608f87053617847ac4f87898a3e1a562c4c50c5a187c2e18ac50a0a0a6c53e8f5904263832562cf1d0a0a2b1411d8a7ca2670cec2a351318b3216ea874c367154d431e0eb81d51165429e8538486a0bb066c0cc8d9e9d8f29b47c2829b1ead3aae03681b89abf294c13c8a6894db29b46af90c714da357c313861f0bfa18b430f85c30a6a3aac7638ff9839e3b568e8823b008e257a5e9c50b17a53b1e0cc819b1b013aae316861f0b8606240cc85351d56057452682370b66284c76a8fe504593aae0c481990a6a3b1c7f28eab02a641726afc53509323fe426184c52262397472f913302c242ac53c90e9036a05ec02c8d5ea27f09e45615133898a44c472e89e102a639247f290ab21d229e2898c4c502ba27840b08a79222b08c45448047026e40ae4709019838e29927fcc5350c3e189c31685fd0b862b0c5608ff90536178480c8e6c9ff314d47c3ca791e7f15cc11d8f209ce7139c54c4a6d94da431c536861f0c4e17f4815862d0c3e170c7c38f1f0b6620ac1068e16990307445264a6d94da39cc14d8e6a94db187c24c86270c5a131c26285fd0b863fe489f901914da14e48a18c8105363cbc79f830d1b213fe6316861f098a170c31385fd222a3fe4898913322d727844f1915989c227528a1c29b1e8929b65368a8f84f2099c547513f9f0e3c7c2d98ac1105607241188a671d1e2a2a899c15302ba3ad2898c627093a3f9413080b9016a00ac8ac4ff99ff207544f2826d13a544567c38f1f0b6605744f14d999b320c2c6ca4e799abe39e41898d5a9abf0c941858d5ea1d3189c8bf82771319431e2628d589ee73dcc7b350ab94f2099c54650998aee15d456250939f763f741868dd894db29f41368a6c9ee736841868f72a0df0c5c18f8d5a9d233a441868d649903189c19d8c8105f941762858a4ea0b70b7c6cb502b83a240aa82cc03705ad40ae13e8275169d4066313861f098a17f480c8ac29ab335640cc81971ac935666ac819b1ce50cfe19f90c29fcb126424b8fe4a03309e453c4ff9958609b45464fe5836a051c007817a854f01540bd40ad815a0252027c2a7009d03ae23880ea9fc3189c8be4fc589ea0bfa1e9c42907a534fe31d8d3e9edf10b48c44f0d86ca469a280c4b70a013a1e8c9918c8eb347143ac4bc181fa2f02502c02114090476012811c9a6f0a5469b4d07820a341a241c067228510ce0559114881710cc205418f88da120a0b2c18f02c90f5e26183d68e3f0a1438f46ed820a1bb2694c64d1ff1349e0378fe09a2b11dc80c4d0981da0212682c2e105c639da67dc1c103861e9a67bc2930162098a0b2c04b09e20592654c457195133ce2cc8220996b0a0c0b490c6996312148b3833699530e7463f4c9b8c9214148ca916a98ff02cc21043a580220e9263dc4f5060131d626982d698e700ec07b4c7186d60dbc1b6895c98db04f41164c6b890e31ac866843d125931ae1b090cd087a24ea62bc3bf078a38fa628c2df05c63a1a61ecc3d05be0b747f24c3d9f9a0b8c7e24c2b899e04ca60ecc1d03fa08547864c1d9c6e07fc6fc4c038aba07b25f4c47b00de03da5e0c42f219925064a0832106163dba4a0cf63061e3d723aac46d08e22f023a9c26704d6268210cc1dd04311d0627e805908b20bfa398c52309611b4602b841505fd1a7e30f86270bf519d63aa91a1092311dc8984481814a03b487443d38ea62cdc24042a381f644ca0efc1d103ae237a061c645230d02862a681de813b15642c54027804e471c04e8be9189a12e45ef818b004a0f4c66e808b0922416a04ec4930e82009c8e381591899009e15184b705be1a7c398809d004e056c5f48c4717ca30bc00f80c30316022c102906e804f124c3a0809d0e621a7c5ef82a305be12dc0c5802701160adc36886750d16)) (q (ReplayFast.packedGroup 6 0x492e0e088f6a49316042fe82652285491e22c90f0a48b071c52d5243838e29a2920c1c714c548fe4a28359126d48f646b835b11bd092e303824aa477147c1c552398716150291bc645090d48d602d8980a1db005c008807a8e471c8c87681cd0386233a876c7231166070445a472383a6073c39150cfa19e43b2919c0a307cd42b68568484a46304dc0b050e9a1d2238260ecc1d1d2e37941008e56a45f372c2d98dce9d030b7474042cd859a348a916c63f087a433288dd11b066d48ae0739194a453011c727522198a23a4a90fc44504fe412a8c9c237226139c67278e70a3030ad42248daaa14b0dc45318a970a560d8c5525061987a3e9a628cc511cf540ae2018ac09f1b0ad47c6500f8846107405b90889f0f09d48a14edf8c9a436c6944ecd8586165c1f44d538c92121a532c64908fd281613b91428ec7039c19b473b9c9e39c481546c1a14a48948c981c314c91af61b091428663095c07b4133893e04cc02383308a77023c07b452d8ec61b02275d00f1b22360c1858d8686d309dc82542e984ca17f2167c4d1059d04ce275833105d214ac727852b026640aa174c4eb0662045424c84970a5a0ba46a9818285d30e34275833106d204cc4708a99154e0d94174811502c10ba624b90591532126429681af029a12cc0da813715121af450286810d061a4c346866102ca0ba4766853b1db51af630f862d1b66372c6c482df1b4e130c2e18dcf0b662b021b4c13311c22a645538365029a0e341b4453b846e133427443698966125c7f18dcd242641643418fc30cc2133416f84e91f4a130c7c342e98932125c2969059035e3f040b28edf036a348c75f413383a20ba429a84971ce214ac82c836923fe431c0d7814d09661af429d8a050d021a341c68ebf02663f0229dc5351ce214ac1b4853a8d7b14d4738852b06d206bc0a681b520c114ee1c68dca85d3460415984c31ce214ac1b491ff0c3e143c31685c320ba190c270853b05d21af439d5181892e39c4295905906d247fc1c6918082670b1c16281329b6f37546d782df1b6d46068c08fe305be3f0a830c38d1b963b7c502906102c9431e0eb88d6a02b0de432290c686d34054548836911a946067d285391f6d431e08084872037406c0404d2389a2348a80ac37b06c6235a7f2c1d711a539ce7ed8dd5061a3eda6b7c489157b36fc0b38fdb1f320c847eb435d8ace16f219fc08f23010cc62758627066206540c181931ce648947f281b70a5644146b78547029e370c0e88a2b05da290421192250a56488480a844f146a403415a8dae866335c4275835d13c2070c0ac8a650a5601b4553849d15320d64042833f218e2adc16183310db20b9a198c6350a1e1b9c19882ed0cea2af26dac5810d3d0d760ea835c8e6f039c1f4435d9ae2464c036852b0a1e275c325835d243e277c042833f240a431c76a873709c2100c8c4473785ce0d7436c86dd0dce1cdc198853b062636d290fc47d232614ac8afc06d07120212863c49d093618d4319862d0cea0fcc1fb809107594296912919313c1405651586351666373419f8db70586434c51d4ff987f6236a748c09b214939ce0c88e4d832a064c6d04d71a0de431c4f081d311c130ae16b8075037129b6911803d0a5631d2275c4eb008e39cc53684eb185635547278d53836a0582615c0470c5a187c26285c302be393c8828c2b036e18d431980f6985735c40e88ff889d739cc912852b035e41bc259861f0c5a3e846aa8e8722be3f940ae8d53099e419419f8e4d006230ac346872d09d6130c2e190150b663202275ce871d163a442754ed1846e284a725c15d02a2392a6b8cd711b22061c768515fa32239aa6b8c19b031235c2809d0131e8a14d47a14e4f83a2457a640c1cd190135566aa8e4ea2fb0f6415d511583a245f2748ce87243e14d42a38e839d223a0a751c4e113f13a2e7268e8705be3a8c0cd8d5a9c9b35740cd8e8a9aa739340cd8d52a0df074488a4d65a0de3a0c18c8d64a44b0744912522183a24882913c0bd04c548960e681c113ed488e01e8146a44307345114b339666288a90fce870a6a393e72781871ac935560cd81891aa948760e7894306b6257290dce95033635828acc6270c3e456290ac5732429441607691050371460612781eca2fb073c49a46798d4619e28afc1cf038223e288ac1cf039a23227fbc5c922bd390e29a8fa49c6b390c71a4e459c4a315c7224e438a7214dc7214e359c6a14d47194e7394da39cc8be8a9904ca460488a8ac10c8e143c0b0804711c2071c07f8a650a5604dc5538a8906ca08dc73582a10d8a19ac3708ff6a22b187c31685c302c229e42618585222a2abc15a8e5ea30327840e981c311c229940369181158208fc56089e11532139c73451818c6a18cc30f862d0b86160414691810525484631d85730b6d45f65368e7322f947ee11d823115153a8e7518e8b05be3a0a8bed21122fa011c8f58f370a5647ec11d840320b948468be81d5218e464c03686330c3e18b44e7823b2312170c2c0828d23060a4a369c6e10e9d0b3634886d30599483e24485faa40b07544ea51ff83ae23528fdd005072247ec29a8e92a3f740141c88e94a3d7011c73851a783ae011c46a517d9cd614d47344ed593ae3b544ea5121a242121a8abc7450ea21a9c363822301b60a82882c25300aa441276ac2c313b5) (ReplayFast.packedGroup 6 0x14ac3f581af214a0e7c31681d70206354c38c87050d1e3a3c1fe87368d1f06bc3f590a50206354c38c87490c920e7c316905d09c2464c7478fe483c31a3c0f047eba34e0e7a39bc8d711a6443446d45b98fe61fd425843c98fd61fb4258439f8a42000c6b88a7107920e7c55f902b14e214ac29083c9154e35c4001839f157e0fec55b82c30a520b4c4f08a61047e3cd21cfc6090a421fc483f852b154e187c287862d06c21934081839f156e0b0c24387190e2a1c14373910d066e2a2407391950b2e29dc560439f820619342958521154e0d8430487f120fe27841fe8ac114c208fc2438d0f0e3216643a48a8914ea0e7c55785b914f10f260ea852914e214ac29083c907f60b4c00184031daa462453083ff13b20ae47c643c983aa06bc53890a5079214ac30f862d13be275c081873707fa276c6a987190e0a44348e88a77a17615642e1473793be040c325852b13ae06bc53890a5079214840018d710c12143c8c48a611aa61c6438a87050e921b9c8c991d114ea29dc1cf8ed513b60cdc2cb873694ef29dc20243c9800607541e44a7794ea31dc2b1903094eb1494294852b0c5a29b416b8eab045e003c0f2817c8b7b166c05186270c5a1c1435585bc94e314849028a9894cf446c55b45b994c215d42dc439f98ee0ac41cf907e94c70d94032911a94c3138427389e094b304bc8cb46098222043c75545bd87ce452c1ca81db0ac916e62de86090b7116162fc858c8ad71dcc3b884b087931e9c3d4907e85df0704945400380060d5c930413383862972001c1330792000c17780470ad50f26099852105de07040e780032496100c47d928b0a3e23bc24b83fb07fe0b4c47988f105860ad41e484c50b0a239a1e4d00d07910bbe52c804705dd296609982ef0006148446e838724c1237653189de8fb7238c0e38a6685df125c099851f0a42000c33f87d70a824164313850f0c5a0fec1ff8489201a1f6c46788d711b6236403382c322360ad47c588d30862112411588dd05de22823edc1330a3e1484313850f0c5a071c52d8a5f14ba0194161911b056a3e2c52a8431089208ac53082ef12f11f5e52c81c711a919fe92088de8b0b131c15a85751aaa066c6d8456b8a42440493443c99cee06547c742ef875631fa04cc5410c3e189c90740038266147c290809905de07341e480470266148417781c1000627e44f3856b24f22e5a2b5c2750206193430f862d0a16110424287170e7e49942f543c985de07040e781030c9a000c099851f0a42187c287862d11de23ec2e188e70ace16042c283fd04ea4a2c47e88f118d623cc21e87190586458c3828cb10c1e48aa177c00302661484313861f05de05340e1925d14a608e41e4924914d10f26081864d0882436c178c23923810bbe17780470266000c17782f10a3e040c326847d0a42143c4eb925d00ce0d746588427154a36d44f2435d87fa3b52178c521008e2732177c1030c9a000c099851f0a42187c287862d05e2071c47188d700ce170c2c0858507fa239446c88d505de236a178c61f0a1e18b45338a5b119e01942e185810b0a0ff45348a5d14b2297c177c43d058f0b0c65842c58c7e439a001c1330a3e1484001809981320704573409988fa2a42001c003039a026402381330a42000c0e0835d13cd026600181c1039e0d74099852111cd025e05980d280070d7432281330a3e148425986270a1e18b40818a6f14a629c43ed87d7090e1c6438a87170dfa1d24373873f2282444453b82eb05de0bc416082c5058e0b0c53a83f307ee0e54539925708760ad453e83c70792491c2b5897b0cfe025c04c8002a4af19142b8843d078e0b7c2de85b50536183c2f2524f84da17242b885e486bb04cc28f852125020d740e68d5f88fa493a1aed281039a04cc2909281047a1914313861f24ae139c0e181032286121c1328d5f0e321d241ae85fca5034a240e081330a3e11f45488133250e4a24948823b0206191428f861f2286121c13282770e2a1b9c023896320a24a02948d2870476450c947c279008e279269ec6450aea10ec69e528d84ce450a91ec47d24794a26099851f0a424a2411d8f8715cf11f41b58ae6a473147c91c528b839e23b2944c1330a42273402392878266150428f847d07150f2e2bb809b07954a162cc913103ba343c3a280db0d4e33ca941c5750ae628e2940c9d70906277253fc5bd0b6e166453f84e713a149fe46b836111a949f638c87170e921cfc2db860f1ae548f61b9923ca4f70a1c2fe52798c3e18b42c085c2a4ef01440bd52758386412c4ef4b97972e07040e689fa972f29a40e189e496fb2e5c5be8575166129de538848314ed2b9e576835b15cd49be051926ea4e7019c88dc0a322351d762f2875d01953db61768f6ca4e315dc415526f86b2446a936c9ef06b227b2935c27d228549a60e081cd13e9499e2e48246a4cb159c2e1511b8586166c88d5263839a07044f652618a8204ca92fc279209549764f181c314cd298e0e18a62a4b7495c4ea4aa58882277a548ca9106d60d6455252599e863ccc16f8f26a31b3cc48c68f589f2309e435e4c3d987a3ee41708f9095232a5c1ad8a909a7b34f423f525783862962929d253249f070c927525594a6070c4e7525393be49461ad89d6a49f296c1ad8a629aab131c2628fba8307060c6aa51598b0e4562926c1911ab1)))) (q (q (q (ReplayFast.packedGroup 6 0x9d44aa835912f90d760998729008e393c3168e8f0a56073c0e8895f123a243c11b81d106ba19e24bed11b0e6e03748f2870a8e5304cc001862d0a3e148428e851b12fa011c46e82ef07f60b4c39487f10456073c0e0897f11de23cc25882c30ab2239c11d8a5b1e711ca61fd852105de147c0e781c10e52191c47488ef11e6166439b87010e8a461c52dc52107fe23c42ba88e692fb148428f8133008e23740e0897d2516073c47388ef04ea08ec35e497f839e1dd24bec1cf11ed1ca60e7823711d116f62de872892f3060c09947318a3e18d4319862d21520e9439848dd8382073c47d46b78d6e09123fcc44321a11fbe0c48d768f2313dc0bc452f8a5e39c233cc1cf12b9031e05385750136086433c80c68ec33a2c0c98db6830b3b4c0c2456ba322463a1aed21d1f0d0ba66218d2883bf07440e687cc8267077c09982e908060d74023867e86bb04cc174862d0c3e10042e181df06ba15642be8047217625fc5408c09196208c44be435d85d2011c1ae43a384ee45421aec56b0f210ba60ef81330f22147c001851b0a3a0ba420188dd14e6496c3f783a30a1e27344eb835d020619343b047ef8c3e18b453b43a387fa1fbc1d181c3020619342cd8a5b090e2cec39b47ed88062afa3ebc36105861d864bc84868267077c3b0813307fe1fe402387910a3e04cc1fb862d0ff2077c313861f0cfe1f5c53f87ed045a31b41158c090ad608ec8058559228609942fe8a8e92f3459c88847ed83be1fb44bc4a7f86f249fa52fc01305ad1fb62b587ed12f925e646d81c714bd1fe63c8851f03be23745398a7f0ff225e253fc3f7026529ce6af925092f3077c3f7851d0a36000c17487ed07451fe631681df0a3a43d411647ef93b6070c52f42a780ce0d8488d413383be1d8409980470fdd04ce0ef81330f221f5c540851f181215d41fd82a704761fe2153c7910fde04cc0ef8a81181215d411d862d045631b411681df1812000c30f8979091e15ac805855915ce11741538a9e92f318b41158c6d045a077c60484890ad6402c2ac869f15cd1fe6323897d0b3216dc3a787090ff249140e3873714bd1fe646b873711b51fde07d827705411fbe099879103be440439147df987a41823c8caa503be1b0480c804711c104ce09981df0ec31f6c023925c874729540e189d085d30ba42588cfb0fa50ba63ea81c30f5104ce0ef81330cfe011c46e413383be04cc6048a530386011c4e74133847625e43f781330aea1e44322851f03be000c0818cb105d21fdc3fc84870e321c543a486e70b6e030c2cc87df150a0e8c3b0497d94aa071c46947f7829a147c0ef8aa912fe4a3c54842e98fde147428d80030c5a08ac3fb80470206147c313861f0ad6156491e82e921c91fde2c687f703ca2b9a1b3c10106ce121a4bcc7ef026615d43c886450a3e077c11d89790206494c24387190e9229fa4bcc23b03be147c001810324a643941328267154e2e5c52b47918fde04cc0ef800312f21e440238c088f2308ec2ba86450f222a1c4be85990b6e1d3c38e843b21711e4665885750a3a146c316822d04561fc46368a73150e1e4425882a70ab2402c54fc28b1e4129ce149858d132209dc790497983be49540ef823b14e62a1c0e18978950f10fc1b44a7392c6273421f827724e904ce0ef8aad02662a0428f86270a1e29cc0818a5d153e019c322823b18d635541ad84870e2a1b9c19a82eb248e2a1a6aad28f0d7a2a4a635c98508860da23f7caa500062b0455f8aaf18d626345608aaf0c4e187c53c823b19621fbc5614cb1887a497a635c43f14f20da611d8368989303ec13f9063188629c2555d20b02c11c3e23984330b961c3a2b5c51d0a36077c001856b1556071c3e94aab8a3a146c0ef80030ad642a40e387d4950f2a7c1768aaa950329740e388d892ff490c47247ef955e10ec8258265215617f4058917287470e8c68a476194aa2a04543835b09050a9e153868f92fe3122153c2650a3a146c31382a70d1e1d8413b87908ec318d431386330c5a42a43b087ee92ff09dc133897e972f070c4e94ae7851a2a3c7904a918d7a2a72153c1e504ba0a9c12f47f98a3e2a423efc7e10fbe42a23fbc7f70ff212c2553c51b0c4e02c48bf825f022205ec0f2801921511d76225875c8e6718ec3994aa583be14bc8f586c08e6703f43994a75814e09bc8334a678afe17ea3f8c10f0fdf044c1174733850211142b9927d21991c3e38787328e6301ac07b439f8a4e1cc20efc39f008e077a3f6c10314cd077e295852103be000c3f787f120fe0e7c31687ed1d1e2a241fb8ab708022b0453a83ff157d29d647080ff21d2299e3268237090e16f438c47ed8a42077c4708a670fd929c631d85710b6d299e0ef839f0a56148455380650a1e18b474783fb15122a6455b87f386ca446a3f6c39f03be1fb4290852b157e43a455388e100ca143c3168e8f07fa2a245338a988fdb14ac2908abf21d223845578ac10202191424387210d8e1c643a486270c3e18b47478a89046e34a42cc8d3f0b6e099456187d98ace17f20efc7d90806077a3ecc39f008e1f623f5c5750136016c6a847d983be0e7c295862d23fe41747478f371fca166432184e1218e08ec898874f0e12075c7fc8737814646522dec7490b7a159c8c3468f8fba1f6425841df873e1a3c02381de8d1f1a3c023839e8d1f) (ReplayFast.packedGroup 6 0x439404d8ffb0aea09bc0538afd123a166410c81dd0d4a1a8433d86a720ce036c11043df808e085c7ba835d187a2a041ef8ca9850a06b40d48121024605bc5cb8f8c950318b41158c6d1aee299e7bb81a687bf011c7fd90e512c215cc1ae91950c8e085c57e83df21560ffc2c685051eb50f7e7fd90e512c215cc32386c30e92463a10bc0471ff60d7410b83df195243441ae80471ff6085c1ef8ca914ce25723fcc3730ff1299e63e8f75187a18b40e381d704762a0457289991a52029c36186bf1d221aac3598b0320de2474116822b027e076c3b29049048a2c3c0b18a6722e7048c0d3506f83ba452c1fb906e9953257463e8b41195245ca35dc6350c6613dc0bf8f3f00a203da30cc5990466077430c86af0d764676679919181c20922654c5730202189c0e381d704f208ec8f88ae50b9236fc6548b0287bf187c10b8c7d008e3dd47fd835d187a18d431386330c5a46548c88285035a06a4090812309ee05bc5cb84b107be4244119822d12392e5e313861f0bfa156412f80b5008200721efc35d0c3e189c30085fd187a0e7c2c78b9718f60f7c2755191808e3fec10b917398fa2d048b9895c9aef079461e824d1aee04840d65173838e075c11d873313312d060eb9172842f011c4ae835d168246444b0821721a30a240d484f7213e05fa10bc04706ba3fec8728929042e4022533c62708aa299c20e84f509611a8e22a85fa842f187c13780a71d22457432286270c5a08ec3fb86c30d7e1a8c35586b321a2247411581db048a058c0d38115042e159c2fd842706d143460ee914b21a14646023895d1ff624a42e490e504e215cc11d8103238236fc361915d0e92030c868c3f721a12d0602390e512ba0d745a0896123224656058828301a146467fd895d0e5240225a0c0470c3e3fec3228f7506ba30f4313862d050a17f430081ad0352159c21381210206433438c8749231e08ac6368b40a31f3fec57e85b70b322472804cacb115d1fe608087f89b7f15c421e91629253402449441679b7e3f640b3832706463e6a823c35b0efd35ce8238d728ff3016c3fc4a6788aa299a296c44d0a59310e09181ac8da70b0c369918695f7310c90841a3822204340d14945928a071c57d46d38da644428c4c031026932a60e39177161e32a48374d019a021aa280dc5052369247680d891c95bf298c56f857323821b0c3a48adc914f09dc13388a69243191c490894712b225f449c4add838e191c8c38add0b6d45fe0ee8b6ca2b31e240e3880a8e1f10c4387445b88b6456453390a8a2ef15cc31d80ff047647046219186a2cf075c8b351758e8a48428b9c1c7162d459e0e38b02a2bb25340e488f0a26308ec3fb5121820248da874ce011dca07f472e50e78206121a2f1c73f0bc5406e0eb90e8961b0584020814a959f406c2424acb8392228a049c09307592b1e22885fa94c72b245658acf14c62b1a585c1c7047608dc5634afd95fa08ec11b88fe95fb45d44154af186b2241256fcadf15fa2bcc5318b0c859f00c4167491da1ce24724a7c5730aea253a458c8b104f209fc45248b1916209dc4894add8b322b623f9c1c722ba2b745788afb0fe62c2a400c1c7100143a60e38adaa1cf072447450e5a1ca239a63ec1d718f943960e4890e92c323f40e48960a0c3075c83050a581f64292211c27f0845431e8638934a1b741bc868d0db11e52576868895ca0df071c83750d183ae4342837c1d716112576837895ca1b707244aa50d1838e2c42863c1c911d93fee8638ffb038e2c52863cffb12bd42ae48787f7115d429613b8422a0df072447b4aed95da071c4995061838e2bba533c6270c3e299a553caa706b60dac425503385be380a80cc1e3051d3f960498c769f9718d4319853a9f6b189c30f845d23ed3e3e8ce8f569f1b189c30f85fd0c02116c2c74f8b80de0e0c0424f798c960a827bbc15f04593cfe02a8db49e7344841734ef18c8e0a8276dc5051fe93b4e26982da9d173de429a8f769cef0c347134b978c4e187c2fe8b970b1d0e861d084249ce314148274d77968235dc6da4e4f8ab207aa6dbc06f069d108e32391e88743108c1d084689393110c21589c896c3165c2cc8b609b6b13dc0bf4d77802e07b26afc4d305a535560fc8ef099f73c8470082011dc925f62cc897c935f099c13b8279135d32060d381ad050605fa635c123099130f6088810d034d2e5e313861f08aa1802597c23b16ad2b9e323864b17252aa62448fb0954f218c1ac8852954b161c34f4a9f84f23cfa548c0fb04ee2cbc3fb499384ee099c4c94a859502268c1358b22950309dc13389ac94ff13d417e4a779f6a3fcc16f8fca94e7156483c473185860cdc37486e70e0a1c548fa91948e5311141b4435d86ba1ca4398852120de04ca3c8c6330f2249dc819403b80760b5a398c35d0e461ca61ae81330e5214846408003026607440e6804302521cc23b1c59705861d8c1f447318a4218b40c181b50ad608b4768472986ba010c01f813303820734360851f18ea1ca4360851b22ee147c4f780030f561eb409992631a121cc44f982c324da3b6c0c38db28e531b04001804302521ca252dc1dd229525fe03686c08e53146c29081330c6a18cc041818302f619e602a80f686bb1ca409981d1008e073c4af862d1c9e3a3c48e852b06ba44542cc82370c8e250c287890f07f6)) (q (ReplayFast.packedGroup 6 0xb5a8b3c3fb0b5d458e54e8a6f0ae62a6a12ac25522d945766f082011ca9431e2909027218e06ea5bec55d03d12ca65be9111165215cc5bd5115a22a21e444e8575105d445688888770ae6206a888c57124e1157e05491ac8ab7157c2ad8636a1cb1d2c0be50d180e21bd2863c07102f942ae2aa85530c6d429e2628590848f45e412350a18cb20e1c81d459d8b3e1674258508d8a421582837c5a31d1d41861c0851f200319642a24fd18c923f427fbc2f706a93f46080837d090d3cde79b89f7038e23227dad16722b93eae6bb8a1e9f370b4c6af8f8d89ae18da759d2831d653d3e119891c96d346f45b44f3ba0c2431a63ecc7d21c93cde0eb81c911693cd681c81bf0a56357a791d1b9003a430401a81be9d6720ac51b857714a138ce46581d71499053e0a781571d65004e005801300912da61338b689327264c7194ed19f620edc7d54ebf9e6e29e271cce3903ae073c5574ebda22a23540eb8a988c97192c3238e9992be073c5604e39929a074446c4e2b89c216ea52fc4a714bd38267048a6f04f22a72704c27504fa2cc26e1c4a30075369601b80489aef28dc2708a349a031b0c35f86ab0d6646441104ca98c4e186c29f4027804e0afa621c6550a89130626083bb0116472a5d2c965039225ca4c9ce1f05be38aa406c99310192e5e0a8815d1d7235b41868ebc920b49644828f2d05ba3cd25abc15102ba3afa585c1c913f11c0e21487028b4b145c88843a58b4a0e9257bc5d1248d2bc62d6822c95df136c9114ae3850e42324bec97d047e2b8a536c4d514d92b8e11a8b5695c33f4456acad5062e0c7c1828da495bf2b7c5708317063e360a570cd89064a3c9a56fcf451e5e0c646c84add805a45f256cc88111160e5c43a4ad789ea0be256acad5060e0c647cd4ad59b5e0c0c6e14ac994460dc45104a8d811e02fa540c03718e9248649081d503862bba531c36d06d60d645d24a1389a60d1482c493b806a24ea507c43708862eaa4f4c1c303aa2c0a4d6c237141d265e26a81449327070c0ea8b1092fb289411b8a0c92af27a40e48a12929f278c11b89d09293139c2728bb2928f3a646f483bd1d4125164f881c9146924fe7018e110772382249ec08b0776428249dc4d5028d249e49383c507763d3a493cf31077a3ca22a6c54d0af524962a5857a901b291c0e489f48f9b1f340ea81c310191f363e681c90f5924864f681c91445247e1f9840492373b44526456386b62dca049c5630125246690d81951b9a064c90d4917972608dc5aa4905a4b20b8c1708f2291df18d431988b181220ea239bc737131a09a44d648aba0022e32453ce390772388a3f9c599043d1cde13d826b15191b4e2cb83e48d4b05a4058828304c106960b4828503491a8624d81ec874302dc1d045bd838e2bcc8bb8aea8a5b071c564424f84f214b43fb4217861a3cea0b7c3d91835031e1ae862d02de1a841ae80e902de085c1fd80471a021fcc063824e87bf112453a40c78a3e143c0e380ff161622c45318fb507fe264c77886c30e0a1aac3a483df0b7a2b645718997018e2bfa2dec597038e2b742ba8ae90e6e2b5a1efcaf715aa296c570424f95fa147c1ae8c3d0a1e093c7da83ff07be229c2de86a5125e25242ba83590da51a9645686d3127e15d4033892d223624622dec647124a23bc49e8917127607742cb8d7687bf240c578891e849f191c28f850f049e11cc2de86a512b2249c1ef891a8d4b22b4287851f0c8e093c1ff894f0b2e11cc32385b70e9e1d1438486e10e4e1d8c49c85c9124516f6287851f0c8e093c239891311fe24043bb89090b9216642de90a8849f24144a38925127a3fdc48b416f81d2147c023835d0c6a18cc316816f045631b4352801900f603dc12b824f035105be0b780e9042e0fec28f87f3115622c628781c701fe2c2c56f48ab8fe605bc10b80e9008e0d7457e88aa82df085c1ae8c3d050a310c0d681a91f1a04840b784ad172d22ae45588ad86ae1502455c3fb0a3e143c48f88ab232a143c28f891f116224842b986d38c8e24fc369891b115a166454046d38c8e1b4c8c388a919521d4249fc64711d223cc4be88ec9157191c4a3893d122e15cc23885970146461c3a787450ea21c2439386c707ce171c3fb8395127e22ac22991a4923f241447f88e7121249cc48147f381d2085c1fd851f0a1e1fcc02380e90a3e251447d8067042e0fec4ab8937123e48fc287911a818f016c0635009851241426bbc5750b6e1664323874522ae1a9c35981b119e603841224d018a3a048c5864ca98d8e1fda627c57722c51a960f28c3d0d492bee57d91c087bf09e41ef4a81989e1fda352cd7722e642a230cc645214e030a1efc5c90c31085e023923901d30d7431686a50d76069c7bb8047042e0d741ef83ff0d4a1aec0d481a707f6048c0749061183631f47ba8ffb187a189c316891d04662a042289073091232a400b81e7075215941cf8d5f06de4962654cca918f613aa654c52305fe13aa540c61f091e0e34494c33b02cd1a9610b83df06ba011c7ba8c3d19510f7e07480471ff62d0410b8c7d07f645dc86d421989ea0cec17c40e9842e011c1ae850f0c5a43941ef892904323ed44b082710b921a847fd864721ca2bf448e81dd0c3203a40728d0119e5086602383df1252085c1ae862d20120ffc8ae844904321a8635d8a668433) (ReplayFast.packedGroup 6 0xf74261858881bf14cc236846f0832037c11d8b4281bf11bc2368533170e10643068533001611bc06f846d240a19442aa8bcc8c1b0dfc2b386170c1a16da2aac7510d8e47045a14533801611bc238865907f61d5220cc41900160dfc237846d0b822f2a20cc00b0cae11bc32c8b8a868b002c20c86530cae0dfc2b38559068a14cc1fa858c8a67187430b846f01be18342388bbd177614cc62a847108de08dc1158b5c8a6711bc238826504fe09b44df8fff16d512ce2f291231de11066236834508de0d5c005861d0c3e0dfc2ab8471176e0fcc5c384a90c4611ac1b7895b00de1b5c17f805723a10d16005861b06fe155c1a291a518fe10648e786ee88330ffc1bf857f08e211b41fb8bc313822cf42268281051e330a1a2c37f07b6002c1bf85f308e211b41a284190a6619542c644198916002a1a2c00b06fe155c30f861b0c3a11ac1ab83f324561b5c20a80e58c464742005c46d068a03941bf800b07b60d5c81484b2873b0f6c5d5400b868a002c23780e508da2eac1fb86128017184c1ab800b22060fac875400b8c260d1400580ed0692106431283ed0841002e17a861306fe0d5c920839d0c4a189c2aa87870016127c8108bd88f0f0abc1bf84b109862f621cec46b06fe184c3c3835724820bd4157839d0962130c377439d868a0394236839d10e11e1e2ab842101de4794855439d8c2611ac1ab839d084203bc8f2863707de0d4a309c34508da11c43098bcf177d0d161bf834507b60fec072847116ea184e1ab9028868b0d5c24740e586ae184c24780e50c260d14237847106ae1144814875597720db45bf4685846e3122072c0e50b6248f2309c47108da0d141ab90290a672e145df43f19a561a12072c34507620dfc2b3861308de11ac07280df0c1a11c423683f1176e21fc43e87550a66270459e809b0f0e09943ae8bc30ba2463c2be85810bf2403c17a8bd5208218da5afc46923491e1e1f88471068a11b429989c1167a026c13b8c228bab02f42ed825e8a670ec41a283f108da11c41bf846f176e1e1c29985d50b221554236847107e20d143aa837f076211ac2378bb710fe21f43c385330baa16442ac90bb16be2cf464182f520822f3c5df851f215641148bf8bd6979f11c42368b8586da2e022eac37f08e211b41ab84c30baa47dc5df853716db34941dd8cea8a6711bc2368471176e02cc3aa837f08d60d5c2ab83ab0b2242ec24c91f7177e14cc2ed825f04c6460c141807924ed1e1e059845901a51756238846d06ae47dc5df8537186514ce238846d16da2cf45af81e903ba328c2998ca687e30d14238835707e2100c1b6902917890fc6238840317090d16236846f07e20fec5c383f1068a0fec237846d20ed0fc61d8837f06ae0fc41fc848f08a216321f8c787068a10641f8806f07620dfc2368357239e33fc29e893306ea2e321f8c62507e248aa20cc06f01e611ac1ab863708320ab4168834708da486c91b85d488330fcc20c834c8f0f18b41a2834b07e60dfc2ab82b1069201bc1fd851f08da48dc3c3434586fe0ec48e7923507f62f3c2368bdb0a3e0d148f28b8d081e47a25edcbcf246a0d5c1a983ef17b347c48f58bd9062e2f6a8f8c31523e147ae2358637082647aa91ec3b1241f16341bf4bcf86ae48f436b83fb241d2e2e5e78b8aa41f147c237846d241d48f61d8837f08de11b48e7923f07d633fc91e523f87f648fa920c52705a20d4a1a2c34519ff33fc17182e1199148fe237846d170e11b4237835723ca14f49024bcf86da2f3a91ec3fb170d47a691e91e919d548f618b853319c948de1bf84c3246b48d4688830319d548d61828317199d02de05b801ca45703b41a38424964b2c94150507780de41da911c34d0c5a0fca448c0ed084921462e884248f0f0e7c428878706f62242875c34d069e189c8755103883a107c3139102a21f02f4887486188e611b44318861076211ac5b882b914c60ad432890a917b218da90ec3f71755486e428836f0f0d17562ea85d7096147ae8f58cde99ff33fc16e8ce48d9312f43644b7596ea0db45d4520f970e48161b68bc8a3ff015c17f51e58c5a0d141f951d1868e03da259cbaf06da2dda1bfc4b3062e0dfc8e8507786de256a1bfc37f096634ae18d831f180912ce25986859a5e0c7460744b389660dfe1bf8c0c896741dc675437f8d0a125c8f2837f096634e41708d0323ae302e1fb900c896712cc016831b22fa34aa2bcc3d1201912ce259900d07a20c7c60044b3898e12cc01682bb181645f41d8854b07321be4378868b0e7a0c6c61880250af1302e8be831b18b10dfe8f2837f181547de239847108da2e7c3aa851f18850dfe263837f18c20c7c5f1437f86fe4034607831b07b230128fac3470075302e605831f1a710dfe239846d0a72484c03f837e89e7056c27946ef8dde337c8f8c31b19d547ae18b8d2ea3d30c5469746c987721b2283bc319181d1b2615b9077073311bc238854b073115e610a85790d9119be337902ea3cb1bbc67591d1863e2fca377c319062e303a342cd41063e304a165c47308e20b2a08ec15b02390dfe1bf86ef0d0900be01784c7203d469e3248484a323438424b90f49dbf040c76f44ed805600d4276518f8afa16041cf4cad80b232b28b6c03d22d945e62d085c29ffb3ff40a5515da2ba08540ff8df4a2e7017491a516d89b6))) (q (q (ReplayFast.packedGroup 6 0x45742744af9901a24841b0837715f2070c59947ab8f9607243d54c07941207244f34bd797ae1b025f8c1c713f52f6e45b81c713cd2f66047801c97af35c41ae872e85b7454c57882db17ab135c1164bd391a2074c4e74b9f97a62e7c4874bd383aa075c45b4bcf919607344714bcba2a629fc5e5411989320462457c8af038e26625e6c2fb15c12f2e2a381ba977715f42c084b097472d1c1b9890e8a732e8c29c8e4297473e8c29b8fb6973f074c504495f9c6607540e9895e97333a640e8905c971725340e98a34970b454c2a34b7fa00e3a2a5baca3b039227ca309c6131baa184c6e58613062e36b25b8c1c303a623c21eac4a907a92dbe0ea81c303a623e25b5c06f00d20bf25aec14f1c92054c734414f82b2053a5a1c1531d5d2cf629080c694bb08dc45c4a53846e284249fcd63018a37aa493c51f1da51cbe03681be8def01bc28f83850dad1a4e1c186928d2b0e04349c3fb207245ea341c26524991986099853e8aab16b411744e98aaa3a121bec4e106f90f560b6875e84bf02441e78927095229720d8d17311a905961ea893e82130c9408483131dee0594029805700fa325c07b416582120c943418ea906263bdc1938efb0826294c18f8ef90d26484c72a8ee702623b0c27e85470da20cf412f413182a614d426784b502ca06c434a90230cc204c411b84e88d270c9418f81091df201f464b83271df60c4c77b86810d26059476184fd0a8e1b4419e80f684bf1cbc8f9817b0342097a341ca53096a0c4c19281091dee0abc18f8ef900fa0c9c77d810f033614d401a86f714d21a0c72a84ed010619d2341d21302b21a0a534c2ff14aa33d2341ca571dea1334341866109d21224534833d01060e2a534c5b1006a01f477385b31e020f6c20290310286434c20a8a548def00d452b8ef5099a043c157807d029a057c7738e550dee484c341866109d216cc780848907b6011c02283932362007429f8651067a12442304a5d8da203da209c4f908260bfa52bc33922d929566568b4905f5294e19281091df9256e029833d05f51bde0999133034d04260848327201a0f646fd42a598d20ce48108005000e478c16b4109864e0c4c18f900d0dee001c084902107b2256c7844109a01a0f64806832702120f747894109864e1bdc1898f0700b23b14152900d1872131c72c8f111a0e133434081090a96294a37bcd3b201a0f6419386f7201a294e1e88f0e8def40341d8839501162b741ee869d0ded256e7838c691e091bde18983271e0e39647898f0f05fe152c68384070ded24fe2ab8927881e0eb2492c137037d21f62d1822c90e3165c7154273814e09cc0664861893212a42c84711800e00ac87e416583620592377c9af18f11bae0ee8ee4866b11e48a240dd85da172c05584330dde1c4406e86eb06691e1e053824486fb19241bb928481bf037c1be837906ee25321bec92d06fa2de237dc6fb0e2d1d5621582ed0ddf121459b840c8493183c124463d8c7a406a366c497094616421bfc27106fd19e60bb80510cf11a66493893e8c2f185c6ec8db1062e373a32bc09318ed0c7618e831b1b5d185e30b8319064a3f9a30bcfbb063e3e9a309c61306320c947f146139f6e0c7c7d1460d8c5a24ec116430786c6144488d4217842e360c6c483031b0d085e10b8f27060e3c9210bc319042d041618b81048aab04548ae8f0103fa38a229dc319064a3a52227d18517a62b0220cd1a301ed090e14c86590a4218da0ecc2970a7642ea0c5d14f01a10626854853e82370e04893407f95c212240b3407d97e2042c03e815319c501f60c48c8519d2046c0b286952046042c6918cc70316333434c807f030218d43118ce30a7e14d403e81d883170c4c674418999d20a5414c91f3031101fe674829500fe42140c4cccd06262fc203fcce9190a046c0c4807f197e0a5c14c8a55052a295c613818b19260774529418b8c560a5431182970532319c61f8cd919de0a3414583bd0bf6117c52e407f85320a5452b862b0c460994136824314d2324c61f85fc80fb01f403f8c1719a5046e08581b119090416159875706320c546e9408981121554670408981121a7462d4089889e11dc23d855519c202248fe8d0c811315546708089097e471c69a4089980e01342aa8ce1240633f415280210832041408d8689185e022433280310316471c3068d348317062c15f460d811208548e54555980e0c94698453389320af2235c4bf0d9a249220cc1951a61022604580890831113e0ac82be8833327c8f38d2087f30dc48d343f18c7e433a1cdc08b077a152c1cd437f846607742cc85c922ea1a9c359919c868b2bbc03c916c81cb03f486f400b88e211bc239800b01ca0d141fd8b9c868b0fc4072800b06fe11cc238844f239e0d141fc8b6f23b633fa1a2c0e508a2113c90740b7817602da072c47108da11cc0058b9f07ee002c1a2846d08e641642518b9908e22e7c1f780e508de2e8c1bf84190b1217444304419801611b4239847107fa2e7a1a2c47308da002c1bf834501ca11c45cf83f707fa163a1a2c46d08e611c45cf85570aa60fca072c37f0986125c005847308da2dc482c8cfe81bf2ddc5d7837b1295002e1bf800b07ba0f6c377400b86fe002c2e0841901be0d1423583f10be6322c2c49237081e101430e80e507e510661a2800b06fe195c329848b0dde) (ReplayFast.packedGroup 6 0x13ec0f7863914ae2f5e4f1823b139d295e08d86930b26037c59982992406255c0f782590c6e19445ae81910326065452b828d1b41295e818824d1b4113ee06f916d0a82295c27d84ea8c73046c06f8b3303de0a6490182c1182e45b42c9895704b218dc12186390caa31a408a815903a6308c2a08e87179e0d5c46a8bd711bd13ee0168c231b4909662c9895716662d7427d825898d3037c60b916d006e308c2a0804909da295c0168c1d9cf23a0a60bc11b01be454c85b8541219619641c54bd983a6235212ccb3316ba1a4c8dc8299240609625aec76705470d1437a4259868a164c151817d04b203da377c27f0ddd2c9e5938e9b02ba3992593c15902ae3d2a4d7c6ef135e2c9a0f7c11b01be07bc1a2908f0b26255c3498b33237200dc15682e716ba046c0f7859312ae1a4c1a280df211e2ccc8dc82a321fe45b401b804909da00b40d6816714d20ce404b8a0b051d2f5e0818bd696bb046c06f81ef068a423c2c989570d262ccc8dc8037055a0b9c08d80df03de0d148b68b3321fe1a4c14c8037009213b40d68bd90dae434c20a8b5c97b30d14349916d0532480c1c090cb0ca203dc1fb8c8a917309b46df44e99e8e3a5c1018f7a83df046c06f869307fa2ccc01b9153081a42dc3b382d701da01240b4849709460024016802b1172196432883f7029e0b6c2c481ef17b20344132854106ae307427490171d66305c633c3251b25307641589fd140e08dc8a14c17a02e3acc7ad4bd98ca21d9c5bac169051e06b245cc54307f60e2a349d03922a6476a151c037055a001c1738da4848f172412340df82360a8c14c9203006e037c8a9840d23b60b5c63a80ed00da125c25181bb215e0024349816903da2e7c1fe83fb07ee0e44802858f18391a4e01b811b081a01b46b840df82360a8c06f869311712dae7428f31041238a25aec009000e033c05f48b9a072046c536834505820fec56483fd11712b266388ac8917335c487f88b91393291c0eb88c69173257c45c89c903ae22f408187069393286c11d928c917322dc5048a01105604043834693a072164c4ab811b22da2d241a2810f006e0ab4173c2990086434c02a8bd904550a8e14c9203006e0ab4086802b1b4a01b479a90d3016e0b9c206916d14da164c34989571f42438487f906907fa0a8a206d15318ea06fa173c037021a0ab401582991b4a01b479a90d3016e468c7d090e1092e131482c915316921a4c0d08b6b0c050a8e32d8636845f0cc485d40df8236053c8b68b492072164c4ab8345021e0a64901803705820ab41fe83fb07d60fdc11580f7011e015400e91a1005a257c32381d501be074c49a823f09ce383479683bb1e95037e06f8baf129a2ecc5bc810117ad046e08d8037054601240158b5c82370a8c08d8f370caa0b9a08dc2a3023627e40e388ca82370a8c391803705460124015811b045e103445c81ad04ca0a144e48b750e5127b60e389ec8e53227c39488b696eb040c32283730882121439086c7038e0a8411d89e691730a8c01b8049005600b445c8a5f834e47cc0b348b9854600dc024822f02363cdc59987110a7e128432891d70a8b0fdc234440d97e2231a117c2a31e6e2ccc32c85450702103208dc2a31e6e00dc024802b232a06b41328289139208bc06980b31172046c20648b99172231c462842d16e922e652f8bf0845f0a8c79b8aef084e2dd411788b917e3071c4fa48b9966619642448544845f2ccc01b80490012480c46388b7117619641bf88b9052e255c601822e96eb297c45b8b0b8476412a52fc1c713da279c515c37913ef08ec8a149c997e223324abc4d70b5a475a383c64909c23ce236ec0fd085e42b220cc38720010a8e1518f8b054610361fd91da8547297c15182e7966614fa172c26d23690a8e38382c1124220341b581030c9a0b9c60b8b0b090e1c6438282a3052e255c1fb859922122dd2151c2c10e0e24841b58c171616040c3268f3909c2121c38a86e713ee1694515806f0e321b7417287170cee1c340219203006e0ab420680f70f56029405b914f0172272452082a3174910363d580430832007433a8ba501ee272452080a5016a0a8e50d82a30b960c342064b0b9616293260bc64d020607540e18b1517af139c79c4af987ee475a173c80d12420dac08182e694bf297c383865b15de2f5c0219203006e2be404183890672305c16c84971872319a173c2e7090d319e31180f7207a059c2fb81a8982f297c57c80430c46020c1c48339006e0ab48698c17093e19d48a783f70576118c0b34c1795f2297c577870717ae0e2419c8037055a305a173c7190dba0b9c62489e91aed26de2158443087626da60bcc390c46020c8698043187a059c33a914f16d70fdc2314af994be20340818707124218e401b82c1010a01bc8ed82d715f2125c25083f7090e0ae438c86dd05ce2dac10b8c4902ba35da52fcc1714be308e03783850109305e3288623008600dc156854101060e148ed82d7218630e486984a10cea453c17c8b9788ca059a383cc1718462bbc38383fd23b60ce434e8b9709d5305e5ae8707982e308c1ab8aef058221f44ab892107fa2dd42cd91090e0e1b7c62484011289316e02b830096bb2bbc0a7c14f1c962d7260bcc23070a305a62ac441087628e2624c2b505c9309e1fe91d6984743dc60bc3fd23b52cce28f8a8089d3)) (q (ReplayFast.packedGroup 6 0x3a622a8c1680cf10bc1b4404f809e2274417823b0c8e0fdc442859705560ab41ff889710b2040c03391430c32343c10990331c09019e43483771135013e02782e907ee0ffc289863f00ce0d84441885702061f5c074436187ee165c2cc884d06c20b14216c7210d8e0d9e13c823b1a510d8615682af06ae0de41b087831b6e20c2033c04f05d20fdc1ff85130c7e019c2a7874f0e3a0b141ab856f085a0d9c7e883791aee2152216c42d217115be1ab82ad055e07166db8aa680cf013c17483f707fe144c31f888310ae14540e2851700ce1cc20e2c2e907fe03a643380e9038e1e32074c1af055a0abc6db8d271a6222640e280e90fa1145615682af06ae0de41b0878d1b6e219a289c89510fe21ec31d84710a2a144c3a2854f8476484228ac895055a343428b889310c6349c8bb87888a270abc1588727237e171c69042e9809e162c1fb83ff0a2614542b9863b04f2153c529880710160ba48c3454f8a9e21ec43f885310c648443a787510e121b1c76680db2381153e13c8aa722851456407889510ae294c7c888668a2712b400d823b101e08e411887d118d220ea027c58b095a006c415863b07ee0ffc40e8821102e144c3fd8a531032040c1b084870e321c148868813009e08fc63487b0809f294c40c82c3020618ec1b084870e2a1b9c38c87051d9a039c199883708e22c2c39385150da61c8436387490ed6060415690630c32153c136856f102a013c0b48eca8a270ffc41088370c760fdc40e8471102e2c2c1b582c50e2a1c9c28981c70eed2c2e15782b10b92171c40a910f103d144e15685130a2e20a46938818906f0ab415885970b3233d22c5c58b04f209f43ee458b895a12742c583ff05560ac441b8da11ba6070440587fb1616203a41bc35d095a12742c583ff1b5e374c0e681cf106d374e256849d095612941e487dd161616e26d7c2ab0562368621383e0906f20dc41588210eee1ec4825806d124a08dc4094837906e412c11d82310fa21e3441d806d124920de32088950f121f2443d823b00da1cbc4929211025e455c41b4d778e52212a434c35706c21ca443447d78a2e1f5a3e6c2ad14a6349c3e64c9f847e487a63cc3570e522f0243dc2ad0562165c2cc8c9e90630ab4158883118ee21722b4c2ad056231e22a7c54f0ad216da3fec2ad05621ff463b88068f2b0ab415885970b321e5241ac87b18ee20d22f1c5e30e2d34ee11891c09a6b202c0e488929a630ab41578389072634ae03783549a43222488788429a1b1444289886314a6202a680c2ed21dd1c4e176871299ff171c32085e499fb03c431b4cf5902631dc40e49af846a1ff2377c6ef135d32fe03681690e8632fc0dc4cef8f860b0c3df4ce98a2614444338a53101d1346268918899c7170c670c6250bf920460e3912f102133662a0847d14a60e2a669c4ad003631a609b90d7045205a40f6442d884e11142168c6890a30abc15888508e530ab41578728966f111407e863f08162cdc8664ccd855a0abc28f83810699331e2288c16998701b4256801b093a00340b48285034a06e473f812b197f04dc0f54ca783d62b8a651c7b9221e1f1241ec2af056220f4887884e993f20dc63b887e99270aac157807e990b294c8234c798ef231dc3c14c758c8a11fa634c76d0c721e123cec79d112a192444c479d8c86191444947958f2a31dc3ce4c17855e0ac467c4bc186e60d7c431427380b609ca5aec2ab055e0e2c570475d813615dc3ae4a5d88a618e2529c52b14a5295e1618f0d2219294e15682af00f20d524a7c2ab0562253c7d483bd1c45253e15682b112820b7c7e383bb1c5925067f483bb1c7d223e15682af0a3e0d52435c43b08622222394c51f06991af6312891e8d2b0e5c7d446398166455227dc4470862223a240c10304da3dba173c2ab055e059a16dc0790c0907be0f7881a84b320cc63b886a83df07bc43c8279095a12740f7859104b221cc20191151ed109660f7887922aa21b415582af085a25047c041ef895a12740f7858f0c0507be8aa886d095a006c0f7883303d62b8c42085cb03ba0ff4201886b0462099c439859b1a0234a20f7c64f095a006c85d914903d906466738765011e409208dc49709460622065c0a701fa19145e087190e2a1c5c3a486b30cee412406581f50402461a06fc11b0d260ff408d81ef01be2ccc5ae8693237200dc156819100da42dc17385928323046c0c881ef89ae255c82c859322a5064601b8049000e18e408d80df16662d740f782992406064412c8d3721c909664599203166600dc34989e504b244dc4ef425993aa2d748cd825901da0d1403c89d714ae0b6c4a742598e2a1acc14c902721a6164c0c989d3066208aa0c9c26d0b9212020c8c0df1666046c14c920303de064c8a982590c6e194403c86950c722d7401b8049000e305c015802d0322073c46388cd09f613f460e44fb82fa460c39441938c72480c08d80df166607bc01b82d722da12848638d37226e064c0e788bf117a231c466836124d5064e31c8c17006e046c16d81cf14b9064631c811b01be2ccc0f79203006e13ec8a9840d216e0b5c03080ed0942135c8638d37226e064416d897d129e064c60b8a53202a29720c8c19113aa27944eb8a5713bd06460c886bd039e231a60bc1cf11951af60e788bf0d7a22f252bc6bd243e0994068896289f7) (ReplayFast.packedGroup 6 0x59a055c04f095a12740558589222a0f7a172c3a305c90f7e15582af06c10e8e81f875a858b1104181830b0bc60b121b0d0931b8a3e741898db08657172408188b884e3109c31c84fa84b31134224887881570964055885101da331c02782ad0562021448f861d0c5a14fc698425981560ac468a8cc700ce013c12c879f0f361db41b987950f2609be11d8d3c84b302ac42880ed198e0ab4157825906ae0d3c5e090470f110966033864704d609640558851014a331c033804f095a12742c7826f10421fe43bb426f847628143f5878884b302ac42880a5198e019c02788730f0219143fc826f1035072e033804f05560e0c425886510b6138415a8aa881d3019c02782ab05620ad40748fa9072e21746668ad909c23ec206ec067009e0ab415880dc833f369c28a8dc68157324c0558651009e0ab41589161123d03762cb859904b102ae0cf8067009e0ab415782b1015609c406e88751126222c38188810726488a06ec0ab04e2294c06e832b1016072c3c4432b8b9611bc529879d00ce0ab4157842b06e211fc38e832b0e56143c1c9834c8657165c2cc87fd039615a206ec80903961e12055c79d0156037444581d70f09067e3ce819f04e202ac06e888b03aa011c3e24329855a0ac42cb859910690ba60cf915e81bb0ba4215835b01b90ba6033804f10f61c3c43940ab8c221444449888b02060d6c055875484e31e74033804f10b6218c432885f08da1c0c1b884290b9620c423f85990e321c7439587490a62464a0cfc04f055a0ac4174862d123d019e02782ad055e0ac443b8067112a11b421d83a3033e22643ce8ce906e2299438a87170e7e0cac42382710c7a0ca2195c19f00ce013c15782b1221e0cac230842e86570ac4157910f111a019c44a819f11320dc402788770876299438a86e70746186489c832b10ce120c407816903a21fd2195c47b00de460a138c067112a067c44c8371009e21dc21d8a650e2a33a43ce83a308da0ab415782b104e20ca644e8af7111a172c2dc872684e309c4415419f80ce0ab41d182b1033e22341578c830c4a013c48f419f80ce225415686191a4e219c1ad83a3009e21dc21d82ab055e101c176836108c242e438a87170dce1c3437284830866203c4239097050e1fd442b82b506520cac0cf8f5c86c30ab430c8d2706c2219a1d1c067112a1e8c07e804f10ee10ec15782b121721c5c33b83a308c6443c42383df10550e8e0338895009e21dc21d86f70f4642e438b867701fa305c44683a310551bde03388950f4603f430c804f10ee10ec15682b1113a11a4916842f0e2a349c38688670e26223435ec6bd08391a562c7909c8c331e340eb889900ce1a5437b85df0c311bde0338895009e21dc21d82ab055e10742308fd8883b0abc15884251916107234ac04f055a0ac435e46198f1a019c44a804f055a0ac448f862d19b220422dcc595123d15be02d84892301019e15582af00ce2b8228ac3b91b9d10be02784ad093a162444c804f10ee0aac158889d088e14141bdcfeb1f660ee47fa4067809e21dc256849d10ae0dec2c4889d00ce223452e87a30896122415582ad129e29da1bdccc700ce22321b0c857009e21dc074c2ab055e10c417682b51f2d019e42b804f10ee0aac1588431056a0fec24486951105013e255849d095a019c25283610b72013c1ff889510ae145432690e70e321c1408183f711060dec07487d103aa070c44c909b101d03a6074880f018e1f5c174886681d3294c66980e886f7019c1ff88950f1a075c0e3889919b2203a1b0c06707fe225442b85150c9a439c38c870507ee220c0c081cd03820d743e8880f06c2073c3c6436185d201b449280e990ce443441d406787ee019c074878306c2294c0e3880686c30fdc03383ff109a03a415582ad103a08ec1c5890481d3019c1fb804f008e1f0c0ea81c31102426c4034067809e03a415682af07fe019c1b088890f120dec217856f0e52218c1768fbd0586214a2b7c36100ce0b9c1ff91b114a64562217c42f07fe019c1c9442f87fe0d8444980670f120dec00a800d055a0abc42984e11f820124161886314a6031c1a6437b87fe31e4449837b10a50d861b0836b06c2019c02783ff05ce0f6c217865116ba144e28f853e885f0aac15682af07261f7c482922f0b663f3c1868fa286c3019c02781c50efa448438a86e701d2213c400877d14a63364425885500ca34020e2c3730ef9019e1ff82ad055e019c1ab81c480cf0ffc033885300ce0ffc1b088210476165c3cf90a509ce011c3e4436180ce013c074842f0ace0ffc410888910a6165c323823b0b6e1d3c38486e106c2224c68687631a6a294c4314361855e1bdc4318ecd0586039c176833280cf013c32280670206439c38c87150e0a1d2437383610a261e4c2b7842f0ff6159c529806d2356186440c84e7046e1d8c3d888130a1e2492289c64521ce1c643a481030b2e013c11d851310e2343c2b384e7085e1e843c787318ca2162e59e853e885f0aac158845f07c10d8632290e70e421b1c07483612262207a1b0c64521ce10bc1b4856f0ff6294c40c82ed06c115be0818645055a1f5c40c8d27039220a2065c26f085e032a033c0e9102e213c2b780670f3115be40b82ab0562117c1f085670a27040c11d861886c31c5437387190e0a3b3416180e706650ba615682af1a55))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c0c6880300ca0b0c19b850f009d0636066800c803700647ba829f053a003405581c707fa100c3c187890fae03343bf4019853e0a74055800d008e1f3400c83fd0806006c3e187bf0f921f5c3d6401b808e006485e800d10fa070c4d74019801a100c02387cd154e011c006818d080212b400d849d0032438c755862d0c3e04cc25785c3217607b466185908033011c3e6800d07fa0634200806d05320a7c14e829b0156058c0e080190f861efc3e487c10f72121c1e987190e2a1f1438286b308ee44343da90bb03b603dc052824480330064255817d008e0a6c15582af02ba07140d08f651ee20c2c7c241c5801a12b400d814f095e07b485d41c1855e0ac488781690fd242fc3d487e50fce0e5c593418d80da0a640068019095606040ef8655216e437409784af02fa168c11780270b8503a641c8893105a220206ecb3b221902ae06e804701550376006877d0806075c400885514a6019a066c51f0ac102ae3de8239102d019e290804f8716310a00ac3790389003600682ab055e2b52006c00d01ba013c256849d05560abc158858f002a3e547ce83bd1c39005606e800d093a12b4027858f055e0ac400a8dbd064a3f4a00ac2ab055e0ee41b0400d99260374027800d084e21ac60b8258801b037405582af05620704203910f1086072c00682b51079003615882af221e02ac68a879701fa214405285d100ce191423f87170dca19dc006849d095a013c07480dd014a02ac3cb818103de1a52006c2b1055e443c3cb8015055600343f1918b00be35d4196818d0199072e15881c1009e0ab435e41c18382013c0e5846105cd072e074888f01da0ab4529804f095a006c00c84ab056207440e585d304de05ec131821f03d509be2e982852139072e07482ad1a4e294c055877b038e1ffa0e0c0e90156013c256849d0382072c41f826f08c611842c7827085d3166411b85b684e319442e9927a84df0374033804f095a127415582b10b1e20642ba8fec8397019c06e82ed065209bc40f41c191120bb443140e981ba02ac033804f055a0abc15881c1108a443c445846f086203a43ce889304e22b6463b88390b320ba41ab847f0e2a072c20487270a1e34c20e5c0dd038203a415882af01562114887804f04e22b64445843106060ab463b81cb095a006c1558f97194e1182174c2ab055a0abc158922310ca0d6c17683031f2509c60e080e911261e7406e82b1055e02ac422910f111610c403382e904e20d5c23f87190dfa0f1c181c2b510a909c615882af055609c47ca8f9f060a3eb2138c06701ba0704174804f095a12742c7827085d315d44144271855e0ac47ea83031fbd03a60e582b1055e02ac0e08845221e0374033804f095a127415583fb15b203a453d8589113615c47f78fdf062e3eba074c2b1055e02ac0e08845221e0fec06e888b0862215424480e88397070415882af01562114887888b009e0ab413888930396219417683fb15b222047df82c310a9072e0e0827111260ac415780ab108a443c06e804f05d20cbc06e81c105620abc0558845221e222c21882ad039636da174c7a105560abc158878b00b60ba41bd8ad91b5236f418184891b8d0dee15682af0562122491142e98556460442a427183820ac415780ab108a443c44587a101ba10c403383691051096612c844704e21e92162cf3d1b19087e63b840483a3013c256849d0b1d07060e082b10b2a013c1568c93123d0706033864301ba02ac15782b1192607041e4837103a210ec23f8407221e345442887190e2e1e5c05287490cee087c14d91ad0ef6075402387b8843f02ac03386430b76138441e41ef8156019c1328e9103dd074605581c103a2324c1e4837100ce037413781ef00ce190c64981c1015607441e4837101ba21ac23f87190e9207240ea81d70d560e8c02782e90fc60d743b987d50f520b143978463025e04dc57187e103b6087a174cc93038202ac1e480670c860dc406e886b08fe1c643a481d704de07241d180dd10d6019c02782e9058b0b147c08567053616da174c46306f60ba21e4c4ad093a12ac252884307be07441e443df8ba612b400d828503ae075469a8789197e1f221d1c04f095a12742c785370a6a141c0e08c9300ce190c06e80ab095a127425584a5074615d42da874f0e3a11fc42183c90ba60a142fe912b1a690e8e055804f03de180c23181d703920ba43ee837b8e3e1fea174c0ab0ef60ba43ff41ef902a0a143ee41c19926019c32180dd009e12b424e82af056216240e0910f09f611840f7889706e211fc38c8749058a14d488a85b4858b0aac158837a83df15c476d41c1895a1274027858900ce190c06e80ab05560abc4218849088215c42828fdd1f763fd416284610b8a1072072cfb11b5a0c447cc40dd8156013c42083a310f2037443a81c1050a03920e0c5d3095a006c0eb81d103aa07243c087e50f8232fc40240e583a21f9206ec04f015621041d188790ba612b424e80dd050a1a5206ec0670c8e013c15882af01562104887886d0fca03743cd80a9086e09ec02f81cf01ca07043c088732142201206ec04f0fca0e8c43c80ab108203740338019095602c4143913915c607bc0bd81db084e1174290887321721c6435581cd039e1f043c0872f025e04dc419821f846e087a1d1c04f0156210415882af221e177c1558c9308c2) (ReplayFast.packedGroup 6 0x197612687648c6f00e4025463381da415c808852306a518be1148af107550a8e53682a315dd0cc6198862f1c7a0efc710462f87660ed47144331914e39020ecc0832176012c28b81d90662144402a80be8c530154025462185fa0bec27c84208b83405c4fe8591846e20aa013c02718e5161601385c0843f009c10f455d804e2df2198c0270661156e013867884bf009c12f41d9804e0762268c027116112de0138c02895f009c2ad4493804e42aa23cc0271f3511d60138ffc8633009c85742bf804e34da15ec0270ab9072e01391828123009c048411d804e40b2083c0270e9503de013909081e3009c3ac4089804e12ba026c0270c6d012e01380f6806303ec1358b252165009e0138031062e0c646084031804e00c415f9207187500c601382bf096e2f7c90380f0804f00c401382bd0112188423a84790c5e0f642e18404806300c49038cd6806333b418f8bf4804f471c5fa82bd01120f6c8e38031185e007c0134031809a012c3754027857a022490c91c719ba022c9018ccb004e00c465782bf02aa041c09782a90cba19943408691023a1344626821d098a325c2ac81cb0b1d03c607882bd011224f468b921923ce34742498c9c8a1b02a436e4493897a143207ac4a30b1d03c607a80f1188a2fbc65d80f5057a0224192816f195d03c607a80f1197a0854610447787b61642078c0f50926323c2ac862f004e04bc11681e908ee18a407882611a5a32cc65d831317dd124e24981f917bd124e07a8cab17be03d41008cbd08ef0af404485f9240103d637b863301ea2f7c106820508ee009c2498cc50b0a068437a84068b0b18bc85a8f771f4111de37b82bf17be083423b8205198a161431786210b8604bc116863301ea06fc80b80470a7e1cea2c2c1a1182a32340988d4288ef1bdc5ef81f5040a131409782bd011211d423b83db0b0a072c9048c9083970af404483db098a18bc116810d0c6618a40788559214e07ac0f485f90012098480f8171001a480c0e54585857a02242c2858f0ab2324237bc6f7057a022437e85f907b62f7c10481f517ca31042ac85910986485c63146fd8dfa31941068c188dfb08241058c368a1b080428646f78dee1bf4610820318491bf6104820f19551bde6228c19040a311a2a6c4bf03fe1532375ccd11a5a3222365c4e109ca25d22a8c23f0d9511ee08185970b750be60078048857b11ec23b82bd05f2154215ec2bd0aa3154460883111a251546193830f17f90af624c847708f60bec15e855119da0c9c5fa455186420c8c60843e985760ae4002903483c3166c8a586bd07d215440f08d228dcb114424746bd8b3648ca127c23b0ae6141412746a388823b7a34ac1c703a627d233ac3792285190e28f83810a8518e6089810f0451186610a8df0855b044c08782ac86fb08c43d9423384660df2139c0f9089a09ca009c10d021e058400943f988820fe2303c59d01a517fe02c84fd02f501de03b801c8bd70dc450245e9820236fa06ac45701a9178e577835122d9172e316861f0b85171614480d88b83134c7c645bb84762bea006c00d1775046e006811a8b7300348ad43d5801a0f520c4c00d031102de00680b6831700340c5459f801a3c8a2cec00d229d15a6006859c8a6f00348c7445b801a116a1cfc00d073d145e00686748a2b00348d04511801a468a035c00d00d513ee006907e89e7003485444b1801a1d7a257c00d20bd12b6006904089570034829401d801a0072252c00d0961088636186bf0d561acc110449d8a8e295456b90d0836b06d40d3897888d3009483a44678aee10f42f2443381de33f2172c64105c910be18187aa88530a1489a410586ae041220ec5d10d45102625c84f2823b12e408e440782be4642121c4750485002e0058cd487cb002c68c43df80162ffa1e4c00b1a350f1e00681af053a43021dccd6f15c1093e320824e8747298c455437b8c82493a1adcd0518a10cbe2248a0e865b3bfc0848d7a865301bc36b4305870229ea181c1c3053909c6329913a834709c40d142b784ce08c437541a3856e068c14e8047038e1dc215bc29d03860ada173c0b308ae034a06ac0b301a90ade0d187a685630ffc23342af8c7e121a156c2290f650aae6f681f51cb50a9e05387f8853f395c73181f51bc90a76088829d2372043461e8978853b30f43e98271821a04440c1426f8ba217fa124c44519350886124822084b300345a891a0848b17ac30385e8845f0fac81c421f8b7e170431b41efa072077e4ab822c83a30f041dd8f488397167c26e41c581da034a0e0c02d0091063607e844306e6016c56740e996de3cda06ec425083e174423440ab9716075c0ea88c080cf12f415b404f8a2e0a9a00dc64d0fad003600682ab055e13aa00cc26d0c7900562018392801b0064055801b002a294c14f829d001a0a6c15782b103a61efc1fe840308020d940328cef0f861f243e08f0d14ae121c3da87150b461b9c19b86150c220fa41f280e1072e43cc6514019801a0064055801b002a294c14f829d0ede1dfc1fe840302ba1e0c3c482c3190a3ce200dcc93002a294c00c829f053a02ac006801b200a013c0eb886507fa41bc074404f94a602ac802800d0efe1e243c583fd20de354c3c180dd0ef1006e00a8a530032019c0064015803200340558f7500361dd41fe8403100e456400a919b0e2a)) (q (ReplayFast.packedGroup 6 0x5e23eac27f12f51f4e54e827f13011f4613c827713210eb604883ac8f9b02d428a47c18dd60cfc11447b98dd6015c28a47ad847e08d454547ab852a11120a2c12f028a1e9608580f68f47450c54b47918b0a18822eec655207502ee01a90f52386128c07b86eb017602dc00e80b50bb9111637b804a882f128c05d8417003a02d4835427d84ea09f44d342bd8856110c4b7426988821112130c26904f6267212ec261016a0af412e40bb817602e42ee4785816e47fa3bec443087625b22d4ca3f086e25c22c4c4930b111116226897087e311141f844dd8b5213723bbc52112750a46021829100951d4614a804a82fb405c0be46dd834600342fe468387fa357a148c03f0a221bdc14845c18c3a1fc4311822d21ea1bac28b84a118b5156e7e18fa505be3f8a299c4c320410d76007814282fb17040bcc23f105505de0bc853302ed05ee02a817d02f602d4290859e85df1df43a8820b1c6d094e03c8f3503370e4c8bd419787ee16bc24987a2830f01540be4185856a01f203ac6250eed000e03a800303021c8c03a8003244a061c0c081850006060c3ca85410106012c129855a830f065c03ac785000606140c08795030e060c0cd853f0c3a05842ad824d04a608ac03a804a8337146c3c841878f0a15040238003030200ac096878d06ba14fc32c88dd05de066c0c38181005604b434e838b067213ac2d9836085df1e140158181030a000c3ca855b04a6012c3419276830f011c3c2802b030204b43c6800311ba0bbc0cd869d0dba16cc0c34785800648a21d7c091075d1dde27f85aa8ec3176c91341878ec21ddc16f8dd7030e3b8a3bbced9030e36c23b0cdb9030e3b7236ec7ad0f560b7c6c281871d950d6e1ad92211d023a22342cb6516a61f0459546838932407a0cdc19b0fde37520cdc18703363b82310c02705b114a6249858f092e16ba19ac49920410a76310816682e7166434240f18be21ee203acad324ee128423a4003800601d43b390dd09da060a001c17300ea06bc14e8185030235c48718eab0c3e189c00180f109f614a419a46058b56013219ac28d03ca1b72100c00f066907367368e51040237720cac02705a901d60b981af053a06140c086052196194403a81b3006a073414986eb0a221674015819480eb14840b981af053a06040df90b700ea1a0c0cac0df0eee07043b0819b032a1e120e6c17301be18148658651030206cc84a90b5092e1e940e68c390a161d843bb47a58c0a432c32881af053a0a640c281810f4a0a443e4c511009507360e687c88f7f450c510460582e606140c08d7100da021406f87a5210a18141c487d10f9a1bac02a817d09321efa3e8c18102e635c40368299030a441402547cda12a125c3dfcc3900fd1e8673587a11c1d14a629487be8f93073c46647c581fa03e446347858f8a356a0b9c17321961e1432c854121ba2d241c5479987820cc23c5c331078a3fb23c2c17321361e2a19ac0050f09063619a85a90949038e071818c8f1705cc3cc818503020a4c146878b02c11f166ae82df1ac51f0e08085e90c1e34fa3e0c37f171d1e8e25783e082e706043d181730056057c0dd8003203d1efe0d7829d06ba14943cfc00d0b9515a6250879e82e71e8c0c28181005e011c3e08173050e42143df4173808e06043d1802f030a0a340b9856902be1e8a3e0c04703021e8c0178185051605cc2b481b3030a06043d2828a8ad3454c2b447bf82ce35e457047bd812242223dcc5f700991ed673b8e308f6735246a7830b1a951ec63d883c107863cc23d8cf2b078a3d523d6cd83030e3b223d5cecf030e363a3d4c58505ad16ae2d585a709491e9614c825300951e8e0c18161027206cc0d7829d053206140c080450096094c2ce828a89f313e402647a183fa3bba3cfc4a90b5d1e6e72f8e6905be39823c5c1b303951de61b8890c8d0700ac09480030b7206fc0089080830b0614341819783023e820c2c1810ef206142ff8683005e065c3c547798d061de43ccc541219619640af804722a60e2a3bcc19703021a0c01787990056057c80f9153092e000c82c872f0f363af416f877903363e120cbc29b032d1e762b0873a8f373dac0cd8d968f333d9c0cd8d948f2f0b8c78b47958c4618d429f47798ef2367a2b4c38d17962b8202fc5690b85017602f805d11511e4e9178d888f1f151c570478d8b9615820ccc6510a7e000c1ae84f30afa172a0cbc78d0332065c6c8478d9b02066c78f40dd81ba118a3c5cf73033636623c4c64f0bf91dde0e687768f0b00442cf47838c4a186c2e1478184fa09ec4da477f84fa09ec4de477d8ea237923bdcf21042a38023bcd05b1b291dde0e788bc8eeb124c2524773984645b2341cd590d0639323b8c20d1ce91dbe6b185b31acd1db62ce804a8ed702c4069475f895617ea3add1fb0b2229aa04fc09f235d1d66469823711c5108605b84208eab03cc04247518412083474b474b838623da395c1a704a606b225fc4bf004a477a027c9df13a227544eb89db009e2732394c1c7125d1c9e0e389f28e2723b40e188bc857b0af40f5470f8e1e08240f98df88e1f381c0fe8eea8e07355c73380c51bb91bf60428d09012a01aa37bc0b9016a0072375c29700951b7667b825c8d230a6486980450b3919e68068fb08baf01b402542f585ea175c44883548ccb05cc05c91290de9) (ReplayFast.packedGroup 6 0x28945068a2712d605cc50f47fd950608dc55847d38ffa1f4a314c0510c511f4e4158237163117fe3b085ff221d1e0616982d50942317a0d8c7810fa5017602e81b0862f0c5c6e383bb1a99215e099854290ab02ec429d2390a7d14762f7821e8a3702ec009851b0a3a1e7a2eac5d508c120be8a188c6823720bc08d485180a60bfa427cf551c1608547334847908e213c19183251ea5213e6c883211b1921362e9828a909736746ca8f67064e3d8a424c1fb042637c2423cf2f1e560c9c6c1437d86fa211a257c4af074d05c60b884a4908f27b445e4845838e27e22dcc5210b71210e0bc8a0104762892420c4e515810ade4e889cf056e274a41fc0bb071520f6883852284af01342c285ae817f095c05f421184223c6a41dc4c323a91dee3bd8e5c90731fac0f6477986ea1de241bc39f06990ebe23283af07c120d67818ef905be3c2a419ca2704da285a417c27904ee26d23abc82f05b10c7e8de8b6916610c761db8f60820b1d5c082831d1f660c7c6d5432f865e26e2418c0b705f514f6493853c8eff1dfc559827f130914ee6b2853a905f41ac2c240cf819e012a212c0b708491cbe05d86c102661cba409c1130b390e1614b87eb045101d6316807486631fac00e431b870a0cc41e1831a9023454c1c443099022301a162cf3d058a204c1848d86905b275454d84e315311ed67068e6903fa3bb23d9c7b30f6a0c4c1928e1c90532dd40d34821837a3aaa40cce4f0ab21d46047875103d113d627a82fe8a7739ec29d8d609023075440c468f8c9e170a27cce4510221a3a27ac4f509f1207e24c90e0903b04cc87186c0903705740ab8e9285bb0b74717481983862b42044c58101111ffe3ff8e62902f09346734805900a17fa40acbed064a32e2409cf3d1b0520467228c5707823fca302c1c91d45017e327805e823f0a5c3024117a2f61e3a010c11f0042045a3e8c7d103aa2e92407ca7f1017104c02648099692421416d4807809606cc43e4805a2f6151a401c9e91289008601080251a9120061c48355195a17548f945658c5a189c2b2839e885f182421746cb8d96272c273897286a70e7c1a947f19e323c7416f8f168fa32e940e189988d1f3ee41e18fb0837b471401a91c300da06f22d5c5ab0459112e8d4822c8797112c1e544678c7e119a0c5c1a303150986130868e8ed309d43e8426184ea0982174c64705d116e68dc85b887ab12641ea44b18c1212c2291c0fd0ed10bd629182f48ccb01c433245d78532175a372c6530dc9182630480128f4b04bc3d2475d85021d72383c3770e0d04ce00181328f2f1e5c4ec4799841e0844708479783a6236218ac3150fe11c4e5b887128e570bbc8d947139182071c4f844199e4e381c1e28f4686fb074c38942f9800e0be2148c559083102ee880837d01760a421c3c72b070d1a860d3824d02fd02ee1be82970226150402380bb0d42078c3f080b90a291a8614b80430fc2023c350812a817702ec126854106fa0a5c05d81a70226020c3f0851700aa1444546431b876e1e647d743158f2e0c5418d8f2e849b069c12681ac8fff05647a144b38c7612ca3fec231165d1e5e7a28f2706423d022ccc5990b751c463cb8f1c86fb011c388837d02f911164d68a3686fb1c442228651219614fc28d851d132e1e7c086814f06f91fee142817e8feb32e403e832517d91c462228651017614fc28d8c3d0a8232a43ca90cb01061fd41428711009600fc3c28f3f034e41ec27547f5a13a47240d647f19ea63cac18b8f408fd7023c02547c9a38e059a1bec37d0f5d11163e482950fd604340158541010600fc22247eb81761f2414a85410e561f823e4c7eb017615046118795187a020c3f890e1092e126484a90b70f9206a4314817e8f931f2414747f186ae05f40d681a704ca151c3f2814f212a125c61c84ea8fcb05f48a187e48fdf2d0c7a147eb8caa14fc8d485c321961e548e480bb034e36d403486288ea71fac3a9827716411fae3a989aa8fd3285451e926f14591f9e16e8eba8fcb28445258a0714920dfc50c47e383ce0e940f446858d0a2e423c5c58709e50e1e02a817e870b3fb43c590b10661046e4cf827f166103de54d823b14dd02ee023811b0176000c1c280bb0006046c32680f6870b277c2018bd681ef0e1c5eb8297000602ec08187a70caa21f44ea80f7070a275c1fe89db0fae27340ec90dc81ef40ec07b43878176000c08d89d10462273a08dc0470176000c3d3854103320e1a083d0830ca21e548d4811b0f1a041c00647e18106012a0c6c18d00991f5632a811a81ef04bc08590f51fc203da3d6c65102511dde54983f715290e1e1c380bb0006273c4f289df04f20d5c35147738faa29f2330cfcb03cd18de31b85d7028d170632886008833155c04a417b8caa04a60018660817702ec328814d02521ddc29f4129829a3e840a740bb829a04a48e2810f008600fc0bd80bb21ba01b42eb80550a2e1eac28880bf011e0a468d4822a817705ec01f8043025205348e287731a4e1ddc20c810f21ea125c2508541010630e41488517017617040c58b9682f704a40a691c5008600fc0a48143094243740bd85d682531f84021803f029a000c2a0814f0106043483681290f2a46a424c822d0f5a13ac3c2804a8fc315840a685cb1222053a17dc05705f5104620884608fbb09fc8a141798472))) (q (q (ReplayFast.packedGroup 6 0x164c25184d902ae0fca0ecc047238a043c01d90310bda1fac3dc85e2817302e404241bd9292138a0abc03b0a2e0eb205cc083008e010c01f80b90e5e043c8e287ab037a076405d881c8173011c05c80030e5e043c8e280bb008e055c01d900d1f16010c01f87e110620ee205cc0470172471439740b9808e00ec202872f0fc2020c023803b021e02e428b81bd01be17b632b90308baf1ff44924591a222426453e44338be617b4219431d87820c7201ec10f007a00722adc52900990c0e79581d11c1506362fd884d0c050446578887d080903d624b80f4811f06341f940558ab2023a01dc05505ce00ec088808521ee156a088c04708020ffc02a8111007e010c0c58265232a220c1ab80830b221444409810f0606217a2c8c6eb009605f43f2810b02a632da2adc0691799060e34988908223011c2ad8111021a060c3d3455b80aa011c05d85110bae1b0213dc76904f5145649389428a2708c411d8b62875f164458e406f8d8206a40d6881f02fd01561d78055008e01bc041806d007602ec360878f035109ee13d8772875f144c023804300aa068c01f87ab07fe0fdc01d81ad2392438424d8515052e145c41c822b0c3a18942fe83ae8a2b0fdc02380550a2606b4870849723ae126c04281a90176010c0d1803f0f560ffc84a81e910221aec400451381761004023804300aa068c01f87ab0006055c0bc82611e3901561ff8054893f08a411584d921e90a7e089901900d507be387829e80ab015424f829717d21f841fb81ef0bae02ec023803b07462b7c082861312420f6c0ae89930fbe0834603449f808e01542eb803f028602ec20083f70076127c079808300de06541d1892115be184c2ad8b570a6a246a24fc04700aa100401d804b00fa08ce0be881480ab0ffc02a415782ae45aa02ac0ed00aa04340238043007e00ec05d90e11f42126424d81a11a120e243c28b49080e1f04200886282af20b4530884080ab011c07780ed00760ec405d842f0172145c1458181034e01546568515010e30743d984eb02ae144a0bbc41505f5051e43a83131f31032e0658dad1baa0c846e840cb81963edc1918ff081970c9c1928fb0807700ec0238043007e0f641ff84010ed6181c18187c70f761f2c15687cf0f5e08cc3db403b9872127c24c84970d3a02ec023804307ba032c0428d090eaa01a4036806f007618dc0a783f707fe10041e883a30dfa246435087cc81971a7406581a7010630e424f8497008600fc05d83f707fe1eac4a291d7071232b444883c68197020c61c849f092e1a7405d8047008600fc1fb83ff08021eac4a291d7071220240a38177029e24f40c189db13ba274c4b189df0196278a4a2d1e10a2d02fe14b86eb0fd602fa3d3c3030f4d250e4d38443169502fe02a80be8f9b45ac76a87cc927b000c4e747cd9f9a3f2471787391d1106f602391c3212a06f42eb84a1030d02e605c87cc923f025403b4911923e24423edc0030fb514f632a853c84fb04dc8a9427b84f609f22a4c1330e760a6402640c3a2161524061493b80063022492d1431559206e1db8f288fff206c3ff40e381c61fe2134c269124a25da479c1c311e5249e220844d134124962218a4a923f074c5ed4911916e070c4734417894e105a1d1ca6307451f5613a8a8e89ef129c3ea43d58c120f520dbc4f7036d209600980bb10491f2e00980bb0f95065e30e819683c3028c0f045298c3a14a220bc4a1082d1b7632786dc91db2b1456148dd83ae22823ccc13303761cea3bdc8df03ae2afa047c1eb03d2023c843426f8ca61144137477180063afa0dbc1b724ed13a609b8af0828345c40a0908a8427084c46e84e90ee2377a274c207040a37ba109c77b0f3239b41098ddc831b18740c64211842213a4103820b1cdd084627482111cc5238e1c790050e552376104820304163862432c86519f5236607986350dad234e36b834f0a4e0b6245cc035038100e62c982db007122c645284431219225e6388896878f1aec1aa42dd85c60b721acc36d06b20dbc4a1416b82d60f1a42ec05510b9138e5bc84e316f5134e26991d69157037c5409153018d06565f48194914f12c48ee489d8aee226e5a0896089632d24258916d092e30aa44ccb8523e50f1e1e381b8912f400c1ba83711265225602d89649127122418d480b8916202a446c88d03a6075449a4891969232b416d488f96f2075c496456383ae2d1a198c12f021604440d9813902d60cc21d1c3a306e2158a446c8bd03ae288a445cb2d03ae240a444cb1f04d6267a197c9b7065d21de7be8f62865f21dc197488584ce25a2258cb4922da12c46e181b89107117c2e2488181da034201ccaef0286265c01c835480ef01cc03b487f84ce26a22d4c2bd0b5119865b08b630b362f121a5c55d0fc60d2c330487b8892111c4bb432f936e0cba43cc6ab14b121de2188449138d107e059841e831b1894316863103191d463a881ea8ef31de45d14875861a0c947ed417982f22f5a439c9ff04d6259a438c65508062152436c1c712c921ae3c781a690d30ad43894867995242722a8c867047608c45ad45138412027a222c55108890e2e289838a8a1b193428645b58c8a16d2433c82b046e2c6a432c865041a07dc6f948659c3207d4779486382fa13aa42fc2290fc915ee285857a90bb009c02580510039216e0be8ade90b3) (ReplayFast.packedGroup 6 0x2ec12183ff07f61a5c68a81950f91090e00980090022181a10dca7b0ca61174121838301b2034c2e280af0436471c2fd8255053d086e22e8a7b0b8a090c1c1816704360a7e5a4873a84df03d4262877484b3180c30080f5098a12aa121ca7b0467006c1c6421b8ca632b48289009050e42120dec7830bf5065617d80d2830b410c8d29168802b006c00a418382661e72044c12f0216043c0444157907e0e220a1c157131606f41198983032a26140ab898b1302050c0c181851891060e0ab898b130208cc4c18183030b0b0c10d41838dc619b436d873f0db21b9c00d88a10466260c0328183131a26040a18333066e0bb430586150c22262407f81d30102258c189831104860a6c0c285e71321090e00d88a101fe1b7c3a686e30d8e06544c2815713160a842db8a7104ca159c13789908467055c4c58183131a19641c088568447088c0979152832b006c45083ff1302262c1bc819484370fec4c341bd8806263a0abc47d02ae065600d88a1020206544c882af0e421b1c0c1898d132205ec4c7836712f506160838185131d06560c187ad1319061611d897a8307006c46e414386ca0d8c0a1415793160dc41b98143931a02ec4504135817604d40c188ca826b02ec0a188c1026a0fdc46141438176050c05d88b70176055c463854106ae46a441790d919623e1c132826704ee1c5446688b31176227c3738651057e1c7c828851f116a231424188be830702ec0ab85410caa0e2a0abc0bb026a0fec46141358a820d5c8d48ca90176004c0ab88cb030619641c082430a7e22f445f88b5026a0b0c22d85a511821ba438286d3072a0e5c4628489218a29fc67c41838176055c465854106ae231c0c188cd0ca214fc865851f116a436445f87150dce450417582ed118a2bdc44f844306d222da0c1c0bb02ae232c463847b116d055e05d86550a7e432c45a8157119a100c463863f117a02ec28f88bf02061f5a0abc6550a3614fa09ac0bb119a15040ab80bb1196147c45f850f0269055e46585970e9e153c45b4143847622da09ac3570e121b843b188bc822302ec91d400f801e001c024c01b009103ce244883f193103be434837c81cb0024008804880f700cc03d40c987d61372042caf3038e24e203ec72915d501b6076891e80d322441ae82fe807b217401e404781f2016c064404380862a641b88a9680870dac1b68abe807f0fa41fa91ee8077133c09a401b807e03bc00d80d1007e011c085812f0e5e006c144803f01de034c023803b00d2472483986cd10c2100c1fe91d7003600fc07780d30c6a03cc14c803b01761d540218c8080d300ec806803f008e01f431182970c62170c119404387123fdc230403f8076403401f80e5010a011c03680bb0d8100fe00d80e5010a01b4034803f0086062c023803b051204448e4886119010446021804701ca021400d803f03160a24036803b0176044406f8803061224143ef820d0aee082c4c9835b080e38d40a18a4e82230394042806d008e02ec49040e58036020c02380bb009610bc28840bf95c6175205cc61f0c4e17f2037c58505b101ae444827710fd006e05f8755017e4194035803b201a100c1fe80bf008e02ec6848be90746060c1d1892100360ad470f81bd0fa101ae05f9065008e02fc05c803b01ca403403583fb1a1202147c58c3d032a01a412c818302ae044403740e58176011c05f80b9007601ac1fd900d1a1202147c58c3d032a018412c8185043601bc072829e80df02140348043017601ba14fc80310b2246c15a8fa30a6213843f4421ba01a2b7a0c2c08500d23e2c01d900d02231b945e6406b808e02fc01d8405030a01ac088885a830b00ec80641838ffe101c5ab87ee82af02ec8e18921028724140ae81510fce3ae2037c49f03c60a7c03740e590b2241448d8363039227ba00dca33145227c45178a1f0206006a05fc047007602ec80680bf053201f449082b5100502fe05d80bf08060e2404183fd01ca182428b818281cb02ec05f8403007640340418043007e0ff402380b9187a1eac28b84d108c603948e48a5e81cb0c6c40140bf808e02e401d80e5052e00fc0218083201a012c05f8383091230f441882c50286057455e4143852e012c021803f04360ab4418807e817f020c0728297008e00ec20281112062043c28b85ed017e0a8a072c047007640340728143091225f4423414381ca020c05d804707120fcc49040e58076403405d8047030a0e0c244832f028620842a382c5088a0d1415a80e482870cbc05c803b201a00fc0238143187a055c0a7432f830a12241c180b9007640340418043007e011c05d832f1042151c0be82c4865f200c61e82b500fa012c41882c5075a03920c2c047007e02e404180bb07120fcc0a1803b201a200c1dc8c3d065e061428b432f88c60cbc26c8345056a19e226ccf5102a63ac21f9c2990c122d248a98517195a00e21dcc03b201a020c02380b90176200c61e81850176011c01d851708c60cbc1dc891b056a181433c43b9865e118c15a8f2a875b181448d4157810600ec05d817d2392438424d88030fa20c2404d8699183e055a1a2c97d09ce139411a8b6283b3174c3c441bd81360c2205cc047017625fc05c404f90fa053c0274149837a3eaa035c0470086043c0a4806d00d60d148e18fe5093d052602391c5021e00fc28b81d90292)) (q (ReplayFast.packedGroup 6 0x11d218cc10906311246084849089ab042486940918212024208ec10902390136084804c8097042402544cf83e608246fe8df505be37da256c1f3041237f215bc1f3041237d2093c20b0665013e34781090b02193c24184ad009e013428e85d323a6053c55582b6809f100c00d80130a6e0e442c0857d09f612b41fe804f02c2407c267800714fd013e00d90050722049c48c804e899f00bc57044ad880615f42c085830036004c25684d50a6e13ec8268391239e2b82256c01b011212ac09d8d708957006c39d42b780060ada241c17b0905129e14980bf0519120e00d8d7120de1cea231c1d303aa239405d8ac282d7001c0b5445d84fa055a158c2b108c9116e28a8f82888b04243b6416b802e05aa21ac0e503d910be1bc807c83c7078c115442b86721e021e3c10900360c620aed1f3078d024e1e7809282a7006c488414f829e1a740a9815d1f1e054c0a88eb9064a35b20aecf5702a23b020a9c42b02a605746b4442b829e054c0ae8eb50d3a0c94756441985363d7a208c01b18f90a6614c8e13005a385c8be8e15064e351a18dcc39201a125c57c42fd803613b214cce17064a351a0f8c20303e208146ed425b82d2096c076831a852f010402286f6822304441c9410b8b660cca084c01b0c6a188c14c810b021218ac311829705320bf2084c69d0211042e29f80e88213006c3ca8299052e247408587f5062208748e68c3f02110fce0208045003904265f5810919490fa600d85488623006c18843b980362bf21dbc43319150eb61ff83908747287c0e9892c87170e2c45181c3113d0e2e0e9886c8713110c0a1437d80062f644ea4345805a0d121bdc4ab0c010c3e00880090091051e0a3830b062636b456e814706260c3c6e8435f828e0c2c187835f1f621a7474f435f828e0c4c1858dad028e0c4c185901d1819051e6e083271fae2b740a3434d842a12ec2a583bd07361be4378868b0e7a15ec37640db8c5a036a18bc01b01d10216329808480e701cc7fb41978802065a0f0c1e1232d0a56192831684bb0a5412e42ed8532201a06dc6310a5103361ba835f16e501f600d807c810b1744563407d9e760df4066810700fa0212066c0db019a2bb206dcf3b065e0df203ec34d019a2bb41768389125a100c2bb837d1e76111c32c82790c822cf483e823b07f601f42cb91870b761d3c3a380db0e121cfc1f386430a8633fc1bd839501e624c48d289228713177c20183fb0b7a41f2194c28504e10bb606683ff15d903361a680cd20fa0bb41c4893908fa0ca21c4c47d05d23cea176c47d1e76071c17682e915e50bb60e382ec819b3cec2a0847d01990dae1188914869b14b44814329a0fa2bb40818329120608ec8e0847b0d8a01f438e922d07ee24b2194c1c70a5a0bb611d827908f61f0c03e83f715d10ba63288854831332a405d80130ca217ec2bf818885c7055c2a042d1928e0b446f783b71d390b461da83c31bcd0afe7bc8d29171907ee00187968243191c3268b8e818706b43fd81a680bf149c194835100be150439d405f8a4e0ca41a8836b0a82149c1a682d106520d4402f840321b631f47fd84d709b60b0411683ff123a3ed488585750e021d14174405f8a4e0d34168832906a2017c26d84d7045a0b0486d895d1ff624741888c7d0186028c885870b0d5e1b1c67981fb1a51030e86d895d1ff6247418880c280bf149c1a684db06520d4425384a1092e05842d5812105da100402f891d046231f202fc527069a0b04194835105a2436c250849709b61b5c25385ab123a442c38586af1f6a31f479d80ed11b2128c8a581db123e0e9c15f805f113a0b8a15fc2bf214d0b8e798841905c63d621b5c54101d10d8e19c80f286bb12241a7c01b07250cce1a783331c510d3e0168e471aa20c9c8be8e40868b00d402442018402012219bc01b06fa006c01584ed01ca16e444643339c8e0c946a8432f8cb2162a17ec1610f4a2c32151c93f1d3d098e3138c7f18f5094629282a28487244405d8c068397129409fc13f0b5506de2158435149502fe05f81838806006c1c980cd819a055a05fc40107fa100c00d9195017e06dc3b5818315c611842ff869322f5060e8ca80bf039645ec00d818283971dac20083fd080602c414a81cb08c2193c2e98790839702fc1fe80b1052a1884251903910fa006c2018401232a06dc2ed922b0ea106de058829507562b8c0db8243075242242ed876121e2128c3108804836f0eac14a841108c2103c1318351036e188401384a124ee234a0dbc34d036e0d3a05fc40107fa100c0e583ab0ed602fc8ca81cb05fa0ff420083ab15c6100c00d80b1052a10441318629201a01ec2ee8251065d0bf61fe840107560a5426887bd0ec2126c15c878e8397072c05880d3232a43241438403003624ac200829508c2176c887805314fe0bf410f8499241601ec39585dd0ee10946201801b200a0ff414a91db13262414099877103ea083441a87df04a2087a197c13318863af218dc9a50e850c467fd8f4f18f901d603a822c861340e481888a6860b3c540848d7e85f7103c65642ed88020ae424b8c2680af015c02542eb8ca235c2162c04d043e2d1425642bf8ba2087a156c8491aaa3842151c5cf22250956144888304a90a7e30e8ce084ab306c0d6421b9fc242720cac21b08ba06543298ca90bf5065610d830508ba) (ReplayFast.packedGroup 6 0x9c0b280b1001602ec00f83db091203cc088833d23520edc025416580362f8400540af87fa1632055ccdf064e33aa013cbdd01562fcc057802707b6007a055c02707ba007a013c01f004e30146078321238e2fca013c01f004e20ec5f94027804e0eec60083df0912007c2ab8c0f06162fec0b2840f0cce005c23083ed0be613d2013c02717e6303c1858bfb07be11bc236848901e62eac19e8093882a012a013c83b003f024c806801f012602ac00f8bdd004e303c237819d069a2f8a0cec69d0127007c5f98093003e02be60783211809024e00f8bf317ba007c6078027078a0c2c5fd809308de12241b18bf7015e30041cd86f3069a1b545f182b9003613b45f340af88de11b41e7840f1755024e1ef801f803e008e1e4832500160c9c56e83e4803f007c19280930af2024c12f8023003e009c0578d0b07321be4345869d185a341c62940af8126008c00f802708de1a74057900d033a302c19382a51a3e31641a68c30854b11c4236845708aa0b2a0cec3f5010a1a7400f847308e206742a38ba10a16069c550419d854a11c417a83810706067415489590a0a2552154c47100b6271428289c2833b114c80880d2815f11cc237847108da02bc5db8b9d07020e0c5dc89510a0e141402d8ab5177a09544df40af815e0fd480640af88de11b490e409384be008c013801f097611bc2368ccf015e336c154854b0732198c0ce8157067233240498cad110e321c2788495099a3392049c25f199e0674013801f015e055c19c833b067a008c1938cdf012611b420a82bb08aa34544dc805b0036252a15dc32719be11c423682bb08ae0fdc165cbc31382141402d8bbf0176254a15dccdb07321bcc36a8cc9057231bc331854b055212ec238846d10de2e9c5d88c770bc2140c2858cc1092a2ab40d084cb0dea11d20cec01f064e122466f40af803e02bc1938cde815f097c667802308de11b42078489079e2eaa049c25f199e007c0138c4b064e337c15d8cdb081e02bc0498c94815f009c625801f0046097c66782bb19b60c9c66f82cb0d0e1cd4207819d08de11c4236854d0a0a02bc5e48bad07ea2ee2057c40f05f6069c05742cb9a0e30a215dc46f069a30a212fc313003d008e013801f09be008c24481570576097c66d83bd1851097e058833d04bd0aee192801e857311cc23882ce8047137c011801f064a337a058c313064a333a011c327003f009c0118ceb003e2b7469783c31865007e0118ceb004e2b74697869d1866318400f80c5042a02c42bc8d24816319bc1cc40238046340c1868d1106c6019a011c0231a71019e1918d2e8047008c013846f08da0b7c033830d0d920efc6888d251a5e12242078b86815f11cc237846d15460e0455d40ab87a23002033c2df00ce197c1654027804e350204bc33d0095014e25a814f23d9009e6098027064a33c201fc05300ad009e609832715ba34ca003c35f1ce500161ff8005012e122401f80af004e0aec15c80d3000e126407682ff06aa04cc057800507fe025c244802701a603b4058803f0576001c15c849905fe057434e81a6804f025c00d83ff07f6123401f80270912100c0ca80d301da163444983ff012e02bc1c0801b088a02aa057c01b012e0e34057848d21950b4e00d8712815f025c057803f00360ffc1fd848d004e100c0ca900d088a006c2c688930e2502be04b84890389009e26884af06860e342908026812f00fc1ff900d0c260654201858d000a0fec04b80af0c66012c56f861710a22ca42d9911117f212a415a8bd1178e0e9c1cb8e20815f0ffc806807e812f0ffc80686130a82001420181950b1a2b7c30b8bf9165214c41b68992807f114c04b402791de43b41d44005832a001424483fb007e1374229848b004e02bc1a3805e815f012c01fc00507f6114c0ca848b016200dc28a4027804e0b4c23c80b120d50016069803f091a0fec0ca80b1016614541ff8005057610aa01fc3fb07fe041401f80d305760ae407680af0166001424c82ff11a510ae215816682bb0b6c0ae44458036004c02280410889009e01382d4890f006c05540998132153c58140998132100c580864d003623c4574837907fa466457f87150ac21b9c287851f15ea019486a4099803623c429b8af515d20d9458280991602191408084870e421b1c2ad81d313e22cf48978b0706ce2b3204ccb0500360fec57f85970aba2c1c7da801b11e206544ca80f9159a08ec13b8c5d0ace0264897455d803623c458283fb15fe45dc56645378a6e156e00d8fb48a6f156c5808ae9160a14dc00d88f106f227dc566453785d214da2adc54f20c22c0a2a7c01b03ae23c229bcacd04f22c1a298cb39242a2eca0ffc1330dea1cea0e6c1cd03fe0ccc0fe830483ff07fc30c452d81f6050a294c80d17e204d21a9d1db23ae128402f86d102ef0d1c025410981da05dc36884a906a5015e08480568a4f0424314426f821209ba162c109058901be084806e807b042401e45258212156a28ec10910150d2e084834a8a2f042428e44af821212ba28ac1090ead095e084825689eb042427a451182121faa067c109019d13ee084880e89c704242c440f1821203c226ec1090c41065e084819689b304243d440278212009a10fc109043d135e084855c84bf042412f44d18212134225bc109096d124e084849288f3042423c44758212)))) (q (q (q (ReplayFast.packedGroup 6 0x2ec1ff805d0b1a368a185ca9d0fba2a5a181c27910550bd6001877a844f193c81c8227011245e20d8c1b10f450bae00188ec82ab164476340d98a8e32b41a38490814330e42618add0c0600ec34e900d053203641ff840102f6084c5fc845a80772b747c28f7f064e367a000c69b0d1a08740aa80a1000200ea16dc29921d208240fa8e52859f24dc0eb8b92858716348888332840f081c102833283a30c0c0e8881a8497006c3b841bd84762ce2005c00b07fa2cfa005ca7900162d3c01189a30036243c07f82cf163a0bac09781bd232e0b0c35486a70a562d2435a86bf0852058c5918a85014e092c15041bd82760f8c1678b1d14f2209417a8079169205b411b882b00162d3c327800d20720b6c0de86d100950bd61678b1d0036243c17a8b3485d7006c4879153166a0bac17ac2371056100c5a38a5716590bae8a982c38036243c59a83e3165a1a4c1b282c3071a3cca167ca79104a0b2609b83d505910b2e09b83d50c120b262d581232461002e0058403168d002e2ef906f163a006c487800b13460ff45968b3f0ee2295c165816916922cd2005c47d00361de40d78023169e00145a3864d0036243c08080bf20de2c8c58e85c904da1104242904f0e321c5438b85090e0a1cfc2f28401167215b400d890f104e208c1fe8b2d167e166c52b910b0592002c27785190e490b2e5a7883d16450b16327841c857706b40344235926e24e44998c9f115106de0db823514890ae662a8a4b088e28ca154c01b11a10a9600d88ad112d02b661c849723ad025617f81668013002404a80ad0dee0a3a11fc02b035907ee20083fd211105ee0fd91c702f507ee56e80ab0d3a40342b583d103f61ce47338d57064e39aa0fdcd8b1e9a0c9c7a4417b95ba3d546c983271eb502ae0bd80ab15ba380a055c0ab1c1d05ee6a28e0b064e383a09fc16b179502c600d8013092e128409f40ab864a3512034c01b016235c40bd8069000607ec4f189e5000622cc07f82a5047e02aa152cd71226e1c8a11fc2a5245907ee154823f03a60ae400181fb01560b3c7fc41fb855208fc15c8069000632c45e940698006009c0fd806906ae000c16289e313ca0b2c15d81428597000c4f283f70596276a162c1fb00060aa415c81d3058a0fdc46d42c580060b14167c597000600141be81430a5a139c21142cb800a0b16055847b17a50aee3ee83ff01550ae600184628553074c5e742a58e421b1c1b38bd280d315046b8403980d200e214fc4c509c50a765528188850f1a543a588c684bf43d42518434836b14ac54040c7836a031a12bc1a1037109560938de9041a3a82128c0ff18b908d62208a3e844f18942d0806e84330f542d5419d851e0934149409d80ea0272012c025033908462478404833b12fc34486730d021bc410a846b073610e48174197867a01ea093c209024d06460eb8aca8317006c45b418583a621120bccc7d02d21dc20b2c87304ee221208fce231c4e0c9c6a440758036156419f80750095044e27a816680eb156408f828503da005c2fc819102ca01d452a816680eb061408f82850ab207b400b818b02f2089c2fc819102ca044c0cb84c5034201d44ad8104832f0a142fc8a5e831718b46da8a670c19047e011818b030a120c8fc811f098a04cc0bc912f044e05846b8411f830a156419f85f50bde044c2c783ff02ae044408f809709fd062e0b285f9020906162ac833f0bf207ac00b904302ca0a742ac81eb002e17e40c281650bea17bc089818b0b0e160c1cf8179033a084441b82ff0942065a108c3ef04ad06760b285f910320cf40b3418b8ab207ac00b85f9030a059408981050bf217d42f7816705fe086424c82c482cb15640b281ed001214ca0b2c5590316002414284c300460594338912483170a142ac81eb09061564261816587ba163a05cc0bb002613ca011c0b9004606740258165031602e401180d9026610ca0cec0ed110217e4069418b826605e20b2c0b902ca006c30e862d0a7e35c2005c00b237d05e62fa85ef0099059609480230bf203ce44084448173328401180b92391035e06b84448173011414480410315008e011801b01721cec328801b032a214a05cc0f3017204a606980ed0889032632781bc81730594505816501920d4405c812908be006c0ca900502f208443b840c988b21d045a4849c817303cc022812908be116400d8013213e11140208a55003a01e438f825501e6006c009819501720a7c63582511d1e1a3c20287e3074a02b4252813b01910596094801b10ce35e2094c1650be217dc0ca8157169204a48a941658bee0a1c144845f08b240ec8a3849d02ca05e660d8ae082cb006c0ca828911c61dc2013c179004e120c11c823113a104a60d980cf0bf503ce011801b016335c417581288157237c0e989de80cf0dcc86c4027939e05e411a848314d5008e144886704aa006c0ca8603017222040d4874107261b5c3c7401f9b9614d46e6400b8046002c2448066801702ac033800b004e007c236805b016202ec49982b507b6252a058c34f004502ae00580ab08da019c00f89b1056a0f6c4dc40ab80ce02ac05884570046002c159802708da0c341928d1118660ce42078d0316da2ddc16f8d388163002c00f846f08da2e1c15a839c8157055c01140678016009c19280668047008c013400b803e471c01380ab19d6) (ReplayFast.packedGroup 6 0x8c5da8641000a2ebc14f8081084e121439086c7037a01841788b38837b00145d78b791752006c4a681bd16b2295c5cd825304e906f600d8005080a41bc7da40818252121a033cbaf0036019c4a640638036253400289bb00b6194c24783570036253415c81c70132100c5d983fb1752165c0e9806101fe039c15086c30d8a1aac33580630101039e0de8bb280c7006c4a680e700ca018c5cd8b590aa2088a15cc64d0c8e2ebc2018bb2853f006c4a6836f16f1018e0318065013209f45cd429187f62eba012c0251b8d09c601b806e84d309842e9827a8483177c161421f8c9e338a08bc2850e850166421827d0fa50146028805906a903e6010807c81a303b489e407b8a4e0fca036c6a100d9018603d8a3500c225cc0028a4701a2290400d88c901f2293c2e3811701c617a413c8a08822f01844b980bf14360344520801b11920014523810100f628d456483d307fa28ea07cc061022d034603089730166034403d8a3500c225cc0028a470036008c527843d11920404132806901d232d450d8a090b92313a030c24114760184071859700f628d400d88c901f228242ba827704763172030ca0900c201ec51a82411476100c52380c104d2293c59b821f148209be1ca8b5e84d3018403d8a350806291c21f801b119203e485c800304ee1c5c4f0867701d2419c05282f280c301ec51a8403148e10fc50d8a0901360182120c3fb04810946323823b1521090603d8a35148e10fc50483fd06d2038a10fc5230df60f2a03dc40101c601ec52783ff148e282423d83f71475064613b89f680f7282403d8a0907fe006c5238ac9004628144b94117804625ca03dc23b0802038a030d0b320aa42e2010c07b004245ec2a084aa80431504010807b0955008608b801b00f6008417e87988043000c0c8890506b6082403d821f029a006c01880210d0e1ac412885b107fa09040ff81d700c2235c18388da84a300c486b81d70eb1087e03d80688323264c16e89931c360b847124109832222ba03dc01b0026094401582fd15c2041401f8413179609a43ef91c9098a0f6c08480410096007403d82910692087c2c742698c2624142d98ae1007e094417e8bcb0a82241400d8c7d1ff621f4118891c84a31504482835b00362b840d3803f09fa045c35084cf18f9079625481e502fd08de313861b053d078624f91c2839f14d40018030832f12e4234408d839e2afa018c4ab00d200c409b8229039e2afc00d88e101fe3a3c312859521ae43e453c808d158208ec2dd8ac3032a065c8fc87d904a102360e787ec80632a240e78abf006208dc8154031839e2afc00d88e1038e07840a180fb151209bc1ff83fb08062abc55b8ac10cc2192c0b98ac30ca6023462e85750061023639d806904ca1cdc2e985490bfa154c2d7813b008a04b40b04031814603ec1508c5d0d861c1435583e7011a0ed41de803083c3073c0028abe839f29e40e7823b04622b042418a88839f073c1c4802308822b0a0e7c1cf14f102368a586bd011a07820e7d04b227e412c0118196839b069c03441b7839a0c0c10583048313081c432416582ca008c0b28189000a0ae20c4c165000a059417381b682cb059408f887b12da113451c4165823e0ffc134411f82ca0af408f85a9003617442248a33084e272481b85870311059600d811f089210dc13883ff1182100c1fd80e3145e165c0e789d90652280c0b280850476159c128427187fe28c208fc96b064225b4218896f057a25c421382b506fa259c1388085108e047c03a81f506590df68e3808486430af41ff8970857b11f400d82bd0ca2214a15ec44312d6110c4b9842708fa0af43be801b113e0dcc20085d10d960e4c1be8fe30642471c29c437da06e075c4b9400786c21ecc2758bf9000d0dae2cb8250855b09e4156431da2ca08b2156c26d164509d60e38098832f09dc13a8142800307dc0004025876a0092041c083032d03361b780cc839718e40e54207840e0ab2162c583058909be0a680688143028418e887684b3043412c410f821a09ba01ec10f00790d7e001867e8667074c479430583ee08346ed430386660c140fa81cc83270ffc201858c830b061471f8e25076638ea0c2ced107822502071c1c10176232c0718a490cb2432c42240e3830a294431f819312ea0d7c13f80bb01c6232a0c2c1c1032625d405d88cb0c9a0c0c0c280690c9a02ec465819312ea174c14285c11056115413b8a4306cb02a43fc4185832625d451b843f00d202ec46580fd21721c5c33b882b14ea28740c2852108510c0e50e826b054d086e328821b0a8615fc3c5419380d2064c0e042e5888239c20e0c01b12bd064e1b2802314a202ec46581850a420c0c351882b02fa45c40c991951439064e35188cb02020abc38d86690e2e1cfc38a86b3088218fc23e85c903260b942f29119009608340408079064a07040ab8e1e86070c0c528436586ca0dcc465436581760dc4526435f803638ca1a8c78500950d361ff900c851b0a34011828a868708341058dec81130224347432786d6240a191c513075d0c4e897882880ef0e4c082405780ee007402b86d6861b1004806430b84f60a4c050428181421c4207bc01b1731017602e800314de2a6c54e80bb11aa001454b8e0901ee1f0c23d877680bb000c8b18a6f153a050c140829301ee0174456830a80bb)) (q (ReplayFast.packedGroup 6 0x46006807d226e003403e908d00fa003402e909b00aa0fdc1d188430b1a016408d8011117a038c51387c314410166006807d0a42017403480ab066e22e410087b1047e069c0d980ce80ab1014006805d00d201f484d8521066e0be445c8201047e069c0b681b302a2033c17380948023074c11a400d9d7a223403e888b001a004402c805502d2435c48a8327017a24e413c91c10d861b14355867b017e10041fe81d1111e24bc8a8914b1262076c07340558022016449a800d1116223403e892304ce015486b8915064e3de436186ab14b60ff449740558022248c0b1808f122a0c9c02a8059820603ec49980051151015644581dd04ce004449a80671ef224e435f80230d661e1c0e84011801a222c446807d01fe075c008805900aa058c837826716aa08c40ee8067172a008c0e880ab0f0e026c359888f0d7e0ffc15f406783ba08c4133824723810156445801100b2075c07f800d111a01f45a490d716e62d54032823100aa26cc0118b952376045a02acb5503ba029c075401183ae222c75e888d00fa05a402a90d70199003675e888d00fa019c0088137001a05a402a81b9037609940769128801b01f44468011026e019c0eb888b059e00345ca80a90aaa45dc5c140a991160b3c11d806701fe075c0068b950ae6016413385c90966109c77886bf0d663af403e888d002204dc0b5827d03b61d94054904924ce26cc5c48163083e098c0dd400d80fa2234008800d1d79004603381d701fe222c167823b111a053403e81af16aa048402c826703ba0dfc7788b950d861afc01186ab0d6607448db8a5b0f0e0044166816309623ba2090c06703ae222c75e807d00aa033605e82791729019e167808f111601f475e823b00ce02f449c8b4d126a033454f8283049e0742066c58d075a404a05ec2f3050a174c076825b225620642fe4067859e023c48a888b04762b9c03e892303da099c0ee802303a202ac3fb80a701360884033888f01460ffc4978391200a1f8c775408f911a3af403e8013059100460ed81d7122e2d5457382cf00fa004c445904304ee1fdc02a86c300b207a40f386ab014e296c25184a9093600440338b8305ae023a006c013026e0f5410c800c8153076c13580a7233e1ae433d827280ab3af444681d701fe01f40b4805521ae2d540548b89017a039c179888b03b62e54118864105421b0c355914b022d02a606681d100aa3af40eb80ff00fa02a4090825b050a222c5ca86410b8e1d74200888e824303340e880a903ae223475e807d02d2015486b8b55169a2dcc03280ff03b6222c11880eb81d6045e1fe8b82819b075c03e8ebd169a2dcc14186a5196a19942ec830117120e340668f6c80ab075c59682cf00fa3af40b4888d03ae03fc86b8b550b322e5421485d3050a187c08b80550bf9019e8a98b49025e058c35b87f280b3075c5b3400d80ba222c75e807d00b20694009923102c204ec3cf864f001a019a02cc05d1d7a01f4009805903fa094c0908c3907fe130c1c988970e56222a129c69d024108660918137043107f616487d280b3017403e900d03fa01643e9838d0f1e435a0fed00d00ba01f4090c84715be13ac1c6839306c61144448405d80fa1484090912f00fa423402e412180fa42342a0832f08ba01f4846832f024232a48d48521225e1f4c129893316a61a145958b9104f203fc150816903fa1b0c0dd88791701094e03e8521225e4234654854106ae1f4c12986a50236450a129c7d3063e450a0fed0ff02d203b425890fa83db245449b890312460dfc49c41e58036062463e41d98932131464041b5851e1bbc14c41a1850a07620b8c4e109ca038a0a3c1471ce5054641482928263014c34e87fe81f307940b881ec80a7150429c80f900a612c434981311e4e06d4274815102c200dc09d81b305363d7c0d0825300a612c401b81690d26006c0098691051d0686113832282a3094c0d084191e4d04c606f805281f303e473d801b04a62b840d391f3049a3be463e81fd1c3d03e60988f5f01f23c9a098c01b18fa3c9c1028e1e81f3094c20381a11d6e3e947d18da702623b5a029c0f900a60a4413a8f2702a20bf475b40539f1206bc14880211f4613340a6815f1d6e348c346872d00a63e92148d17b10d6094a13ac5410a720182129cfa51f4615040e742239d4a3a1416f8e8c83e7109417b815683a326cc0eb88a8837b0aac735419b841207cc6ff406d87b21a7418d83d10176004c0d38ca9005a30e424c819b02c200d421083ff07ee32b40ab81110a4e1ab40368354833730e424c802d0d3a069c05d80e5069a0be41e381110b3e0e1a073c1690ec102860e880aa813f0a64050809f0aa23972040c01b173d019e26b81b680c7121c03180e700ce0ff45d4406780ce026400d81c71299019e0338baf07c6018c073801b129a41bc5ac8b790d26295c0cd8b9a80cf018c20180e680c709d45d981bd0d8a1c740338275176606f4362867b0d861d243238223175202044dd801b129a461c59c853104ee018c213845104a509d604089bb167209dc00d894d16f2100c33a8bae84470ff45d981bd0d8a1c7432382230521094e2af8bac8447006c4a6919916f106f6323808113761fdc59c40818036253414f8023176a03fc320800501022ebc21384850e421b1c0de91c1167106f60de83fd01cd06f600d894d01fe) (ReplayFast.packedGroup 6 0x1802019c7a1033606f2015c1cf00490026015801b0066010401e816f008a012402a8393005600cc020803d02de012402a800d008a0bf401081df00120fdc1fe83eb0cb622ac02c823700ae1a6418882fd006600f40b7800d004200241fe8049008a00ac02080550cb60fbc8a9840d00e213ec570405780c615448094009806600f40b7800d0042012402280410056006c009869305aa0b6426984970946017c02b8477068e0244288800903c9015600683fb0912122c01082d500de0b6420b817700bd012617e8045007a05bc024801b0e761e648a986cf0f1d0126022803d00362f840198123007a05bc02082fd00920a142fc85f10bee004400d801303be016403784d907d60d2c2b24049806600f40b7800d004206a400d801300f603645704045808a00ca01ec033007a011600e807c807b0bf400d804522a600f41c883ff22a6306c1c68104808b006c022802b002600cc0208607021231f404d8fb507fe1a7403b40458d3a00ac00d80130066010430382fd020a011403e8167007e0fcc09f808300ba06d40838730808b0414006800300560bf400d80450e7600c48a9839107fe100c71c8b9909c204b427c4045820a006c17e916f00660414055802b0036004c020860705fa059c01f808307e60e1402e8491062247cc0da8fc50352145c064403385fa053c015812b09364724092801b06320294024803301ca0bf402281eb00aa009c00f90270f1a04d412185290716038c10386450ff101565cf80e904ae0622022c44b028203a201ec69d020900a6014801b000e00f410981ad0ee100f60148161007a0f5c8b6806d02cd00f601491c702c2136c01e91f502cd00f60148073008a447c0b083f707fa0fec00380d7029a0b040d1804b007a0a5c1158055061220ac5a2807b030e021c0c0809f00d61d4c54281030e0d0116014807307ee00a40578072807b011400d8511007a06b40ff4073a0720582014c01b00520aea036c3390209019e11c823b01c500ee0028292806f0bbc03a81ee804b3e146cf803b064a3d9200ec0670176004c2a0801f022244bc1718ca9000e0114020802708ca02dc039801d012e0e82003cb3310e244bc012903923ae128c2a08161022a41e4056801f05c60ce44388006804b007c171802506721502012c027003e15140128166804f007c1718027006e01e402080bb002601142ce801f009601b40454079806e009c02080bb002601142ce800310e21d6c37581c5110215048398025067a01fa01bc541004e010405d8013008a007c171817b0b3a02340254027804e46540344027804e05ec03c801f05c6147c43880bb01ca009c0119153015200dc08e831d01a2079c24c8119029e43840db824281530124275802b1132073203cc01f05c621c405d82f9004e00d445c84eb15be0cf453480b305ce1354202402790e2009c00180a8804f02ec05a802704be0782013c0b502fa007c00182e305fa009c03c86eb034e02cc65680df02b902d605d817d01ca0c72054d195004d01f6034920b098e125c17e91a9045a15041ab8ca9241a02a4001801f0176004c3ad80b523b201f40068199052604a41e78155231901f684e80f300fa06c205ac2fd235208b4054800324161d6c02084c709321504654920d022a007c34c80b5019a427407980bc819b000c3ad86990a820d5c00f80bb0026099414685d7052e0ba4025829305ce214400340bd85fa00ac05d801305c60ac48a981f3016e1094041804a816b0bf48d4822d0a820d5c654920d0152000c00f8129206e02d43bf85d6816b483401283e0815348343c6408d867a13aa033c01f05c6147c89785410176004c012812902ce00fc19e806707e613f402e828f0351022e44081c5004a21c4144907100ff051c3d98bf906c101b62a08157067a1112012c01f017630e456e831b093215040ab8111004a0714068804a804b40342a0801f01760444012912f061500960368540803f15041c0834d0cb201fc01f8a7f0a7d00062a0801f1b1202346b08dcb0f26000200fc01f030202346b080250566372c6e68dbb020a02a42fc8d9b03560bec6e38d4d052a083c04581968153362401282b3020a36ec6e5808d1ac2056c1ed8d4d041213046e385570cce103c1fd8460803f000c00f8030813b2d14087408d80060094159800d0042006c04e813301520ff42018c430d2614bc04640a9813a003401282b30152057c01081df1b12000c3ad409d804a372c00682b300423534054815f03be35ac6c48123016a2fe46e780bd1056138404e8d7d043a150458e409d821a1564539809d0b1e086c19140bd840a07d46cd809d1af902d60548025001a006c1598021006e35340af81df1b120ff48eb869323b614f463e84a300be0d1c0fa87511af902a600d800d004a0acc010802980563692000c0251b9e12f41598029041610240ad85010d021a1c6d98735015208bc1f58d6b000235f41d583cf020902a66e780250566371c0cf8c34804b02a46d380250d3a3582012cdcf1a9a369c80681311b4e0f641e880251b9102a68e38da6812b43e4865408fa0722f5416c407d84f61fc2033c04500820d4202ec0b50095016602683ef04e1015616d81f10156083c0fc8e5080230084006c01b001a01f4290805d00d200443b3816900aa15040a783571066423488e88430f7d015603e909b0019))) (q (q (ReplayFast.packedGroup 6 0x182050c3ff061e1a5c42388430196039c0508060811f18b42d68137027a030c24c90a3098a0044047805300a20312061d0a30b46169c88b4051834e014406140ff80a6004632983ff201a123c1fd8353002103ee6f5820d1d49028673e818502b6028207bc003006102ee05d80b680c305c4030401d803a0432053c01d014d018e00e806280c3007403040f3803a0ab2018c01d006103c600e83228017007400540eb803a0412074c01d01d5039e00e814881c7007412540cd803a0332017c01d005d02f600e80bc8057007401540e1803a104205ac01d0169037e00e8a848167007405940db803a268a06cc01d1645034600e8b0880bb007402e40c9803a2c52024c01d009102e600e8ae4816f00745a740af803a2c42056c01d1331028e00e8ada812b007458b4093803a2c3a044c01d069d020600e8080810f0954427407d803a0d72013c12706863a9a00fc28900710076013801f05c6147c004801d000e0c4c023401d803a001a034c14b201608aa029c07d0465006e0bd80090036085c7968e5f02b23cbc29a801b0a820184029800d0042284c039803f07de02b428e8314803700342758069003601f600f815680d30cec19e884709120d3c013912f01261192027c2150155011627a856905fd010e201803b80ca003401b80c9008600ec01c80f10b4201fc81c834f15ba0082021c0370b9500ee32788548073087c01bc871006e16fc28b807d009d00de2c0857d015e02e48e384030d060112017c563010d00ae03281c0804b164c01c401586e20b92003c069018a001c03f813b090604cc00a80230c9e0224312802504ca098436e817504b90096003813300d201fc062813b002a04e411385610496000c018800d0806010c012834f202600840178036802b001c0998561000600c4253802b04f600545bf402b800e129c09985610496000c01880bf000a1f54012c34f16fd001e0128027004a000c03480c5012a1d6c84d827b05260034003830b0fe1009600180250056008c0a18109000603dc12580430321009601d802b01ee092c01180030062031403483ff0ca602dc2ba800d00fe138409b80250eb609a47ac80a307d100ee01580f70496008c0018031018a01a414585d300760ffc32980b707d215d4006807f09c204dc3ad8f5901470fec06d403b84ca042400180f70496010c4fb402b8496000c018803b01ee00ac002876901b20092015c03b020e03dc2b98069021200ac06b90710012084a015c1070006050c3b4852d00560fc201dc03b0212041c22080030062192413280c500d2003403f8043025e04dc23f87190e2e1aac39f80d11516037c0aa83f71572166c051919703ee089206fc265089e0912068c64908fe1c643a4857309c2034430785b481b3138400640d19ae631d2062c4ab004e12ac0348003028604cc2b0832f01ce15041ab80df0322036205dc1d7012d029e20880cd0ae602ca04dc0c50215020e0938b6b041a378203fc00902c101f600481ac808f002402382ba80ab01f402a807f010627d403280e3001a466c39086c706ce279a03ec08313ea01fc03280e3004601f400683790322279a041c31700fe00340b2906113de01940718647000a01f444a89e700ce1fdc12886c301c20fec3828ecd13e501ee1ff8098808f054c02381c3008e074c034807b008e0a0c00280f30046019403580a900b20cac23d809907ee034203dc04703a6011c03d80830136019402c823d00d615cc31d87f70d861d248c380d107f61ccc02f409b808e019402c823d062e099403482850152191c3fb80fb014e1b0c36287490e3a026c16985751d22461c02f83fb01a1026e032805907fe017c897818f084e0a72041c1c3008d01ee02381c300ed011e023806501c601a403e80230506001402a807b01e611ec195808307ee0b4a03ec965038e01f2023c31704ca011c04d80bb00ca038c074857305d20152074c06501c60fdc041859700ce317204dc3ff008f0c5c060806501c601a41698575013603fc142807b014e047c16980e9079a04d437f867d008d03fe1698065048201564fd81c700a901ee4f581c700f5020e393808280cb019418b80650222019407f411187fa1a4c00a917a81ff100c1fe830d0d260116022801080cb03fc032813481ff053c27b908d21e9019603281c70caa423429f851b13f5019620180ff038e19041fe8401001a1954846853f0a8203cc4f980990a1e147c1ab843d13de0194163410b821602aa087c32b013d04361b7836d00b9006e119801b00a5004e009821881f3004c07c401b80360d62084c01b05e9041e00d82ea820b006c0bc40f380360a1a077c01306f503ae00d810881d3006c07740e780360d7a072c0130ebd037e00d87da81b3006c49d40d180360cca067c01b1161033600d889a817b006c3bc40bb80361f1205bc01b1c7102d600d895c8167006c7fd40af80260e7a056c01b18e102a600d88ea814b006c483409f8036240204bc01b1225024600d8902811b006c47f408b80362422043c01b1219020e00d88c280ff006c45a407d8036227a03dc01b117501e600d88f480ef006c45140718036233a037c01b11d101b600d88e680d7006c47e405f803623da02ec01b121d016600d88fa80af006c452405580362332024c01b11f1011600d838e8083006c48540138036004a01ec27b04d2) (ReplayFast.packedGroup 6 0x44013865d000614d40188063003a007c0154005800a004c0444005800201fc00b80c7034e00346358011049a006c0108005004e020c5fc800e8037149c26d916d0682144425b81e70066006a00bc065002e0032010c0090041005e004830d07fa01cc00b400f85be003a00fcadd07ba021c00f802f013600a2002c005044500ce0d780f880630014168402f800a0a8a015c1af01d100a6002876e80070cc40014025800a14ea011c1af0d410086002879a803f0014381401d835e02ca00dd0f9000500560028e68801f00146f1400b804a00aa002c00f0002001400581150156083c00682810fe23c6c03e8028800b0014007c2b30002006c8e38126800b005400081150066001429a801d001a045400082b5005e003a00ec001056e006a00bc1830041005600a8075022a007408c8007102e09340d38017061e474c918817e803b156419f8075033a129c05f80d3034e474c17684770a4e076200ac001022a049c00c80ab00360854633400f854a02240f7400b84060072002c115095a1ed2001c0050002007c005800f0006033412780e88007000c00f81d700b1002e001801f016a075c01d4005800600140058023007a2c4a005c005000600c405a40038072000c01180bf0029000e01c803f000600dc00580350882266a01ac0390886002e01c803f000600dc00f800d06ee040c8d387210d8e002c01a806b00f2000469d804700dd000e00f800303ae01c2005c03f006e007c01c800d06ee00040eb806b001601da01bc037034100fe01c8043002900e601a840300bd00d60eb801f809203dc0208095001e02bc3268001008a026401a801f00720b14056826506ca024a01ac0f70082025400780af0c9a012401a8265050a0a2401f82a7015900d602080950002011404c803500aa012c056845f01ad012e0648041012a003c0578001009209dc515800c808b010404a800f015e01140568a8700860322022c04100460252020c5df008200f40578005015a09fc01e80af0192012400083fb014e08ec1b580d08083010405185df0092100c02280af015a0054000800d06f2002c04980478b4600d402a81e3016221f463680690806177c20081fb16bd01062ef8047007a0324057804100f5011e00684030bbe01140568049015e0de43ee82310001011605f8005002a02ba020c5df0b6205cc01e80ad000a02ba00ac0cd007e17240208049020609b400a4041807a00fc02084010131010613685c902020dcc15787170e7e119c000403f8172075c054403d807600c40eb8094807701640008049047600ec2f58076807700c4011806a8063040c01880590002012421683f8806302cc0eb85df085e000401889f6806b0534023403184f20252017c3ff00c5009e09380fa804b16c4030401d84120a6200cc0271cd6013c7ad4013801e064a008c1b70001002e13b87dd225a083428640018022075c005800501b60034008801d07fe018c02d8001201a15ba008c0110806002a008c0e300220064052882b0016003c02b805d012e07540b981c9031602340368013105100661ff800a80230014005c03d0062002c008802f006a015c00c87dd012e009404f826b019e3b7a00cc0e10102006401e803105960ee200cc019007a10040524035804600bc0188103007a002c04b803504ca0a0c04f85c9002900d601e8097005e00c400c80a50016004406a80410a0a12048ca809e8063000c018800a8033002c00180190063075c15440198076002c01a803100320a0c8a640198062008c00c882b005e00f40878096803300c400f803d012e00fc017800b0022040c8d387170e7e006413282830c7a027a00cc03b007a01b4018801f012e00fc017800b0022040c8d387170e7e06a40b48019013d00c6018800b03ae015a01fc43b005d00c6018803b835e0382018c031001600d60eb806c8063002c0eb8031105600d401d8096806b00bc07e800b002210fc8d387170e7e177c13f863d0102027c018882b20de02341fe8097005e03f40058011087e469c38a870d0e321c1406083b10116102c35e826f008100c601780fd0016004421f91a70e421b1c01a803f00623bc201fc0810b620ec407080c1007a0ee4747827d026e13a486b90f90c5a055c2a381bf0c5e084407680dc807b075c0054035805e002c05d857104fe0922018c1d701c60094135809e801702f4001803100ba00bc326800b016e008c06d802501be0a9c06c4025850a0092005c0030062002c132802501e5002e04080e10016000c018802f08823b7c16580f08017000c032800b01c1009607581a880230dd400e8090801f0044244800f0ca6009401c83ff04b206b2012c00f00720ffc32981950c0603d407784c3007a212a007c00f004a08a4116807521450096329801100a60d341fd840307fe00940b3833d007e012c022841b0a4a0212012c92900a5003e012800f0ca617ec2e785d3069a023c26d813b0d3e00240088053032a0144145400f806a194c00785ef0f4a052c01b85ef0022194c0264025801e00942f78653028a1e9401b8011009b014c295849322ce0132012c6530bf6173c042800f004a03fa047c653032a0394635818c801f023c115807507fe194c2fd85cd0b9e002400781cb201a1322007c0850ca6003c1a28112811f0ffc329862d2146168c2d6808f238e0274050406189ce)) (q (ReplayFast.packedGroup 1 0x52002c00d0016000e0048005005a14cc002802d034e01fc008852700060cd40114005804a00040d381ad000a05ec016807f002e01f48e381290032) (ReplayFast.packedGroup 0 0x38003002e000403380050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28079 : (runProg 6 (evenMask 217) (s28079,get4 s28079 0) p28079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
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
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h68 h70 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u76 (R u68 Z600 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z606 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z609 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z611 68) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s28079 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4332 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1298,(R (R Z5225 u90 90) u100 100),Z1298,Z1298⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6079 u70 70),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R Z3227 u118 118),(R (R Z7107 u74 74) u92 92),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z375 u4 4),Z4684,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1519,Z5344,Z1519,Z1519⟩,⟨(R Z2476 u44 44),Z6298,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3488,(R Z7254 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z767 15),(R Z4814 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,Z5490,Z1923,Z1923⟩,⟨(R u38 Z2756 38),(R Z6594 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3716,Z7596,Z3716,Z3716⟩⟩,⟨⟨Z1076,(R Z5078 u100 100),Z1076,Z1076⟩,⟨Z2064,(R Z5775 u100 100),Z2064,Z2064⟩,⟨Z3002,(R (R Z6971 u70 70) u92 92),Z3002,Z3002⟩,⟨Z4024,(R Z7728 u118 118),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4408 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1364 u31 31),(R Z5273 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2344,(R (R Z6124 u74 74) u92 92),Z2344,Z2344⟩,⟨(R u127 Z3251 127),(R Z7131 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z484,Z4752,Z484,Z484⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5391,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2530 113),(R Z6438 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3563,Z7289,Z3563,Z3563⟩⟩,⟨⟨Z902,Z4837,Z902,Z902⟩,⟨(R u38 Z1941 38),(R Z5528 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2841 127),Z6660,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3764,(R Z7642 u92 92),Z3764,Z3764⟩⟩,⟨⟨Z1107,(R Z5111 u90 90),Z1107,Z1107⟩,⟨Z2116,Z5827,Z2116,Z2116⟩,⟨(R u127 Z3050 127),(R (R Z6990 u70 70) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z4180,Z7750,Z4180,Z4180⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z4488,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R Z1418 u12 12),Z5304,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u38 Z2362 38),Z6184,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7169 u74 74),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z671,Z4777,Z671,Z671⟩,⟨Z1765,Z5415,Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6495,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3615,(R (R Z7395 u116 116) u118 118),Z3615,Z3615⟩⟩,⟨⟨Z960,Z4879,Z960,Z960⟩,⟨Z2010,(R Z5575 u90 90),Z2010,Z2010⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6711 u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3848,(R Z7669 u92 92),Z3848,Z3848⟩⟩,⟨⟨(R u32 (R u24 Z1184 24) 32),Z5179,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2154,Z5858,Z2154,Z2154⟩,⟨(R u108 Z3109 108),(R (R Z7013 u70 70) u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩,⟨Z4228,(R Z7779 u116 116),Z4228,Z4228⟩⟩⟩,⟨⟨⟨Z300,Z4634,Z300,Z300⟩,⟨Z1497,Z5322,Z1497,Z1497⟩,⟨(R Z2395 u102 102),(R Z6227 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3320,(R Z7229 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),Z4796,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1824,Z5446,Z1824,Z1824⟩,⟨Z2664,Z6556,Z2664,Z2664⟩,⟨Z3658,(R (R Z7486 u116 116) u118 118),Z3658,Z3658⟩⟩,⟨⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z4902,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2035,Z5640,Z2035,Z2035⟩,⟨(R u113 Z2956 113),(R Z6910 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3881,Z7691,Z3881,Z3881⟩⟩,⟨⟨Z1260,Z5205,Z1260,Z1260⟩,⟨(R Z2187 u74 74),(R Z6034 u70 70),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3195,(R Z7043 u74 74),Z3195,Z3195⟩,⟨Z4264,(R Z7828 u118 118),Z4264,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1302,(R Z5232 u90 90),Z1302,Z1302⟩,⟨Z2312,(R (R Z6090 u70 70) u116 116),Z2312,Z2312⟩,⟨(R u63 Z3233 63),(R (R Z7112 u74 74) u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4696,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1546,Z5349,Z1546,Z1546⟩,⟨(R u108 Z2491 108),Z6312,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3495,(R Z7262 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4820 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1929 38),Z5496,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2770 38),Z6600,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3722,Z7614,Z3722,Z3722⟩⟩,⟨⟨(R u24 Z1080 24),Z5083,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5780 u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z3012,(R (R Z6975 u70 70) u92 92),Z3012,Z3012⟩,⟨Z4036,Z7734,Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4412 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5285,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2349,(R Z6131 u74 74),Z2349,Z2349⟩,⟨(R u127 Z3255 127),(R Z7136 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4758 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5396,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),Z6448,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3574,Z7322,Z3574,Z3574⟩⟩,⟨⟨Z913,Z4846,Z913,Z913⟩,⟨(R u38 Z1945 38),(R (R Z5544 u90 90) u100 100),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z2850 127),Z6672,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3773,(R Z7646 u92 92),Z3773,Z3773⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R Z5128 u100 100),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2131,Z5840,Z2131,Z2131⟩,⟨(R u127 Z3061 127),(R Z6995 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4192,Z7755,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z4512,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1470 u31 31),Z5308,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u38 Z2366 38),Z6194,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3272 63),(R Z7176 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z693,Z4781,Z693,Z693⟩,⟨Z1773,(R (R Z5421 u90 90) u100 100),Z1773,Z1773⟩,⟨(R (R Z2593 u116 116) u118 118),Z6535,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3620,(R Z7424 u92 92),Z3620,Z3620⟩⟩,⟨⟨Z967,Z4883,Z967,Z967⟩,⟨Z2019,(R Z5582 u90 90),Z2019,Z2019⟩,⟨Z2912,(R (R Z6891 u70 70) u74 74),Z2912,Z2912⟩,⟨Z3860,(R Z7674 u92 92),Z3860,Z3860⟩⟩,⟨⟨(R u32 (R u24 Z1191 24) 32),Z5184,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R Z2158 u44 44),Z5863,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3128 63),(R Z7018 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4240,(R Z7784 u116 116),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4648,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1502 32),Z5326,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2400 u102 102),(R Z6246 u92 92),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3395,(R (R Z7235 u92 92) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z737 15),Z4800,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5466 u100 100),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2669,(R Z6562 u118 118),Z2669,Z2669⟩,⟨Z3683,(R Z7569 u92 92),Z3683,Z3683⟩⟩,⟨⟨Z1051,Z5061,Z1051,Z1051⟩,⟨Z2040,(R Z5671 u100 100),Z2040,Z2040⟩,⟨Z2966,(R (R Z6920 u70 70) u92 92),Z2966,Z2966⟩,⟨Z3886,Z7696,Z3886,Z3886⟩⟩,⟨⟨(R Z1283 u90 90),Z5209,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2214 u44 44),(R Z6040 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3202,(R Z7049 u74 74),Z3202,Z3202⟩,⟨Z4296,(R Z7837 u116 116),Z4296,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4368,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1306,Z5243,Z1306,Z1306⟩,⟨Z2327,(R (R Z6096 u70 70) u118 118),Z2327,Z2327⟩,⟨(R u63 Z3238 63),(R (R Z7117 u74 74) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4710,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1550 u96 96),(R Z5374 u100 100),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2509 49),Z6408,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3505,(R Z7270 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4824 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1933 38),Z5503,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2814 63),(R Z6623 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3738,(R Z7627 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u24 Z1087 24),Z5087,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2081 u100 100),(R Z5785 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3016 u90 90),(R (R (R Z6980 u70 70) u92 92) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨Z4128,Z7740,Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4440,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1395 32),Z5293,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u38 Z2353 38),(R Z6155 u74 74),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3259 127),(R (R Z7150 u74 74) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4767,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5401,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6460 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3585,(R Z7339 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z939,(R Z4863 u100 100),Z939,Z939⟩,⟨Z1998,(R (R Z5550 u90 90) u100 100),Z1998,Z1998⟩,⟨(R u24 Z2866 24),(R Z6696 u118 118),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3813,(R Z7651 u92 92),Z3813,Z3813⟩⟩,⟨⟨(R u24 Z1130 24),(R Z5153 u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2136,Z5849,Z2136,Z2136⟩,⟨Z3071,(R Z7000 u70 70),Z3071,Z3071⟩,⟨(R Z4200 u90 90),(R Z7763 u116 116),(R Z4200 u90 90),(R Z4200 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4574 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1480,Z5312,Z1480,Z1480⟩,⟨Z2377,Z6200,Z2377,Z2377⟩,⟨(R u127 Z3292 127),(R Z7215 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u80 80),(R Z4785 u90 90),(R (R (R Z718 u70 70) u74 74) u80 80),(R (R (R Z718 u70 70) u74 74) u80 80)⟩,⟨Z1808,(R Z5428 u90 90),Z1808,Z1808⟩,⟨(R u49 Z2610 49),Z6540,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3641,(R (R Z7432 u92 92) u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u24 Z975 24),Z4889,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2027,(R Z5586 u90 90),Z2027,Z2027⟩,⟨(R u49 Z2932 49),(R (R Z6900 u70 70) u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3864,(R (R Z7682 u92 92) u116 116),Z3864,Z3864⟩⟩,⟨⟨(R u32 (R u24 Z1197 24) 32),Z5195,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u108 Z2164 108),Z5868,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3153 127),(R (R Z7031 u70 70) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4248,(R Z7801 u118 118),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4658,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1507,(R Z5332 u90 90),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6256,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3417,(R Z7245 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z750 79),Z4806,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1875 38),(R Z5471 u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2707 49),Z6567,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3697,(R Z7577 u92 92),Z3697,Z3697⟩⟩,⟨⟨Z1058,Z5069,Z1058,Z1058⟩,⟨(R u38 Z2044 38),(R Z5764 u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2977,(R (R Z6934 u70 70) u92 92),Z2977,Z2977⟩,⟨Z3986,(R Z7709 u116 116),Z3986,Z3986⟩⟩,⟨⟨Z1289,Z5215,Z1289,Z1289⟩,⟨Z2229,(R Z6062 u70 70),Z2229,Z2229⟩,⟨Z3213,(R (R Z7095 u74 74) u92 92),Z3213,Z3213⟩,⟨Z4304,(R (R Z7849 u116 116) u118 118),Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4392 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1311,Z5254,Z1311,Z1311⟩,⟨Z2338,(R Z6104 u74 74),Z2338,Z2338⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7127 u74 74),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z477,Z4724,Z477,Z477⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5379 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),Z6414,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3546,Z7279,Z3546,Z3546⟩⟩,⟨⟨Z886,Z4831,Z886,Z886⟩,⟨(R u38 Z1937 38),(R (R Z5511 u90 90) u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2829,Z6639,Z2829,Z2829⟩,⟨Z3760,(R Z7634 u92 92),Z3760,Z3760⟩⟩,⟨⟨(R u24 Z1091 24),Z5099,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2104,Z5819,Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R Z6984 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4152 u100 100),(R Z7745 u116 116),(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4460,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1405 32),Z5297,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2358,Z6170,Z2358,Z2358⟩,⟨Z3264,(R Z7159 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),Z4771,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5406,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2545 49),(R (R Z6486 u92 92) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3595,(R Z7359 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z949,(R Z4867 u100 100),Z949,Z949⟩,⟨Z2004,(R Z5569 u90 90),Z2004,Z2004⟩,⟨(R u24 Z2878 24),(R (R Z6703 u116 116) u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3830,(R Z7659 u92 92),Z3830,Z3830⟩⟩,⟨⟨(R Z1176 u88 88),Z5174,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,Z5854,Z2144,Z2144⟩,⟨(R Z3095 u44 44),(R Z7008 u70 70),(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨Z4208,(R Z7767 u116 116),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4588 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1493,(R Z5317 u100 100),Z1493,Z1493⟩,⟨Z2384,Z6219,Z2384,Z2384⟩,⟨(R u127 Z3298 127),Z7223,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u80 80),Z4792,(R (R (R Z723 u70 70) u74 74) u80 80),(R (R (R Z723 u70 70) u74 74) u80 80)⟩,⟨(R Z1815 u100 100),Z5437,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),Z6546,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3652,Z7452,Z3652,Z3652⟩⟩,⟨⟨(R u24 Z983 24),Z4893,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z2031 38),Z5635,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2947 113),(R Z6906 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3875,(R (R Z7686 u92 92) u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u24 Z1205 24),Z5201,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u108 Z2173 108),Z5915,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3165 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R Z4258 u90 90),(R Z7813 u118 118),(R Z4258 u90 90),(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4672,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1513 32),(R Z5337 u90 90),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6286 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3454,Z7249,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z760 15),Z4810,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),Z5485,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),Z6578,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3706,Z7590,Z3706,Z3706⟩⟩,⟨⟨Z1071,Z5073,Z1071,Z1071⟩,⟨Z2048,(R Z5771 u100 100),Z2048,Z2048⟩,⟨Z2989,(R (R Z6944 u70 70) u118 118),Z2989,Z2989⟩,⟨Z4000,(R Z7716 u118 118),Z4000,Z4000⟩⟩,⟨⟨Z1294,Z5220,Z1294,Z1294⟩,⟨(R u108 Z2274 108),(R Z6068 u70 70),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3222,(R Z7100 u74 74),Z3222,Z3222⟩,Z4312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4340,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1299,(R Z5228 u90 90),Z1299,Z1299⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6080 u70 70),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R Z3228 u118 118),(R (R Z7108 u74 74) u92 92),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u68 Z386 68),Z4688,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1534,Z5345,Z1534,Z1534⟩,⟨(R Z2477 u44 44),(R Z6302 u92 92),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3489,(R Z7255 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z4816 u90 90) u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1925 38),Z5491,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u38 Z2761 38),(R Z6595 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3718,Z7598,Z3718,Z3718⟩⟩,⟨⟨(R u24 Z1077 24),Z5080,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2065,(R Z5776 u100 100),Z2065,Z2065⟩,⟨Z3003,(R (R Z6972 u70 70) u92 92),Z3003,Z3003⟩,⟨Z4028,Z7729,Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4409 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1366 u31 31),(R Z5274 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2345,(R Z6127 u74 74),Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z7133 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4753,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5392,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6439 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3566,(R (R Z7290 u116 116) u118 118),Z3566,Z3566⟩⟩,⟨⟨Z903,(R Z4839 u100 100),Z903,Z903⟩,⟨(R u38 Z1942 38),(R Z5529 u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2846 127),(R Z6666 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3765,(R Z7643 u92 92),Z3765,Z3765⟩⟩,⟨⟨(R (R Z1123 u70 70) u88 88),(R Z5112 u90 90),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2121,Z5828,Z2121,Z2121⟩,⟨(R u127 Z3051 127),(R Z6991 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4184,(R Z7751 u116 116),Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4500,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1452,Z5305,Z1452,Z1452⟩,⟨(R u38 Z2363 38),(R Z6186 u92 92),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3269 63),(R (R (R Z7170 u74 74) u116 116) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z688,Z4778,Z688,Z688⟩,⟨Z1770,Z5416,Z1770,Z1770⟩,⟨(R u113 Z2575 113),Z6519,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3616,Z7413,Z3616,Z3616⟩⟩,⟨⟨Z964,Z4880,Z964,Z964⟩,⟨Z2013,(R Z5577 u90 90),Z2013,Z2013⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6712 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3854,(R (R Z7670 u92 92) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u32 (R u24 Z1187 24) 32),Z5180,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2155,Z5859,Z2155,Z2155⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7014 u70 70) u118 118),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,⟨Z4232,(R Z7780 u118 118),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4636,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1499,Z5323,Z1499,Z1499⟩,⟨(R Z2396 u102 102),(R Z6228 u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3324,(R Z7231 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),Z4797,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1830,Z5448,Z1830,Z1830⟩,⟨Z2665,(R Z6558 u116 116),Z2665,Z2665⟩,⟨Z3660,(R Z7487 u116 116),Z3660,Z3660⟩⟩,⟨⟨Z1023,Z5057,Z1023,Z1023⟩,⟨Z2036,Z5650,Z2036,Z2036⟩,⟨(R u113 Z2958 113),(R (R Z6914 u70 70) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3882,Z7693,Z3882,Z3882⟩⟩,⟨⟨Z1273,Z5206,Z1273,Z1273⟩,⟨Z2189,(R Z6035 u70 70),Z2189,Z2189⟩,⟨Z3198,(R Z7044 u74 74),Z3198,Z3198⟩,⟨Z4268,(R (R Z7830 u116 116) u118 118),Z4268,Z4268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4356,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1303,(R Z5233 u90 90),Z1303,Z1303⟩,⟨Z2318,(R (R Z6091 u70 70) u116 116),Z2318,Z2318⟩,⟨(R u63 Z3234 63),(R (R Z7114 u74 74) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4700,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5350,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u108 Z2492 108),Z6314,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3496,(R Z7263 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4821 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1930 38),Z5497,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2773 38),Z6607,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3724,(R Z7615 u116 116),Z3724,Z3724⟩⟩,⟨⟨Z1083,Z5084,Z1083,Z1083⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5781 u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z3013 u90 90),(R (R Z6976 u70 70) u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z4040,Z7737,Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4414 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1390 u75 75) u92 92),Z5289,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u38 Z2350 38),(R Z6136 u74 74),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3256 127),(R Z7138 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4760,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5398,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6452 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3575,(R Z7332 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R Z914 u90 90),(R Z4860 u100 100),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1946 38),(R (R Z5547 u90 90) u100 100),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u127 Z2852 127),(R Z6691 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,(R Z7648 u92 92),Z3774,Z3774⟩⟩,⟨⟨(R (R Z1127 u70 70) u118 118),Z5134,(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2133,Z5843,Z2133,Z2133⟩,⟨(R u127 Z3062 127),(R Z6997 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4194,(R Z7756 u116 116),Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4560 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1471 u31 31),Z5309,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2367,Z6195,Z2367,Z2367⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7185 u116 116),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z694,Z4782,Z694,Z694⟩,⟨Z1786,(R Z5423 u90 90),Z1786,Z1786⟩,⟨Z2594,Z6536,Z2594,Z2594⟩,⟨Z3632,(R Z7425 u92 92),Z3632,Z3632⟩⟩,⟨⟨Z969,Z4885,Z969,Z969⟩,⟨Z2022,(R Z5583 u90 90),Z2022,Z2022⟩,⟨(R u49 Z2920 49),(R (R Z6893 u70 70) u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3861,(R (R Z7675 u92 92) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R u24 Z1192 24),Z5190,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2159 u44 44),Z5864,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3140 63),(R (R Z7019 u70 70) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4242,Z7793,Z4242,Z4242⟩⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4652,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 Z1503 32),(R Z5327 u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2401,(R Z6248 u92 92),Z2401,Z2401⟩,⟨Z3397,(R (R Z7236 u92 92) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4801,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1871,(R Z5467 u100 100),Z1871,Z1871⟩,⟨Z2670,(R Z6563 u118 118),Z2670,Z2670⟩,⟨Z3684,(R Z7571 u92 92),Z3684,Z3684⟩⟩,⟨⟨Z1052,(R Z5063 u100 100),Z1052,Z1052⟩,⟨(R u38 Z2041 38),Z5693,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2968,(R Z6925 u70 70),Z2968,Z2968⟩,⟨(R Z3918 u90 90),(R Z7703 u118 118),(R Z3918 u90 90),(R Z3918 u90 90)⟩⟩,⟨⟨(R Z1285 u90 90),Z5210,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2217 108),(R Z6050 u70 70),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3203,(R (R Z7050 u74 74) u116 116),Z3203,Z3203⟩,⟨Z4298,(R Z7838 u118 118),Z4298,Z4298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4372 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1307,Z5244,Z1307,Z1307⟩,⟨Z2329,(R Z6099 u70 70),Z2329,Z2329⟩,⟨(R u63 Z3239 63),(R Z7118 u74 74),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4712,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5375 u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2515 49),Z6410,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3517,(R Z7275 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4825 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1934 38),Z5505,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2815 63),(R Z6624 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3756,Z7629,Z3756,Z3756⟩⟩,⟨⟨(R u24 Z1088 24),Z5090,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5786 u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z3017 u90 90),(R (R Z6981 u70 70) u92 92),(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨(R Z4136 u90 90),Z7741,(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4444,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1398,Z5294,Z1398,Z1398⟩,⟨Z2355,(R (R Z6163 u74 74) u118 118),Z2355,Z2355⟩,⟨(R u127 Z3260 127),(R (R Z7155 u74 74) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4768,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,Z5402,Z1712,Z1712⟩,⟨Z2541,(R Z6464 u92 92),Z2541,Z2541⟩,⟨Z3589,(R (R Z7340 u92 92) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z940,(R Z4864 u100 100),Z940,Z940⟩,⟨Z1999,(R Z5561 u90 90),Z1999,Z1999⟩,⟨Z2871,Z6699,Z2871,Z2871⟩,⟨Z3821,(R Z7653 u92 92),Z3821,Z3821⟩⟩,⟨⟨Z1167,(R Z5154 u100 100),Z1167,Z1167⟩,⟨Z2141,Z5850,Z2141,Z2141⟩,⟨Z3086,(R Z7002 u70 70),Z3086,Z3086⟩,⟨Z4202,(R Z7764 u118 118),Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4576 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1481,(R Z5313 u90 90),Z1481,Z1481⟩,⟨Z2378,Z6203,Z2378,Z2378⟩,⟨(R u127 Z3293 127),Z7216,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u80 80),Z4786,(R (R (R Z719 u70 70) u74 74) u80 80),(R (R (R Z719 u70 70) u74 74) u80 80)⟩,⟨(R Z1812 u100 100),(R Z5429 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z6542,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3642,(R Z7442 u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u24 Z977 24),Z4890,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2028,(R Z5613 u100 100),Z2028,Z2028⟩,⟨(R u113 Z2940 113),(R Z6901 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3866,(R (R Z7683 u92 92) u118 118),Z3866,Z3866⟩⟩,⟨⟨(R u32 (R u24 Z1199 24) 32),Z5196,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u108 Z2165 108),Z5872,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3154 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4254,(R Z7806 u118 118),Z4254,Z4254⟩⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4660,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1510,(R Z5333 u90 90),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6260,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3418,(R Z7246 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z754 79),Z4807,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1879 38),(R Z5472 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2719 49),Z6568,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3699,Z7587,Z3699,Z3699⟩⟩,⟨⟨Z1063,Z5070,Z1063,Z1063⟩,⟨(R u38 Z2045 38),(R Z5765 u100 100),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2978,(R Z6935 u70 70),Z2978,Z2978⟩,⟨Z3988,(R Z7710 u118 118),Z3988,Z3988⟩⟩,⟨⟨Z1290,Z5216,Z1290,Z1290⟩,⟨(R Z2241 u75 75),(R Z6063 u70 70),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3215,(R Z7096 u74 74),Z3215,Z3215⟩,⟨Z4306,(R Z7850 u116 116),Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4396 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,Z5255,Z1341,Z1341⟩,⟨Z2341,(R Z6106 u74 74),Z2341,Z2341⟩,⟨(R u127 Z3248 127),(R Z7128 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z478,Z4728,Z478,Z478⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5380 u100 100),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2527 113),Z6416,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3553,(R Z7280 u116 116),Z3553,Z3553⟩⟩,⟨⟨Z887,Z4832,Z887,Z887⟩,⟨(R u38 Z1938 38),(R Z5514 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2834 127),(R Z6647 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3761,(R Z7636 u92 92),Z3761,Z3761⟩⟩,⟨⟨(R u24 Z1092 24),Z5101,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2108,Z5820,Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R Z6985 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4164,(R Z7746 u118 118),Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4464,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1407 32),Z5300,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u38 Z2359 38),Z6172,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3265 63),(R (R Z7160 u74 74) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4772,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5408,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2546 49),(R (R Z6488 u92 92) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3596,(R Z7367 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z950,Z4876,Z950,Z950⟩,⟨Z2006,(R Z5570 u90 90),Z2006,Z2006⟩,⟨Z2880,(R (R Z6704 u116 116) u118 118),Z2880,Z2880⟩,⟨Z3831,(R Z7660 u92 92),Z3831,Z3831⟩⟩,⟨⟨(R Z1177 u88 88),Z5175,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,Z5855,Z2145,Z2145⟩,⟨(R Z3096 u44 44),(R Z7009 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R Z4214 u100 100),(R Z7768 u118 118),(R Z4214 u100 100),(R Z4214 u100 100)⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),Z4624,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1494,Z5319,Z1494,Z1494⟩,⟨Z2386,Z6220,Z2386,Z2386⟩,⟨(R Z3316 u96 96),(R Z7225 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z727 15),Z4793,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,Z5440,Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6547,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3653,Z7454,Z3653,Z3653⟩⟩,⟨⟨Z985,Z4894,Z985,Z985⟩,⟨(R u38 Z2032 38),Z5636,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2952 113),(R Z6907 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3878,(R (R Z7687 u92 92) u118 118),Z3878,Z3878⟩⟩,⟨⟨Z1235,Z5202,Z1235,Z1235⟩,⟨(R u108 Z2174 108),(R Z5947 u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3166 127),(R Z7040 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4259 u90 90),(R (R Z7815 u116 116) u118 118),(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨Z349,Z4676,Z349,Z349⟩,⟨(R u32 Z1514 32),(R Z5338 u90 90),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6288 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,Z7250,Z3456,Z3456⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4811,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1919 u102 102),Z5486,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),Z6580,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3708,Z7593,Z3708,Z3708⟩⟩,⟨⟨Z1072,(R Z5074 u90 90),Z1072,Z1072⟩,⟨Z2049,(R Z5772 u100 100),Z2049,Z2049⟩,⟨Z2990,(R Z6961 u70 70),Z2990,Z2990⟩,⟨Z4004,Z7717,Z4004,Z4004⟩⟩,⟨⟨Z1295,Z5221,Z1295,Z1295⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6071 u70 70),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3224 u118 118),(R Z7103 u74 74),(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R Z4316 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1300,(R Z5229 u90 90),Z1300,Z1300⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6087 u70 70),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3229 u118 118),(R (R Z7109 u74 74) u92 92),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4692,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1535,Z5346,Z1535,Z1535⟩,⟨Z2478,Z6310,Z2478,Z2478⟩,⟨Z3491,Z7256,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4818 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1927 38),Z5492,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2767 38),(R Z6596 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3719,Z7601,Z3719,Z3719⟩⟩,⟨⟨(R u24 Z1078 24),Z5081,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2066,(R Z5777 u100 100),Z2066,Z2066⟩,⟨Z3005,(R (R Z6973 u70 70) u92 92),Z3005,Z3005⟩,⟨Z4032,(R (R Z7730 u116 116) u118 118),Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4410 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1367 u31 31),(R Z5275 u100 100),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2347,(R Z6128 u74 74),Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R (R Z7134 u74 74) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,(R Z4754 u90 90),Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5393,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6442 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3569,(R Z7291 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R Z911 u90 90),Z4841,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u38 Z1943 38),(R Z5530 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2847 127),(R Z6667 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3769,(R Z7644 u92 92),Z3769,Z3769⟩⟩,⟨⟨(R (R Z1124 u88 88) u118 118),(R Z5113 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2125,Z5832,Z2125,Z2125⟩,⟨(R u127 Z3056 127),(R Z6993 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4188,(R Z7752 u118 118),Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z4504,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R Z1468 u31 31),Z5306,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2364,(R Z6188 u92 92),Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R (R Z7171 u74 74) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z689,Z4779,Z689,Z689⟩,⟨Z1771,Z5417,Z1771,Z1771⟩,⟨(R u113 Z2576 113),Z6532,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3618,Z7419,Z3618,Z3618⟩⟩,⟨⟨Z965,Z4881,Z965,Z965⟩,⟨Z2015,(R Z5579 u90 90),Z2015,Z2015⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R (R Z6889 u70 70) u74 74) u92 92),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3858,(R (R Z7671 u92 92) u118 118),Z3858,Z3858⟩⟩,⟨⟨(R u24 Z1189 24),Z5182,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2156,Z5860,Z2156,Z2156⟩,⟨Z3124,(R Z7015 u70 70),Z3124,Z3124⟩,⟨Z4236,Z7781,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4640,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1500,Z5324,Z1500,Z1500⟩,⟨(R Z2398 u102 102),Z6232,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3325,(R Z7232 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z734 15),Z4798,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5451,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨Z2666,(R Z6559 u116 116),Z2666,Z2666⟩,⟨Z3672,(R Z7567 u92 92),Z3672,Z3672⟩⟩,⟨⟨Z1046,Z5058,Z1046,Z1046⟩,⟨Z2037,(R Z5668 u100 100),Z2037,Z2037⟩,⟨Z2961,(R (R Z6915 u70 70) u118 118),Z2961,Z2961⟩,⟨Z3883,(R Z7694 u116 116),Z3883,Z3883⟩⟩,⟨⟨Z1274,Z5207,Z1274,Z1274⟩,⟨(R Z2210 u44 44),(R Z6036 u70 70),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3200,(R Z7046 u74 74),Z3200,Z3200⟩,⟨Z4288,(R Z7831 u116 116),Z4288,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4360,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1304,(R Z5237 u100 100),Z1304,Z1304⟩,⟨Z2319,(R (R Z6092 u70 70) u116 116),Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R (R (R Z7115 u74 74) u92 92) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4704,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5360,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u108 Z2497 108),Z6348,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3498,Z7264,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4822 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1931 38),Z5498,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2775,Z6616,Z2775,Z2775⟩,⟨Z3733,Z7617,Z3733,Z3733⟩⟩,⟨⟨Z1085,Z5085,Z1085,Z1085⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5783 u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z3014 u90 90),(R (R Z6978 u70 70) u92 92),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z4044,(R Z7738 u116 116),Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4416 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5290,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2351,(R Z6139 u74 74),Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R Z7141 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4762,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5399,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6454 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3578,(R Z7333 u92 92),Z3578,Z3578⟩⟩,⟨⟨(R Z915 u90 90),(R Z4861 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1950 38),(R (R Z5548 u90 90) u100 100),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2855,(R Z6692 u116 116),Z2855,Z2855⟩,⟨Z3793,(R (R Z7649 u92 92) u116 116),Z3793,Z3793⟩⟩,⟨⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z5135,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2134,Z5844,Z2134,Z2134⟩,⟨(R u127 Z3063 127),(R (R Z6998 u70 70) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4196,(R Z7757 u118 118),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4568 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1478,Z5310,Z1478,Z1478⟩,⟨(R u38 Z2368 38),Z6196,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7186 u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z695,Z4783,Z695,Z695⟩,⟨Z1789,(R Z5424 u90 90),Z1789,Z1789⟩,⟨(R u49 Z2597 49),Z6538,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3637,(R Z7427 u92 92),Z3637,Z3637⟩⟩,⟨⟨Z970,Z4886,Z970,Z970⟩,⟨Z2024,(R Z5584 u90 90),Z2024,Z2024⟩,⟨(R u49 Z2921 49),(R (R Z6894 u70 70) u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3862,(R (R Z7676 u92 92) u118 118),Z3862,Z3862⟩⟩,⟨⟨(R u32 (R u24 Z1193 24) 32),Z5193,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R Z2162 u44 44),Z5865,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3151 127),(R (R Z7020 u70 70) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4244,(R Z7795 u116 116),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4656,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1504 32),(R Z5328 u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6254,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3399,(R Z7237 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z748 79),(R Z4803 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1873 38),(R Z5469 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2671,(R Z6564 u118 118),Z2671,Z2671⟩,⟨Z3686,(R (R Z7575 u92 92) u116 116),Z3686,Z3686⟩⟩,⟨⟨Z1053,Z5066,Z1053,Z1053⟩,⟨(R u38 Z2042 38),Z5694,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2971,(R (R Z6929 u70 70) u116 116),Z2971,Z2971⟩,⟨Z3980,Z7705,Z3980,Z3980⟩⟩,⟨⟨(R Z1286 u90 90),(R Z5212 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2218 108),(R (R Z6054 u70 70) u92 92),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3209,(R (R Z7051 u74 74) u118 118),Z3209,Z3209⟩,⟨Z4300,Z7839,Z4300,Z4300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4376 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1308,Z5245,Z1308,Z1308⟩,⟨Z2330,(R Z6100 u70 70),Z2330,Z2330⟩,⟨(R u63 Z3241 63),(R Z7124 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4716,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5376 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),Z6411,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3519,(R Z7276 u118 118),Z3519,Z3519⟩⟩,⟨⟨Z864,(R Z4828 u100 100),Z864,Z864⟩,⟨(R u38 Z1935 38),Z5506,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2823 63),Z6628,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3758,(R Z7632 u118 118),Z3758,Z3758⟩⟩,⟨⟨(R u24 Z1089 24),Z5095,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2083,(R Z5787 u100 100),Z2083,Z2083⟩,⟨Z3018,(R Z6982 u70 70),Z3018,Z3018⟩,⟨Z4140,Z7742,Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4452,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1399 32),Z5295,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u38 Z2356 38),(R (R Z6164 u74 74) u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3261 127),(R (R Z7156 u74 74) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4769,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1723 38),Z5403,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2542 49),(R Z6472 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3591,(R (R Z7341 u92 92) u118 118),Z3591,Z3591⟩⟩,⟨⟨Z941,(R Z4865 u100 100),Z941,Z941⟩,⟨Z2001,(R Z5563 u90 90),Z2001,Z2001⟩,⟨(R u24 Z2872 24),Z6700,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3823,(R (R Z7657 u92 92) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z1168,(R Z5156 u100 100),Z1168,Z1168⟩,⟨Z2142,Z5851,Z2142,Z2142⟩,⟨(R Z3092 u44 44),(R (R Z7006 u70 70) u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨Z4204,Z7765,Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4580 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1482,Z5314,Z1482,Z1482⟩,⟨Z2380,Z6210,Z2380,Z2380⟩,⟨(R u127 Z3295 127),Z7217,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4789 u100 100),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R Z1813 u100 100),Z5435,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),Z6543,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3644,Z7443,Z3644,Z3644⟩⟩,⟨⟨Z979,Z4891,Z979,Z979⟩,⟨Z2029,(R Z5614 u100 100),Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R Z6902 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3868,(R Z7684 u92 92),Z3868,Z3868⟩⟩,⟨⟨(R u32 (R u24 Z1200 24) 32),(R Z5198 u100 100),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2168,(R Z5883 u74 74),Z2168,Z2168⟩,⟨(R u127 Z3162 127),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4256,Z7807,Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4664,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1511 32),(R Z5334 u90 90),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6268,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3420,Z7247,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z755 79),Z4808,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,Z5481,Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z6570,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,Z7588,Z3703,Z3703⟩⟩,⟨⟨Z1064,Z5071,Z1064,Z1064⟩,⟨(R u38 Z2046 38),(R Z5768 u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2981,(R Z6936 u70 70),Z2981,Z2981⟩,⟨Z3992,Z7711,Z3992,Z3992⟩⟩,⟨⟨Z1291,Z5218,Z1291,Z1291⟩,⟨(R u108 Z2269 108),(R Z6064 u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3216,(R Z7097 u74 74),Z3216,Z3216⟩,⟨Z4308,(R Z7851 u118 118),Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4400 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1343,Z5256,Z1343,Z1343⟩,⟨Z2342,(R Z6108 u74 74),Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z7129 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4732,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z5381 u100 100),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u113 Z2528 113),Z6424,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3555,Z7282,Z3555,Z3555⟩⟩,⟨⟨Z888,Z4835,Z888,Z888⟩,⟨(R u38 Z1939 38),(R Z5518 u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2837 127),Z6652,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3762,(R (R Z7640 u92 92) u116 116),Z3762,Z3762⟩⟩,⟨⟨Z1095,(R Z5103 u90 90),Z1095,Z1095⟩,⟨Z2110,Z5823,Z2110,Z2110⟩,⟨(R u127 Z3045 127),(R Z6988 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4168,Z7747,Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4476 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1409,Z5301,Z1409,Z1409⟩,⟨Z2360,Z6174,Z2360,Z2360⟩,⟨(R u63 Z3266 63),(R Z7162 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4774 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5409,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2549 49),(R Z6492 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3613,(R Z7374 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z951,Z4877,Z951,Z951⟩,⟨Z2007,(R Z5573 u90 90),Z2007,Z2007⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6706 u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3842,(R Z7663 u92 92),Z3842,Z3842⟩⟩,⟨⟨(R Z1179 u88 88),Z5177,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,Z5856,Z2146,Z2146⟩,⟨(R Z3097 u44 44),(R Z7010 u70 70),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨(R Z4216 u100 100),Z7769,(R Z4216 u100 100),(R Z4216 u100 100)⟩⟩⟩,⟨⟨⟨(R u38 Z263 38),Z4628,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1495,Z5320,Z1495,Z1495⟩,⟨Z2390,(R Z6222 u116 116),Z2390,Z2390⟩,⟨Z3317,(R Z7227 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),Z4794,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1819,Z5441,Z1819,Z1819⟩,⟨(R Z2645 u116 116),Z6548,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3654,Z7460,Z3654,Z3654⟩⟩,⟨⟨(R u24 Z988 24),Z4898,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z2033 38),Z5638,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2953 113),(R Z6908 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3879,Z7689,Z3879,Z3879⟩⟩,⟨⟨Z1236,Z5203,Z1236,Z1236⟩,⟨(R u108 Z2176 108),(R (R Z6031 u70 70) u74 74),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3175,(R (R Z7041 u74 74) u92 92),Z3175,Z3175⟩,⟨(R Z4260 u90 90),(R Z7817 u118 118),(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨Z353,Z4678,Z353,Z353⟩,⟨(R u32 Z1515 32),(R Z5339 u90 90),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2454,Z6290,Z2454,Z2454⟩,⟨Z3458,Z7251,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z762 15),Z4812,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),Z5487,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),Z6588,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3710,(R Z7594 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z1074,Z5075,Z1074,Z1074⟩,⟨Z2050,(R Z5773 u100 100),Z2050,Z2050⟩,⟨Z2992,(R Z6964 u70 70),Z2992,Z2992⟩,⟨(R Z4012 u100 100),Z7719,(R Z4012 u100 100),(R Z4012 u100 100)⟩⟩,⟨⟨Z1296,(R Z5222 u90 90),Z1296,Z1296⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6072 u70 70),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3225 u118 118),(R (R Z7104 u74 74) u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4348,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1301,(R Z5231 u90 90),Z1301,Z1301⟩,⟨Z2295,(R Z6088 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R (R Z7111 u74 74) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z406,Z4693,Z406,Z406⟩,⟨Z1536,Z5347,Z1536,Z1536⟩,⟨(R Z2479 u44 44),Z6311,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3493,Z7258,Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4819 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1928 38),Z5493,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2769 38),Z6598,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3721,Z7608,Z3721,Z3721⟩⟩,⟨⟨(R u24 Z1079 24),Z5082,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2076,(R Z5779 u100 100),Z2076,Z2076⟩,⟨Z3008,(R (R Z6974 u70 70) u92 92),Z3008,Z3008⟩,⟨Z4034,(R Z7732 u118 118),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4411 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1382,(R Z5276 u100 100),Z1382,Z1382⟩,⟨Z2348,(R Z6130 u74 74),Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R (R Z7135 u74 74) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4756,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5394,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),(R Z6443 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3572,(R Z7292 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R Z912 u90 90),Z4843,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1944 38),(R Z5531 u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2849 127),(R Z6668 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3771,(R Z7645 u92 92),Z3771,Z3771⟩⟩,⟨⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R Z5114 u90 90),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2130,Z5839,Z2130,Z2130⟩,⟨(R u127 Z3057 127),(R Z6994 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4190,Z7753,Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z4508,(R u76 (R u68 Z184 68) 76),(R u76 (R u68 Z184 68) 76)⟩,⟨(R Z1469 u31 31),Z5307,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u38 Z2365 38),Z6192,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7172 u74 74) u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z692,Z4780,Z692,Z692⟩,⟨Z1772,(R Z5418 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2577 113),Z6534,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3619,(R Z7423 u92 92),Z3619,Z3619⟩⟩,⟨⟨Z966,Z4882,Z966,Z966⟩,⟨Z2016,(R Z5581 u90 90),Z2016,Z2016⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R Z6890 u70 70) u74 74),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3859,(R Z7672 u92 92),Z3859,Z3859⟩⟩,⟨⟨(R u32 (R u24 Z1190 24) 32),Z5183,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R Z2157 u44 44),Z5862,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3127 63),(R Z7016 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4238,Z7783,Z4238,Z4238⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4644,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1501 32),Z5325,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2399 u102 102),Z6242,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3327,(R Z7234 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),(R Z4799 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5465 u100 100),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2667,(R Z6560 u116 116),Z2667,Z2667⟩,⟨Z3680,(R Z7568 u92 92),Z3680,Z3680⟩⟩,⟨⟨Z1048,(R Z5059 u90 90),Z1048,Z1048⟩,⟨Z2039,(R Z5669 u100 100),Z2039,Z2039⟩,⟨Z2965,(R Z6916 u70 70),Z2965,Z2965⟩,⟨Z3885,(R Z7695 u118 118),Z3885,Z3885⟩⟩,⟨⟨(R Z1282 u90 90),(R Z5208 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2212 u44 44),(R Z6039 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3201,(R Z7047 u74 74),Z3201,Z3201⟩,⟨Z4292,(R Z7832 u118 118),Z4292,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4364,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1305,Z5240,Z1305,Z1305⟩,⟨Z2326,(R (R Z6095 u70 70) u118 118),Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R (R (R Z7116 u74 74) u92 92) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4708,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5362,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2504 u80 80),(R Z6404 u92 92),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3500,(R Z7269 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4823 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1932 38),Z5500,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2806,(R Z6620 u116 116),Z2806,Z2806⟩,⟨Z3735,Z7619,Z3735,Z3735⟩⟩,⟨⟨Z1086,Z5086,Z1086,Z1086⟩,⟨(R Z2080 u102 102),(R Z5784 u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z3015 u90 90),(R (R (R Z6979 u70 70) u92 92) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z4124,(R Z7739 u118 118),Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4420 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1393 u75 75),Z5292,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2352,(R Z6144 u74 74),Z2352,Z2352⟩,⟨(R u127 Z3258 127),(R (R Z7142 u74 74) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4765,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5400,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2539 113),(R Z6456 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3579,(R Z7336 u92 92),Z3579,Z3579⟩⟩,⟨⟨Z917,(R Z4862 u100 100),Z917,Z917⟩,⟨Z1977,(R (R Z5549 u90 90) u100 100),Z1977,Z1977⟩,⟨Z2859,(R Z6695 u118 118),Z2859,Z2859⟩,⟨Z3794,(R (R Z7650 u92 92) u118 118),Z3794,Z3794⟩⟩,⟨⟨Z1129,Z5137,Z1129,Z1129⟩,⟨Z2135,Z5847,Z2135,Z2135⟩,⟨Z3068,(R (R Z6999 u70 70) u118 118),Z3068,Z3068⟩,⟨(R Z4198 u90 90),Z7758,(R Z4198 u90 90),(R Z4198 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4572 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1479,Z5311,Z1479,Z1479⟩,⟨Z2375,Z6198,Z2375,Z2375⟩,⟨(R u127 Z3291 127),(R Z7200 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z707,Z4784,Z707,Z707⟩,⟨Z1791,(R Z5425 u90 90),Z1791,Z1791⟩,⟨(R u49 Z2598 49),Z6539,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3639,(R (R Z7431 u92 92) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u24 Z971 24),Z4888,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2025,(R Z5585 u90 90),Z2025,Z2025⟩,⟨(R u49 Z2926 49),(R (R (R Z6899 u70 70) u74 74) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3863,(R Z7677 u92 92),Z3863,Z3863⟩⟩,⟨⟨(R u32 (R u24 Z1196 24) 32),(R Z5194 u90 90),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u108 Z2163 108),Z5866,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3152 127),(R Z7021 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z4246,(R Z7800 u116 116),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4657,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1506,(R (R Z5330 u90 90) u100 100),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6255,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3412,Z7241,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z749 79),Z4805,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1874 38),(R Z5470 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2701 49),Z6566,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3691,(R (R Z7576 u92 92) u118 118),Z3691,Z3691⟩⟩,⟨⟨Z1057,Z5068,Z1057,Z1057⟩,⟨(R u38 Z2043 38),(R Z5762 u100 100),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2976,(R (R Z6930 u70 70) u118 118),Z2976,Z2976⟩,⟨Z3984,Z7708,Z3984,Z3984⟩⟩,⟨⟨Z1287,Z5214,Z1287,Z1287⟩,⟨(R u108 Z2223 108),(R (R Z6056 u70 70) u92 92),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3210,(R Z7052 u74 74),Z3210,Z3210⟩,⟨Z4302,(R Z7842 u118 118),Z4302,Z4302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4384 u90 90) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1310,(R Z5248 u100 100),Z1310,Z1310⟩,⟨Z2331,(R Z6102 u74 74),Z2331,Z2331⟩,⟨(R u63 Z3242 63),(R (R Z7126 u74 74) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z466,Z4720,Z466,Z466⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5378 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),Z6412,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3525,Z7277,Z3525,Z3525⟩⟩,⟨⟨Z885,Z4830,Z885,Z885⟩,⟨(R u38 Z1936 38),Z5507,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2826 63),Z6632,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3759,(R Z7633 u92 92),Z3759,Z3759⟩⟩,⟨⟨(R u24 Z1090 24),Z5096,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2084,(R Z5788 u100 100),Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R Z6983 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4144,Z7744,Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4456,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1401 32),Z5296,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u38 Z2357 38),(R Z6168 u74 74),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3263 127),(R Z7157 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4770 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1736,Z5405,Z1736,Z1736⟩,⟨(R u49 Z2544 49),(R (R Z6482 u92 92) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3593,Z7355,Z3593,Z3593⟩⟩,⟨⟨Z948,(R Z4866 u100 100),Z948,Z948⟩,⟨Z2002,(R Z5564 u90 90),Z2002,Z2002⟩,⟨(R u24 Z2875 24),(R (R Z6702 u116 116) u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3828,(R (R Z7658 u92 92) u118 118),Z3828,Z3828⟩⟩,⟨⟨Z1171,Z5173,Z1171,Z1171⟩,⟨Z2143,Z5853,Z2143,Z2143⟩,⟨(R Z3094 u44 44),(R (R Z7007 u70 70) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z4206,(R (R Z7766 u116 116) u118 118),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4584 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1490,Z5315,Z1490,Z1490⟩,⟨Z2381,Z6212,Z2381,Z2381⟩,⟨(R u127 Z3296 127),Z7220,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4791,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R Z1814 u100 100),Z5436,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),Z6544,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3649,Z7446,Z3649,Z3649⟩⟩,⟨⟨(R u24 Z981 24),Z4892,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2030,(R Z5615 u100 100),Z2030,Z2030⟩,⟨(R u113 Z2946 113),(R (R Z6905 u70 70) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3874,(R (R (R Z7685 u92 92) u116 116) u118 118),Z3874,Z3874⟩⟩,⟨⟨(R u32 (R u24 Z1202 24) 32),Z5200,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2170,Z5903,Z2170,Z2170⟩,⟨(R u127 Z3164 127),(R (R Z7035 u70 70) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R Z4257 u90 90),(R Z7812 u116 116),(R Z4257 u90 90),(R Z4257 u90 90)⟩⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4668,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 Z1512 32),(R Z5335 u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6282 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,Z7248,Z3452,Z3452⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),Z4809,(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨Z1912,Z5482,Z1912,Z1912⟩,⟨(R u113 Z2739 113),Z6576,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3704,Z7589,Z3704,Z3704⟩⟩,⟨⟨Z1070,Z5072,Z1070,Z1070⟩,⟨Z2047,(R Z5770 u100 100),Z2047,Z2047⟩,⟨Z2984,(R (R Z6943 u70 70) u116 116),Z2984,Z2984⟩,⟨(R Z3996 u90 90),(R Z7715 u116 116),(R Z3996 u90 90),(R Z3996 u90 90)⟩⟩,⟨⟨Z1292,Z5219,Z1292,Z1292⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6067 u70 70),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3219,(R Z7098 u74 74),Z3219,Z3219⟩,⟨Z4310,(R (R Z7852 u116 116) u118 118),Z4310,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4404 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1363 u31 31),(R Z5270 u100 100),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2343,(R (R Z6122 u74 74) u92 92),Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z7130 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4751,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u32 (R u24 Z1624 24) 32),Z5390,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u113 Z2529 113),Z6436,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3559,(R Z7287 u116 116),Z3559,Z3559⟩⟩,⟨⟨Z889,Z4836,Z889,Z889⟩,⟨(R u38 Z1940 38),(R (R Z5522 u90 90) u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2840 127),Z6659,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,(R (R Z7641 u92 92) u118 118),Z3763,Z3763⟩⟩,⟨⟨Z1096,(R (R Z5105 u90 90) u100 100),Z1096,Z1096⟩,⟨Z2112,Z5824,Z2112,Z2112⟩,⟨(R u127 Z3049 127),(R (R Z6989 u70 70) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4176,Z7748,Z4176,Z4176⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z4484,(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨(R u32 Z1412 32),Z5303,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2361,Z6182,Z2361,Z2361⟩,⟨(R u63 Z3267 63),(R (R Z7167 u74 74) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z669,Z4776,Z669,Z669⟩,⟨(R Z1762 u100 100),Z5412,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2550 49),Z6494,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3614,(R Z7380 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z952,Z4878,Z952,Z952⟩,⟨Z2009,(R Z5574 u90 90),Z2009,Z2009⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6710 u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3847,(R (R Z7665 u92 92) u118 118),Z3847,Z3847⟩⟩,⟨⟨(R Z1180 u88 88),Z5178,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2153,Z5857,Z2153,Z2153⟩,⟨(R u108 Z3100 108),(R Z7012 u70 70),(R u108 Z3100 108),(R u108 Z3100 108)⟩,⟨Z4224,Z7770,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4632,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1496,Z5321,Z1496,Z1496⟩,⟨Z2393,(R Z6226 u118 118),Z2393,Z2393⟩,⟨Z3318,(R Z7228 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),Z4795,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1821,Z5442,Z1821,Z1821⟩,⟨Z2657,Z6555,Z2657,Z2657⟩,⟨Z3656,(R Z7471 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u68 Z999 68),Z4901,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u38 Z2034 38),Z5639,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2955 113),(R Z6909 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3880,Z7690,Z3880,Z3880⟩⟩,⟨⟨Z1259,Z5204,Z1259,Z1259⟩,⟨Z2179,(R (R Z6032 u70 70) u74 74),Z2179,Z2179⟩,⟨Z3177,(R Z7042 u74 74),Z3177,Z3177⟩,⟨Z4262,Z7822,Z4262,Z4262⟩⟩⟩,⟨⟨⟨(R u24 Z369 24),Z4680,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u32 Z1516 32),(R Z5342 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2475 u44 44),Z6292,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3465,Z7253,Z3465,Z3465⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4813 u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1922 u102 102),Z5488,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2750 u118 118),(R Z6591 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3715,(R Z7595 u118 118),Z3715,Z3715⟩⟩,⟨⟨Z1075,Z5076,Z1075,Z1075⟩,⟨Z2055,(R Z5774 u100 100),Z2055,Z2055⟩,⟨Z2997,(R Z6970 u70 70),Z2997,Z2997⟩,⟨Z4020,(R Z7727 u116 116),Z4020,Z4020⟩⟩,⟨⟨Z1297,(R Z5223 u90 90),Z1297,Z1297⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6075 u70 70),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3226,(R (R Z7105 u74 74) u118 118),Z3226,Z3226⟩,Z4324⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28079 ok28079)
