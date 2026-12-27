import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s29715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 9298239987019668127816) (lf 1400995) (lf 1400995)) (node (lf 15839371466) (lf 1098953083654012936) (lf 15839371466) (lf 15839371466)) (node (lf 7986896947) (lf 8707709972986590625834) (lf 7986896947) (lf 7986896947))) (node (node (lf 110510650499207) (lf 13423370312) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174669969) (lf 122608834625548) (lf 16174669969) (lf 16174669969)) (node (lf 16711950489) (lf 1098969576328445964) (lf 16711950489) (lf 16711950489)) (node (lf 8255332443) (lf 8560181066288524214332) (lf 8255332443) (lf 8255332443))) (node (node (lf 5570256915) (lf 900805692213264412) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 12819152934) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 6936777493816350752788) (lf 1990819) (lf 1990819)) (lf 17249050873)) (node (node (lf 14698127515) (lf 102266258800686) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 1098986074036666436) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 1062950674377408548) (lf 15906726091) (lf 15906726091)) (lf 3440943))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 1368201) (lf 9298276025712291807322) (lf 1368201) (lf 1368201)) (node (lf 12470404365078690807826) (lf 8560117987306438590472) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389599349) (lf 846774592655032370) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476787339) (lf 16912769148) (lf 11476787339) (lf 11476787339)) (node (lf 4094107699) (lf 1004400583371014164) (lf 4094107699) (lf 4094107699)) (node (lf 68725987057755) (lf 882806686598234124) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 134153572876356) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268876947) (lf 8043681221830785957916) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150619963546) (lf 1004403883919212594) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443613413) (lf 107762072190996) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 103914386186389) (lf 9150503894947532996662) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466157489704943750) (lf 1099000918181838922) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623630434348) (lf 1044943972181000228) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715851) (lf 860280996443275272) (lf 129204361715851) (lf 129204361715851)) (node (lf 1613973) (lf 129751499767816) (lf 1613973) (lf 1613973)) (node (lf 16712130803) (lf 846777891189915704) (lf 16712130803) (lf 16712130803))) (node (node (lf 81000834017453136196747268) (lf 119856431841296) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4093943829) (lf 105014769303588) (lf 4093943829) (lf 4093943829)) (node (lf 778319) (lf 107758314094604) (lf 778319) (lf 778319)) (node (lf 9445872513900345131196) (lf 15570108508) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282159251) (lf 9298239962830412316700) (lf 12282159251) (lf 12282159251)) (node (lf 138551150198940) (lf 860290895269298232) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911015) (lf 9003056024455457079316) (lf 16040911015) (lf 16040911015)) (lf 3424537)) (node (node (lf 1319055) (lf 138551887888456) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 1099000918718709842) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 6936741474914936373286) (lf 1957999) (lf 1957999)) (lf 3457359))) (node (node (node (lf 13355835527) (lf 100066497314860) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856059404) (lf 105012488011784) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 2040023) (lf 93461307228172) (lf 2040023) (lf 2040023)) (node (lf 136905775554793) (lf 12348784696) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7600842263877932630150) (lf 95667712540696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 778276) (lf 135801968418983) (lf 135801968418983)) (node (lf 843843) (lf 801722100888141844) (lf 843843) (lf 843843)) (lf 2056439)) (node (node (lf 10268893321) (lf 1008916274136809516) (lf 10268893321) (lf 10268893321)) (node (lf 1663171) (lf 891817742196850748) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 1098971775351734308) (lf 16175145191) (lf 16175145191)) (lf 3227941)) (node (node (lf 6509830173) (lf 123159932829786) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 7231790284410349322248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 108862791794726) (lf 70926084186217) (lf 70926084186217)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3342701) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 9298140910026889052236) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339945998) (lf 6936741458422261956616) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577896691) (lf 11409260586) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268778629) (lf 13691805772) (lf 10268778629) (lf 10268778629)) (node (lf 3959873587) (lf 1826828) (lf 3959873587) (lf 3959873587)) (node (lf 67626206978123) (lf 882798990016725004) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599003) (lf 127555966140476) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013707411) (lf 95667980976156) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 122606687322150) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 8707664924895688933396) (lf 7852597349) (lf 7852597349)) (lf 17249018081)) (node (node (lf 14698111115) (lf 131953073193006) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 13289119814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 103360267517988) (lf 16846250187) (lf 16846250187)) (lf 3162419))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 1515657) (lf 14965792804) (lf 1515657) (lf 1515657)) (node (lf 16309215443) (lf 7305757404690416893960) (lf 16309215443) (lf 16309215443)) (node (lf 16980549875) (lf 8560172053591711318066) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624500363) (lf 1080987066810892384) (lf 13624500363) (lf 13624500363)) (node (lf 4094058533) (lf 1004411578487455764) (lf 4094058533) (lf 4094058533)) (node (lf 68725718605853) (lf 101161244229644) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 111063962566726) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268876933) (lf 8043699236229295472668) (lf 10268876933) (lf 10268876933)) (node (lf 4094124061) (lf 1004410480989077554) (lf 4094124061) (lf 4094124061)) (node (lf 1892455) (lf 9002893894868871446548) (lf 1892455) (lf 1892455)) (lf 3326217)) (node (node (lf 846764701413228692) (lf 113262180548666) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 57729259986953) (lf 1564764) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873101) (lf 111056849027108) (lf 132507057873101) (lf 132507057873101)) (lf 3162439))) (node (node (node (lf 107762072748165) (lf 10939924496) (lf 107762072748165) (lf 107762072748165)) (node (lf 1053944578863022218) (lf 1004403881100640264) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 81366276538380) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 7453367412465659838520) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 7527172381168909221904) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 105015708942372) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 13556596748) (lf 1827023) (lf 1827023)) (node (lf 1153060609204256956) (lf 134155988795496) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 14429905047) (lf 12214255660) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 1004411580903374904) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 846767993437601828) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391773)) (node (node (lf 1269903) (lf 123158993305676) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 765686706262343688) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194347) (lf 97867675353126) (lf 16175194347) (lf 16175194347)) (lf 3227987))) (node (node (node (lf 7305658333200028598407) (lf 1597484) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 1099000913752653832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101255833) (lf 111055640756236) (lf 15101255833) (lf 15101255833)) (node (lf 16712130745) (lf 1062950674377703480) (lf 16712130745) (lf 16712130745))) (node (node (lf 10035172900632860393480) (lf 112160387203096) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925142) (lf 14966030372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 891794094777729044) (lf 1892581) (lf 1892581)) (lf 2023663)) (node (node (lf 12416393365) (lf 963882476215304236) (lf 12416393365) (lf 12416393365)) (node (lf 11953832472922519257092) (lf 1004418178241675324) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175145189) (lf 11945787428) (lf 16175145189) (lf 16175145189)) (lf 3162407)) (node (node (lf 10805813401) (lf 131956428636256) (lf 10805813401) (lf 10805813401)) (node (lf 42336231399437) (lf 8559955857719852957704) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723048) (lf 9003074048749571244070) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 9298140911126400680014) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532684431) (lf 97865662087176) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 1098971775352143914) (lf 16577880275) (lf 16577880275))) (node (node (lf 13490135177) (lf 14631067738) (lf 13490135177) (lf 13490135177)) (node (lf 102816619585683) (lf 129755190755340) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 1044928579017981964) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 1098981670956793916) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 112160655638556) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 860290894329774122) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693637) (lf 828743701471100948) (lf 7315693637) (lf 7315693637)) (lf 3187075)) (node (node (lf 51129505521685) (lf 7527109351664846848054) (lf 51129505521685) (lf 51129505521685)) (node (lf 127007083520135) (lf 122608834805830) (lf 127007083520135) (lf 127007083520135)) (node (lf 1941613) (lf 891820483057057828) (lf 1941613) (lf 1941613)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1564767) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 7305793433487435923464) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549861) (lf 127555295051826) (lf 16980549861) (lf 16980549861))) (node (node (lf 42333143965709) (lf 9150287701274697891856) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852154917) (lf 9932890132) (lf 7852154917) (lf 7852154917)) (node (lf 68725718491165) (lf 882808885621522444) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067245805) (lf 134153707094086) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3691192343) (lf 9298122869240100470812) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860061) (lf 12819251250) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 115458653700116) (lf 7047274535) (lf 7047274535)) (lf 3326221)) (node (node (lf 270359) (lf 136351925076026) (lf 270359) (lf 270359)) (node (lf 13490512069) (lf 15570108511) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091597) (lf 15838576676) (lf 139104396091597) (lf 139104396091597)) (lf 3457353))) (node (node (node (lf 2617319431) (lf 89620398571544) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 1004410478170505224) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134471) (lf 882786895388639244) (lf 14430134471) (lf 14430134471)) (node (lf 16577650871) (lf 8707746009480191049784) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956871) (lf 85772107743256) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 107764957872164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12987084341976450695200) (lf 16375513100) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1007727)) (node (node (lf 31337759301641) (lf 13825065004) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564855) (lf 14966784056) (lf 1564855) (lf 1564855)) (node (lf 62129454227529) (lf 1062940778772611108) (lf 62129454227529) (lf 62129454227529)) (lf 3359007)) (node (node (lf 1564823) (lf 123159127523406) (lf 1564823) (lf 1564823)) (node (lf 129207314784459) (lf 882780298318807048) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943823) (lf 7305739406784581795878) (lf 16040943823) (lf 16040943823)) (lf 3473751))) (node (node (node (lf 40133315338245) (lf 123156241842220) (lf 40133315338245) (lf 40133315338245)) (node (lf 11745419407) (lf 122606955347980) (lf 11745419407) (lf 11745419407)) (node (lf 1843401) (lf 129749620129804) (lf 1843401) (lf 1843401)) (node (lf 16712114409) (lf 7305793462074738245692) (lf 16712114409) (lf 16712114409))) (node (node (lf 1224996691971768328) (lf 131951596797976) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 3825655833) (lf 134153237332004) (lf 3825655833) (lf 3825655833)) (node (lf 1876131) (lf 1098959680723779604) (lf 1876131) (lf 1876131)) (lf 1958079)) (node (node (lf 6789122479188201341064) (lf 1117004865827602476) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13758963909) (lf 891820491177246788) (lf 13758963909) (lf 13758963909)) (node (lf 16712016073) (lf 1098976173398310948) (lf 16712016073) (lf 16712016073)) (lf 3162411)) (node (node (lf 15100813465) (lf 138554572243056) (lf 15100813465) (lf 15100813465)) (node (lf 59929625468997) (lf 801715503818375176) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194345) (lf 7231952432688632627242) (lf 16175194345) (lf 16175194345)) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 12282290311) (lf 8855446081551400173658) (lf 12282290311) (lf 12282290311)) (node (lf 1071978770998018190) (lf 7231952413996934955016) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 8707691962986127622194) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885787659) (lf 16107462768) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322978) (lf 122605478903828) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1126021967331868826) (lf 11945787404) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2072701) (lf 111063828348996) (lf 2072701) (lf 2072701))) (node (node (lf 1677893651) (lf 131951865233436) (lf 1677893651) (lf 1677893651)) (node (lf 138001260109979) (lf 12819185706) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 7231970434992514236436) (lf 6778560549) (lf 6778560549)) (lf 3285391)) (node (node (lf 51131384569869) (lf 123157516910646) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489772093634) (lf 13557555274) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722466349) (lf 1044942872669356068) (lf 62129722466349) (lf 62129722466349)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 666607518017028104) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728661) (lf 9002902895471056437256) (lf 1728661) (lf 1728661)) (node (lf 8121147447) (lf 8707908135768241799218) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 1116971880478507024) (lf 42334217805837) (lf 42334217805837)) (node (lf 7852236857) (lf 122605479362580) (lf 7852236857) (lf 7852236857)) (node (lf 1826911) (lf 1044938474622779404) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 127556905664586) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268893331) (lf 9298140883638609985564) (lf 10268893331) (lf 10268893331)) (node (lf 68723570745373) (lf 1044940128856637490) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577798375) (lf 134150351650836) (lf 16577798375) (lf 16577798375)) (lf 3522833)) (node (node (lf 188431) (lf 119860189937736) (lf 188431) (lf 188431)) (node (lf 15638012101) (lf 15839518828) (lf 15638012101) (lf 15638012101)) (node (lf 1080994218402152652) (lf 1062977062656868388) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3293515))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 1004413776705437704) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804116066455) (lf 81370034634764) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 8707755016679445807160) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706443) (lf 10200907800) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 111063492804644) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 1099005860212703244) (lf 843877) (lf 843877)) (lf 2105591)) (node (node (lf 10330428900450345598996) (lf 16643981356) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 614467) (lf 1098983324787834936) (lf 614467) (lf 614467)) (node (lf 13282196222757368004680) (lf 882798990016725028) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490079)) (node (node (lf 8191210140627507527822) (lf 123159664394326) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 666607514057605128) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040714415) (lf 7231970444888118886438) (lf 16040714415) (lf 16040714415)) (lf 3490139))) (node (node (node (lf 9740205143286557491204) (lf 12215148598) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384971407) (lf 122608163454988) (lf 131403384971407) (lf 131403384971407)) (node (lf 1646745) (lf 828753594659684364) (lf 1646745) (lf 1646745)) (node (lf 9445854497302812360888) (lf 8560172059089269456956) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1204243) (lf 8265123213309972791320) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 1004403883113906214) (lf 12416639129) (lf 12416639129)) (node (lf 1990891) (lf 6789167512429386874900) (lf 1990891) (lf 1990891)) (lf 8658067553)) (node (node (lf 6107389979) (lf 1135030259721961516) (lf 6107389979) (lf 6107389979)) (node (lf 8412634141899923931268) (lf 14966882372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742763) (lf 909828284765110308) (lf 7315742763) (lf 7315742763)) (lf 3391789)) (node (node (lf 319523) (lf 8265123239698251857992) (lf 319523) (lf 319523)) (node (lf 130305886871749) (lf 891787497707962376) (lf 130305886871749) (lf 130305886871749)) (node (lf 1153054011731837160) (lf 7231970447087142141994) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 8043708269816829296716) (lf 1466531) (lf 1466531)) (node (lf 129756131049668) (lf 6936723444023752441864) (lf 129756131049668) (lf 129756131049668)) (node (lf 8255332435) (lf 9002857878166480322602) (lf 8255332435) (lf 8255332435))) (node (node (lf 10268778631) (lf 13690830883) (lf 10268778631) (lf 10268778631)) (node (lf 1974417) (lf 122609103093772) (lf 1974417) (lf 1974417)) (node (lf 1117015867253129368) (lf 801734195516096524) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8255135803) (lf 111063291478076) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 981870486713892892) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949019) (lf 11140849702) (lf 67623924949019) (lf 67623924949019)) (node (lf 8929278100447367282850) (lf 7231925398996240449556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17249050865)) (node (node (lf 12550627475) (lf 109962840309806) (lf 12550627475) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 1099000917779185732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 1098979471933243428) (lf 15906726059) (lf 15906726059)) (lf 3457327))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 1908903) (lf 9298240000213807661152) (lf 1908903) (lf 1908903)) (node (lf 12470512451469747699730) (lf 8707691939896383438856) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681444) (lf 9002857882564526833714) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624270987) (lf 16913031292) (lf 13624270987) (lf 13624270987)) (node (lf 3825623077) (lf 1004403881905946644) (lf 3825623077) (lf 3825623077)) (node (lf 53332555816989) (lf 891813885987192844) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 1098986069003305028) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537312403) (lf 8265042150715703230492) (lf 10537312403) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 860290894866645042) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 882786896999645204) (lf 15906676933) (lf 15906676933)) (lf 3178761)) (node (node (lf 103914654638229) (lf 8855446061760190873654) (lf 103914654638229) (lf 103914654638229)) (node (lf 1646665) (lf 14094426194) (lf 1646665) (lf 1646665)) (node (lf 110016824868412175078228012) (lf 1062958370958917668) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 1004396184519131144) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2007189) (lf 134149546344456) (lf 2007189) (lf 2007189)) (node (lf 16712130791) (lf 8707709980683172020280) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017453136398098436) (lf 123154966773776) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7852236837) (lf 122606955348004) (lf 7852236837) (lf 7852236837)) (node (lf 1843423) (lf 1044942872669356044) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975676) (lf 15838576732) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429642899) (lf 9298275991627431346204) (lf 14429642899) (lf 14429642899)) (node (lf 138551150198940) (lf 1004406083345154104) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 765703198936973348) (lf 16577781959) (lf 16577781959)) (lf 3490073)) (node (node (lf 1564833) (lf 113263388508236) (lf 1564833) (lf 1564833)) (node (lf 50033081294923) (lf 1099005865245966440) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 93469628776486) (lf 7584211023) (lf 7584211023)) (lf 3490127))) (node (node (node (lf 11208417415) (lf 102265520603180) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 1062954524547579912) (lf 1433647) (lf 1433647)) (node (lf 1761433) (lf 101158828146700) (lf 1761433) (lf 1761433)) (node (lf 16712130805) (lf 127555697705016) (lf 16712130805) (lf 16712130805))) (node (node (lf 1187857) (lf 100065759117336) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 1826852) (lf 135801968320663) (lf 135801968320663)) (node (lf 843811) (lf 828743699055018004) (lf 843811) (lf 843811)) (lf 2056431)) (node (node (lf 12416393367) (lf 1080973869248479276) (lf 12416393367) (lf 12416393367)) (node (lf 1728707) (lf 1004413780195098684) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 828760191729549348) (lf 16712016103) (lf 16712016103)) (lf 3260709)) (node (node (lf 2214797329) (lf 131956025983066) (lf 2214797329) (lf 2214797329)) (node (lf 1679437) (lf 7305577260705321746440) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242088) (lf 127554489745446) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408225)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 9298167931624653324364) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12322920488879339913230) (lf 93467615510536) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846332147) (lf 127554758180906) (lf 16846332147) (lf 16846332147))) (node (node (lf 13490004101) (lf 13825761358) (lf 13490004101) (lf 13490004101)) (node (lf 7717969971) (lf 122609640030220) (lf 7717969971) (lf 7717969971)) (node (lf 51133398212635) (lf 909820588183601164) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980598971) (lf 129754989428796) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161191059) (lf 7527055294175667142684) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 1099000915765919782) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258181) (lf 9002812830075578630164) (lf 7047258181) (lf 7047258181)) (lf 17248952545)) (node (node (lf 14698373275) (lf 136351119769646) (lf 14698373275) (lf 14698373275)) (node (lf 118211393167559) (lf 13288333382) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250155) (lf 1044938474622779428) (lf 16846250155) (lf 16846250155)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1908921) (lf 12818571300) (lf 1908921) (lf 1908921)) (node (lf 14430134419) (lf 103363220307976) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028069) (lf 9002893911361545863218) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 909820593553129611) (lf 83572547584016) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 4094058517) (lf 909832138022010900) (lf 4094058517) (lf 4094058517)) (node (lf 68725987057741) (lf 1044936275599491084) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672658419772) (lf 13288308806) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537312389) (lf 8265060165114212745244) (lf 10537312389) (lf 10537312389)) (node (lf 8389107771) (lf 891817741525762098) (lf 8389107771) (lf 8389107771)) (node (lf 7449944167) (lf 108861583835156) (lf 7449944167) (lf 7449944167)) (lf 3178765)) (node (node (lf 103364831715482) (lf 117660227125306) (lf 103364831715482) (lf 103364831715482)) (node (lf 57729259970569) (lf 778332) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 14093533220) (lf 139104127639757) (lf 139104127639757)) (lf 3211591))) (node (node (node (lf 1105927) (lf 13087408144) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 860290892048072712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 65426781003847) (lf 747678904554258444) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 107764488110136) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 8043699229632225706000) (lf 5301739535) (lf 5301739535)) (node (lf 65424767508519) (lf 122607894986788) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843297) (lf 753676) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 134156257230956) (lf 1056891) (lf 1056891))) (node (node (lf 7896026202252887867526) (lf 12482723884) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516151) (lf 909832140437930040) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 891803990382395428) (lf 1908841) (lf 1908841)) (lf 3440925)) (node (node (lf 1564827) (lf 131955086458956) (lf 1564827) (lf 1564827)) (node (lf 120410416455883) (lf 801715503818178568) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194343) (lf 8707664934791293583398) (lf 16175194343) (lf 16175194343)) (lf 3277139))) (node (node (node (lf 1122313) (lf 112161125400620) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 122605478772748) (lf 11745452199) (lf 11745452199)) (node (lf 16711868617) (lf 294924) (lf 16711868617) (lf 16711868617)) (node (lf 141303956283625) (lf 1098979471933538360) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1224988445433233416) (lf 113259898847256) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651826838) (lf 127556167467044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 9932406804) (lf 1925349) (lf 1925349)) (lf 2023647)) (node (node (lf 10805780617) (lf 981896874993221676) (lf 10805780617) (lf 10805780617)) (node (lf 97926681079912863791333380) (lf 1044940129527726140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016101) (lf 97862709297188) (lf 16712016101) (lf 16712016101)) (lf 3211559)) (node (node (lf 10805813393) (lf 136354475212896) (lf 10805813393) (lf 10805813393)) (node (lf 59929625469003) (lf 8707529810309797806088) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200706664) (lf 6789203553321033809962) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 8855446074954330406990) (lf 12282355879) (lf 12282355879)) (node (lf 1071978770998051014) (lf 8707664918298619166728) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 6936804531906789441586) (lf 16577880243) (lf 16577880243))) (node (node (lf 7379382255801213173892) (lf 14631329882) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 133603213631667) (lf 129757338238988) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410684874907) (lf 1098971775351734284) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 9003074060844199149628) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 113260167282716) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 1004410480452206634) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693605) (lf 8560117993903508357140) (lf 7315693605) (lf 7315693605)) (lf 3195139)) (node (node (lf 33537050976269) (lf 109963377180726) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 1062958376529264710) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722712109) (lf 909834881834975268) (lf 62129722712109) (lf 62129722712109)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 32438747504683) (lf 105012487356424) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 107761266884616) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 129754318340146) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 42334217707533) (lf 9664036880) (lf 42334217707533) (lf 42334217707533)) (node (lf 7852154901) (lf 14966489108) (lf 7852154901) (lf 7852154901)) (node (lf 12839492374438441861196) (lf 909830483788398604) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 139105067245757) (lf 9003056051943247773766) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838675991) (lf 8265123215508996046876) (lf 5838675991) (lf 5838675991)) (node (lf 4094009373) (lf 11946156082) (lf 4094009373) (lf 4094009373)) (node (lf 7986798631) (lf 9932865556) (lf 7986798631) (lf 7986798631)) (lf 3375377)) (node (node (lf 270351) (lf 138550948364346) (lf 270351) (lf 270351)) (node (lf 110514274869385) (lf 15571083368) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590605) (lf 16375513124) (lf 139104127590605) (lf 139104127590605)) (lf 3490121))) (node (node (node (lf 4764803079) (lf 10939990040) (lf 4764803079) (lf 4764803079)) (node (lf 33538124898317) (lf 891817738707189768) (lf 33538124898317) (lf 33538124898317)) (node (lf 16577650887) (lf 909808493555515404) (lf 16577650887) (lf 16577650887)) (node (lf 9150697582724241866934) (lf 9002893914660080746552) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745239183) (lf 8043483061248158040088) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 122608700391460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 127550328897548) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 974959)) (node (node (lf 18143619751945) (lf 14362001452) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564847) (lf 1004418177973239864) (lf 1564847) (lf 1564847)) (node (lf 66528037642313) (lf 1098969576328445988) (lf 66528037642313) (lf 66528037642313)) (lf 3408159)) (node (node (lf 1826967) (lf 131955220676686) (lf 1826967) (lf 1826967)) (node (lf 120410282221707) (lf 9126903816) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943791) (lf 101166210285606) (lf 16040943791) (lf 16040943791)) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 138549404860460) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452263) (lf 122607492284428) (lf 16040452263) (lf 16040452263)) (node (lf 2040033) (lf 134148203511820) (lf 2040033) (lf 2040033)) (node (lf 16712114361) (lf 7453367414664683094076) (lf 16712114361) (lf 16712114361))) (node (node (lf 9731956873) (lf 136349643374616) (lf 9731956873) (lf 9731956873)) (node (lf 8120639543) (lf 134155384815652) (lf 8120639543) (lf 8120639543)) (node (lf 1925351) (lf 7231871355800711905300) (lf 1925351) (lf 1925351)) (lf 9445859000902036996286)) (node (node (lf 1269787) (lf 1135019264605519916) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 1004411581708681284) (lf 112713432342661) (lf 112713432342661)) (node (lf 9150666052579048063176) (lf 846777889042399268) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195179)) (node (node (lf 15100813457) (lf 138555109113976) (lf 15100813457) (lf 15100813457)) (node (lf 51132458639373) (lf 828737101985251336) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177961) (lf 101166478721066) (lf 16175177961) (lf 16175177961)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 9150593986731289870426) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092016033906830) (lf 7305739390291907379208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 9002839868166017318962) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033271307) (lf 16107724912) (lf 5033271307) (lf 5033271307)) (node (lf 1089971177395601554) (lf 747678908379611156) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1126021967331803290) (lf 97862709297164) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727732084845) (lf 13154091076) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946361877) (lf 136349911810076) (lf 1946361877) (lf 1946361877)) (node (lf 7010609527555859234970) (lf 11409285162) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906709733) (lf 103364025614356) (lf 15906709733) (lf 15906709733)) (lf 3293443)) (node (node (lf 85835946946058649289785356) (lf 131953610063926) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7896134315035445444742) (lf 13556768842) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792233005) (lf 1062957271447273508) (lf 68726792233005) (lf 68726792233005)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 105012487553032) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16443400389) (lf 111059801817096) (lf 16443400389) (lf 16443400389)) (node (lf 7986798679) (lf 9003056040948131495986) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000833945388945089052676) (lf 100065222246416) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825508373) (lf 1062972117538930708) (lf 3825508373) (lf 3825508373)) (node (lf 794719) (lf 1062952873400696844) (lf 794719) (lf 794719)) (node (lf 141304224653501) (lf 129755928952906) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10268893319) (lf 8855446047466539712540) (lf 10268893319) (lf 10268893319)) (node (lf 139100906021021) (lf 1062954527366152242) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257863) (lf 1044916484390486036) (lf 15638257863) (lf 15638257863)) (lf 3293461)) (node (node (lf 86441664369572614215221262) (lf 123158724870216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490495625) (lf 16376127604) (lf 13490495625) (lf 13490495625)) (node (lf 1135039063399416012) (lf 1099005860212703268) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3359055))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 12818907144) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798001593970114710) (lf 1044916484389896204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621024313) (lf 111063023042616) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 11745222791) (lf 900803493190008856) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 122609103093796) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 1099008059235991564) (lf 876645) (lf 876645)) (lf 2105583)) (node (node (lf 10330428900450345598984) (lf 16912449580) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 680003) (lf 1099000916973879352) (lf 680003) (lf 680003)) (node (lf 13282196226605860044872) (lf 11408850980) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3522847)) (node (node (lf 1318945) (lf 131955757547606) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 6567707497755597504520) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855513644349823500462) (lf 103365233573926) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244381))) (node (node (node (lf 9740205143287027277830) (lf 13087719478) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8781505959233624260750) (lf 107764957872140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2039961) (lf 846767993437601804) (lf 2039961) (lf 2039961)) (node (lf 2056315) (lf 8707746011679214305340) (lf 2056315) (lf 2056315))) (node (node (lf 1812111379) (lf 9298140881439586730008) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 1004410480183771174) (lf 16711622839) (lf 16711622839)) (node (lf 1925315) (lf 93468420816916) (lf 1925315) (lf 1925315)) (lf 8658034801)) (node (node (lf 10537361555) (lf 1117024657037197356) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 1004418178778546244) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 12348489764) (lf 7181262891) (lf 7181262891)) (lf 3522861)) (node (node (lf 352291) (lf 9150566955237920948296) (lf 352291) (lf 352291)) (node (lf 129756131049668) (lf 9127100424) (lf 129756131049668) (lf 129756131049668)) (node (lf 1990771) (lf 103365502009386) (lf 1990771) (lf 1990771)) (lf 3228009))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 6778363941) (lf 8265069198701746569292) (lf 6778363941) (lf 6778363941)) (node (lf 15839371460) (lf 91268592222216) (lf 15839371460) (lf 15839371460)) (node (lf 8255332403) (lf 107763548586026) (lf 8255332403) (lf 8255332403))) (node (node (lf 13490004103) (lf 13691543628) (lf 13490004103) (lf 13490004103)) (node (lf 16107552912) (lf 1564684) (lf 16107552912) (lf 16107552912)) (node (lf 51133398278219) (lf 828755793682972684) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 909830484996472892) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 1008892084880769052) (lf 10134659219) (lf 10134659219)) (node (lf 94902964506261946789871642) (lf 14966636582) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876069) (lf 97866467393556) (lf 1876069) (lf 1876069)) (lf 17249050849)) (node (node (lf 14698111123) (lf 112161863598126) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 909835989198389318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 882808885621522468) (lf 16040943819) (lf 16040943819)) (lf 3506479))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 12416508041) (lf 9298276029010826690656) (lf 12416508041) (lf 12416508041)) (node (lf 12470512453668770955282) (lf 9002839845076273135624) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028083) (lf 107764085456946) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476885643) (lf 1008919577168183374) (lf 11476885643) (lf 11476885643)) (node (lf 3825623061) (lf 1004406080929234964) (lf 3825623061) (lf 3825623061)) (node (lf 68725718605901) (lf 909828284765110284) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329235005) (lf 8707908145663846449220) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86321931657349) (lf 9298059818845317169180) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548349) (lf 1004406082942500914) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 8560172037099036901396) (lf 16443547845) (lf 16443547845)) (lf 3211529)) (node (node (lf 846764701413228692) (lf 109963645616186) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 57729259987013) (lf 14093639762) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623227781164) (lf 1098987168514752548) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 734172510832263184) (lf 13221568645) (lf 13221568645)) (node (lf 1053944579064422562) (lf 860285394489851912) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443285653) (lf 9003056017858387312648) (lf 16443285653) (lf 16443285653)) (node (lf 16712130775) (lf 9002857885863061717048) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 136349106503696) (lf 1171471) (lf 1171471)) (node (lf 7852236821) (lf 105015306240036) (lf 7852236821) (lf 7852236821)) (node (lf 1827035) (lf 1062957271447273484) (lf 1827035) (lf 1827035)) (node (lf 1153060609606910140) (lf 16375513180) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12282159239) (lf 11677319212) (lf 12282159239) (lf 12282159239)) (node (lf 16912982172) (lf 882806686598291512) (lf 16912982172) (lf 16912982172)) (node (lf 16577781927) (lf 801731996492808228) (lf 16577781927) (lf 16577781927)) (lf 3522841)) (node (node (lf 1826977) (lf 117661435084876) (lf 1826977) (lf 1826977)) (node (lf 99739700883462732043010058) (lf 666607512983797768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584210991) (lf 8707628905994274553894) (lf 7584210991) (lf 7584210991)) (lf 3162451))) (node (node (node (lf 13355901063) (lf 1335340) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 1062972116733624328) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101255881) (lf 103358119837708) (lf 15101255881) (lf 15101255881)) (node (lf 136905775554745) (lf 129754720993336) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9346855575561) (lf 102264782405656) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 122609640030244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942187) (lf 846758097832935444) (lf 942187) (lf 942187)) (lf 2056415)) (node (node (lf 10805780629) (lf 1135017065582231596) (lf 10805780629) (lf 10805780629)) (node (lf 1613893) (lf 12819333180) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 846774590507466788) (lf 15638257865) (lf 15638257865)) (lf 3309861)) (node (node (lf 6509830169) (lf 136354072559706) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688581) (lf 81372987424776) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657386792662171752) (lf 129753513033766) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109418018) (lf 9150666036628746534988) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 131405532717255) (lf 8707628889501600137224) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 129753781469226) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268844169) (lf 13826023502) (lf 10268844169) (lf 10268844169)) (node (lf 7718002739) (lf 14966030348) (lf 7718002739) (lf 7718002739)) (node (lf 67626072694811) (lf 11408850956) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315739) (lf 134153036005436) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 102265050841116) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 860285396771553322) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258149) (lf 6936804515414115024916) (lf 7047258149) (lf 7047258149)) (lf 1157563659344281824)) (node (node (lf 8043618171440365453450) (lf 8855446057362144362542) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486189767) (lf 14966898758) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772246187) (lf 1062952873400696868) (lf 15772246187) (lf 15772246187)) (lf 3506487))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 1908873) (lf 122606687084582) (lf 1908873) (lf 1908873)) (node (lf 16309248211) (lf 846751502910849032) (lf 16309248211) (lf 16309248211)) (node (lf 16980582645) (lf 108863597101106) (lf 16980582645) (lf 16980582645))) (node (node (lf 24740152582155) (lf 85771570872336) (lf 24740152582155) (lf 24740152582155)) (node (lf 7852236851) (lf 1004413777510744084) (lf 7852236851) (lf 7852236851)) (node (lf 53332555702301) (lf 1062950674377408524) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672658288700) (lf 127556637229126) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 702645114753925252) (lf 9298077833243826683932) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 33539064438813) (lf 1004411580500721714) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986815079) (lf 8560181044298291658772) (lf 7986815079) (lf 7986815079)) (lf 3244301)) (node (node (lf 103364630364308) (lf 123157785346106) (lf 103364630364308) (lf 103364630364308)) (node (lf 1477237857281687620) (lf 1826908) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 139104396091621) (lf 753700) (lf 139104396091621) (lf 139104396091621)) (lf 3293511))) (node (node (node (lf 1006706695) (lf 927831143100301328) (lf 1006706695) (lf 1006706695)) (node (lf 33538124898341) (lf 1004406080123928584) (lf 33538124898341) (lf 33538124898341)) (node (lf 12618104422856248672278) (lf 765693303332175884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 882806688208945208) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 8265060158517142978576) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 105015977410596) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585337444088922204) (lf 15570108428) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056879) (lf 9003074085033454960744) (lf 1056879) (lf 1056879))) (node (node (lf 1253401) (lf 13422362668) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 12819300408) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 11140382756) (lf 66528037642343) (lf 66528037642343)) (lf 3473693)) (node (node (lf 1826971) (lf 136353133035596) (lf 1826971) (lf 1826971)) (node (lf 129206509478091) (lf 828737101985054728) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194319) (lf 6936804525309719674918) (lf 16175194319) (lf 16175194319)) (lf 3359063))) (node (node (node (lf 13745036271623) (lf 117658683621420) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745452175) (lf 14965571596) (lf 11745452175) (lf 11745452175)) (node (lf 14430052505) (lf 6174310412) (lf 14430052505) (lf 14430052505)) (node (lf 17249018101) (lf 9003056044246666379320) (lf 17249018101) (lf 17249018101))) (node (node (lf 1224996691971784716) (lf 119856968712216) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653868811560468630) (lf 129755190755364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 1044916484390027284) (lf 1990885) (lf 1990885)) (lf 2023615)) (node (node (lf 12416458905) (lf 1008918473160097836) (lf 12416458905) (lf 12416458905)) (node (lf 11953940559313576148996) (lf 1062954528037240892) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712081641) (lf 1044932977064558628) (lf 16712081641) (lf 16712081641)) (lf 3309863)) (node (node (lf 15100813469) (lf 138553498501216) (lf 15100813469) (lf 15100813469)) (node (lf 51132458688525) (lf 9002677715489687502856) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507192107241) (lf 801734198334734378) (lf 132507192107241) (lf 132507192107241)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 9298140915524447191126) (lf 11745419399) (lf 11745419399)) (node (lf 999912930287337614) (lf 9002812823478508863496) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 101167015591986) (lf 16846315731) (lf 16846315731))) (node (node (lf 1138699) (lf 15033720928) (lf 1138699) (lf 1138699)) (node (lf 133602945163411) (lf 134155384815628) (lf 133602945163411) (lf 133602945163411)) (node (lf 1126021967331868874) (lf 828760191729549324) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846119099) (lf 108864805060676) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 891817740988891178) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 8707691946493453205524) (lf 7852564549) (lf 7852564549)) (lf 3219847)) (node (node (lf 51129237020685) (lf 112162400469046) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151111) (lf 1098987173548294214) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930637) (lf 13153894436) (lf 68727060930637) (lf 68727060930637)) (lf 3440955))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 25841543503883) (lf 122604673400840) (lf 25841543503883) (lf 25841543503883)) (node (lf 1728709) (lf 9002893888271801679880) (lf 1728709) (lf 1728709)) (node (lf 2023543) (lf 134152364916786) (lf 2023543) (lf 2023543))) (node (node (lf 24740957888517) (lf 900799095143497744) (lf 24740957888517) (lf 24740957888517)) (node (lf 4094107685) (lf 1004418175557320724) (lf 4094107685) (lf 4094107685)) (node (lf 12839366271999406604316) (lf 12616957964) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 139105067180221) (lf 9003074066341757288518) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5838659603) (lf 8855419025868775440412) (lf 5838659603) (lf 5838659603)) (node (lf 8389107757) (lf 1004418177570586674) (lf 8389107757) (lf 8389107757)) (node (lf 6912794663) (lf 127553281785876) (lf 6912794663) (lf 6912794663)) (lf 3457297)) (node (node (lf 221207) (lf 112163608428616) (lf 221207) (lf 221207)) (node (lf 15638012103) (lf 15839256684) (lf 15638012103) (lf 15638012103)) (node (lf 9298240007368016167116) (lf 129749620588580) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162443))) (node (node (node (lf 4765048839) (lf 13087473688) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723179) (lf 1004411577682149384) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430036119) (lf 9932275724) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 108863999754296) (lf 2039929) (lf 2039929))) (node (node (lf 13892722831) (lf 8264843990133075312664) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 108864469516324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337444088922144) (lf 134148203970572) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 115457138689183988937637950)) (node (node (lf 31337759285257) (lf 15033172012) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 1044940129259290680) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 828755793682972708) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440927)) (node (node (lf 1564815) (lf 136353267253326) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 74772964802568) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 8707691956389057855526) (lf 16040911055) (lf 16040911055)) (lf 3539287))) (node (node (node (lf 9739988966106397196292) (lf 11678277678) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452239) (lf 122607894986764) (lf 16040452239) (lf 16040452239)) (node (lf 1843353) (lf 765703198936973324) (lf 1843353) (lf 1843353)) (node (lf 17249018089) (lf 107764756545596) (lf 17249018089) (lf 17249018089))) (node (node (lf 10805715081) (lf 138548666662936) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136281) (lf 1004396186532397094) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 91269397528596) (lf 1990887) (lf 1990887)) (lf 8658067577)) (node (node (lf 3959660571) (lf 1008926169741606956) (lf 3959660571) (lf 3959660571)) (node (lf 15369609413) (lf 13154902084) (lf 15369609413) (lf 15369609413)) (node (lf 1925227) (lf 882806686598234148) (lf 1925227) (lf 1925227)) (lf 3244331)) (node (node (lf 1008894837687255184) (lf 8855355999663247949896) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 59928551661581) (lf 846751500763168776) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952557) (lf 8707691958588081111082) (lf 17248952557) (lf 17248952557)) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 9298167939321234718810) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 7453313342881852227592) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 7231970451485188653106) (lf 2007157) (lf 2007157))) (node (node (lf 2885804043) (lf 16644333688) (lf 2885804043) (lf 2885804043)) (node (lf 1089973376418857106) (lf 1004393986301149204) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956382669815962) (lf 1044932977064558604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084829) (lf 127556503011396) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10182728842672787832836) (lf 138548935098396) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029098) (lf 14966669354) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443580645) (lf 9002857866071852417044) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 85837127663781805736280084) (lf 136351656640566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486430125394151096454) (lf 14966931530) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824881924623630630988) (lf 1098986069003108388) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649227) (lf 122604673597448) (lf 102816082649227) (lf 102816082649227)) (node (lf 14161584277) (lf 9127559176) (lf 14161584277) (lf 14161584277)) (node (lf 7986798647) (lf 7231970454783723536440) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017446539126980612) (lf 109960827043856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852204069) (lf 1099000914557960212) (lf 7852204069) (lf 7852204069)) (node (lf 778331) (lf 1098981670956531724) (lf 778331) (lf 778331)) (node (lf 139104664527037) (lf 134153975529546) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12282175639) (lf 9150593952646429409308) (lf 12282175639) (lf 12282175639)) (node (lf 12685099164) (lf 1098983324385181746) (lf 12685099164) (lf 12685099164)) (node (lf 15638257831) (lf 1062930883168403476) (lf 15638257831) (lf 15638257831)) (lf 3326229)) (node (node (lf 1319067) (lf 131954818023496) (lf 1319067) (lf 1319067)) (node (lf 15638012041) (lf 16375513183) (lf 15638012041) (lf 15638012041)) (node (lf 1135037413930598604) (lf 1099008059235991588) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3408207))) (node (node (node (lf 13355786375) (lf 1008895937198424092) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 9127583752) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843415) (lf 1062930883167813644) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259515448) (lf 909828285973217336) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706439) (lf 918817891967926296) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669463) (lf 516132) (lf 135802102669463) (lf 135802102669463)) (node (lf 876647) (lf 747678904554389524) (lf 876647) (lf 876647)) (lf 2105567)) (node (node (lf 84122774184073) (lf 918844280247222316) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 882810542942093372) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028488) (lf 93464662720548) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3178789)) (node (node (lf 2214830105) (lf 136353804124246) (lf 2214830105) (lf 2214830105)) (node (lf 8634004080183119200394) (lf 6789068426640514777096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 8707709970787567370278) (lf 1974385) (lf 1974385)) (lf 3277149))) (node (node (node (lf 9740205143287027277828) (lf 12483584058) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1433745) (lf 122608700391436) (lf 1433745) (lf 1433745)) (node (lf 16711950537) (lf 11140382732) (lf 16711950537) (lf 16711950537)) (node (lf 8389615707) (lf 9002893916859104002108) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 9298167903037351002136) (lf 3422724115) (lf 3422724115)) (node (lf 16711622809) (lf 1004411579695415334) (lf 16711622809) (lf 16711622809)) (node (lf 1925283) (lf 8707628896098669903892) (lf 1925283) (lf 1925283)) (lf 8658034785)) (node (node (lf 10537361547) (lf 1135043453861691436) (lf 10537361547) (lf 10537361547)) (node (lf 47834058006599) (lf 1044942878508122180) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 101161244229668) (lf 16040960235) (lf 16040960235)) (lf 3359023)) (node (node (lf 417827) (lf 9298140907827865796680) (lf 417827) (lf 417827)) (node (lf 13758972100) (lf 1044909887320260616) (lf 13758972100) (lf 13758972100)) (node (lf 7852679251) (lf 846770194608521258) (lf 7852679251) (lf 7852679251)) (lf 3309929))))) (node (node (node (node (node (lf 155655) (lf 3260781) (lf 155655) (lf 155655)) (node (lf 10773348923200854310916) (lf 8265123241897275113548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 6789167505832317108232) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 108863060230186) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731907717) (lf 13690830915) (lf 9731907717) (lf 9731907717)) (node (lf 1466419) (lf 778252) (lf 1466419) (lf 1466419)) (node (lf 51133398278171) (lf 846770192460890124) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599019) (lf 12617220156) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 1134992876326191132) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 1004418176765280294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 8560090972305744085012) (lf 7315726437) (lf 7315726437)) (lf 17249018097)) (node (node (lf 12550627467) (lf 123156980039726) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 1004413780866187334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 12616957988) (lf 16040943787) (lf 16040943787)) (lf 3522863))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 15637733513) (lf 9298276037806919712880) (lf 15637733513) (lf 15637733513)) (node (lf 14698602707) (lf 7231970428395444469768) (lf 14698602707) (lf 14698602707)) (node (lf 16712114419) (lf 882803389674061874) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624369291) (lf 1080983768276009050) (lf 13624369291) (lf 13624369291)) (node (lf 7852204083) (lf 1004410478975811604) (lf 7852204083) (lf 7852204083)) (node (lf 51133398229021) (lf 12348489740) (lf 51133398229021) (lf 51133398229021)) (node (lf 68726792364093) (lf 9003056050843736145988) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537345173) (lf 7600977378459460927516) (lf 10537345173) (lf 10537345173)) (node (lf 4094124077) (lf 882810542271004722) (lf 4094124077) (lf 4094124077)) (node (lf 1099008067021611204) (lf 8707745989688981749780) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3293449)) (node (node (lf 87971467575444) (lf 112162668904506) (lf 87971467575444) (lf 87971467575444)) (node (lf 40136939708425) (lf 14966997074) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 13556596772) (lf 139104396091627) (lf 139104396091627)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 89619861700624) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 1004400582565707784) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134154513055892) (lf 9003074032256896827400) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712130743) (lf 7305793459875714990136) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973579) (lf 138548129792016) (lf 1140973579) (lf 1140973579)) (node (lf 7852040213) (lf 122607492284452) (lf 7852040213) (lf 7852040213)) (node (lf 1827031) (lf 13288128524) (lf 1827031) (lf 1827031)) (node (lf 1139548161054703804) (lf 129757942218856) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14429642887) (lf 918829986595848236) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 1004410481391730744) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 828753594659684388) (lf 15503777959) (lf 15503777959)) (lf 3375389)) (node (node (lf 1269911) (lf 119860458373196) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 74769206706184) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 7231925408891845099558) (lf 7449731119) (lf 7449731119)) (lf 3195219))) (node (node (node (lf 13356032135) (lf 548908) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 1098983321566609416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16711950551) (lf 107756703219724) (lf 16711950551) (lf 16711950551)) (node (lf 16712130793) (lf 134152767569976) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143082815497) (lf 109961363914776) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925158) (lf 12818546724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 882786895388770324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056383)) (node (node (lf 10268876937) (lf 927853678659469356) (lf 10268876937) (lf 10268876937)) (node (lf 11953940561512800755778) (lf 12617244732) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136905372803301) (lf 882803388063301668) (lf 136905372803301) (lf 136905372803301)) (lf 3326245)) (node (node (lf 6509830161) (lf 138553095848026) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710789) (lf 666607517815701512) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723052) (lf 134151559610406) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 9298276018015710412876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813078204559) (lf 7231925392399170682888) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 134151828045866) (lf 16443662515) (lf 16443662515))) (node (node (lf 13490069641) (lf 14362894422) (lf 13490069641) (lf 13490069641)) (node (lf 92487031319406406267060242) (lf 127558314950668) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 104576584825608357357895706) (lf 93464662720524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 1044938474623041596) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 109961632350236) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393267) (lf 1004403883382341674) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852630117) (lf 101165002326036) (lf 7852630117) (lf 7852630117)) (lf 3162371)) (node (node (lf 1286173) (lf 102266795671606) (lf 1286173) (lf 1286173)) (node (lf 113812943986823) (lf 1004418178912763974) (lf 113812943986823) (lf 113812943986823)) (node (lf 9224444023324234301610) (lf 1098981670956531748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522871))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 127555698213000) (lf 122608834625599) (lf 127555698213000) (lf 127555698213000)) (node (lf 14698569875) (lf 8560136001704948105224) (lf 14698569875) (lf 14698569875)) (node (lf 16712114405) (lf 11946131506) (lf 16712114405) (lf 16712114405))) (node (node (lf 24740957921293) (lf 7379400270195359711248) (lf 24740957921293) (lf 24740957921293)) (node (lf 3422855189) (lf 12819005460) (lf 3422855189) (lf 3422855189)) (node (lf 68725987057693) (lf 1098979471933243404) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 129755660517446) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 9298086840443081441308) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 1004413779524010034) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274567) (lf 111060607123476) (lf 7047274567) (lf 7047274567)) (lf 3293453)) (node (node (lf 103364831715476) (lf 131953878499386) (lf 103364831715476) (lf 103364831715476)) (node (lf 1477237857281687560) (lf 15570821224) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 132507057823949) (lf 15570108452) (lf 132507057823949) (lf 132507057823949)) (lf 3342663))) (node (node (node (lf 1543577607) (lf 1008895936393117712) (lf 1543577607) (lf 1543577607)) (node (lf 24741897609229) (lf 882810539452432392) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248573974) (lf 828743699054886924) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781943) (lf 8560172056890246201400) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 9150503874056812068880) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 122608163455012) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585320401457348640) (lf 15838576652) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 1007735)) (node (node (lf 13745439023113) (lf 13690830892) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564859) (lf 12348809272) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 945847186716147748) (lf 66528037642341) (lf 66528037642341)) (lf 3522845)) (node (node (lf 1237135) (lf 138552156323916) (lf 1237135) (lf 1237135)) (node (lf 113813212455051) (lf 846751500762972168) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194287) (lf 7231952430489609371686) (lf 16175194287) (lf 16175194287)) (lf 3424599))) (node (node (node (lf 13745036271621) (lf 119857706909740) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040452267) (lf 122606686879756) (lf 16040452267) (lf 16040452267)) (node (lf 16711868569) (lf 127550328438796) (lf 16711868569) (lf 16711868569)) (node (lf 141303956283577) (lf 9003074058645175894072) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1224996691971784712) (lf 123155503644696) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1515577) (lf 129757338239012) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 1062930883167944724) (lf 1876163) (lf 1876163)) (lf 1958111)) (node (node (lf 12416393353) (lf 1080976068271767596) (lf 12416393353) (lf 12416393353)) (node (lf 11953940561512599404548) (lf 1062972120223285308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145161) (lf 1062947375842476068) (lf 16175145161) (lf 16175145161)) (lf 3326247)) (node (node (lf 10805780625) (lf 136355548954736) (lf 10805780625) (lf 10805780625)) (node (lf 59928551710733) (lf 765686706262540296) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194349) (lf 6936804527508742930474) (lf 16175194349) (lf 16175194349)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 8855446079352376918102) (lf 15503581351) (lf 15503581351)) (node (lf 1071978770998050958) (lf 6936804508817045258248) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 8560118010396182773810) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812045835) (lf 15033983072) (lf 1812045835) (lf 1812045835)) (node (lf 837769598262853778) (lf 105013292859412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 999919527894007962) (lf 846774590507466764) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9298289549712696230074) (lf 9002902928456405270596) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 1004411579963850794) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 9002839851673342902292) (lf 7852564517) (lf 7852564517)) (lf 3260675)) (node (node (lf 51131384569877) (lf 113261912113206) (lf 51131384569877) (lf 51131384569877)) (node (lf 127007486173319) (lf 1099000917913403462) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930605) (lf 107758314094628) (lf 68727060930605) (lf 68727060930605)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 860268901815189512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 2007251) (lf 108860778528776) (lf 2007251) (lf 2007251)) (node (lf 8121147479) (lf 1062947375842820146) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217674757) (lf 918813493921415184) (lf 42334217674757) (lf 42334217674757)) (node (lf 4094107669) (lf 105013293318164) (lf 4094107669) (lf 4094107669)) (node (lf 12839492372788972978204) (lf 103360267517964) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 141304224719085) (lf 13556744266) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838921751) (lf 9150566931048665137180) (lf 5838921751) (lf 5838921751)) (node (lf 8389107741) (lf 105015306584114) (lf 8389107741) (lf 8389107741)) (node (lf 16040927463) (lf 129752305074196) (lf 16040927463) (lf 16040927463)) (lf 3490065)) (node (node (lf 221199) (lf 113263120072776) (lf 221199) (lf 221199)) (node (lf 13490512009) (lf 15838576735) (lf 13490512009) (lf 13490512009)) (node (lf 1135039063399416036) (lf 134148203970596) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260747))) (node (node (node (lf 9597689991) (lf 89620667007004) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 909832137216704520) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650839) (lf 945837291111350284) (lf 16577650839) (lf 16577650839)) (node (lf 70926621122665) (lf 8560181064089500958776) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11745222795) (lf 9297861658262689251352) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 122608834625572) (lf 101717107957927) (lf 101717107957927)) (node (lf 140752589668512) (lf 1062977062656868364) (lf 140752589668512) (lf 140752589668512)) (lf 2105595)) (node (node (lf 31338296188937) (lf 16107044908) (lf 31338296188937) (lf 31338296188937)) (node (lf 581699) (lf 1062972119954849848) (lf 581699) (lf 581699)) (node (lf 13282160193960349040712) (lf 846770192460890148) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473695)) (node (node (lf 1826959) (lf 119861129461846) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 1062924286097981448) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 9002839861568947552294) (lf 16040911023) (lf 16040911023)) (lf 3391835))) (node (node (node (lf 9740205138888510980100) (lf 13087653934) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384971431) (lf 105015977410572) (lf 131403384971431) (lf 131403384971431)) (node (lf 2040009) (lf 801731996492808204) (lf 2040009) (lf 2040009)) (node (lf 17249018041) (lf 882808887232200764) (lf 17249018041) (lf 17249018041))) (node (node (lf 87970662170760) (lf 8043699234030272217112) (lf 87970662170760) (lf 87970662170760)) (node (lf 8120639513) (lf 1004400584578973734) (lf 8120639513) (lf 8120639513)) (node (lf 1892515) (lf 8707610881700160389140) (lf 1892515) (lf 1892515)) (lf 8658067569)) (node (node (lf 6107144219) (lf 1135026961187029036) (lf 6107144219) (lf 6107144219)) (node (lf 13758931077) (lf 13154115652) (lf 13758931077) (lf 13758931077)) (node (lf 7315742795) (lf 891813885987192868) (lf 7315742795) (lf 7315742795)) (lf 3309867)) (node (node (lf 303139) (lf 9298077857433082495048) (lf 303139) (lf 303139)) (node (lf 59929625468941) (lf 882780298319003656) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248952553) (lf 9002839863767970807850) (lf 17248952553) (lf 17248952553)) (lf 3178857)))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 1597575) (lf 1597575)) (node (lf 1515687) (lf 9298239996915272777818) (lf 1515687) (lf 1515687)) (node (lf 12470512453668972421186) (lf 101164197019656) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121131123) (lf 103366038880306) (lf 8121131123) (lf 8121131123))) (node (node (lf 5033517067) (lf 16644595832) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 1004396185324437524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817037) (lf 846777889042399244) (lf 53332555817037) (lf 53332555817037)) (node (lf 70926889558109) (lf 129755526299716) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 86321931657363) (lf 7527172387765978988572) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150620029082) (lf 860288695843356722) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241477) (lf 7305793440084505690132) (lf 15638241477) (lf 15638241477)) (lf 3326211)) (node (node (lf 85837127663781805736280076) (lf 138550679928886) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466154191170060422) (lf 1004418179181199434) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016382146554406048989228) (lf 13288128548) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 1004393985495842824) (lf 129205167055019) (lf 129205167055019)) (node (lf 2007237) (lf 127552476479496) (lf 2007237) (lf 2007237)) (node (lf 7986667575) (lf 103366441533496) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017453136398098442) (lf 112159850332176) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7852204053) (lf 122606686879780) (lf 7852204053) (lf 7852204053)) (node (lf 778327) (lf 13153894412) (lf 778327) (lf 778327)) (node (lf 1153060609606975724) (lf 134154512400466) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429659287) (lf 9298167905236374257692) (lf 14429659287) (lf 14429659287)) (node (lf 16912982202) (lf 1099000916571226162) (lf 16912982202) (lf 16912982202)) (node (lf 16040911047) (lf 8707908119275567382548) (lf 16040911047) (lf 16040911047)) (lf 3375385)) (node (node (lf 1319063) (lf 136352864600136) (lf 1319063) (lf 1319063)) (node (lf 1044945627757707400) (lf 16376389748) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135039063399366860) (lf 6789167522324991524902) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3440975))) (node (node (node (lf 11208351879) (lf 1080953531236483100) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 14966390792) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761481) (lf 91262015537164) (lf 1761481) (lf 1761481)) (node (lf 13872528070710259417144) (lf 115461069619256) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892968591) (lf 1008889885857513496) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 1564708) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 765693303332306964) (lf 942183) (lf 942183)) (lf 2105535)) (node (node (lf 10268893333) (lf 981894675969933356) (lf 10268893333) (lf 10268893333)) (node (lf 1630403) (lf 1004410481660166204) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 1044928579017981988) (lf 136905372803303) (lf 136905372803303)) (lf 3195173)) (node (node (lf 2214830097) (lf 138552827412566) (lf 2214830097) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 6936642379230459625480) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856946281) (lf 107763280150566) (lf 62129856946281) (lf 62129856946281)) (lf 3318163))) (node (node (node (lf 9731907719) (lf 13087752250) (lf 9731907719) (lf 9731907719)) (node (lf 1974447) (lf 108864469516300) (lf 1974447) (lf 1974447)) (node (lf 15101141145) (lf 1062940778772611084) (lf 15101141145) (lf 15101141145)) (node (lf 8389615675) (lf 108864268189756) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 10469343260) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475160) (lf 1004413778718703654) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990851) (lf 6789203541226405904404) (lf 1990851) (lf 1990851)) (lf 8657969249)) (node (node (lf 12550643867) (lf 100067235512366) (lf 12550643867) (lf 12550643867)) (node (lf 56630687948871) (lf 1062972120760156228) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846266603) (lf 1044936275599491108) (lf 16846266603) (lf 16846266603)) (lf 3408175)) (node (node (lf 1368227) (lf 9298167929425630068808) (lf 1368227) (lf 1368227)) (node (lf 129756131049668) (lf 1062924286098178056) (lf 129756131049668) (lf 129756131049668)) (node (lf 7852679219) (lf 8560136020396645777450) (lf 7852679219) (lf 7852679219)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p29715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fc36a483b90861b5241bc83b0da91fd642086d48fe720f436a47f1906e1b52273c7f109cd1fbe3f784e68eb71fd427347598fe6139a0ddc75903751d5e3ab81ba8eab1d6c0dd471f8eaa06ea006c71f00191c6e38d800c8e2f1c5c00647138e260032387c70f00193e3620283de860b0d24182430986920c22226c4bf0899113e25f844e8817130420543c586b20f121e4c359079110961ad842489a312ec26844cd89761332267c4bb099d3dfe1008f7e9eef0d3c7bb4ef7898a3bda7b2c34f1ec9134e0f384d29e7b186479e4efb84063bea183c349060d3c761ae8f1c885b1314216427b86a609ea20dc4c90835090e1008242848f08041234245840209121bcc35d06f11256262849487c30d841f043db86c20f6a1ecc36107b13b8e1018ee2882b132420a44138992104a20cc4c908310b9e1a882e685d70d4417542ed86a20bb2191c34f06450c761a7831c86370d3c18d421d83fe0872124c20104910a5e10182968537080c14d443386c610ca1cfc35f073d116e263845a85cb0d4417242e986a20ba214fc203053d0a661018298853b080c14e424b8402092a1d0c35f07410e761af839c87330d7c1cc439b86be0e6a1eec36107b90f7e1b083de9dcb1734772449d898a127224cc4c50931125e26284968937131424d4edb86c23b6a26bc4c309ad3dee1af8f7a9eb708047ad41af840606ba780c3511e013e2e28e86329f1305647c3c7e50e83209c3a047538ea606ea7c2c03f06d93e0e27a86329f031e343e9c7eb0fa51e2e413878a903f1e9440f4f7f84da028412345458a8a14f433c4f7d8b4e16b42814f7b80ce151c1d040db81b6035c015436d86aa0db23a7c1e10fda06743cd874e9ef307bc0b84f778d160c7226ac4bb09a917262e585c90a052f9e1a8813d05c92f7e3f28825904e20925eacbdf17aa065c0cc8bc497ab2f9c0c98bd497bf2f7c5e7819518593dd613582449ee71b6437086be9ecf246c7b38958863f0d3c18f4f71837a071c0b84f6f838a074c0b84f6d9ed207a40e381a89ed715142a086f29ed307a40b84f67865a26c27b2c68b063d3d8e29780530ab23d8603c87278ffa14ce3ef8726859f14cc30082cf09ce084439087f486430d3c1904f5f869e1a2c1904f5d82fe06aa7adc58d01520922356c6f50c421ab27acc50b0ab108de0fd8099046d247e2eb85d30a0508ee0fd809904752326464891f015e25727abc3ab0a160db27a9c34f0c16183c191477786b215ec3bb8f5286df00ec1b74f55869e182c307831c9ea707ec04f823a86df14441b747a58fbe1e9239dc7df0e753d4629086bd0c651cf63cc873c9e9f13cc27a86969e9b13ac27686969e97146c29e8f329e9317141a680c904cd134e25d86ff09a53d1e79987010de53d161af84c9098e0e823c4c82d0f113d0e0f78f4181aa03da79fcf3f1d3e14547654f3f8a1e14447504f3d822610ca169c34b05a51c96392879e9e7700d41b54f3986be018406f83a0852b00ac774829505d11df641c877c9e6f070c0ea80f69e6b1f8c3a4c8330e91203640687ba9e671a1c342850292d7128c4b54f318b0a176a795cf2f1d3e3cac74c4f2f9e5e0fa41f38cce9e5f3aec1fa8cc89e5b05dc2474f2b87de0f9c65f44178992037c20b442d8d1a10b424c4f29986631041fa8bd29e4f3c9c74f83f3199d3c9e1f883f7197d3c966658ec307ea3a6a791c51b0b0216e23f4c7eb0fd10c1e3418179060d3c861a786930b921bca78fc4c5069e1a543794f1d808e0de20d7c61902260a6a0d6c1ad037a06ba78dced31e3301dc417c75f0e4b20bc3924f178d161bca78ac7030d7d3c4e40287609e231a841fb85a29e1f1c443ce436786aa0d9a786c5770b3d3c2e1aa836e9e1315e412b859e9e0f0c440ec4f058f42201641088048e3b1e9438e8f038eca3b4a780c65102920ba23dac7b5105a1e7277fc19501813bf63da882d0eb9081e01d81fb049e14641034efb8c2e1a5414e475183c206ec268875110721f8277cc6610cd61bca77bc68909313bd633386750de516961b08ef48b43169426d85a087d715dc1f585a29deb163405483dc820f041c08281d88ed33bd43b444178bb2105a364c4c90bb2106a363c6c70dae1b2276ec2031db91dbe26484168e431c843b748018eda1eb63ef87ac8ee320043b8480d907220323d4c82d0f691c4638887a89deb20b43fb4ef3905a1dc23e5c13f03b11c6638c87ca8ff314bc1c247158e2a1fe23d5c7150f551dde1e387b90eed200641688008ed720bc3b547b98e3a1ee23b9c76b105e1dca778c6fb0cb93bbe41687688eeb20843ba4eed8a621562775c7e70e6b204c39a45bf83d6069a2ddc5bf09d616ea774c145028200aa09cc13b027200aa773c68903021262772c4c50796105a771c10905353b8603f808700553b7e76f82f705e6238a76fc99d05e223ca76ec1090c1e0a6a72ec1bf038e06aa726cedd1c9a0fa472e4edd87da0fcc7244edb82fa06041ef4ed9838207240d54ed59cd60b0c6be4ed383ee081a768ced31daa3b4276bcc9718ca0ac465e4ed59daa363c1518e229da73b4c15c82a1056a35c276ac2a7057a3592768ced11da73b4c15682c31ac53b4e6c182a91c353b466b98e1305623912031c05f00c607621b4c35506d13b3e7678ed1005e00cc6244ed19d9e2f6401c8bc49d9f00c401b803d178d) (ReplayFast.packedGroup 6 0x1c741b3443189ea0e74218845aa02b185c80a46af8cfe1aba858cd0f1cce0b1c6bd50af8c5218c448f5019819a406241ac6370266113a354c6a9106a42b63f484cc8813079c065840909a920a60f581aa8e87014401a80790e4a0da239fc63702661bf40f281590e7e1d0c3e68829089e197c1bd854b077d42ae0c58695093142a606780d10055429e0f8903aa14b193c17650a38df2128426850a1893e0f0c75b503383ce40ca84fc371088d42760f384d486130ce41198308a13704cc31b844ca1331e2c3ca50978f2620da84ac51906d93e760f0817709463e7216ac2f5026218e416a4907a12625dc2518906a12712842578902a123052422d48d78942235a847c67d20b9056e0f2815aa11b18dc32e497d8b3216544be508b895612b424f8938a11306ac7ae817d04913e1e37e81e51f0d421e1a7817f03b142160bf83209dc3006c00e801f003207ac77080d101ed0f460c083d10935420e7f8817b00554206109827aa07f091c2e8903ea0ff176406f8418903f207c3114fb981b23ee2829c13720a541f61198fd6a0f70f3c1fe50798ae608ba83bc1a3020d41d68308ed0a08b41141b550738b06091a811c33b204541c60bf8f64a0df0484094802aa04f409c0764f5783ce3f9c077419b9eae066a832d065030a0a5a836c5210c6541ae0288210a0d301cc0ad5065835e419414c50678b160922832c6170931418e0218092881310243e087e682f705ec09181a6860f0a24183478f826e1e3a830c109052d1e3e25f83490c7e0a24169878f1075417e2198446a063078c818505d8df23cea82dc6e1093141661b18361092d415e0bf81a8a0ab071c7dd50538c7e0b4a828c3d3209f062424d504d803604b27fcc3cb20991efe7fc87bea09b1b5c36d904b893641260e4876ea08f1cc43d350458ab2410e38a879e810306b476c81ab01ee010c040902ca02f0d3c80b504180863c6c015503f8b1a1dba81ec37107f940ee38284d69fb7091c121858d1fb540e614185baa013402420450379dd6401a81ac445080940ce06580ec9fd33fa41b650318b86032c421502f8f9a1f8426a502d82f605f4015502b830206aa814c1d905be09ea813c7350ead40963eb87bca04705fc7af50218db21b84362501f8e62202280ec6490de5406e1e190198b8e102280bc68f063e405630986f2a027171c13350118ab2403e38a875ea01b00ec060500b8d260c82804cf8f01d9401e06480eca00b1ba413d430982ea19fc18450038b0609123e5c4c70f9540063858f928f631ec43f34fff824a047c0154ffd84660c227fdcee50796037406c8497085e00aa7fcc7cf089d3fde3828f929feb01cc0774ff383ce01cc7c3c4d51f0e056a7f8c12b034d3fbe38a88029fdb1c147cb4feb83923bda7f4c7670f4d3f9e77584d49fcb3d247f1c77d0e653f860e78170891f1a0c1e1848e9fbf3ba41754fa7885e3bda24ec6950939134e0f080af09a63e9c3f381b70e6a03b27eec37d0c7e04dc2274fa38b863e8a7dfc5950dee12c40bb867d07861abc7df848e9fb7062c24d47538e921d4a7ecc25d19193f5e0bc868306113f563a680ec9fa718a435f4fd186e20ffa7e7c13d05d53f363858f969f97060424d4fc98b8610227e3c547073d3f160bf833e9f87072407b4fc18cfa123a7dfc7b310693ef678985a29f4f07847d34fbb83d2049c0d34fb9879e02aa7dbc3cb082d3ed60f385c31f2b3e542f34fb3879617ae0c58695093517962f586cd0bc93ec61b884049f5f08cc1334fad8fd213527d5c4c7084e3b9a7d4c5b30c621afa7d3c4d31e6a067a7d2c7e90f093e8e06584089f431cd40774f9f887e10127cec19f1e6a13427cdc68909353e662e1837d08153e5e0f984d69f2b3e4426a4f9383da135a7c8c7e910293e3e3dd87329eeb11741cf4f638b8e09a27abc0f10e9b1cd43a64f4b8e321e8a79dc4d10d5e3cb640e87e29e4f0e841df4f25814202a43b74f1b80ae01640ec471b8e361d62788c1bb0fe9210e07685e70e72205a420c5cd0bf120fe33e87d8907b032c07748398df212bc268483382661d423cbc7970fd920c6089861905390a561a882948ea312ec3a842cf83f20b3a416c3a91ec5209e0198f1a9043143c78848139e4e3c921b7c3f506dd1dde01a8f56813f027c3bb47f983fe3dd23f5c1ff1e951f7e1aa8f3a8fb312f4796479b86ae1fe2133c34d04cd08e60fd823887030d5c1c0438786ae0e1a16ac34b05a908460fc8210841b07e4106420f83f2083a105c1f9041509a61a68268878f0d641e342d186960b42132c34d04c90a3e0fe828e86d70d541b5442386b6108a1c1c35707050e161ab838487130d5c1c4441f86b6107a210c35b0841123e25e848e8813130420447558f361d523cbc79b0f2d1e3e3cd878e8f0f1e6c3c3477b8f361dea3a2c79b0e891ce63cd873883771fac0dd47c38fd61f0a3d9c7eb0fb11cde3f587368f331fac3d947438fd61d0a006c79900191d9e3cc87668e631e6439847298f321ca238dc7df0e351cbe3ef872e9023204c40847c190261f023d8c8130f611e0e40987828f9f209c3e7481d906620c23ebc8330fad1e4e41987928ef320cc3bc47f190721fc23e6c8390f991eee41c87ba8f2320e43c8480b901620723eec80b0fb91f6e41087da8e5b208439647ef905a1fba387c82d0e1d1f1641687c48dab)) (q (ReplayFast.packedGroup 6 0x92e04a824a965716042de4b279016201a58fc48508491c8639087a6962b3bbc1074b018af2167a578cf0b1e0a167a53fc34f06a24342529c44f14630dec20c498f869e0d44830482189da13e42de465b84ba3b4a1a3c57910410c0e24283c883fb3c4c2cf4151960205445298b3082af167c5c2880882a307f45938b1f15be2c542868b01069e0d1c1a882211e6e087c769875d0eca1d7c38885330e2a29fc1ab852f1462296c5a683a900a601e487685590aae0e1c0a682f50caa18dc32d90d902a2263c181815694ff2c048758b8887d7030425483ea8fa30d4c14241fd976a07f45938b1f15be2c5428683e316020d3c1a982211e6e1f4458c82850bba16c476987650ebe1cbc38a8a7f219e436c5954a7f95be2c542868b0121d629fc5788b0c9657433c5d4819916c92c9e56f8b010fa22a141278b18964701dc3938556963f2c041108adf0066296a58acb99175d29ee28980331da5293e5278035005e29ea527ca4f007628ca586c52f0aad2bc651983a914fd07f6580822303f92bae4c982f5137d2b66338857295ab1c941b64ad1806a0db43928076958b00d43d3879f0e521c5403c82f51eb12b0617a8948955713cc2de47d1869e0d441a9824521ca090a0fecaab03fa0a36146850d0a162b42146cb7d0a322baa0fecaab16020a340fe47c18f821f4254bc5dd0b71290627484f30b711ff602980788eb713e4319428d869e294c1468ad1164e1ff41548b81216a2d72146ca5321d60d441468aeb15aa2b141d2875b1592089451d803500a6290457885ff055a2b34863869906da1e9c3d18729101601e43118a4b829a4312520c28d14a62b143ad8ac9219a2a5c1558acd14571af4863475b869e0a9c1508af1216a2b32146ca2b051a0aa4151875b1496431c02090eb1481292e02090eb0d7a29065b58b6116820e941b690fb044a292a3adc04121d62e545e18b590a5e0e941128a6700a643d41b6428d94a643ac59e875b16722904020828d1da529061a790d3161a093485a8b22851b0e947f441fd851a294c3fe81fd17462baa0feca5321d628ac56a8aed158a17fc0fe4a2b94a60ac415e821f163d1ff656882b1164d07f61108a3b145614bc0fe8355068e1ff456c90f9158215e487e8758851b0a345208bae94af014c0aa8078948343ac1a783530eb629045298ac51676010452b84f3162a3b4c12890ee962b40241108a4494af01041a7835106a6087400c805b148a4024769825121e1294e1a7835106a60a6414b84f500360872520c34f06a22e048688b268eb70d3c1a88b2b21a22e52146c28d15d6087c1518b548c03026405e428d8c022c541468221149d0a36146822114c50a36146875b0442295a4c8c7150aad1d6e87c804121d608845298a41074a439a146c04106aa2dc40fe83c107ce15dc4c8828d0eb62e163b38ed296e343ac1a883530a5214bc10e805b14a52646373834f0de20d441a98b7109e6163c10e801904850a361a78351051a0a2c4c84b71869e0d4c12882450442290258ac601044228ea300d0eb0c022dc456a8b9300820eac58a8b8507ce0dac3d387671da6097453f4b158756010487590f9162a439e12888439fd23b4a300c34710862b445158aed0ffa180456c47fd806a14bc1d4805306ae07f41f3857706d61e743d3879f0e221fbc39490e68c0300d4515852f0752014c1ab81fd068e43e4560857921fa1ff43ac85570ab2181c30286010df6177c3fa87d321fe0dac3ce87a70e221ca41c3909b00f143fe1f88ae6a1fb00d41d487a506d9402601a83a90eca1e943ef83f507ce4022421cb7521f60ea442187dea1f700cc29783a900a60d4c3d3879f0e521c5403b855701c617741424843806614bc1d4805306ae1ddc3ce87a70f3e1c4439487670e2a1e6c03c80771da6155c2ac81e3019602cc37d85990b86210a804c52f0752014c3ae87650ebe1c4429987150f3601e403b855703c6032c2ef9008a1f30d3c1a990f78b1a02a412550f586a21e9c3cf87290e2a01e42ac814d05ee195417f8b58a1db14bc02981fd0af20944769875d0eca1d7c38887ef0a66439e38a879b070e181c302860100f2155c2ac85c321361bec3e987f49f5b2bac5e18ba385622ce25ccc22316012d2e1638a66934343d44d04aab960243ac37881d508322aac87690e695572e645808435088243b45558ba3138d0b5616a8fad0f192aae5a58aaa97472ea42428ba2a1eb0bd44e64b99950a2e64580482f905e3b4a879c7ab0e252e6687586f103aa43b420c8ba921ce0fb45cc50f184862c32877c245161943b637381cb086a12625a5c21f16960aec56c50eb86a20d4c874c54700ce0872873c35106a60f641ed90e589e6006410e50e381361d9439780c0870314bc1c050e188a2437e02e839ea1bb026c06050db831e0d0286cc35106a625fe4bf82f511c1435e0898619053d43562c085b48f0f01141bc426593de0bd44cd41578b8a09943c3883a82a30d1c1a9815102ae435c17a898b21aa231286bc34706a20d4c4bf88bb21ab03247a487830ead434e1a78353200543463078298a19f026406050cd86a205a4865c67305fd43260d3833ca18f0d3c19f50c58caa0bfa861c3a90a5e43060298386a17f10fc33c50bd874a14bc7ac50bb8082425285cc451076a42de29d839ea16b1af419f4349869219fc3f850b38082) (ReplayFast.packedGroup 6 0x12e408e871f80fa01e40ef804f009a1c7c2274b9f857a1a7a5c8ca2f0a5e14c45c8843f15692e46163869e945f11045594a2d898e13245178f7b14592e3e3168344970f089457e4b2d8dde1b742fc4af7965a3dec57b4b07898e13245838f7b171d28fe26384c914aa3dec51f4af9898e13245a48f7b15f12e1626384c922192c767778722962f01442ac8769041d1a7e26384c90d3d2c2e26384c922052c262218ab28f5f1ca43d7460d8c1a29f257fc29b0645287e50f894081f303e45714afba0863d6257acb171ef62bd256bc6a10c451ee62218ab481f31ee407c8bb8957f008409647b580a2209a07ccab301f22ecc3da83f717591ed601c850d157e1d943d287b515ae2de250fca1f0946288a56bc0390a1a2eb457d8347088a2efa07ccad701f12bee40487670cb52b5e8188b1c958b0a1410f827a957f00e4286865a8f7303e481887b9049e2c723dcc0f922120fe41f180391766143455f87a70f712afe01c8bb30a1a2e1254ec10902592a06821836c949b0eac3ef49fb87562b1247bc58304911ee65bc87b586d61cc61d583a5171a04d452f469f8a6214bc55f8f7b15ad1396823836a81f303e45594343898e1324298852f153a3dec55440f988822eb41a18bb308722de41aa850b00760fcc07c84e5173e2e842fe8f0b0f3a15ec3f781f715b515ee26384c90a6214bc57f8f7b170d13965d9850b09ca0fcc01d83030f6a3c2a07cc43901f22e9a272c439174d03e607c8b9c826b131c2648a8081f30d0c5df84e506862eb45bc83f300762ecc2858f0b0f3a1f142428425083e04d407c80070f52026c1e28b310af61e7c38a87a30fba202c3d387310aea137457187b911ee188c35282bd13f62ae45238a4d14861a7c185801104912ae628583ab0ab127ee5d986dd0dd613140b484790cf229241d589fa91ef142c78587a70e52196447b814d02d229241d5807891ef196432a84c3098e120c1fe84c3098a281c39f88f68f73026c26184c500d6010c0b3869f0cb20ff45038f8711ed1a7e311869f025a063c05d84b50eb3032c7ab400b890a0d6418187b70f721c643ac800b0849122e26384c90a6214bc57d8f7b16e5122624584891e212ad626384c916163dec5cb410b898e13140854aad898e1324298852f16123dec5c84aa787d6133a4bbc5830b6d240e37f8f9487d73e442f34343976607140e6844315722ab40d383ed01360fac55d9119120610ec553850b007623e43ce87a70e6203040cc83431549240e55c81c5039a069c55a84850986131448189750332424c55286bd12ed44662218aad157207140e681a707d62aec88c86bd06894466552825915312cc62428b3086871af43e287a9068610dc55a848506062cc42bd8aa106162a7a1f5c09b07da2ecc283857722322ad421d8aa700763c2c3ce87a70f421ea4398880507920fac12e8a98a23315dc1ac83030f521e741b7843f154d445e307911582120a721f5c09b07d5444e16b8edca22320943f9438580aa14d41c247178e321c5a887c3bf0905442e5ef865e8e3f1f3c38f51058266079437c8f8909a144060f281590e821f9426a50ff80ba3d12555c4e91555425e1f48f0a868f095c1a35031898a1324809c0a90b1a0f827a9c60f05393cf6185833e951f131c262865691fb0c2c19e471d80821c7247dc2ed05fd23e61f98f0a91ab235447e88f9095e23ea47ec4a3095223f2546c0cd20252a0e32b844695030edc881471b81fe17f438d4a6f9f2217a2341c683212e0c1a535c82f00f9042e08584328c1b2a3c3068a7914de29ac1608a6c94df2a3c3068a7908862a541618a6c8caf0d8c79e460da1fe442c882850b06d61e743cf87c50e2a440432a865714d6183454a82c714d918360e281cd098a132435e8f5109f218343078a8d034e2a2c5398b31090a2a0c1f080a91ea60d0a32bd1052216142c1b5879f0e2a440426386550f4e1ca48878443152a195c3ce8eef0992164453682bd14ea44441148a3520622a047bd8a6f16d60b2417f50318f3e1c543d387290f3a1c442978b7d00a6155c8188076a2234414285836b0f4e1ca488882291469444626384c90ffa1d0c886d10d1501443e26384c9029a059c51a87fd00f22a04028910d9ef629ba885c04114d943fe1f1910921fe2a32884c4c50992441e2c083d8a20b131c26483a307560e9451a8a81220701741cd51018a16131c26490bd15023dec53785310ab20e8c1d5839b00ba28d287fc3e507e62a0a87ec69503160c827e3c57715e3144457848d780ce3f1a46ac8d311ae235278bc7031e2d43ee17c82eaa1eb410c2ab4fc3837a3f0a878c055041d43be13f82468607026c1f68302981b093c6064bdb97b60ac41598bd897b72f6c1638bf0a1db2dc4873cef30eba3b4a872c4e508493c0e3978f02a1b314ec1ce50cd853a431e27c8248a18b0c2c7ad50b58dd217e2807c689092940262c185bc9fd3160c2dc4bd184d641ca5e1c50d1da52e8e2c083dc973316341ef4b95a01e3b4a080c09b07de02f204bc35b0202025c3874b9382da058c0ec4b898a6201441074b8186160a725bec52f0752014c1c24b718af2095c11d4b6b8a6241aa389c76b0e252d861fa836a96bb19448484b5980320f725a0c03900662f4259ecf4b1e152cee31682fe9663040c5984b398a320104769471d8e3a3c2a598c6070849))) (q (q (ReplayFast.packedGroup 6 0x462602e8414a30f0acc1638d6c8f7f1efc2054f119e2236ba8c2ce07074a3812756cead1d413c467888d94a30704cc8bf5181838e0bb216ac6fd05a945fe1be8637089d0b560f282d4a2fb1bfc26a517b826205628bcc6ff099945de6838ceca2eb3dec1df51738372102a6c8c3ab075236428b8cbfb1b2a0eac6d7516f80823c2a8b6c05322662c328b5c1070295178e37f85e309a929ae0198a6a8a4f0dd42934e6b8d4e1a8c7355169884e120a1c4c53507113c66019911d0752014c78c516782920baa58acb150eb9459600d80928f331e6440a5163831e0d12775cc411d8e0ea475740e99dd603a2878c53521e145867258c1f074e39528a6c10f22993bf601c8f030c01000e01c8f0300052fb65f582af18252f6e5ed8bed055e30521e4cefd079106d601e8ed2833b06d40ce515f86160d028aec8f105ee27ba8adc05908b545660f28f90a2171bf488551578b2e273a4fbc5970b3227da8aac18b06451c96392807ca2a7014489751518a622e248a1c7690aad31165ed8c0088ff11f423f82fe98732fec8a18d94986b30e462283a51869453e0328455073d4536186829ca2971bf48a4c1e509a9451e6d982a71ad1451689d8958a28335d48a08bf28ee71dcc1075125802244926d2cc01074e36928a1c3a71b3d45061d38d76a27f10d45ae47b18f62135289ec311049144ee1798948a27316544ad513786fa113a89ac107025944ce3938076a217442c26a513184260baa061c21321f502fe39781008007030c00180bea25f00d403b912d8e4a1f7a895cbdf09a9178e3f388110bc544a63d28a4c84ef09dc2ed512792960cac4ad51258032024a891c035075644860288b89223f2c7403b509780ba0e72847d0f506d53f1e01d83e6801300240604f8d814a091a27fc5851f190a5627f829495af143c56b43e787ce3f1a7c8c4a1211d30fe29b8f90973f30fc5cf4b8583c22e12556c4a31559196e01c865a88471484211501b8076425a3eac50b0fa93c5e1a78f1691f300ec47c448f819a406a0bcc179091d446e28c911aa1cb095c8724e95828a3a525c3c651170d44760198bc2a1f704f487d4b4180822d02815c1ed205520e60f0883886df0d541b7477786aa1dda773c4c51dcd446e020836aa233080c100910d867e43fe1a2817f064529362858a4ca1cb02642bc8238810307ac040509b8a6e14e437950938c720b4a848c427211b060424c504385760afc600502f80ca0e6a218c1c7037e069a0a1c01b028610c27fcc58507c13e462be851b0a053e1629f839c9eb301840ec4e9584320baa068c1eb01a20762618cc311d2a30fc1d48e9c9d2b2e7c6194c319d2a2e7c6184e95987e3a52788c3a51b3d3ab675883a51d9138ee298820e9a83350415782c71c69350669c82b11a09341e6a08e3b058e341a6a0c2b1055e350261fc3ab074e3ab25cfcc3f074a30da5c8d01505392e3626480d503b12e1e21b9090970b128c2684b7d87ca121459884b70f931f6c3e44b259a6636b41638ec4963f17442814b0787963fe426b81bd0382126c371876e95fb165c37b85e695ef032c2e1840a95eb1b6c37186be95d307ac7a04aad82ee29c2545c1e1033929c60f0819e94af1bf48464a3d8dfa0794817909a945b0b1c1598ac68fab0e947c2460381fe2c7a246c60f0c65053e0a7843f16f1121e818825114e1112e1858242829f2c240a787d509160e94285809d007e03fc1b687a70f3e1cf438a82bb0ab2112c17b811c889729b40ca8ae8829f122c1d2850b013a152c0a78041090e29d407c836d05821e9c3cf8b430ece1c5432d82070aae2d5c58785dd02a714842c18422829f29b4565848b074a0274285854b01f200dc1b6879f0e2a15642ab86fb0f4e1ca43ce87c50e221f5407f861d160a12e45148225147a014c5be87fd070e2b442e1814f02a6112c84680cb104620ac3aa87f1091a180c21247d5886e2c145458a2d0fa928fe84687cd104528b62a580f905762b923eac21f16a51ee62908f510d7a13e42db471f95d2065c567469f8d3e2b1c1608b248d3f0abc1558ace860712148728302801715dc005457b84522d42271c03114ad138681886e50dba073426284c90d8a0c842c0829d00420f8226fc33b0d85122e26384c9160a3dec5c64487843e2c12211c6bd0b6d027629485310a5e027451f90ff08462acc2438af9173e1ee2243d0ff170d108e298852f013a28fc57e869f0576089457c434380360a6a04ec52f0a62152c04e80f9170902762978531013a2ad45c8848b075600d4516852d09b2137c25c82b306da1e743d387c50e7a1ca42708a8f160e0d0c07f8423023a10940bb871e868714c4297809d156a0acc2708a8f160e2e4424583ab006a13641b6879d0f8a137c08c842502a614bc2988b910916027455a8119068628b40a784b90a5a137c1d5803509b20db43ce87c5056613845478b070846113c3ea8755090e2ab2270c4c709922bda1a1c3ab006a13641b6879d09c2138c026870f018e2b4204ec52f0a622e4424583ab006a28b429684d909be138427184c7097213242218343086e0db45568b070f3a03fc3e28423084a1214243857b20623c440a9814f089e1f543aa804d0e1e027457a4f118a6214bc21b8b07155a137c221834301fe2e4424583ab006a13641b6879d0f8a109424384230f4e1ca439e8a2d0a5a) (ReplayFast.packedGroup 6 0xd4432386f2973302a45cc4bfd80ce2ff2931c6450cf1364638585cd09ae070420c406380c60872681d263058e0ac46814901816624025fccc6d0562326a367cbf91b221b3a5fec54707392fe65fe8bf7074a2fe2833c31320cd498e67382b31acd185680a82988c23185430886f2a4c3148c1bc525f87e6293292ec60b0c121bca92dc1df067202bc0cf52598d160c8a92bc1230256036a7b1c0cd1ec54956369865ea4a7146c2b952518c861904281524f86f641fa2f3c5c30bcd427614280df0bb245cc20b506983c641a203ec6ff213901ee38086be800301f4000807a8fb71f6c25b524d8b020f82925c39923863ffe2a186f2824b426c2b9411f824a047c1a980db03b205f47ff51f383fe09ea8b9cf5b04f5401680282ec80c301841cd480f8df647ca2f4c5c30df6154c2f4880f102a1f3c8b95249827a05c2511ca231a6941e60ff84f709e241e28b9c7c322e5491e1b0835d09f613bc922c5b707f5490e4a683351381490627484f30b6d48fe2c483d8a47b15fc2db51f58dc61b5c2fc45678df647d22afc5670abe3cca91dca8d20321f0c3c252398ac215a47995237829e2eca91ac53715b1288e69083a51a5528661af92349277286451184a9127509de2c38276a413146490451d58dfa47524f4c6fb13d1050e32481428cb7144c32d4fcb8d123f2a8b3c65122cd0f4634883d0a0e30cec8384489897a1222814c35320513fee82c8ffaa2b701748ad51ffa3fe45f291ac53f0a0548ce7328ca707ea392a918c25d1aa948be6538df3049e35ea90bc3f3194d38066068e00990f37d490b8ccf049e36c2606cc87181948b62c283d8990f097c12a825b18c130366068c6504a2321a606c25d181906360528315021e06327c2c05d1f0948ae29b85daa453362c65c824f1bfd489e7ad83fca44b118486f5223921e26ec910c4a31371487e29f840d212d487625987db8fb61e8290dc3e5199148661278dfa9ab3317c1298d4299133564126825919113f667ec8d56a42f37d4706517983e63d021f5c6ff07d645e2553c6ff154d09de2a082769fb3355412b8c629beb37d41288fd89beb31ac12b8d5a9aaf3604656824f1be9303612b825f1aad2fbe606825704ba2fba7c4c1e51f1146ee8dd91969d670eac1d38eb2a42b11841cc5213920626ea6accd5904a6319a908c259049a31d25e4c24d1791447e028911ea41f148c8cb520d8a2a36ea6a5c05100a6352a905c50d1d994826288850b1b71481e28685130a323a92267c1e1099d48167258c1f0756398a861d0c31815480e6158e89075639d2606cbc904a22f1a5ebcbd7181a2ffa798c40d1e611c963ef80350e49480612e8fbca3fb47f448b4de180a601446f047b18f62243a538ca7111b147fe37f8a6ea3fb26b41968954a3ef0bd44cb518fa31e120a8e3c6ff23ed46fe8e391be9c0332ec700824f1b1947ee6678e8b04a638328fcc32d134d47de2cc8f94a3eb45f42a98a6ea3e7154c2f44a8b82ee128c54548a78a1a3bf242fc85f0946229a859c51921653bf61278efca3473ddc8d18f64a3e306fc0e780f6a3df1b6c7cb442b8856120a8f6c521091944ae37e912b14ad47ae0c08fbaa3d30f0c66451e780aa0842195c329065624728c6d18d1fa617228f2c2c11a71478e6868e13055e35ca074c0e909a1478617b88e6a3bf231417b88aa987330e415e8ea11d620e9c621438980aa0e2245dc8c511560bd445d51dd837a135a8edc39500d120be4178078a3b30e3c0344fd38dc61b6c7e951d7874a2c328eac6f513d91ec619489a4844b0ba411282ec875f1ec41d751d38946271a8e8ce35055236ca70fcd871c3e0ac474651cf8a7e0e828e6ceef16d5472e307829aa393035420a49af935e0ca448c49e98dfa27a24f2c4a313c9471e0f081e511a1471637f8158a38714fc1cc51bb89d246ea8e0c01d0032003c10c8ee900d10a5674a8294a37f23bc0ee8916a37b414c14489aca37713ac2ed4a07896212a450351b98a2244ba8d6c6f10dc61bbc36d91ac9e0f1bc43778ebb204a3c1a8dbc10f061a0a5a8dac061073945ce31b837d22e6113a8d9c587048d46c6144905288db0efc23683a0a35f02940ec51ad9ed608728d5c201040622448aa887ca353062c216465d8c421bf432e4751894605dc3a84ebb8b0e09123cbc3c31d750c160f0817522fa1e5c18251a785e225228d2c4f509f2176a7c6c31d1f1a0c7a8d1c187048d467e37186e90526467c17651a18b621afa8cfc1c70645460e2be85b68f8303348c187c11f3146761b89196a33707fc10182e6833b1b8c36d86c282b3077426887e50fc61d043a4819d02b1197632e84d0a33314dc2b951978afa16e258fc5d5163d36860aa8cea95830cdc47f4a719582256230cc20306c6186428146cf9b420e9c6cc46ad83c222b232ec7e50fc6209440e865d0d9e1ab2267ca71099d465619d86c0a04b0284123417982f21efe812848e8c7f033409b837d0c7e1efa213c4270905464e7318e55074a392a8c8c2f711b1463e21a845a884f109c5ae518d8c622bd28c3c30b04891a0e25e8682a2ef1bf426a4901816224027c4cf89099d430e70583ab1c093cd60a482ec8d070d2c341474f8e9e1342683cd0722ee461c6dd4c459a8236cc67582b31ad129c679a8a708f5f014c86187af00ed2f6e5ed8c44a3172f4c66683ab197d)) (q (ReplayFast.packedGroup 6 0x2234277889b2392212c92d809f1e9113461b083630cfe19f21a4c4b10836227c37a8639050221dc1a6836106c612ec0f084af09a21f843f487f5069219f2258c28110ee0d7c1b085c10b8e104c446441b88ce11cc44b86f90836224c230888f050221dc1a68751026611ec42a4467850221dc1af836101920334233884a883711844478473112e12bc37c828110ee0d341af836106c6127443f849520b205d437181c908362234066847b106621520cfc69909f616d40cf84b11f9a212a258c36306c21a6427d85b509de22343cb849d10fe0a0443b80cd111212c40ef80b11fa9067e34c84fb0b6a0d7c1b092e1112e078437c888909620a0443b836106c6223426887e10fc61eec3a4881d091e4064449849d10fe067c1f786ae8f2f224c44484b1050221dc1e187bf107d13ee444835d06c23caa277c35f06c24b82233d1c911190a0654b879711463efc2338281113613bc27d8869068216dc2cb8e8a9f7f119c54b879711460a0444d92e5111a216c014801f09de009427d835d002e0d841b1849d11263efc92292a888cf1e5c54b88a310b60ce443442818502119a54bca9725d7403c4494a979a021e5c42d92eb112e128c0f092e5111a119c9768a970502226a54bcd0109de13ec54b52ed8b2216c444d85c3154d4bae7f684668f2f119c140879709de13ec2db8d008f2f119c1b08fcb112621a4972888d0502226c9758d0b111216643cb52eb89de13ec1ae836107fa16e2685c35d06c2100a680c35d06c2100c7958888955b3404685474d8e9a2ab26b5c2f70e7d2f265e78bc9178d33566db8d6b054e35f25fccbf919a9403e1b08363201d4ba62e189029fab3f54058819e8c730d7c1b186390c6e21ec5ae888e88cf09fc23351e98fce1cd48194fb59112212c1b08ff723ba216c44980b123d1119e425889b08ce3ed497592e90df611cc44f4fc981960fa41fa8fc9101a179a975c889113613bc27d835d10d216e42cc8e9ea5d32224972888d1136032c1b092e90bce20543e18fc907860f9444991dd0b6a3b0a7dac4671112212c972888d1136225c37f8fb525d31664434446791364b94446884b08ce4ba444b86ff03ce170c1ae83611f2a164420152e988e24b94446889b110201cc42a84690902223c2f4889e88cf212c44d92e5111a032c23388971f33079c07787378e6a1f9c03e4467a5ca22342e180cb25d203bc23887330e6e22043dd88151f32203c4478467113d4ba60f192e788ea2152357c3310d5d4b962ec92e48cfb21fc33e849d11254b961af836101be106a971c1c7037e06a2970c5cd08254b7e0c09058a5bb40cc7f18a8ca48f400492346c981be1b227a9cf531062043c77b52db9cce36cc15a8e8ca5b314842dc4d719ae20b0c6854d719ae233c41568ce09ae30aac1628d70a5af1ad455543af8dfe154c1d7474f83c2128c3a752d5a5763caa969c4af03c24172322c5430c8a437a248c491088d48362e68f849a07340c90652d1885e4a7a967c57d0afe1bca0adc13105ea056a421c51910854b3674392cb9cea0fcc65a475b89d61d6a964c99b05e223c2903d2072412366c2838d988c57189431585029087010442149918ebe13744c852c7848e090c2c5831ea1eb0d9c29890f4a58b150c32283a0a587001411c52c1a546333295fc3a109e60f8295ec09b01794aee06a80cf07b94ae628a850b1cd94ade01d92b58a1614c484751cf8b9a473a8bbc1e722ed3cd63288f34a5670eac57d8a4ca41b48346ce509985120c1c84c90529203151c10f8f01043922d648088b4a56302a42c68246a55f13d427685729c470fdc7174d0185620b0c1638d009a17342c15782c11c45342e68e82a91a15067e0ba8331033d0cae195890ca03b131c80e52ada02a0a7a22cc459074106ce03b8b1d20d503c628c88f881d703ac0d980f086970d2c0988754a557014428583ab15a146be12180a1235d29be37f8a6f00f94aa6444888500554a9e11492a58442459a951ce9d07ea3b1a950c58107bd45ae2b1856b0a05411e8b581d88177411c05d529f87fa4934202529d84be318a906cd031c560abc6944a278a1648324bec3f51b6125ee4be897b0b36289a2dac4fb09de16d294dc4f309d615ca8f9c20123e51c4e32382e8841f1c4c10741fd8a2607f432d40bf817e1d9294cc5310aad4a5e777820a8c7f171c31f52958af2168a58ad01f219d07ee0fd80990e1d1dce28d85f30b6d10962fe842489b7026458a84db09b21dcc11c4b159da618bc3ae84dd1de608e2317cb151da5189e31786270a054a4e1a985d70de54a462d885f8831314ec1cc418583120612947c221077d4a3635e85bca5171a3493c849aa51314842da43d58d1a140c1ea849aa50f062c34a831ea4f30d842909278830b06140155285871a175420c449d831612728eec70523ba3e6a346c68d0d22140a941c5cd0edd468638191a0a503145447c527f81aa106293ed1990ae649ee29d84188c9314e43248502a4f3160428152778bde1bca870c3b721c149d62e692738e0e17e2938c3b724df010c0b38092878b130425e83c4883f17f425e84bf083d1f2625e84bf0bfa49b43e4841ea4db12f425d86a109650e0626084bf07010f1604d83c49e973d2c935c4bd097e03fc21052698e162102933c02f00ed27ee29880510f3a27ec777906a9e4b17347929072a4cb) (ReplayFast.packedGroup 6 0x7c410080b30b6a323220dc1f1069a211c42b886b10de0324436841a9e67212c1a28172909707c4131884a9e0f072c0e181a69e0b06042df4ee98a3616da1e9c3d307f9395e0328f589c772f5c0d34e119ab2069a700cd8f056635926f6c0dd00552746034802a930f27444c389990c7e2762400c6e90db619e22aec42f0055156e2ae84d90ab51c3e29f8ffe84973bbc71d870f04c6092a315c80121e1005e00b862a9b8b005c8b54627802e189a6b8c01725150f5600b83d48d1b005c3464649802e19220c2c017030935be00b92569ab3005c8164d43802e48e22afc0170abd342e00b9250823f005c08f4d01802e3f7a659c017231932ae00b91c0963f005c58f4081802e020261fc017187d325e00b90ae9843005c8544c1b802e41ba5f7c0172105247e00b891e97af005c8204b85802e3df22e4c0170b911fae00b87ea967b005c7a34b31802e3cca593c0171dd104e600b81388057005c0154503802e140a54bc6a10b412a2e01d836d07e602ea43cc347164e2b5a3aac20303fe1d5443c4a2784a2097463a49ff98be095c6a149fb9b8a093c63f49f984023f62491c499253d0da601d8368920317bc2fa83c383960f0a454c3251ae1228e0338900913f1a2435f489b8a3a48d2449c26f11250a562808294913344640b9429183060a4222cc54308b1225e28c8a2681b7005c13181f101b503a60f380e89127161c78342958c960a523d7c3a90f5d223e06e91d8907f1b84176477389fa08043b98c8682e721940b9883e911303543b7417382e60c9c432486d840607fc44488611e6a21b2444c131111121b64368133111311d44284877913a223443c4173840608040b98f7710f91d565f388528b6b08cc43e435d83e2098c14242cd811e08ba0b9c1f1040221941ae82cd02e621f2166c2331bf505ce1018201063605cc0bf88770ef60d74450886503e20d340ff889110f2216425e84a9111221243aa80af0b6a31ec1668c969113223c1aec8a110ca080c100833911120d7442c488f90ca13c427e8201050616dc700488d840607fc17d8360910b22540f2885290ef080c0ff8201063a0c6c370918090eb2214059886490d333bc1528d6e83e321d40f8827d109107c60f8887510d209fc44c888b10ca08046fa85c30dfe079c7ca41f183e2225242fd2590679207638192908e1335a46bd82a519d5173e42f88a883e321d40f880d323de47ca0f8c8750b9e07c4384887708e211d440e82ff20f1222643288a1065e21f20f8c87508e2173c27884f703e211cc2b941f1840607fc10084d7037e07040f89005103a2206117847305fd173e0ff82010b9e1c2c43fc27b10f7070426b4877840607fc10086d90db60bb40e7827a90d3037c2ec91f2883712f40bb81df0835216e6358c990562334242ac201190d212e8008284907f08046c3883ba43232d23bdc18b0ef520de1e5904a8ba7174c13d483383da069a3e6c37d0f761f3420586d3226d207600a801d01250a4614883228fe7114446b47d98cc619b437947d793fe248c25489f88f7f14c428685588f7b17cc79547b3996a3a1c0ca8d1a8f2f07840ef88c28ef7080c100869506451d560ef88488ea71d4c61383a91cf11d4e1d383a5185d1d4628a836c8e931bfc88047478752391a38ec22918611bd665583a519451b5660d83a518411abe1d383ab1cad1aa63bd87ec8cff1c1c2b686788cfb2fbc5eb46398c8e0baa2dac0c90ea6496a014c035005113ee7268ca889df1b8436144db99620f9465944d1a4223562258c1e722ee02cc81b449d82362a2a247c443035911a66f682b11c21119e6c18df7049e32ba20dc0b1204d0f0e0e686f286c7010428c83e5167a2cc21b0c64705cd0d7e3d4879d20350d760bf831a869347a403e43098a321c72140c29b059208420d8c03909b5055e019851302ad05e64fd8a4c813f144412b859f1e0a1f7a014d12d00f1009629a91e6803f17148e34017813e228c00f8017005200940d8828102f24aa4807835d253d0a061af8361239105e604f88a325d60c244468897013e228c1408877093e0f0c24781790f7a1eec43f87d70fc20d2442d9023046248ea1a4c7d90d962e12184c09f11463fb40d8c281050a027c451801f002e00a401281b1255216c468541b187c6027c451900f112613bc0d8888d1f6a225a0cfc1e701d9027e04f85911a01027e0cf88970df2027c42d84d125be224c25086a9050221dc1a684d1033e225c258809f10b64b7c44984a1061218e444f8461111e0d741b1861d088e045c093885503ca441415c905c86131be425d90ad0fe906c61b084ef214222320cfc09f10b61a64923809f10b64b7c4498889094a1a64800889b0b6a1654761409f89a20a0443b834d033e106c44f86390dea12c41a48897013e06c441b8793061221a20d8c4bd0982224c583888c813f0d2444b846703ba215404f8469111d027e23381b1013e106c44f86f509620a0443b834d09a218e41b1836110fe127444984bd0fe61f3c1a4889722fe11c4440446789a20d8c1b0887f093a224c0bb841b113e1bd431c828110ee0d3425884bd10760d2444b84670eaa13ec447813325cd13ee1af836316ba11a443d813110a9027e1b1836110fe127444984a902ee134420d889f0dea18e41408877069a067c25884bd0fea1ecc7e086d50f061fc43a383e306be)))) (q (q (q (ReplayFast.packedGroup 6 0x42c25b419190920bbc1158b0503f2075c43884b90a422acc5d983a30d02143404e861d01e20f8c26384c506ce1e743d1879f0d3e0b043e287dd0e2a195c307848d16d2156434c84e101fe2d8c24284b7096610840c8912a8d0303c41b8884e897307140e681a915662ecc04e80f106e20e8c30e8b2d240e12e4340884f85822d7a340c0f107460f8c1b387a705821d9c5b7865b14f112e637286dd0d8a03c41f184c3098e12e426284c914522b4c567871f15de0d541b386a7109e1e7449f8931125e24e44a189410fde1bfc52b86370b861a048884871888621223c9c50d00a21e4a436cad3055e2ca20ebc84901e20dc40e986eb03ae0fec7a8860f05da1bbe23c82fe83af08ac078837103ae084611483be83af2124078837103ae00647a2840509ea3d420ebc22b160a2ecc4248b09076e11e437781d7206209ec04e80f106e20e8c1f184c7098a132492692bf165a012c17f82850592038c108886d0eda1e94420486f8aca140a436cad316fe2944589851304a2209a429c4c709920ed40c4484f8aee15e456d9031158521261158486908f2a3c429460d8ece2ce2243c84910da121c5c18a7d058e03e2243c86d1766211c07883e3098e13148b780410f4e1d9c7698487152a03e408b8a83109d121e37286dd05860b1c07c860d090e29e435f834490db2bcc53680f9022e0acc2238a8f158d216601084329083142c01f8f0a8fb7291c5268b2882f32ecc0bc92368913195c5a9448781e221bc20184871525042e56d848515c903c626188411392131442080f123a62442078c7db0912042c42080f11097273417b88e881e3122417780f10dca1b74375862d10961afa244c841098a0d8c37286dd038a073424486c3088606a2244c48901e2210426386eb098a0c9419d89c5138e27344d3862d0cfe0bec84c8994909717cc33c4489821603c442084c5138e09fc4208985091223a22bdc33b1eb912260f2834d10821bf426482830af618dc09989c3117e03342e38489081115ee26389c48217216408580f10af6210442585c704fe242a2bdc841098a21b41b184c90af611e40e281cd024e06a47b782f9098e0cec4e289c3136a26544d38fdd1f0246c2245c051091521be0e281cd034e183408b80f890b32164436857b038a073409381a91ede11ec17c83251082131c26289c5138e0d8c4e6899506761bf431b8683134d21b6093886b9566218615d8ae290b3042c43040f19082130c4e480f10217210426291d281e32104078810b0fb721042628363939e12844e3410b89862722078c8590886210442c88610882048c34c86e50dba131426486bf0d86441c426833b02160a740788ae5158e2b4c5be8ada81e303c41588bc117060d8c5d040f194e62cd45978b2901e212143ed48638266440242cc1c5039a069c42c88619082244242ec1e505ee44aa42ccab3032a2a2242bc855125a12844944855894612bc5044853909e2af454c82b11541213e5168b3f055e2bca426c4f909da16e2425c841098613142648a03140a128c493484190822e741f28b79087e21265178bbf058e2b8a420d1091081211e284850d15e521065dc83f715111dfe1a784c30e0a1a2c38744d189a2370463d824f1a911dee37c8ff28eab17d493b46cb8b5216bc28145b58b5616cc685441b81b2037460d401d803a0bbc20d85b50eaa0bcc44e45b5883611ec429441b85ee0bc443b435d873e30c200ec865109616d41ae90010d962254425817306760d74426801d0b9a17e442485910ef6079c20d46cb86ba17cc42a45b583e216d41ae884d0efe1b2c10182011906324c1588c608eff212c1ae86cb003a05cc42788571ee60cec42086cb040607fc11582e7108e1dfc43248578b9a17e41158201190e39947308e670d4221ca427c84910960d740b9884f11320cfc800867b0ef622542c88173064a079c44888a10df2128479d484f8b6221d2426c6d70e062262425c35d0d9600740b98203004613f4100833d068a1dec345870324b2072435f85cd0b6208ca423c2030402386c23388610512218a3bfc77f13f121161638cfe9073095c6de4793a23a00cc3ae87650ebe3bbc29980278e2a2dac16480268eff1b2c3bf8203049e0ac464a477f840608046f58d55056237da365c1730a021b2c7a8874d90aa2192365c35d0ada1c1c00e85cd02e617e435e83452002225436581e710911b2e2b6801d0b9a1c1c2fc859102e60d148008895067e1dec20dc173064a22847c8889084670f7c3b741758b8a240a013c559149601e200ec84902ea009c00e889510b2079c0f88233083602bc80387350fce20e4450887d0d1646aa119c23310c9106e431877b10dd08ce0f38173064a07c4057874d200d05d620d8027003a05cc19281f1108a2134427884703c205d41198a8d0f0a1dfc3f487931ffa1b2c26a441b804e00740f8841b114a21c442e823303be02bc5468fe3200d106e013888b10ca07c411992dd015e2162013c01d1092009c0b9832503e2222c450833b10fa2194119923b151a0f043bf8fcb0f2641f44484027912a079c0b9832503e2222c013887d0ef6219444890a31f221f843f3877d0e6a2a3412b9032804f0c0434c833f02e500761ae884b1e66080400e8c8710c9007601180150e1605cc1018027003a13f410086b50b620f7426b91dd037a0c8c20d92a91092) (ReplayFast.packedGroup 6 0x1afa4fbc185093127d635d924092c70aec15f8db284cb099447849398c720bac29c85728d4f1a9c3528eca92633c4c54b492d80723c0c496492f8b06461a496c039257902fe01c825d017e196a1e4c577079124a61638d1a924f132414d4921906217ac32b490b92160aec1518d049217343c1578e1491ab36b40ca8c6a91a7318c6be819519c5229625784a1124122860c381830055227605383de912b308407b489183823f823e5d0ff0639047e1a9813f03d2047c3e5817101123562445caad1c02339243ec30b106121e628c916e90ef036c13d487584d64ac2439c5091dd921c607a81d890db42940a0843290d7010c3ed4861a1d20bec7804857825610c2429c0a503b1213e424896312ba16544b2484993ee27d42cd8a0087b70f741ed85890931211e0ec8d590fb51fae28d87eb2479027604e8e568e1f02743874841813a38ea3aac09d0ea91f6604e87d88c2b027430a47db813a44d23a7c09d259d1d0e04e90468e7b027477a4731813a2e4a38fc09d235d1bce04e92ac8dd7027494946e5813a2e42092c09d0249047e04e811e8c23027430846dd813a497234fc09d2495018e04e80628d03027493240d1813a0342271c09d2135138604e8f168993027480a44c7813a41da262c09d210d130e04e8bd68973027481444b7813a405a259c09d1e35122e04e8f6a8913027459e4487813a3be2210c09d1e41041e04e810687f7027437941d9813a07621bec417207d08d604e8e57073907de845885683a7183c5c041c58a6a1fba0c8c75f0e2a2c320bcc1770e9d053e84a81c50f4d04d612e83f52165042e01d836c81f3008412440f1801e413204ecbad013a110c0a78486813b03e40a6809d108e064204ec43f0216053c5d98ab301f2027407883e305760bdc56988410e622bea085c10b01f2053409a819116b62a3c59082b1159504d607c814d0986131c07883e3029e2acc5d9810b09122d1c420879f0e2a04d424183a3013a142c2ab87a1100a074c375923704120bac56590b308420abc590860f05323d441858b57161e165c25b41358caa11dc0858489168e053c5d9809d1572292485e837c81f30fec21f810b09162b8c0a78bb307f648dc07c82af1642045c28684c5098e195c5a980ff08421bac0e9820905d6183c14c830b161e0d6c01e8179149207dc07883e3168e45bc09a879d0f4e2d24777876700aa43c47698235001903e6245810b029e03e453a448b87f6218458443fb95c60fec15d83fb15c6053c07c82bd15290fee0858a7501e20f8c0a78bb315c614340858489168e45bc3d3873d07f603e2244c10b16a2110443543fb8216131c2628195006e04741fd80ff09122c821fdc10b054a0acc5ad437d96162d220bcc14f02f22acc5d9810b01e20f8c220837d168e0eac3bb80350e861e9c0e28af886fb053c0bc8ab308822ecc04e80f107c60df432c82bd25662b4a1bec14f02f22acc2208443176603c41f18b8307561ddc01a87430f4e2ad40e2c7290ff905e60a7810b0dba1bac08b837d02f20fec0e284370cf10fee08b837d02f22a3c08583fb16420abc56543fb81e20dc41d1811706fa05e4547806b029e2ecc1f183fb0e521e9c15287da87f700c403c84e30915071608b83fa82f307140e9806b021605c40a780f107c606445a98179087e2dea1bec117038a074c035810b02e210741be819087f707140e9806b021605c426184c709050df6085814f246e0736104822e8323053c08580f10dba130c26386eb0cf2427c241414f821603c40e981c5039a13140c88441045a05c4264837d07f2069c1fd84b30d3e2e745448485029d12ce1168a5e86fb08b40c88441021613841be868114c90df6264810b032210fc220822d09c212cc25c837d0dca1a7c55946e5899217f426180f103220dc426381c503a61104085822d02e2120c32a8a592062290c43c8a348d3f042c0aa8b5089672d6c2598abc8d032aec0aa8b5689c3064421f86dd0dca1afc27044b989721a845dc44e18322073422081c50986074c085822d02e213140d388d48993064421a8ba686fb064421f86dd0dca164435f844101e20dc4429810b098e13142648485142227f450a837d16922e5c15f8aa88973064421f8bbe87f728bc0c843038f521f14181419195c60fec0c88443057a2efa0c8c10b0322111c54784b915462af41538aa08973042c5a88a8f057e0a9459f44b382aa29a20c8cb7909662b8c338851d021603c41f1851922de1e8440284b905760abc590848d0d321af45ab84b703222c3a25cc6710a3a042c07883e315460a8c550848d0d321af455d84b703222a7a25bc251252912ce0858421884212cc55182b5154912ce15d82c1168510865658a99056e2b3a1fdc10b16a10a06178899883af010c096410b843e2b8c085822b1765042e424843f0215053e0ca88d28217075c424814f021603c41f184c3098e19cc241814d02de2de43a18a5e83af075c424810b0986131c37584c90ce6120c0b782af050221b4528860f07522dcc1cd801b21f60a6a140c50d029e027407883e3098e13241d2916f07561e7452a8a471dde0e6c307804b00360a020ebcb091091064681883fa82172124339822b10e22acc0eb8b0503f22ecc07883710746212417783e3098e131425c852103222b4c38f850b06ce1e8c3ee869f0cae183c246869909c2)) (q (ReplayFast.packedGroup 6 0xa542814b5b8e0608240a881ff1c012cbe5ad83fa95832b044ad47538d9e2cbc1608752a0530c3c14c50278a3616f280dc48308722d7280bc95b0956253a80ac30f0dc92f3e0c08bce903b1c0c40e85b10dc61b12807c4e10f612f3e0e583c302fe2f3a802c1eb01ed3ffe29183f90b7a0de434480112541217e42f83449ffb287c1a24ff3965215221a0cd590681122e0a8848a965710c40958fe09403280419f49fd87f22caa492c509148522961d48bfa8faf1f5c4528925094627f26aecc6d04a63572647c259049a323a7f1ccb11b0a093c6fc4fe1838e02ac59340bb807602ec1b44b11a1a62c427efd20322e209348614def993e35cc1278dee9fbb16b42d385f50be6342c55286b10ea937f61908183124e0c7265bcdfd196e093c6c44fd986a22c9c01581d9021e0bb2588cacd14ee093c5884fd5830a22727bcd1f11ef1287e0f58f3723e23f0c07b80d1143d3f367e185be9f8314845158fc0974f3f0c79b8f41174d3f066be8b0e9f7f32fc1278e049f6b2c641278ade9f2b38241278dac9f033c94839801907412ea61f98ba8807f00fc624464d8c9a15225c8cb91139d3df690b8e609be337c4650824f1ae93dbe29187869ed733441278e0e9eb318b403d4f518dbe1bc42fc4f498a62450c5b549fb93f635427a3c6d921693d1602092b49e77094412e8c909e4314347904f33887e0efa790c03322d93c6e1d48e0a9e2f333c6d882591d150d0645083409e2731ac12d8cb49d5f3abc74f83a51d8d3c0e20083789df310043c34ef58a32454a776c2c71a6d0a2e14580249d07162c1224e818bfe36ca611cbcd17e609746114cad84b232b273fc25b04ba327a738c25d1ca1395e6bd8ca704ba399255dcabb04ba4502525c09d1496076270dca8f24c61a7a6abce43193e0fd471e4c859aae321412b9230990b318c1288c849853091412184eb18510cae70d832a9c7714e4329432f934e0cbc4e74e1b86720cb44d94e01843637aa6fbc7030d812bae57588e6923b0ccc19a891c9bd7169c2d68b3116f135f635a857f0b7935561048151043a4b5c50a4d2d91d2273441a89c4934323a417ac2f51341347e1dc83fc95132a244b1c963057a34e2682c2a7057e341268ac1cf0edd341e59482e89a0715fc34b4cff814a44f266bcb2905d932e623186530c231b743084ca3838607440b84c958a362f8a641c51b0b71197e37d865e968f0c8c3478b468c67147436e863298e3046c6884c618a36494c92086bb0d6a0492614c01106f12d7e0aa8d36943f033c5f74935943e12bc25089348d271a3c3498dc4884310845af458f8dc2163a572cae50e3d306e517912497d3463c1fe4be38e9e16da2a2c5450cf2191c10e4bdba5623caa5d0c58b1741163e2c78b2897af1a548aa4bcf8e9e1a5a5e0d193169a2cd25dfc5210eb616da5dcc5b30b562ca25d9c6dd20d92eb627e84f10b6d2be600c8af8974f02741d04ba1862609125cec16d02d2069a5cbc3cf0edd2e4e31089ea972323a44e6865d83ca19725c1c9c10c4226fa5c0c371077d2dfe04e839e86870d0c1ce4b7d8dc20c3c17640638916018a1edc3db1e551bbe23b86ee96f7169c38185ad0d6a2de659483fa96e71b8418782e896df360c6b182b319c52c4e6c08b131a292da6380868085030a044774b638afe2d7e347850296b7407432685029503341c6818a810ab5230646388c11f22230a4cfc99f13e52c7658e80789587266456189ea96af148c8044b53937601cc4774b5183ca22aa308c611088d2d2600b8800968f1a4c2814b4386a61c3c79c4b3f98b62f141d58c5085eb0bd44ca4b3da0fe404a59ac70f07392cbe5978d2517d20e9c6964b2f965e0eac1d28be2965f2f841d48d1e965b307c73183a91ca92ca6327864b0a0504e613181f106a608f4188813903b1126e0c2849a9647114c7bd4b2188be194a2c4c58907f52c4e1578e18961f199433783fa961735d46bf83a51aed2c266638cbf074a3332582cd0317b60eac6834afb8b06140a57cc021029529d61fd83230992194a263c4c70346068453a4af386220cf2577c311014a23da572c31103b12b8e13181f106a61aec2d585b30c22140a56dc6b50d760fea569c73105fe2b3e334867707f52b2e4c982f3137d29a665c8a6919612b1e6a186c495870bd44774abd867223d255dcbcd19420e9c6514ab98142038255ad1670905292601d8a48956739d474483a51cfd2ab68c28e0a955316f43428502954330ac5508e88954b342c33c48af817202cc4574aa3815e243a539c15f02ca07623a9c75314e639c2550c3a91cfd2a7e36186e10a922cc254cc455077d2a5e2d28f2a933f267c17a88f4945328a465c4a9594aa16da549c20902a21324170874f0a05297e52f8e74835307240e081a8951f1b8436b86789513258c6754a83875245b253ed221121d226e371889b0d8529e60fa81d894eb052c0ec4a739d020eac6144a6d9c8a0b1c6864a6987562f3a532c52f149124a64948e8c94bf3a1c1f28e8294b339fc61583a71ce92956685848894a31adc36e4a4b88aa0e6a524c50b211d291e6c583ab17e9290e0288531164528d68d28c3e945f05840b581d8945b0afc6c74a298cb232f250ac48b043928466ac81d8941304240154a0580ae4622501ca0318e2141c6374a038a1a144c66b4a0183d605fc0d349f99662) (ReplayFast.packedGroup 6 0x55a55dd1071d6d29668fc8910919b01442988c148f7b417446346c1985e300c95b8c268ad32334057892a827f04fc117456196621b020c4c09d03b20284015413f8be61ef40c48157157615840c4856f0bee17cc2f88157027e15a41a88be722ce3f3c08486e50dc214e42218f1510260d144da916b181a296418a8b7e8ad317cc2b088130ad104fe0b88f7124922244651813f239210646438e57152e0bca429c0a110a506262f981890f7b1584319c813129d15862f984048313055c0f4818904fe17cc2b08c870be64ac447e87bd17ce15a61798e568ac309fc2f9908f190d06260ab81e9050617c42b785f31e2600742fb81bd0ad215845ed86330386118c0c48c1d1582449c4a6914514b22f9c1cf801b0dc930766a18df68c6712dc80541898bee17cc2f881890c652f6e13f92b10be60ffc3de8ac79e26253a560cac11c7d2af68128ae49577049c82a81709193042437248b5996a22be2b688c88e8f2af446846d588a63582357c7470d5e1b522b6c8af1169055e11785f30ada055a0c4c283003a2b1a0abc4050ade307438585dd0be209fc22e81571c02212c5ed8c8682af135c0e09233136a39940ab92b1190a253a0abc76f02ae062455d4e6b83864322734cfdd0c5a3292195c32b224d264e47382f113252a8e55188bc983b30741174e499cd639bc3528e6887cf4ac41fe4147828e0f9a6bcc451238530762b68f608c1b1184308905e82af055c60e43e781ba476a0abc3e71aea055c72443e78a2200d478583e70f4e18346bc462b8c560e1260ecc19179a3f1c60e51e1a3c226fa3a3ce4f0e8e3062578c57915e13d867b08ab51dbe47ec11752119cc6374c7a28d7aa3f717cc919827f23f63214202894ea3f748cc95883ff1cae253a8f9c25b21653f860e78fe0a3df07046b781a6a3d3028c0ec51e791de0bdc4f54fa58d160cf2546ca8d1f4a452a8f2d08521fa48fa7b0c56f045d0cbe197894e943712a450d4c25839201a260acf610aad300631486310a052fc61d5884297bb30941638bdc854f300415e82a717e1300660a82a3180124c628989311da5055e2bb8156a3b30fdc653502f97fa40ba8e9c10d053546464218e3c97f3464470a446997f233541278468a39f15e40fe51c98a762dfa120c24104f5471e1fd84e30bb545ce2ec86c901be45ca5a1cf7b1686174a8e0c4e30a0546c659482eaa05f459c1cc902f0a860baa8d7cfe9232e09ea894cb8922461db40599128a30b17648abc0df04f5402e80585029ac30fec3878652995b2ca4173483998e620e46b0480d901a46146568d809cff455c4e5480da30a39fc94e45e78bce203457b51ab858638fa8d2c26f2365464673382b11af5463e58f8888a31b043c1904a6d94da35ca8c4c10d0539461664f8d7304ba390a8bfc921256243f27becf7d1c953a9658f8412866f270419b890e94f30b7453c4e2d9c5a38941d28e309987330c6cc825d1d49421e27c90869e9f3d3c1cf516f938226ec25089b8a2db0abc6e551378df21d62884c2c323c924a64948d869d6f3adc89b91089c4f389c6cb4f179b5e333412e8ec69e273c5c789825d04be361a751cda707de36c2740ce811ad1303660691fa86270c4c19f4e2b9d420ac47124e279d460ac47134d67a39e17e266cc2d9061a0762454cecd04ba3362156c2ad05860aa471542ad9b3a0ab46b3488b9152222a8b5c9cf066e2442660d16b1982065c628516b8332064c6914f4f9e9e1c3a8aac6b70d622de28a1cb99082d45061f38da6a27b321c4a7513787e6486a89ac38d079a140a854c2031ab1163e374858e9f0713a47c14aff805604360868afe9c9b36a42dd45cb8d96172c2a44ca58dda1b7c33c44fb9c9a13ec85483e5194944b6290874f0d6216da808c50d20223b4a895c58507b1446e6ca897d18d5425638086788b13425488d45858b0a162288cc0251d6144463ad9288a21332fc1f68e98a20b3a848598db2a1ff0ab41618d68972b1efc2868b94a16b440c86f85d5111142c62448adb02e542be3748889258942b61a886470e9d41be337906ea137426c95850a99c9a328201ec04100792a963808aa4a1471c043614b7986a22de2850ce871996064c699509ba0fe169201fc03b007d00f601c803d18a1426637486e30c362c7a84acf0f0709423e95883fea1171434001508789da16da841d27907f941f658f8418a0f31b8437185489b53148435b874f0b71364e5948d0098d331a46c98d9707da319a6c9c3e507d231b2634cc691b260fcc6d4506f8cca1d3c3134935899624d204fc3f5013d06c612781b09ff741bc7fd491d923a2b02790c3a91e413ffe2c08ffe946b17b451a4855895a215283bc0cf01ed40a630b90288d9741bc365445980ca1162837c283003941660458085011e0074015504d8b5a169c141801d0a05122e104848a841f07e4107409f8af2027a0fec25d03f902060b980809ba314c46e84d1785820b0c68b4a9787c62a5a6e3ccf3055e371a825ca892161341e68381ff05c93ade75b8ccb07d23a6a5c9cd7b1086392a4f6cb9313d910ae241842b16b934068cd8d0085e72734179899495ff043c0ec41878042061c57f50478e0e19e2820c60f063d050e14b8143053140de31885c888b743a422d503183ca23a2816cc3d1d360eac7604e01a32225625c2c5ad0e062e14598901c852b))) (q (q (ReplayFast.packedGroup 6 0x193206bc0d7048109e62c382789413080c5044afb84022bea65cc6d919712e464258b90849707e41254a75869e29d25e0c3a317812cae0e78b2a87b70f8c1ed4e1b8a764852701cca51c3537ae3818dea91371b6c44d4a9384062a4a6b8c5211ae1360e37190149abb11e41084cb7927a32f2482c97912ea12a44824c8fa34a3c9a437c51b10dd207e40f8b96943738045c9493d9c06093c6c74937943624f44a184a1126d28966c18a2c903f0e3c73e4199991e357465b4197993e06640cb8c4e842311c410847db9ab206aa249c229050a207c1df4211820a0dc424987db157e10e410881050b6616ac00e91ab05fe3b6414288f71ec242ac51291fb253d3b668d582ff0fb6124c55f84390422067408282851ec242048c281c91dee4a7a486c333064e2432510d131107f073c84047db803a124c08287db087204ac09183188fb700742498211020a3b640ce845f050a09ec10a82170442088c8c6907b0fb50c6651083fc8423124c41f8abf235610e48438105042223dc83990ab157e07d47b0929f01be176460e82ff05b60b6418c4211892620fc8d5845f01e2490408283fd0b023ba47dc83a104213ee610f918505092afe0088abe9adf0bfc5938d6f03b139ce0be81aa936746941fd483f936646ac2498105003a0ff4054883e936746ac2498105003a26cc41fc4390246463472e83fd20b216047748b8100ce0e3c9268e73211a20fc17f49b3a3564904082801902fa117c7dc83fd07421604774822917010cd61938335136546360958123005528867ad80a9256242ac926802b071e41fa50dca1b095e128c51050fd8b023ba2249c10506e2124a850c29b231a0a623d9c7b3214134362c18f7e8927041484f845f145a062617f8351003a08ac114888b05b2248432b81131062124c87e8b81035a01240fa8188993f34347208195193d455e48b833312a9296652c894e991708ac1df4c899bda1dba253c4a712090f9612c8c89049a0f9464551438b06468c8014f2781f20fea6a1d1432309345e38286c28fb70efc8e68284820b24a40828169235504162dd89291a8613bc8d5822b0fb6010c08281d68fb7350c49491ab05fe0d442dd819d08be03c42208a411e4e11c40fa8439050a087c8ab80df0fb6004447b90ab2285043e14d8299021e3d7a678c213050920ee6788d17107509e613c9024a3d309d41425175913a47a49504e9185f249226a1c1ad024e350a647cc8f196d350e2388285035a16ec4268591003a3a4417f821f1db239740ce84ef235e09ec1768523222a042461a823d03b6350c447812b0055350e2d28eb71a862722748c285035a21342dd8e5d09de44c46c1cee31da1347610991669a2f09641268c8c99e331ac6ad82531b0d3396110822322e9338e32c887294db362415e8e90945b29b468e8ce3145a3392671c2b9056e33c2536ca6d1a2e360c1628ce2982b1b6460a51aba3564b6c15c82bd1b0d46ae96d91ab1af5223e0428219028a223a8fdcb290a062c7c2b2821b071a1522356c1e70d5935ce8c88d729dab3b5472051f996c60c8268ec2bb056a0af468e51db8446459a8e8c3bf21d208ba505c10d052d281e5038a0a90f7104c20a86db10f5473679c8f7b04f546060ea86f10edd45ae1d48eaaa2cb0e342ea8412a1ff0d4416d874ea1931dbc20a85d5073d402e0108115085e0f7a747cb1f0edd28fe8a681a68c6f18dc0998a3f089d1ece80587b28837106c20c44b3834606842594d998026459244bce8f112e36742848d98844b026c1074105820a048c112508f85b60c3c1fd4e7d9bda106268ccd19058e39f2715ce2b1b290c6617f870d06a20c641765085869e0a5a5cbc02b1bda2e5a714cd25055e38a2112c2ff153a08925eac70f21bd291e5238d84967f2cfc5ea505f9a4234d41d58be4921305d448450559a420b1c7504a1d88ba417a505ca0b094e2872186cb63061a0a4c191500b832e066462a4e858d621adc0924a2596520a4c8c08f649437286c5124e779cee0fa4742486d89ea195c4364f6184261bba6c5c4511ef51d6e3ad8cd705fd0c360e3830d05d931960518ba286330c641e181d8821731947b08d8b1a9236145fa8b6b0e42042a7b0cb411d1e3d823fac5c50fe93f7620683be9d4f3a9c1fd4ded81b237b27e7ceb71369017e02f84189f8f3b2475083ab18853d8676988430eba39e46ec91cd184d3d7674d88431b593c2e494911518393bee20c80d925413ace4e5898502ea27224ebc9d710c623b2632cc65108632c24c0c9af23fa240c2e2898106522422277c6d909dd19361c9864c9c3f064c557481f9e7209ea3a8c7510a2a207a60ecc1d1c3d34a616082c31a513a9e24585da8c5f14c43174e1d96621b0a69dcd851c3a0ac473e4cd3a0c23b8c30b90848633076418c918899832c9c1764bd597aa30b466083ab1a76064c6694e8f912e145c2868ea6967f065c0cc8b3e985b30b473b83ab1d1d3a5e6c488431ced39ce77d908c9bef0fb41f98e729a87272c97489c2892f060424b4ca38d16185261ac1ad1eba4452085c897021530be01d8c6a983b43fc8e84c158dc21ba43768b2e913b160444e4c038e1e140a5edcd8919ca06546324929925244246d982c519d52b065d18eb68de7049c7b4431793160bdc4704157986a3acc74b83a91d4d03e62c5831701f21bca09fc13f08f6) (ReplayFast.packedGroup 6 0x244c19689a8974712b42534329921a0ca246fc4ad0236237a5c8c6bb0b752d462c292ba96870a0c4ab4b37a2661562573c25d1bc92b8e28992010cb52b56387839e956f3cd485283a0952f014460b465f97be197a53fc1ff00ce00aa53ec17323f128a62ed90b0927b24f45144a3590be0c6a509c51b050609f42b18a351529279605383dc93a71aec35a8adb04e63a9a49ecdef2452196449e490582e62cc48514115814a0c548639188811b02344e981148e131c244a6484f845e235c61847098666243a1f8c3f106111b3e6218bfb05623042362d07310bd1abe01a8ad483df213c745412992161c2208ac08d0d5e07bc08a81290242279444a4115822a3de2357c08d1f85055e35786cf057a055a08ac08d02d20452194c94b065223fa348cbc9255632c2250cc09255637e20eac8d704f646148e1416384fa4ac208ac11502e6080c1008fc310bd04565098437050611e423a81d502c611ec231869100920be413e8fc3022a44444268f37094104560f78a7d022a1b7c3738a7f09321b140fb890494fb0cf41a2834f0d7a045250bc1cb0392285a08acb8d03b218fc6108f13190e23f408a4a1385f21a4422381af1889075650984371e861a440f7828301ee07240ea80cf1246101453cc6e10dae44b250bc10d239518fe4a68949128a254431f895294273d0c348804903de03dc0678c2125a2111a348c08d0d2127ce231910293cb0804101885f02e51a460f7869123e211040b849df91ae08ba348c08d0d22274e0938fcc9347145c413497592ea36e42878dba92eb143428485071b791ef66098bff0562311a348c1690f79129e4ba84a712d912568558f5b04921a4424a47bd88f208ac21a816f08f611d423182f904fa1ef24c6d1b718891ef621f81ef1e8224a47e183451dee2c9414187bd13133b246d782c71a691ef64c487bd14f926264dd881f13191ef63de855313a626244cd863f13b52636509898d134618fc50b49d78b76290470e44918a4612424b7c5231fd1259e6d78f3b1d8d24fe6218bfb058e2f92490c345067a1a2c03d45e992d225c44ae896f0bd2259a483d1d3204a4282482cae7166e0abc55b488f920e2412436ce871a660b046d6481f93d6154c4dd47bd93ca246a365cdb51a7a0abc71b45058a0a078c46146c1839e04546f64697981a042a32ec2511925194e9588c868c6f195c8bf88308adf3c4c085413984da04e218fc2db063d141671088ee893f1be426a4493952e321a1e9cccf1a6e064c745412f845204ba105c5ad0b4e3fcc6f5412f88ee11e400e812f04162efc35886b705fe0d443148c8b16860a12105c47108f204bc17f87d104560efc1058d5d0d761ad43878285043e007422f8f3909260e84007801900360f4c0788c25034635ba1e9c3d3088d124e14287d1093e42721e9c12f0fa208ac1df86bb0d6a1c3c10f83a1003205141e986e90afa0bb430c89210b660f721e9c22b077e04bc3e886bb0d6a1c3c1d0801b00320a1410f84930c222b8c577843317463e6a105c12f0b76490400e845f08f2084438686ef067e0d141e985050a360efc10f828504c6082c8c2888f20f60c2c8c68c44841705fc1a882c907c60e8c1d0804b013a068c255820b0eda1e941b390551b2912ae6f38d4d058e33d2156c2ad1a75128652086531b51127e2ec918506762b6c5778a7887a704bc5df89770b6e48f41e94491948221348cb865315b50f4e097821105fe0e4687f910c8633076c0d391be83132ea4542412f825e16b42d385ef003a1bbc1a891551bd62dec59484f509c23c2a097c47708e217d42f7856f0dde0d4400e849f0b5216bc594845f077e087c0c4812f09ea132430882ed0256048c0a2881f074104be0c482ef043e15bc24f85a90b5e1bbc00e85f50bde2de41a88bb3077e0dec23c845f0c6e2ca42c883a30d960e445e78491022e10e40958123231a0f4c18c8697025e197437c84a113ad04be33d8f5d03320c945be87bd025e079c82e8f8911e912462d485af1652124422382ed10da06fc0e783d31fe23f620c4c21f04fe15bc24f86ef0bea17bc1a88bb308f2117c44b82c90bba0e8c1a2891d03122afc83984ab021506260c484468cbb27cc4ef873f11e9127e23b849e895712ac0cc449f955615bc1df837b0bea17bc13f847908be11c43778f81093d12ae26892cb245214c42ab87f71dde41ac3608bc8893f0bbc1d186370cba405c41d833f127e0d8e1b184ab093d19767ae8199064a2e4432e80b319951246223835105b6248432b84910ea927b66358cd1058e315231bc9ed11de27ac4ec91d50c6d1ef65a887bc9c43079c5a8485990b20f7a493d085124d300e3a78c02984b06840964b43984a148448f92790a062bec1fd84170ca22d0a6dbc33920b91b562bf86d50e9d309632786ea93cf012421881a7184a384249fcbd705b63c7a499c90b19d60a946b4492b8916087242ac3b1082912964f084a51391127e1b1849f13cd07de42a81f7125624fc2528932918f0fec2a4868c8cbb22ac462865d118d3626685904694db362471082a31c810ae676a8a6d05720ad46db5015940e2894768834f099126ae051907c922b245419489aa9ec33bdc9504f27945a44547684deb86a237aa76cd1f713a9197617b865c940f41d4516485590aa281a6c1c5a523c9193636b8d82866b0cd489342418baa)) (q (ReplayFast.packedGroup 6 0x1d0a4f4c25d1af5278e7388ca08b0b16148e349b3a0ce26ca1f0c4fd00460f82272c03b09ca40324d1c28307fa10144c0c5810845252e6268c5d04a2312201fc03d007d23ee81889c89133145c28c8e529127459c4d0482fa16e277a3ccc51b14aa494a3a4c4130832073c8ba46c587f60b6c30a469180723b4a2cdc033105d12ae812876e80cb1154032405fa1d2017c10e44a184822e121f5c07311b10ab638285b31c3906ce73f859b0e9105667ad8402825b37748948e7a803f08ac0ac8173143e007c08582fb025a0fac0ac827d055a06cc60e42ad811a2afc83980f107c60a0c0719241210e247410e8ee31f8628d422088971792128476b82ad1dfa2fd48a98d4882b3007c1f5812d02160bec25586b502b22ba40d09005019e110434b4159803e042c09683eb05f612ac13e86bb0d6a3fb41928117011a0a0c07891bf067a11dc2308ad51f860bb454e8ee3008e46a461892231376243c0ac88e689570a0c8438345067e3b8c57481a104fa40144a583fd019e49349588bd6884f042449343eb825a15bc00f412d82160bec00f8283025a0fac4268ee318390fae17d808d050647c47e1827d2072213477182ed03d62ba406880f72376319456d90af045611041df8c311f9d0bb655f86c483df148c482412d845607bc363812d04fa07bc255810b05f6007c0f580f7019e3f0c14186770cd22d447958427181a0bb423f83ea884f323c96342ed99a60c6c6068bc912b907be255812d03d647c413e881303de0cec38f913c83df04b40f5827d23e2042c14186770cd23e5c4498798825b042c255847712421b1c141891d240607ba085c22b025a05cc50f812d011a007c13e821f05da164418f8abf20e63f0c0468abf05fe0b241f1828301c6110444c91bf021624747af89808217225c250842702161344348922891333f0c8bc8f970dae1a5e21c89228d231a441278bf522a63612213c4a114d23bf4523412d811a0bfc00f821f05da0c7c141812d15d247c450f8ee104062eb455b8fed1702406a096c08d05fe007c13e821f05da0c7c55f8345067a41cc7f685ab0d6a16cc35d8291025a00540238b79233e2c7c50c929f11be109a176c21f063e007c046869715d20bfc8f88fc3143e101420084fd0046080c21e83e120b60bb234bc08d003e0c7c10f827d05fe0b248f888990d8e247422083ff24064ac434b4899868a0cf4202868b008e2a7447d456f88821012255c441003d0c7e115801f011a0a0c8f88fc3043e09f417f831f0b76213425581eb15d203447fb80f7019e41cc81191151e6a2adc220910e89570a0c18f884d0b76023417f801f04fa087c7e191f1157e41cc2558f5f222a283a255c27d011a2afc83982830b763fb452082ff1f861aec42f84ab153a011c2b78eb71e624a841df84268adf023413e82830b763fb48df859116850c7e00f8fc323e20c7c0f580d101ee033c2b7858b82e646322b7c31f03d603dc0678fc323e2034404682ff003e087c2b78f7305da080c8c6456fa3e2087c04682ff03d603dc067833f16fa22648c6431f803e087c13e808d05fe268c2b78abf05923f0c14186c70e1a24744f192030216303412391b30486162c18f83fa93c7011c54e8c1c8adf023416491f11f2e1b1c36c891d05da2a7402392030add268e0468345067a1a2c10f91f111f62a7447e80471337204c89e49198aa62562484c58b048d0cb64d7832d25d247f246fc441077d1d2e6088e31075638922cac0511345007e115801e89570cf4847885e893b1b4c88541e58a3e0de20d9c701033a328c851401f92523f3400f415985de47140ac89e313d212744f7874b05f61d048bd899a803f09f45ef81b3067a1a2c00f8fc3095506ce00f83e304fa2f7c7f681b30b2202348df828301c631144c489ed164a23f40f28195122e242448c41e599f6229c67541b384fa087c1778283188a24fc4c481b311fa0eac1d48c8703ca0bec2ca44ab9f621aec2d585b306e2427c1df83fd0e1e4ac430c885e803f087c00f83a303673b3c04680e3095624fc4c489ed00a214c493381b30e520b243ff82ff0caa21cc3df8db2803f3f0c5ef88df0b7e1ad413e8fed003d0c664da894d0172243a00fc9ed13122c94622808d063216441418b43182602e448c808d0506007c17d8acf035e465c2918446982723fc256895496870a0c75948df97be3fb47e6833d0d16311447e8c87129a023403d8b2512b2253c5a188ff0aa6237c69a48fb9ee601ec47d46378c6e111a604d2b108012f7e4948fcd068906ce255893f00a206ca5e4d2031fbe449a250cdc1094237fa5d4cd191b09283e27782ec941b0d1449449f184b2462a4f5c1eb1f8606924d4c6bb0d6a16ac59746538ca610024a5d2410a462eb44bb8b4691272e8444983fa903f310c76483a91d611e6664383ea829736cc765825d19a10196032814a8f1f3b0c665825d1b591d262cc89f0875b0ea466341e5929a25144ab89590b8a0eb200fc01f103e0794473855311e5007e3a48553136a26ec00f89828e9327344c5801f13d51656380808d0506251446c89571292171409887490236118447f833b0d7e19ec4aa894b12a61bfc3c743eb928a253c4ab85c512b616544d483ea8e931d244aa43ad8aa6203c3cc83ac85b30b6408a81d887d70fac4aa49a9a02e2552489c97b141e165c506432d92a2) (q (ReplayFast.packedGroup 6 0x1c0c2d885f3050600742ee83a311be04bc23b827f0bde11c449d813f0122241c35a86bd16f2225c76f8b4f1efa23ec1db89350eaa18d41b38ca11b9e394c6ba8e4f1c8e2d140fc85310072243402a87f70e223bbc1c3879b21e200941589053019a04dc04b878c86cf0d9c3cf8715084e243487a8dd6884f35fc73682c70562344c2138e16926b05445ba8b551e8a2b22483c283025e04fc23885a7003a16b438184770b6210b449a86b11ade3b7c71f8f7d09ea0edc2218549035a1bb452c81f5120e468a49ac283025e16b449a493b8bde09fc141812f0be608845ad91d0926b1c0c141801d027e0edc54f48df8882237a48acf6b1b652436284855b0aae2c3432c8dd091bf17cc141801d08f211dc1d883bb11be08bc2f7820b05fd237e21f821f20952266316860c90df404c1fe44a791fe129c5d1896a8d1b07240e081a6885b0a0c00e8c010b6234621e1c68d078610b2430cca7032a343a39fcf011526459a0eac52100ce151c1cf8453073a43ac0ff866d0e9e140c305860f203a1764430406191ae461403081d486370c6c7854707926a24ea378c14505c915163838544804f1e743d3879f1dde1ca401346df9de64b0a32bc22d156e1f4231bc6550f7d18667248e451c821a8472145959ea21f42280c521170a3a1224cc6f10db61ba42f68c94863705fc669831a8923104c13c841485db09ac11742cd84de48aa0ddc2cd011e0bb42488fc31f3606ea176cbdf003d06ee0dd808f05da08ba248c08f08be0b34141844d011a02047e1859508722afc7b042cd86e21b1c2d983fd037605cc0478283089a16042dc8fed143e3f0c22f83bf059a14047bd909f226a0f3c08b8109043e17ec5e88a7f005a3d7c23b8699011a0e8c2488f6706d2380465b82bd0ea23612248c477011e02342489157121a2454700873f11b1124636381bb011e08bc22f84910d12126421c84350b2b09f431b4501811e0a0c30c85b90a8e2e02248c6c7037611dc04683a305da0dc41fe827d25620da449e8e00863f2a5c6e642ed83b62f7c141882908be06ec277808d05da3d7c7b28fe90cae148c2238abf17a10bb6047801f063e09f404782ed23a10e1632c8cb685db023c8f882ed05d10c7e2208a2c85db0a0c42691151459076e047827d1e6e0c7c0dd84770d7611c435a808d0506117c117848b09220e1422088df19ca2e9c57481db0a023cc456d82e105d914062c8828307fa3adc759438583761aec18f8477011e3cdc13e84910d6a08bc24591f11f9a14047cd83848923023c117828321d247445c08490870b0a0c2ca852306e225bc1c28a9310bd165667284471112195c37482e88a031ad435d808f045e122c13e8283089a4ac48e883bf1e622b6c170885e870b148c8ce431f811e291a166c31f03760b3218fcbdf1b8106ee28d808f03761b7c35d8173063e0dc42d583fd1f8647c400f822304fa46c49588f5f140d0da66f78d72863f06ec36c86df0e021aec141851b1fd2023c18f8fc323e2088c7af82eb140d06ee28d808f0506088c1c28f231fd215c4280831f07720ed40468eb7011e038c1d1884b09f6253c5e68df106d222643d38bf31aee1ca40dd4501811e3cda1c2c477076a023c79b837107fa3f0c2808a1f044637fc2d583e30a360e8c2b2827d10de291c59892b10d860e14309885e870b023414180e30b0a3b7c2038bcd070a35d46e78c191ca637c42ca438586d21e7438888991a8e0e146bb48998612093c44c8c0722a636fa5e6cbcd18f2318c77a8ca08a03088c6ff8371011e0a0c10082030a0207c40b982630d6a3f0c1fe8f37064637e42c28ae9067937fe0478dff23e2080c11582e49bff16ac28d808f23e246c40478351003d37e622f84771c753706047801e9b6f03fc8794c7f8f6623fa63dcc7f04ba096c63d44b782e6228425b4c7f9bba096463f46018072093c300444d8b0211320eec1dd11b12bfe10190f901522bfa6d4c039172935be27984e922aa3e0a06bc503123e035a57ccaf910a534f636c82db124d34ee2908aa90fb134ce46b907f00bd34a677d91069a332aa436185bc955315fc5544b71895e36da44ac1090406023444a81a3153921de0108011047a21da56cc3f52371228e45188d690e3147456c47fd832623fa3e9c451216d1dd6290923d23062c3c5df43b380ba0ecc049444d8a460fe42dc441b803a010c20d8d991cf906ee02983a724cd025e3e981bb012e11320c8c50d223a0ea40c8472d8c8e4252393c7270ff90cc60798870818302643ba872d100a2dc40608331252932ae28385571fde3c22651c0a71835324e38185f88ac305cc38085630ad61582647c0ed033e1412645cd2917513176028859a947f28fc0d64c4d842e09ea10ac2150509312665582fe84e30a14138822e988f1afc60886870d0a3712612ccff034d304e48f82848b1706ac0be858a98232a3c35f4b5da05e2d725fac47318c12f5e01c90e30d21077e867901f2529066e0ef80af0335227651a8bd711392f7e36f86e70d852f268b98284956f08ac55b4b858e06147435885a70bda29448e04b7d835e42ac832407b8d8e419c03d4b518442350a55bc223027d1dee37c8ab70ef52d0e3f381b91f412ade0dc8f56907b070481d47cd819620f43e6873294d3160496c4a479e6e007a507c2970532008486349e393c635d23a1c107184a) (ReplayFast.packedGroup 6 0x367a10ec2ff05d9082e00f8705032e11c4105828521a609bc1fd420b8b66160c10086e10dc61a2c59882451eb623dc20b801908ba0e6c1358548832f11c48698bf50e0a434c2c1820111361e6427185390d1644b49138441045628b200fc27d003d034e14089032591007e25580d3091602342c182470042007c0cb81d72095065e114801fa0061a2c958858321a6122c10084e1032e1c04851801f043a146c22d873d0cce138c514820b09210876801848b0d16428c2c182470032434c2ed419789c2122c2c1824700324ac4869819708b618fc520821d0217042c117463fa56240f222dcd1f1905065e7f68583048e006481292b1011a080424191f1032e146c641927d0c9243645f44197a1a6122c801810b23e202347f6848309c2160c12380190bb613bc22d91428327065c64f8ca90326344222dc1af08b608ba2edc68b0d76285411744e19fda122c2708583048e0294046801f0e5a176c27786510c23076c24145db8916160c12380d3011a2afc00f857b11fa28b22bdd1f105d1007e24590d3003d138624590d3003e4ac42c18c831a3e3fb4100851b1652400c345824700324094869808d09c213d4957829314523c0486444e18a36080461f8afb16d214f455a4457982a342c24140d383d61384069857b2005034e22b80d3011a13848698ff703d6122c2c185db0d6a33fc0ec814903b6120c1378b6888af1384069808d21a607ac2c185db19fe0cec0ec88f715f2115c1378ada8bb707ac2c1908889c309f4255c5bb12ee4ac429183fc8943160c8698abc8917054c290858304023fa47bf90d312ee1ac435b842d15f61c3c83e827d048e414421f886e885b434c528860f04de450a129cc6f1abe094c91444278afa176a20dc0450776024a209c1e91c21104629189fc87d72f4c605824f17f50f267ca8cca87870fac4594397937e1bf44dd437d83ce3f9c6474121824236bc2858d948243143428c8e9c819b08a420b837d22ca13cc27480cd024213a477c83fe8243175420b8889050a13a427984f509ee175420b84132302459444483970a860e4c3b780d906fa151c0e791b1039203342fa87550b620f0c0228ffb0056024c7a78121087e10d4360830f14490f0e27484f3082e45941be83fd019b1e1c1e185b9019a16f21e1cf2b22790e1e1c38d7a875b1c2c6b3437d8baa13cc95884aa86cf14842db4233874e43c439087de8417104420b892f06fa426400c87d283130fbc04d865b079215dc1f7825d17ae12a457141878f4a42ea0b6c2a31c6904de5e983ad1999044e48e9202812f16c404b85ad019a0de413f85ef001e1e1c78e87030be6044c117820916b6054450a8d550d6224a2089c5b1012e16b40668379002209fc83985ef0026003c2d385f30506007410f8113026e37ac105823302920e6a09bc5b10b5a0de40089073022617bc0098f1d0e06249c09b863f10761af4622413788c6118417f41138bde16c42d68379002600443818187124e06240b681130dce04da0c4d023146a2274824416d8b6216b41bc80131e3a0a5c0b6862d03121ad44454189850600742d685a71a16428c3aa89011cd505b62d885ad06f2004c14b800f1e3a169c38182ff031210fc0b686c3067a069c0e48edb2191062635a86b11115061e2d885ad06f2004c2d38703050600746f58b7904663ffc68a41378b5a169c38185b10506007460a8b2f0482460482683c307bd033604b85ad0b4e1c0c2d885f305060074066827f0bde087c114813703121ad419e8b79069e13845978d0b05fe0d9c2818d611862061a1b3c1690c21061e1a784f50e1e3f3c84d889d030e2df495041898b5a169c38185b1050610b40c488af196a1ec44da834f0d163adc1b38dfd0e1e426a0c4cc312406150c2708328826f16b42d38703026e10b40d68e5d09ea048c119818885e745c47e382c3240508ce27a8283003a2ca485284e1053906260938ee305fe18b460e41378b5a169c3818283003a177435a86bd06762de4801823303122b6c68582ff024e07a409b89e6831305445ba8a4f1e0e062495a898f1f5908ce8b88c31218604dc5ba8a850312093c18441378d6a2b3c56d870f05fe049c65c41138506007425040cd812e169c2d68427046609fc09b80cd1e4a044c17986b50e210bce2d885ef09c21d544808b75031226847dd8a59067a2d92089c0970e06169c2d68427046617bc13f8283003a1b843768c1500be04fc0898413140a2b5202fc48b00bd044e141801d0b4e16b460a86ed0dc2025c3818bd5050600742d385ad182a1bb437085b10bde025c20d8d910832120c0e481c1039e028c06e80890e9200ac4fb81132015033604b85f30e06169c2d885ad084e0334119827f026e0a0c00e867f0dc21bb460a869f18620bcc75b83dd18ca328a33fc5b10bde1384801867f15b61c4641d91448cff2dd40c48a851f6a253a119c5ad050600742d38b2906a216c42f985ef0eaa37ac5ad86890a9204fc8d890fb205e44940e78232819b025c09b85a70b5a109c38185b1050600742f780cd15963adc5948b7916b643ec344813f224a4a82213c283003a342c316867e86cf16b42d38283003a0d445bd8b29201e32d209bcf7d0be604dc13f8d7b06ce0e1e1848e4a86cf329c902919300ba1c0c12c824f1c7e37cc35a8f25178104de7be80cd8b6226d204bc5ad0b4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82c35a833d050a08bc29e827314e90dde5b783771a720abc71a43778562211210bcfa50d7d065e0cb83a31fda11cc40e85b108ba0ddc10b83b30416018414242178e0a135c0df81bd1fda00745dc85b107f216ac1ba8ff710f6085c3618b79067a09dc66b8293182509de5bc89e70a8209dc48f8293168d085e35a821686ef1c147f6801d177216c42d5837706ea04948cc868b0fd608ac2eb481d8e0a1afc34586c71fee0cf22ebcd9305ce008436e4197832e08a4220904a88cf119c1638cf9049e313a0cbc7051fee065c10b833d0d161afc1fc8fed0b620a1420b84d7038206f42d58375003a082c92c853d0a06184c4e988808a7b175c626421786ea3fb400e87050d8e0ab440e819d050a135c10b81c1153e31341d9820a832f3fb400e8705146e1b1c156819d0be6065c29e887f050928de1d18ff70e0a0cf434586bf0be611cc4354a35819a437c9704a3387763dba216cc7d07ea37920a8c1510859042e0a8810a9133054444c4a2f82a22be2515c151183514060a88500896705442594a2982a2328a429c15110a51d0e0a88742866305441984a1782a234ea2c2c1510b0926ce0a889b2935305444d4479982a21e62362c1510d8928560a88ad485b3054416c4a1382a23362508c1511425274e0a889d2822b054408a4a0b82a2282a503c151211d28160a88c028dab054436a49fd82a22dea463c151118d27de0a8917493cf054475348c982a22322306c1510c1903e60a880f8935705446b0498f82a246224b7c151239104360a8810c92d705445f1493d82a229e249dc151225524d60a88e4c925f054456d490d82a241ba484c151165d241e0a88ae49203054452548df82a22dfa324c1510c9122960a88bb2898f0544263489d82a229ca44dc151145d21ae0a88c60908f0544569484182a22cd2031c15100c520260a88b0e8ff3054456747f582a229423edc15114a91f660a88a948fa30544423477582a221aa11ac151046902760a8809c8e1f0544387475582a221023a7c1510ea91cfe0a887d88c2b054430a473d82a21d3a398c1510e791c7e0a887308dcb054438f46dd82a21b92092c15102491aae0a886dc8d3f054434f466b82a22e32068c15101a1138e0a884e28993054426444c382a2130a244c1510911121e0a88486820f054408343fb82a20fea0ecc15103b1198612783eb1e36381a32bc0cb06f918be0f18ff4821f043c7bb4567811a0a12210c6e1084112762b385530939168e0a88d3b208d1656286862e8aeb46340d6450b82a207a450844db9e5a1aaa255c1510ee9128689a8e8e802f054428d866b0cc2158c3a7801717c50d761d1835c892341fc958849087cb025c2de43c38e7e43a21b3c58302e62f442a387f9014a140c5b1904086a712ac1b34047808e2a7215bc2b706a6363c12e8e9286a7096412f8dbc856f31cc66d825b19790a8615a82a1056e33820b8c08302e10d46634819907ca1f6c26d434f808e1012197c08f23e10a3661f8800843b0d343fa42078106022445041d187563b1a0a8c1d1087e05420e8cbbb15be0b1c0a88441155d07361e1894c83973b6447541c3812e10420d2c083011200aa0a8c89d02a208a40e681c3039606945ba8a3b146e07444458a6283a328ac5a541cd82a2072c0d2898f045228ec52281cd14c628ac1588a66839b072c0a882291476070c5ba865b0eca110c3d28a612502299a0e1c151039608a45194151969a05442988b750a1606940e881c306a20d4c0e6808d150a087425087d10bba2b7c58c8207049e1d7c38a913b0aa9087632b81cd011a1652104c50b2089073632b83511dbe32940d2834f0c5a0cfa0e5ca850cae05445ba806b04120d445d781cb01c602342ba86550439072e5ba8657051a2ebc3e88151075614c401a85dd10de290c2ab80b30ffe1d9c88e8ade834b195c5d7832f0b222a142d181a516ea2fc456f41a5834a2d341148a5a834b0bbc1978591039a072c54285a302ce06920e5c2ef0cae0cbc2c8889b150a168c45281a58386072c0d28808914b110c652489b865e16441a88a850b4629c2404cb651c3e23fa0e6c657039a05422d1c89b15bd15d602880350a1614c41d58b36865f0cbc2ba85a311362bb22d1c25f04ba2b322bacadf14ee096c548432f950a2d945da834f06a60cbc2ba8579048a2c62197cb750076227419788090ece2f0c56f432f96ea227428583f5069e168c2cf86990bba0cbc3e880e3069e0d4c56f83ff1dfa43dc58c489d8cae2eba44dc25916222db2445c25d06df14640208ed30eca1e941b74657845a3cdc32b4009801204721f7c3ef1e1921be1d592b48fb737dc73b47d39eb64ac49438b3c838b0d5c0e2478d80a200d41d58a430b3244ba216c2fb20522b3a1eec0a31bda0f7206bc6bd0859008e01180d68313144c0c442cd8b0e0b323adc50b23ad03e636b80f88e93023c85a474792123f6a390c6e91a790ece02283b28e2308b455b403f86ca00fa376c1bd142d141671085048dcf023c802464d8dce1932360c08f20ed007e141801e8d5b132c8df808d0d5919fe246875a8c9311ec65c430d89da0c3231fc34f1bf9176e0b987da81f31b8c07c44e18e8e2362255c52122a90c9e1938fd689172d0c7c343d987be26ac1ec421d85fe08ba105d0a708e6065c2d9801f0b0608041058b29043a0a1222dcdaf114a) (ReplayFast.packedGroup 6 0x1c4238cc71f08ad1b1674682c71b0d1ae611586a5888210fc82544218506007419f842122190c0e181872b21b919264938a070db9182e4498482897f12fc36e8021031204322c7c4a710d90b6e046862d05fe0b6c11582290c1e080c2c786b70a421ac45028f97170e3ccc241458f84fa10fc1ed858f2562100c7958ac68b1f0f6c606858e89ff1a2c7e1832087bf348c69383f718a10f6e30786b90d7a1acc10183db07be02347cb84ff0c62182c32884a5087e10145c388131432161c89e460b9eb2120a27fc6b907be3e5c046860f229a1af430583b9088619c41158405102616fc21b8ef711fa212c27f460b87be183c8a6860b222e16fc19e460b87be0c2c04786bd1e660ec4202899a8b93276c4f7885d11e10f7e35e80e107be0cf227fcc8511fe23742538c7087bf1af421f8405102613fa1edc6bd07be3e7c1ed43dfa1a20c2c35e808d21960f7c642858f887e101431943df811a1af43598f591dbd0f6e1ef860f229a0a6c01081af087e0f6c86884ff861644f21efc60f0536006c01090d106162df476e843f229a1ae435982030c6218b458f84a509fe41fc752892b07be13cc53a8649050a117c6cc82ff027d13fe22989aa88272184730424385763c42092c2bb1a6d0386247833b01c23d6c307829d00420a6488b8f530d721acc51f81c1024a129436282e104f60a14305822d19250496307820309fe3fe42928b1e81c3123c307833b053a0a6400d80210d721acc09282db0d8a26cc07082430c6209da121c60f040640da070c27501c247a20c4c26d04850496247860f06760a7400982990282006c01091170d721acc31682030826062420185250b923f44170858f1b32090c13f8125045d0626247833b222e183c14e80130036080c209862d087e3cac42581891cc1182e21f813e8313329c6bd8e650312396a2e4c60f0406129417585c904ad03862e680e0864f269419389b88abb417c8b885458582480a1bec0c906f9137e35e848e8983098c0f8891e897f09bc75d421d8392069a0d4cf6d25c606a429e41c3838608721a5c1c3069512ee0e18756896b070c3f844a58d721acc1fd44698b561aec0d081a30d6a279c5dc8062887b07a40d38431039214f47b843ed8d16137a1f4c701188d009e0288531004d0f5e3459194874b17cc1d243c580b2418a1d2d29b19050d8e54790a285bf086466041819482146c9298aa90e6101262c082830bde01241db8d29068a104409783a50302068c82541818302069c21c90ab067d01261418411025e160481383a5077e04fc033804904fe1512024c5810506104416f8049003a04bc81383bf027e019c410836308a2362c42c83d70ab90d8e208858105be0e9422342df85060074208812f0b02409c1df813f00ce2aac1e283a5074610e41f483452002068c16f8a99071631940ec42df8346019c00e83a1081e131c0ec833f231a0b7c85580a907da10f41b1897923ce48ba21ec36309490fb62348e27108633521f4c58107d10f162088581204e0efc555846d081e0f1444e83e99db60d121e2c04908260d121d2c52125190e264dd890f095e27021c1c60b0e9d089e28e86ab0a05070e0e183e906ca0e0c11383b50386147429d86710e2215ca1c1c3ed0712070c5d883a515620e0c21e4389896a2d3c57083a505762ac21c1cf4b0eed089e1138b8a8703094488e4227838610f41e28b77044e49ac25d42278f8e1eac1c088810712070c1c18bb1044e110c54d438387060e9451c43818f8e1eac1c18a5d07021f1c3d583891606089c5d844bd8a421adc2d5870f0a0512ee1d28ab0887b10dc5d2441f816623fa1f6c1c307d310fc5bb43c5887e070a1d2c44303850e061d283810fa9070e5438bbd03862edc5d58ae107d22e941e287dd100e0b0c1a382b116ce2c6c43e8b3287d32eac1fb87c88713130425f8388878b0fdc936435f84ba44720e1c3c503862ef45438b9b16ee14541af43c583862ef45438b9b175612f425d83ed07d20f120e1cbbd150e107c5bb81c30899107e21e841f175512d61148a5c883f12f425d928107e6107c3d186a50fba2d9c8b184b4887b1a645d5841f897a12ec94083f324390fa63db87190fba107c25a8ba5032a10f4558435f87d20d7c1e243819e1e0e02440c3a5070121fe01d851116c10e0e26084bf00a60e9c1c14679814628a2215c5210dd21b6c28d8a470cf2023406a852309e210ac80d84151862012401583cf23c221ee7be89b4885b10b46ef48558b7624d484a4845898a263a40ec08d05064b248ff82808fd736946ce46bf9e2623dc41d45d7a3ea3c522a0d07f050914f6046801d0112020c2854501813a0e6a242c09d21b111fe5a487da88cf165c55343738d7a05cc28042918a263ef47694277803a0a1448f8ac484af09cc1424047887e011a10bc2170d8d08465bc8926808f11d402341979296095c12e8cde815734fc676825d18b5011e1ba8fed003a3fdc382881d0b560fe42d884d7037a06fc0e080471772065c1b9847d10aa0ec41dd821104161ad419e80ab052209dc4e84197903a3fb47fb844107f247740cb8435121e239c08d894d154626e462b8c59090a314a023c1971fee11fc239844105fe011c17f899306ed011e4c98047121e25340c988d311fa119a23fc705103a135c0e081bd0b623fdc7f6847d077211941dd847f0422)) (q (ReplayFast.packedGroup 6 0x35346d385310015077e2c88c8703be356a125c0a9092a2e620dac5fd04ba0b1c5f282e31a6900261ad8ecf0b2236cc69c8ec9188606d40a580ff032a0d7c707830321160b04825875d0eca3af47468d41043e00242c6830b1bce01b412542e386be1d8c498880b05c62b5a2e4c43f086a11046988dab058e3afa2bdc43f088215ec2c5c3f713d915ee21f8441164915ce1d883b308c6147a2b0c1eb1c21147e3c384e921bd07961d8851f0a760794247800f08c242da293c43f1d96110477644fb927a1adc35584bc82b313ec0ac435186a2380427d416d857a05b226dc5bb2482421c84144b1850a088c2e9448f8e2215ca244c033188111a674586a11d0d08ee349873080131cbc39d819507ee00220dac591036a0c0411d41b5822e15e4289824f007224a40da82910eca1a6439790db219d08ee76585790a26052c01c90e7047510ae0e491ee884f03240778f8f20310f8651389fa86fb2c5458043638a760a021a7c93d0b6e0c5e35b83fa85cf3fa404b900885c7154c4ae42818e2221c2138c30b06ed08763dc86bd043317bc2fa88a4840720848364193807600d40208bc682fb05f44b18bdc82fb2fcc8218bd882f720ec00f8f1282b3064c4884149893e1be426d410b9d861a8c76240d380c61c44177810b0c5a018c141801d1cd20512031c10b08ee034c0ac8063045a042c1778223029247c431c414981a609f40a4815900c6042c2a5862d1fee4b2417783e903e222142e2881c8293034c0ac80630a960cec192814902161c047fb85911e46320c7e590ad0e7a0a0496486350dfe179440a87e92292238447688e311ca171434140638292042c316870105de1cb49318a8f10023d64031822f03d61c04079808700fe28cc3a1817b1e0a2262031c27d03d6018c1108fc282b3052408582ef02b1034e0a4810b05de034c0acc62d0e0205642b586670ac21cf42dc41598c5a0d8a069c2ef021618b406985910289034e19d8ff702920bbc282810b0c5a1c040ac82812592034c974917d0b821f9c40885e50a964254931864302fa34cc84e417d91d60bc44cb415986760a1400e87010c8e33c4898842b1a860d840df893b097e2caa0a4cff702160bbc0a485ab0c5a16cc0ac801d154a15c42da82230b2216c4282854b0ac612242e082850bb2178c817826f045a1d5c220817d187226f20bec505120623bc4618955137605d603983ea82b305242d985ab021618b41778159154a08b45748a1082b305242d8859102160bbc7fb81ff040607c44428361050205d49644149821618b438082ef1822227c116814515d205241f084008293042c31682ef07d1051600e83e882170bbc76f81451fee042c3288149177216ac2d98203003a341c197848282930bbc0a28edf04320cec08586e91ee60f6c0a4821305ca073c218844502b242020a4cedf028a042c7b98ff70ca2052414281eb09061b9c81a821c82931c442d88f4682170bbc76f81452336042c2d887c682170bbc76f814502923fdc282810b04320084008833b23ce0a1467882e707b60a740be8591125e1704481915c82fb13b457a8a211eb605647e88f028293042c1778edf028a08640be81bf02923fdc360848282fb05f401080111d2a466c19d82e922620f6c14e861723420a140f580cf0fa216fa085c2ef1dbe3a548cd8145043209c4171827d02160884574831705d23f345048469069d0c5e1778edf05c607ac74a919b038e2fba085c1eb06760bac68082e7039e0cbc218804307b6263c957810a85c70bbc76f814504e20a14678913110ae3402138ce9504321c4413882eb1a0210c4021822e84e31c448cd821b04e2071c0df8bee84e316c4381919b05d20f6c29389f8843305cc2138e5d035a3a54175918d02fa20a41718cf0828b3fdc0a282190676479c42591df1c0209c413f83170166141480387330efa03241be84b10d9a3ebc4d8427185de08640a2833b1dbe0a14678827108573b9c7e588311eb60b9c17286e9107d09c610c82ef028a3b7c42582851a3a33c4215833b1fee120c138909d157509c6142852307760ee413891ae885708641928ff705de05148f38edf0676212c70091df016610ac67882851ee644c417381bf039e263c27c8fd314423d6c61284411e5510ae1428d1d19e23fdc282861d09be038417382e50dd2073c84082310b9216648be86a904c108660a28edf05de0b8c1428219084f408426f84ee85c7025c24786c6843339748984145884e051476f82ef1096162c21582190c220884171857a8c230bbc76f81eb05ce0b947b981c70886069a10cc2190de1162e2c590211d2910ae1ed8f731d2a42a40f581a70882204a0a2c145084f021c0958fcc828b0bbc76f84df0fba1aec00f90230506213452084270dd210ac00d814504321b74172442b9dbe0bbc1418a41109a137c3ee84270ca23fdc1718611038e42a417242e383d607fc1718d5903b205ec610442784fa137c3ee86bb0d6a007c81181eb05063fdc8cd892f1d2a109c58f8d5901aa19ac0ed898f02920b9c50a822108551f762778e950b1707ac2c581ac8fab25fc4c547cd8452291a3e4c13303c601cc3e647c799661c4404b8c928f6f2aac2d1447f8b6616ac23f47ab894a0c4c40445e38502178c96447a38db61ba439e8c828eaf10c4175472ba3fe272a340c6810ff224ac11747118d72) (ReplayFast.packedGroup 6 0x287c497853905d646fc7af83a1065a38f460b831f25722b420ddc08f053a3f0c197808106e20efc22f8477063a007c0468ba703d60e142d985ab03b629f40b98c011662140c0dd84ef0c36341c21c83290f2a15cc72282b31c250e16047829d01020dc41df845f174e07ac1a2829d0102023c1b883bf08be2e9c047829d05062eb484381eb038202041b883bf08be11dc238831d0746007c1178f7b0942148448e83fd07960e144478808870b09340cc8937070a0da21d0c08d0506072c56192e904c90a7624c828309c6020404783bf0a420c7400f893d0b7629044268635126a29a42dc91970e7e1adc35e918f08b22c8c22986d505ca0e8400d84ff0539138e21f8499850616ec18e87af03763b420acc1ad02b10c76047831d148d121e190907914f90c7621f84870d7a0a0c24c8a69003e0b6c358831d09be0204071832914be1a8a24cc4870d7a05cc35886b70102023c2d5843f077e1c3c6004487850612aa040c22b107e121c42b86b70d62138c24c8fed0102023c7e181730c5230046b885ab02f6163a42bca2d09331ebc243c4870506023c5d68ffc890f12641418ee9235615fc27c848720d920fe41f82830b7643f468f483f87720ed40478fc3003e02343d780811ebe110c55f819d08ee10e493f8ef7253e493475b884b14b238fa3d7c08f1f86076a328c69f0e021ad4387865103d61ebc86f8fc311bd1ebe3809263045a2ba234fc7010d6a1c3c32884610d3e235c86f822f0e6210341fe85ec8d3f1c0423086b50e1e0e7c007801d0ca2148c1bc85b102ba176414246518ca21c0470d8e028ca31a7c7c290970a8624bc328469f8a762ff411746518ca246aa29dc53b091d194635b86b10d3e114c29cc6b70c6218a435e86b102e62812016c08d10ae14e40168453106114e629c848e805b215c00f8651011a1b8436c802d1fda3ea42d58457245e2192016c8570ca200b47b7919310f500b642b8651011a038c7f684830892398c72a8c1f0f5e20fc016926090af3dcc81084430c621234094483f9cc6392c72a8c1f006a1eba328c08d1dbe1944418cfed090520a62d590208f2b023476f44a1894241f23b8c22b23b50d1e6d88c6b1ab636b46d990e50ee20d1a1bbcbf9078a451a152c3771a0a0a92233c97b08cd18f631e820e8a6f19c41408f830a7214dc25245d7987e1cc22afc62d1e2a157c2eb430788ea20a4418833b135a47ac4f0843d05de0c9417c899908c60c1c4ec87950f1646f2418c829067e05fc7dd443d824e10f2414c1270359207621f82b688d311a474648159cf23764613880b8a621e4a0d7c1af1dc6111a3fec9290f47054462244c5898a282a2f2cc3922c1097e12f87fc82e30bec2f2413b827605c20e2c03510dd00fe0fc81c4806f00fc01b418981420622246c3db0919038626f80e080c70a0c03145ed8bda1e8a166c5f1059904560e48114901330b474b4807876e27ca3f8c17313ad0c365c7892084ab13d418641db8d7a076a060c25501811b5627c86d48fbb39cc55f47d18b6626a2156c173055907860f08b708f8f0bbc4994115837a0452138c2711459182649382e106b50a9669c8e35054a0dda1c1c60907051b46141801d0e7e3622355c6ab24f112be86f88d7027d02c605888b9017222c2233c91312e10ce619c81e1095e165c23386d125a51e5e861824f22e11e0e4e489cd11d2270c54689848edf17bc2f9874f0a922aa23b1c7b3035a20ec47f4303860634aa3abc72122191b160d686c48e87023c7b747338a2e144c765471785760ad468d4703857e0af467742458b063e3412246f19026435475b42e98dc22dcc46482e8878b05b45fc4041878a010401c8cbe878b30bc6ca419383262d045fb802f18cd057638085b507f5029e0ae83c4805737b401580a70edd103e0fb8a6c819b037420780cd073d1b9e10b83448d07247401ec3450d0500de01e8c67006e339a36ec52f041119263248c4485c7160417185bc8d9b198c336896a814f029c0ec46c58f662442235c39d08d60e82360c3ab006a14443b68eef0f4a1fdc1b5859925311ab6391879d24ce02cc1b546a98df6255a12cc61d148d094e9578f8a849b48a4129824d04b23242351ccb51b0e3a244538dfa8d07110468d843f0d8919ae68d8bdb0576327a1d9c9f30765199e68d91e305760a946b24643a3b2399225dc0272501099e25d878304cd18d627e84f10b710c5e35883168c2f426464446118c2211040974611811e0a0c20fc4ab148d02c6058841e8c07008443b829c891f146c24745e58ae21cb22f1c6ad0f2e245a2e4c3a32326425c902458b8b76191c49a872c8af706840d181d88ae73b7c17f8d0e8a4f13cc275848e8a3f10c47b4450f8e62138c2474413940206b20cbc197129633bc1278cfc87530654488435f987a45ac760435b87f60c3c36e4303875234d20f2cd371b6200561638eca80130ec4004852306f2003c00a81e51afa0c0c2fa8b9086072854229874f109a2812171c0970b71079621f81df888224a2005c4351b550026004800b1b6106d607f835b01361c5c301400b8a4e00260048441076215cc022805d0f0e13c421f851f08ba11842b084630016244411482210c16104a005c58b164900260f28441086a0ec421f857b0b922c944f68ecf0012143c2fe86a1036a36bc67588d5057e35ec0ef821f0496))) (q (q (ReplayFast.packedGroup 6 0x6c01180f90452064c1158897043e051c08a81bb040730ac7448ddb055a39d20ddc83b0e12490c03d83fd244e404c8b490aa828f0bcc4a640f98046007400d8229043e0a147dc8d0d213a08f407c82f904060b640fa81bb028e15d2101cf35037503e601180f91f71045690189f122e103e66868023050a09bc60e811501f2211a0bacceb18aa34d44538cfa80470204046801b05de08a45238fc30a42008c81c8635109a2904101893509be0b6c7b28d710cca46fc0ba817b094e3a1a011c229148e14848f8821f011a008c35e85ab05b605cc66b8b3a8037006c7f680238452107a00dc01b04aa008c38290a70ce616ac49e801d18020bfc32786eb050909562558023803609540238523230625dc1ae801b04aa011c29185b700460e8c2398527210e49044bb923d074608a413b8fb9039246d41a2832106562a82011c01b04aa011c29190872482460c4bb923d06e20d7410f828504ee008c0e4894d068a0c8435f435d88821a3456242098a620822156c0270fbd095600d812f003a11d4239825524820ab41ae82ff067e0d141fe845d087205fc0f68f93024604ac85588df0dae1b6c73e89232026028c50987ca86bb006c23a812f08e6095415682df868a07b427f42ad8036007423a812f08e60954843892905be0ab41ae8abf253d0d7600d8475025e11cc12a908708ba24a400e82df248203c41cf854085bf11cc23a81ed1f2604ac2ed87dd05fe1b6461a82de855b40ac097801b08e611d412a9241091e2c1c22e8399048624a44a68abf107610e424a401b88e60ab42dd8523025e0d7423a821f0a42006a1aec2ad0a421f32173cfed0b750ab62dd884d1fd21c147f684d7038209da00dc01b04aa29047fb82ad10d640ec22e82e7157e03c4197835d1f720e12173c45d148221ac0e08229050a0184624835d115e27b200dc2ad04aa0b9c291858314823fdc43586b50e0a0bfc19e88fd1e6a08a41428f7f04de21dc00d80f1142a0d7420c8385870a26d200dc255055a21ac3828447003610bc324401b948221347fb92a100363adc1ae89b484ab16cc1568ff7003a08a410f82850416131437484c105fe095419e44c58452082c41e8ac4855b13bc0ce84c5055a08a4115821f050a082c2a4850988ba0182262c7050fe2148c1d28d171fee08a40a183d7a40622d21d3cec106be2c347554329835a31fa14cc05d142907361b8812e82fb120c004913e82eb26bc8fe87b1093a3d9a0a1c3290d16247200dc01b01e2287209bc2ef02fa258c3f582bf19d20e9c673407b839a08a417e822b05f604dc262807b0c5a0a143348143033a1fe43458f0a82873fdc2828591067624bc14c85c109820f5c291874b1f8e0ac48b84137898a01ec31682851fee1c0400e84f509f213b432086850fb6170413785d907da04dc8e18d790286186a09bc5910a0a0f5c22d813702ea19844ab41758a0a240c47788c302ea25521ebd21313790736262862d003a0a141eb84f509f213b455287db045a09bc23d80d3183e48bc0e643d7898a18b400e81a921460a14131807b0ca21c041f68655051a2da430a83d708f61a640698e631cce385472a85090bfe14bc311881910363bbc38a90f10ab2374c1108b2c87af01ec316801d0bae06a634386851b8a2a3a0a2c127035101ee03d822b0c5a051203dc62d0a6a3dcc84a8229024e1c041eb82fb20c2307436781a3039a321c03d8461145d14d63168af50d8e00743d183e8898b18b4380801d07da157c2f784a121461a1478543518c7614d4227421986a22e7410c835103d20be40b481c703921314622421986a20bf426f821889ff069c7e281ac86a3025c2fa82fd06a217bc452435182d22832129c9fd0689089e4b0896511b645644af40178e22089c00b867104a5005e38883730d7a05cc00b42278772110c11587110ae202043dc8bbf0d6e00742b2851d09fe1fd418b86ab044e2bec414847902b20d4442544ff8e2215c40408bbf050a007464b42038d7a16f42be86bd1f82080a0c0c51b232e0602271c2c11c7d12862d685a71a1624ba24cc65b223a3b1a23fc47511d1116627584f90b023a92204c01d02c205ac04480830dca228455c889a870b0f8c560424398620e140b38a2302de090c8c943858e3a464c1c28f108743170c37f8408870b0c7c61883a3056a0aec559829d14450cbe937816701e10cb644d8d98863f0cbc202832f102630c4114832d1e220e1418f919301c60e8415e82b51d5a2acc331866d13650e161978c310452464c07180211e220e1479583a1057a0ad41518ead1566074c7164385986208a41c2832f01c6169440983a0865b30c4114838508e60cb2197c0e3003e0cbc1f183a19e2204845568efd16110cbe6188229070a0cb413e8f1123260a0c52091bb0c6a285c1974385850649fc37486db0baa17441c28f97063e20042908935084616dc0b9847e870b1014248899a865b3c4418f919305060cb47f68bad09b60cbe15e8eac865b0c7c7f68405065a0a0c2338eae865b101422e808d0506204c474827d130a272c4e187c113890c7e8c98795011a0e8c24192a5186104be040812e863b3b2c41c825d0cb90a766cc90630966075a0edc513241506ee17c82fb09050206040808f053a0dc41df847708e20c741d1801f011a0a0c0718591065e3f0c0dd84f70a8649041c685470a7e) (ReplayFast.packedGroup 6 0x6ee15e8e4a836b0ac46ca41b1845230ca0ccc2c71b29051e88b8e24825f002c114812397f6097462041198dfe1a6c35084cd0fc21fa44a88949128a1df40e182cb1ec5044e4ac894d093a2552081c359044903fe4348d8081f3097458980c185760a8c684409d888201d6005904a80e30b1c6874069a0da0e0c5df406591a20bdc48d405598822fec12e8bd280a7110c094403f97c20abc607401b802e3e7c00d85370e2200fc221851d087e1bc4362403f80360a0427b86710a4e13d41b1843f0a3a0dcc2218437007e3a9483e8feb07b100fe293803f13ca3bdc1ec403f9e561b1200dc3b90036005c409403d96be3102015c47911d1006e221801b080e19c400b83bd076a0ee41d1851d0456088c011802b1b2a0aec690402b805636c45fd8ceb0a2237840aa802880571f1c24687168047392c72a8d7b0b12374a00dc671003611e4425401b8ce2005c1de83b507720e8c28e80230456307c7258e55006a1444029836b00361e7472d8577005638fc2468e1504463bbc6e9828b007d00ae72591f31af5008e1158e6480370ee4725803506aa16946f983a30ce2147428887df0f3a1e8421b8e5f194e07ec06081031c7e123470a40138dc610345ac88408017002c04b80230036002c009812f0432087c2f785f50056120c17f833f140e3cd2015c01b001640041a2402388c2002c00d85ef05060074250834500261c4433982290326054432a85dd0046048c58288971501008e0058013025e086400d85ef0506007425083450bea0cfc3fc868f0cd22f3c34a867305f6087c388860d034604ac01182430b9634a47e7402380ca140404e802a8037004c00582290e22006c8b8920305860b047e3844320bd006e0058711002604bc02a82290036253492183e3043e17740c980690016004c00d827f07cd006e02a8023001609fc2f785f51556208400d803d00e241cc0108927183901c618d8928807b015400588211556006c11480130e220bcc164801300161c4402a88211556006c44b812f043e08a42ee924318563a247a48dda8047002c04b82290016004c38881130046002c10c827f007a2afc839403d8016004c097803d0452087c38883370bba064c75b83fd00d2257201ec2290016004c097827f256201c419b8193043e1c442ee803d259601a44a64071801608a400987110225008e114800b002604bc10c827f043e1c442ee80232562064c03892031fbe2cfc47f4071866e346c01e92cb00d223fc08d88da80d3093426892b51fc500f60cc8e968047247400580130432346c75b83fd1222046c47440138016008c04b80130079008e0058097123a004e00585ef0882004c33987fc8027008c005900100aa10441148219086a125c21f84830a4611040d68325050609fc2f785f5003a164400985a912122e84034893f0a0a23045a9807311ea3e444764069844e45bc1e440138046002c02a8523088206b42fa90090b7a0de46be873d00261d5a02ac0970015008e005809700161844291827f0bde17d4141801d0e2206b41b88aab10422d5c2de8aa907221cf41d884310d1a087c11480690d022c8200dc00b05060074486906c8017002c09780230a46007410f80551fd216e414285d30856008c005812f0a4601547f4821f0b7201c414285d30392006c90786bb067a217c50386ee80e3015400d800b025e008c0388a41088a07bc0824071801604bc29180551fd21d8a02ac1cd0015006e005812f0046148c4bb918309561844494821f050a09ec34683448017006c21f800a803708a410f801b0016005c8b8844320be19cc3dc85448037064c011800b002e12ac26f86bd0e1232d42b681210405002e011828504c6087c11480f9028e01c400581bb1b65002e005802301f20a140a3807104c608ac10f805500ea32346ad8e0b1b860b1c8918051003622ca03ac0550016008c14282630456087c07f8d4d1b5e31ac89180510a622e2401780991b2a1db422685330882369c03a8ceb06b2046410740ff850a098c16388b3049e31f4666912301fe315202ac00b004603e4142814700e208a41f588b28017008c07c8285028e01c47dc8263043e08a400581bb058e06d46028be5181604245e9864d0362012c02a8c37073a27d442041bb9bce310c707805103623342038c30b00e223dc0108720836b002c0a38023050a08ac10f80f9058e06d46f18cf5021231f439080711b86093c4a683ab0882377a0dac00b028e008c14280f900a206d4131822b131204246668721036201c470541b580460a141318b890eda1e94028800b006616541638777028e006c08ec9ed01ff110465f401b80460a1413180f90362006c08484410e423efc038c26f125e3cf200dc023003a006c6908cfb0a46160c577826f1a1a25dc38c892e8017008c14282630456087c1148db31a9a36bc5fd81f900a22e243b68eef0e761e943fb800b10e6187c3bb8d95086a11342208dab1b5a31ac6d38ecf036a33aa005cbfb22e201cc038844118d636b46758195023a03fc005414780460a14131822b043e08a4622844110b61b3c02081211c56051c12a82b10e9606ea12acde71d9244a45f841bb9c623724717802724bd051e09091711b6635346d684bb1b5d03e60ef80f8822b3a746ef8b89186503e607c822b045206ec0a3883b022a16947e741bb837605a449441bb87c6)) (q (ReplayFast.packedGroup 6 0x17d42f7822121de4a7c4638b291a1604ec17983c9245e0e2423a8aea8307033438882250485044608880cd0e220564618800b165a10fc15f881e82b32e7c0cc830317c904461128110829316041f241118be6002c09f80cd050600742c883bf0bea17bc13f81110b5e16c42d492430286187445286d108e6189c23d867b0a0a086c4e083e70291050e825837723560424304413b8b622292088c0cd077e17d413f8115001604fc14185dd032604440a68143115e049c0a281e91d2204ec6aa4143998e2f4c66687270eb504462f78283003a002c0a18111194e47844c986470436168a088c5ef019a0a0c2ee800b115e04446bd8c1f1caa064479080b314c90446141801d001604420a1c5ef050600740058ccd1cc622bc088d1e101a6264c32387b6819b03340058111019a002c5fe81430be608ba0a1c097019a425c55583e3220613cc141806b001640bc1d9846308ba1184892827f21de0ff41e08245245e0e1a088c3b7076204fc5fe845f1ef503360d5822103560a0c02e9271076e173404b800b0bea09fc79281f70afe08940ac836d073e03342de84f51dca340c0888447030622943708143035a0d6c0944143971e050c41d866b11fd060e6cc81831135044621981110659056614c81ab0e22090400591670b9a17d40fb86e1050601749388097003a0aac94180d9034a3adc1fe868d0b4626841a28158855706ac38885f5048211442e6828300ba49c400e86ab088d0a660d58283076e118c6cc41f7876e0fec22982988357002c388822f0356235c22985470fe61c442e6809705060074005827f0bea0aac3a78f2521d216bc29185210b46111c2a3914f0b9a0a0c17481f7024e094c921920510763802129d20323c20da20fbc91d07ad06ae2fa800b076204fc13f90e905c206ac141801d071a06bc55485210dc2025c41085cd0016094c7938f1f057211c40fb41ab835e0b8400585cd0dc20ec409f827f21d2025c4108bcf06464a0c0e081cf03562dcc19f4323812e06bc1708283003a0e345548521001601248d542e180160ec409f827f21d217347928097035e20841fd82e1065614841b9928303920c8c8868f2686e7025c0d7800b00923b42195c00b076204fc13f90e90b9a0fec1708f25012e06bc410838d050600742de8581250607240e0832308e20f541b98323068a0cac2074373867e06aa1b6c00b09d2148c25742458a0a1f540e58427117506be2d485af050600742f985f50bde0dc4005836d027e091426481af16520edc2e541af8b5e16c42d483710be617bc2fa8283003a11dc452824506da06bc005813f0116021430a89271142008487783b7090d06be2648283003a0cfc1878b79035d0916005837106da04fc04580850b5216bc141801d08ee17d42f785b1114a09fc65682450a060dcc1f3842086e712dc1b9424586f216a42d78283003a17cc23b836d001632b42fa85ef0b62229413f85490dc20e0c122863f06e50e0e2f783790be60db42a486e106e209fc2d883e722190de61b6800b06e20edc09f4373867e40521b6c5af0be611dc2fa85ef0b6222941b8827f001608841df91d10556151c7c08a9308423b42155c547001617bc2fa827f078505260a488c312aa26ec4c383eb08de2d4a150c6670542343c16082ab1ac5076e28b81da86c74ac4705435d86ca06621aac3ab02290cde184811486430654761431b98d636c41fb8dac85e70d941219105216636bc6bd8d9f0cb21b7216cced30932280a16bc08f0746038c8598bfb22a63532078c08d01a203c2156cf2b136a0aa6156822d049e0ab400d8f2b1e7e0aa40468f2b055a0b5c47d82830a9609f4111894f1e26321c5d0860b0e6227242e0872a85af08b47e181f322f2121411682cba2c2006c61c42ad9e56045412182ad052e253a0e8c1d118810a5e14b8054855b1d2407980f508aa09f44a7913d120e3c4a154c0e31af6329c7328e5b04ba24b214bc3ab1e2d0a2e11e89b2850300d41b64277a2ce1cb42414119850604644ab42599b6a31b41fa8d9684ab28bc4d9424f8036291a126c4130689089e3548958844b10fc04e421993f60f844ff4203876a11941d641bb824e034a085c6a7021506d60978bd28313042447e830b0346062416c82968363141c6d84199888204520a3c5f10bee0d6a08ac1c31d3e365465f865b0eba3bbc0dd8e9d022a39d415a82c105860aa47258d211d4238943078ee322260b240d88dde822b06647028d95022a348415782c71c4a3a841ed8f3c822b365408a8e4b057a0a8c10181471d41045610c8229022a0a1412c81b4822b06ec0cc81151c0908660cc8e050bba09fc95881c31d3e3a642bb8d95197e3cac0fe411584c609ac08a41c38016392c0e18203833238146ca82b5054639d41858e24838736540058e4b03323814801827f056a0af473a81531d4106ee6ca801b1d4208ac0dd419983323a7c0058e4b1b2a080c22181991d3e002c0e1420f97fa105c4514203857a3a820d4c1a9214507ee0408d5c83df110c3b14199833236541288513197e010487641cda196291a0e1cd951a420aec72541b196d606c20ccccbf033206d469080991b2a09442c8865b0eca1cbc6ca80391d36204c77f41b588863a820ccc3011b2a09440cc8d21036a38940e1906105920b5c6ef8229186629ec3ae8eef16d608ac74e41c39b2a) (ReplayFast.packedGroup 6 0x3a401c8daf00f2356a074c0e91ab63834705850d178626440fe40e980f236bc8e78ec680f301e46d88cab0a6203661108d4c80f3143434887610ebe201438a8f092532012e1108de4805727a4732402798d6009c5e9802b19a208a42218186804f00ac66880290bba0474635851906ca0104013806b00f2012c00d8c7d199a462c46640798056334403581108097012c0158cd10052008c08e8365190e006c43a8ccd1e562932025c02b19a201ac01480230bba0474635851906ca0104013879d0f4e1e7c3d487290ece1c547698c87003633348c588cd0ab6155c03c8c7d0caa087c26e8529000a012c43a8ca719923cac1ff80cd078e23a4203846c805700a4011811d18d60d94020861d00562f4c15e82c313da216c6538cb502121c8406c87a70ece04fc0a38c8705b103666358029004604741b2881310f100ae30e8182805300ac653822901b200ac653802919a231ac08e8365231609144f640d9805608ac653402b805204ea009c01303ed00a608e8365005200ac1f18a691d6d00a601483e3005700ac08e830918d500a608e8365102600ac4ab8029045a333c66685e101b201ac0758c8d0af204741b2804118d6009c4a388e9011a22dc06490b307e20a4407485530d3225b4240846681d7009c08e836504624ac479583ff128e23a404688b71fca03aa015c0d9023a0d94013802b190e4ac479583ff0ace23a2015c0d9023a0d94290802b10760f9c7f4402b823a0d9421186bd09fa136a014c01b0222053c014800b127a08bc015883b043a108c2be873e805714840a9836680530364088811d06ca00a40138c8725623cac1ff802a8053006c0a780d90222006c014800b0a4208bc2a388a303aa183c2468afb107500a606c8111023a0d9400d918b17a631ac28c8027199e321c78992b11e560ffc014884900a20f6c1078c7c822304741b2801b2316210c63540d981b21954131811d18d614641b28041004e044466381a5199a42f441687f717a63bbc11090f118f9044606c8c6b04fa0a1c0d78ca704ce0364131827d050e06bc6538bd303e204746358519004e0d94666918b045e0bb4033854704e6323423584170222333c64385790702166c36f875c8223151c63585810fb2148408841af8caa06ba06cc263023a31ac28c802706ca036413e828717a60a64005822b043e333c666918b18fa3174155c6c117110a6606c8c6b194e099c653827d050e04741b2918b045e084c56584791dbd0a1e635822900ba49c40c3c2ab194d0366131811d06ca061c0d28243029e08a465380c3818603620a7c11d06ca090c6638c6b0082009c0a78bd2834b0694635418798d6061c0d2c01b0456069466841878746331c08e836518d60efc1108c7d21e2061c3b64027850e009c17b8ca6804f08a408e83650456462c5e98ccd0016333c635851900820a1c32a814d043e31f401382ff0a62293416487930b323d22143c2870452329c14c8c6b08860aae15d8c5485330a1c0c1c22903050a1e5e98c6b035e329c0aa8c55057a0a1a133c01b022106be115811d17a600d41b2918b04ce31544f68ccd001631ac14c8f13172a06ba14cc00b199e31ac08e8ccb055e0fc41208c9884cf099c143c44319a1099e635861d048b09141618cb4848b002c635811d06ca204c859813f190d09061ed8f3d190d047665f843f023906be10f8c7c827f31ac668813f034b0af4653419b804616ea09fc18910b504f621c908c81db0d3413340dd819a26f206cd1e108ea26ea061c0cd15960bbc26583971306084c8f0808d17ce0a1c4a680c30e1203648c28231117a26f44878aa309a60c147ce84ad134a26e47d989b481b322f44de8aa3069226da061cacb099647844a680c30c96084c1778be7027a07a442280c5011a037445e40cd819a09fc4c140cd81b2033456591e1027a0a0c17780c9129a03761cb89bb03ce13543f3873501de03b403586f31545036614188bc819b11d48f04097842646c202fc021253d0126093851e804717cc0118049019a173497085f5012e06bc694805f08224a3a04bc023009203342e6841901ba03640e081c90506007497085dd012e0f8c2d883f91b220f2c1218115024201041b5879f0e2a08841d38bef0fad025e2fa80230092033497085cd1a52025c02fc0cd20fe0a0c00e84590b9a16b43448b7900bd025e02480cd0b9a17d40118283003a116400585bd0a42050a011c00b019a01242e68419039e0a0c00e845925c2101c04b83e30b5e0fe48d88243004606bc565847b1325025e04b8049001603342e6841901ba0364141801d08b24b840cd85bd0822148409f804314120dda0cdc00b03361484825419b819a0124141801d08b216f20c1cca7027731ac088c2bd19a1012609d81110506060c800800b033610f40d28225022a1c4403585dd044209047be8eb701a601249668d830669090690880d31392270c45f9137139d06ae917894e834b089489283848337400408882250e220334141801d001616bc2d481af0bea17bc110843d224a115c463929e8277002c09d85ad0a4205261a291aa82770444110813b044a060c03580cd050600740a4876f1d6e1b8448881a511d226d404580850936046c4a788bf138e0ccc0bb819a834b02444da413b8222089402081150e22060c0668283003a002c1f185af0b6216a40d783fd0cf2)))) (q (q (q (ReplayFast.packedGroup 6 0x64046804b024a008400f922f01a601fc0bd8087175a0d041989241011e08b4112914f048626f2010c0210506255c13e8652809700841f1828312ae00640bd8029044208b4092827d01ba19540338c871e2e00ac06c8079256214c41ff855506ca1fec0cc8805009609746d385770b3a1a641a240678506255c0bd8345003e0084076828312ae00640bd80f5045a049406e86bd207642541e485cf0b69008606e8473004203b41418957003205ec04780dd171e26f403387010b761c1c3c740218506255c092808d0042007c2dd8063245d00861418957003205ec014808f0442049413e80dd011a321c015802118520c2c1b092c881db0a0c4ab801902f601fc079822d024a037404680ed025e3c142308199098e0d942c58020825f0a0c4ab801901da05ec116812504fa037478283d10ca6108c547813c81db03b41418957003205ec047807f045a049413e80dd171e2a3c400865308c220dc11289bd0736090a076c28312ae00640bd808f04fa03745c789bd00ce1c042dd8c87256203b2033c019045a03740928a8f011e01fc9318a150d4a090a010c28312ae0064047827d190e4ac415640198506255c00c8c87004200641418957010200a411287971379008606e828312ae088c2b8856b00320494046922f23e224e496440198506255c13e92b1003e049406e80e300523c4c02a802b00762e84097814b00321cc4444822f1e2e01e4541802100ce151c2354021857a367a00cd2b10402200475d91a504f215ac166830b00220064010861721721052097c28312ae007c13e8f13174247c409280dd00361cfc11785871742091c8c380190e2646b439f412581ba023411482fb039903761418957025e087c1148a470456049406e808d01c600a40da8f13190e3c5c8f8803b01b21234100807914860bfc79a867f074620c2097c283011a457409282831cae255a092c28312ae002c00f812f245d0376274813b024a002c040801f0a460372097c283011a457206ec28312ae0234014922f04ca037418f8797254e437a092c13b0506255c13e8147256200a478b81250452291c10f812f0a4a036408a8f2b038904961418957011a04920a3c283190e255a09dc28312ae023428d822b024b457472b411d82e606a2076c5eb0e8e3a0c82740eb82c214f2073cd6d193a097471c40cd861612fa054c0a9207d027e10b8682807700e40178bfa801b1c440064031821611a2006c27f00460034763803b013e00c40068daf00463b1c2ee81fd004d027e011800d1d8e0fdc666403b801a3b02018c5770af20d8c75c400d84fe009c018809f07ee0f8c00680eb0046152c03c803b190e1a443af8715023a045204fc00d004e03ac01180790076321c3488761100a045401885dd1e12168470486a1087e383a04dc43f022900ee958800d01d6177401180790062009c12e86910ec220141f78115007630ec0c88ea900461004004400d8046152c01d809f022a003422d80090802152c01d800d08b6027c08a8bfb00120f8c0cc8ceb004e00bc13f8031004601e42ee92b111aa321c1be8d5a801b008c18d809f033233ac013803b17f600bc13f8031004601e42ee80cd024a1fdc3ff87fb0f5220147848d5b043e4ac46a68da703f201445218f4922a223341ac809b0aee0f1c00680e701ca04c42e380fb01d90336088809f8a9600ec5fd827f004e00c401180790bba0d944be83ab0fbe071404f879d0f3e35346ad87a90e2a087c58685570ab621d46bd8d9f09ba14a432a83ff1b4e0334033809b078e080c203846d0f0503a60748d5a824b087c94c8d4c8063008c6d880230062399409d8115087e051a018c023027600c40cc8d37045204946204031804604ec1148c410a1a087c6f28031033234da0a3c2bd1d9504fe1d58229188104ee01180eb1b6104961d58115002b10fc00a4031804600c42ee82bb119a3d241638e65029a0b248658eca823b177401d8009074d03ae013888b0e2203ac01d80231d8e34dc62083ab0576399408e821f10163792075c71101d60d9401d8023004e049409a84431d9503360118bfd24ea0332092c4431f8d047601d827f004617740138c871e2e048c12e92b1043e379479781c481d7009c01c803b00461774388811d043e03ac09a8ec71882379429881c5124a02cc3c940eb86ca008c3888519007603ac013411d86ca008c38885190076009c08e80eb852e03aa08ec023026a0af473240eb8d221d943d29281205900ee3888229007501e628681b0809704946d8403b8222008c0138365007600ac9198386807709fc02583650486008c1d1920d0bf21c2c93982830076321c95882211e560ffc305840908c628d201dc0790046009c01d827f0bba03ac6d88af11ab64ac48a040eb861201e601183651025012e01185dd004e012c03c80eb06ca48244be92a316721d7c38a9299044210b2075c04b004603ac3218e6081d704540118f47077610fc82380cc80f3012c13f8023004e321c01592b11e5e06640758ea28097008c13f85dd004e01e40258f17044203642988a4902231a9408a40eb8046097409240d995ce3532025c0230bba012c6d78ec703fa15dc9588eb880970364286803917861d843af88050e2a4a642ab84dd0b3e012a06ccdb10a0e03ac401871525320362075cdb11e1a03a69588da680f3008c2ee8027190e) (ReplayFast.packedGroup 6 0x2348e88992804300ac016827d002e0ad411780630041023e015811507c6268c0bd90b280c700b490189a300c501fe016827d0056005c5fd8039057a0ad46218c2b0036268c031822e809b166489c4033805a0742000c02b022a038c01981210002013434c802d006608bc13e802b0242023414180e307460c7c8b8806317fa228c1f18ae90052138477e920322be430a026c08d009a23d2000c0390d5e0002031c31f00fe43a2026c08d009a05ec46c404d802e0234031803d11b20a0c014802d006600ac090811501c6110c1bb88fd07d61e5c1e483f30e4900f601e8a88806700cc00d81491fda006c00b808d0032152c0198a8906ee04248d588fd0446052401691f1050646fc46c8c870102146c35d8939124e23bc2e091fe806700b47e191f10036005c04681eb01a6034407b80cf006646345444033811a1dcc428402b8056005c1ae801b151100ae1ae8017006600ac0478009009a00b40718be51a6a33ac78c8d2a811f005c1ae802d045e00cc11283e3009a0a0c071802902ea21d4047404d805a0132015c225005501360aa80ba805700ac01682830052015412e8da080670a0c014804d06ba0234071809500660f2446880b9032a05d204ac08d11b10136016822f06ba005c00f8875050600a4026808f81c633ac69b80bf1a5d01361418029011a0aec751840111d100f61ed8128806700b47e6402b805a00f200bcd7b002e00cc016804d165a4814731800907c608bc1d18bfd01aa09f414180e3005200ac453892d1be602a472d404d9af601341b2802b1efa0c22027c635030101366bd801b1cce066403840178a1a144c28b8e631cca005c7334033809a374c111802b009a00cc731404d9af600b460f80e300561ed2019cdd3011e19540168c1f01c635ec78c8033178614344138e5520221d743b28005009a013c26e852b0a5a3bcc39780951be608e413487810f0a1f3c3e1840b12a225341c5844f12a50256071801f10ea399472d8101004d023e0168c1f0506255c071827d1af63c64286882714d601344ac8945129a171413487810f0a1f3c3f488352296254c232895480ff01fc04780950ee20a0c1d1802d03e609f41d285271e8203dc04f92d50bd102561d1807f011e02343b88482811f00b41d1807f0c8e3a543b890b7059501fe03f802d240a110c043d05f057645c203fc02d009748147e382bd22e100b6114808f045a01ac141802d0072012c03f809d063e191484a9241244901fe0258225009614840358039012a00b4047822d05060c7c32283fd0b02487c1a7404b812a101413e809500961004958802d0e9a01fc04384450ec615845c7404b84fa0254604822d011e00b43a683e9044201ac01c80dd009640bc31c8243038e1104092404b81ba08b404a83e3050600a40768c87005a012c3a683e904fa041c4aa895b1b6204646d940dd845a00b4400874d01ea03cc04a807f010e03745cb4107845a02541f18283005203b407187331dfa0af470740ed81c639946bd8e631be6141c77e40dd820e04341524095812a00b403f8087011e08b40358039063e0d943a18787033213c429283e90ac21a0a04ac283045a00b4047864510aa02540048812812b023c35282ad02c644f2025c473005b01ac025809501ba00b401c40dd85060b9a016c08f04fa00b404a8633013f321c95882a8812b01ac01c808f009600b4116831f00ba3dd4025802d1fda0a0c92084048097023c046809f090608848b3804b0129027e1108795011e023455a405ba54e120a016c05b01da03740468edf011a0114047802d090610d4112843f045a09dc0be8b5d2336086c2008375079a0f3c14a405b81da0114047808d05061c34097843f044a120c8b3844103fe016c2b0809e825f1e5406e40ed9fda1104209868281bb01ac01c804b845a006401589191cc500e601c808f009608841148365033208b404680dd0caa03b44c9822d0c72191c0e390bf0e0204962df868281db0a0c014802b1af6398c6d48dd281bb00e40478229011a4784015894c807303740058bfb04fa00e206ecc1f00960d745f280bb85762fea01cc28300523104071803904ba196c3b2872f020230ec9588c0b0c020fdc61e404b81ba012c04a80bb022903760258095011a09f40da8c1f13261e542b891d080570a0c0158028812b0a0c04780290452025406e802b8056007c91740dd811a264a04ac08f1299012e08a804b012a02ee4218bfa812b015400f83ea8097023c0208229045a012c08a808d0506088404a8d4d1b5e35ec8f0865504120f8c2c5911a812b0a0c0148115026a037403f808704fa08b40908283005208a407a80f3022a0234071904b078a1dd4504818f012a2a2c42180bb1d6e4ac41e440dd810e023c1108229011a0a0c06e894d23c222341b086390c5a3cf47f08981190d03761418029045208b47318dd31cca007c3dc922f0caa36a2025c04b011e05ec4a6404b9856012c5fd801b0586310a025cbfb1856012c10f82b5183d012e02580ed045e002c620811501ba2fea076c04b022a0b24071803501da378c02880770e463bbc83584d922a6049473182b51b5d049600c80e300163b1c2cc87b51b5d03b601a82c901c6019c1178d4d0016379406ec25b1085019e88f8b6a8097480c010c1151b0e0084040801f10762532010ce8b026a009a00cc28312ae)) (q (ReplayFast.packedGroup 6 0x1f4a025c16700e900e602580390046009c0cd8085044a08b452080870632090c86f90e100ba118c09d8446810f008c520804b0072066c112822d001601ec047843d0906034c7d58b511efa17244da4085804614847f486bd03dd00e6112819b004600e435e8a691d6e110c362403980462134025808b010a0edc112822d0336002c23b80f10d6a021c06780f50386412c19281171d6e009c02082f300720cec0d1898f06ed00e6033891101d202bc37e81790071033e011804b019e441c00f808e819f012c045812309d60214067800b03363bdc21c904a810f048c275804b0116066c0e481c1039e021c4fb8fa702e5021e0258d0d001611dc0488225010d048e011804b001611dc04882251fd20b8c043404fa35e023a025c0230016012c4268a41009e146c1dc8f231fd2048c0ea8479010f3adc42581aa809f012c23b800b0046012c0cd804f010e29044268191011d07c60058142832308bc1098b20810f008c0058855126a24bc078404f8bda008c0058191045d012e01180270096013c112819b03e226d40058087240907c611281c307e640b40e183f303e207cc565807b063107ce005822f00460552058c5c11205012e01382250386066c02583f3016207c40dd83f3205a0c620f8c00b1cc102c6011804e8097008c0278023001608bc4a7804b107609ac047404b844a066c00586bd009626d2033c0b1122225c40578066814b02940a741eb8046189435881850325007e1db907e803b1b2c00e82591c460fd415783de803b326c62c82af18d9001e00e801e800300040034097803a025a0f1c0010cad01ee000807a83bb000414e41d5803a175a0e8c01d0d55073600e8352838b000419741b180021a7a0aec01d02b902c600080b0835f00042f141a9803a08ea0d2c0010961065600e84fa832700042a040e180020382053c001014d06460008256830f00741084185803a12f20c1c01d07d1060600e850a82f700741464175803a081a0b9c01d07b9058e00e845682ab0004678414f800228aa0a3c00124dd04f6000841a82770004831412f803a1a4a092c01d1981048e00e8aa882430074552411f8002085208cc0011791043600e87d0820f00045624105803a1e62080c0011f7103fe000850481ef00748c640f5803a126a079c01d195903c6000810481db00046cc40e9800215a2071c0011545037600e913481af007460040d5800222ca068c01d1211033e00e8fd48183007408f40bf803a1d5205ec01d030902ee000909c817300048ef40a9800222ea04fc0012249027600e8c3e813700742614095803a2cc2049c01d164d023e0008284811b00040fa40818002024a03fc01d0a0501e600088bc80cf00044674063800222b2026c001115500f600088c48077000445f40398002232a00ec001003900ce48e8c2a805b35d41638e5280572c4c06080fe805323cc4ea87c913b900868b386390905007e49e80d70979006600689bc802f39bc1588e18802b122c8a54011818a06e4529400983ce078c4dd847511cd001e838833b01c21b1a002c01b045d000e38689aa800300b400180110001000e0018001001600b40718bfb1b62093c5238daf00f2087c6a680050f1a026a002c003000200b41278daf0032002c10f8d4d0a6236c413e800500f217842ef8a4712b2154c4a68009000e253a004c867000600b45fd8d4d00a207e430e8001001636c456e82ef0032038c02682db1ad20b3c00484451d9e01dc3918ef10fde208c30284b48013000c0168bfb1a9a01440718ad10229001e16b8371022900162bb857901d1000e003800100160a0c014800304ba00140198199022a002469b40118ce6291a004c00b0029001601682830052000400580030246087c06c8051000e3c5c01d808d01c6019c93382c90e520bfc3ff863680070a0c01480070002002c00c802d01c6005c08a8199000a004469b8ec71dd6154400483e30642000a008c00500220a0c014808d01c6144c00f8003031e077401083a300020bbc00c8113000200b45c78a4680433fb41a2401f850600a400b8005022a001c1f183f7001200b41af4005802e04540168001050600a401d80070016038c01c84990eca14cc3978077000a02f41f18009043e378200bc84300020a0c014800700160dbc0194011850600a40038001001600b40bd801106ca005c4f588ff07a6007c82f825f2405007e141802900220004005801702f600b44f588ff026a0f4a00bc01106ca05ec000800b080a204c22186c7006225ca008c17b000200b408a8a47088a0ca2003c001005a093a000c001002e01fc0aa800719d61c5c01e824c800f110c00880e30056007c090801700020bdc03f802d032645c41418029022a36cc21c8dab1b5a2b4414085fd000a001c3ce875115161f142548424803f005c000807f002200b47e191f101e20bc417b8283005200ac08a80e30036088c6d98d4d0a2a01446d683f3225e0e8c61c882f0ee211844ce4011802e00b413e8283005200ac08a80e30a320af400f801b06ee46ac44a8ec500220fcc77e844b1c1d007e00b82bd050600a40158115005a00847e381351d8a3b2c1f9801f122a42ca010c02d045e005c15a82a304fa0a0c014802b022a018c09a808f0042025404e80811c66204c120894e813b00b48f88017011a0a0c8f0894d0e26162c1204095805a) (ReplayFast.packedGroup 6 0x79c06581b301a6004400a406d88ee0122008c03b11d201bc03689c913961bfc047804903ce221c0698011015a039406387010c5a0fb40b884d5134e26543f287ed051204c41a5878b05a20b4c88080fb0c79031e01d8011015a034c474806f00da27244e586ff03ce220c44389cd2296050c3f2854d0a9e209401089c5147a295c431871b01de164c974402188be0122008c0d3007623a4037806d1392272c37f804903ce00444e6802103c6050c0dc80c72202117c077c8e9139201244e6914b0fca1f3c1d18883110e34b44e2879b1b6e28f2008c9c913961bfc01d81e709aa00843f681b70021032e4a7803b122203260578026818b11e4024c03b136a0124062807308f623a2062c00d1396272401d80490246273c37c81e70006253c0d98c41093e1d647cc87ed138606dc07980108093031401d89c9136a27340f380c900d600344e5849d05de253c01380af00922442064c03b139227348bb87e70e6a079c07780c9130a09fc01d89c9136a45dc3f3873503ce03bc06489850dfa1d644e189cb249e0eba062c03b139226d44e691770fce1cd43f287cf0dfa079c4748073002a18bc3ac82ef05ea031406489c3130a34742ec8a311a59004623089c5007627240f389cb22fa1f9c40887e50f9e1ce4474808f130a032c2ec8477136a18bc0918011139e253c3698afc8197195401d89c903ce272c8be87e10f761bfc4e180cb0b861d6457b837f069647fc9598995022a0bec352408f84c6023a079c06b00763e6406280c91136261483f805d011202f45a8407f80fe0a4c0794147801a023a0a1ca6f22fa1b4c32f413f8aa61bec09f881710564954407413f8e721d1431781b920d1048e239811c824318b40c1411d88ee1c04001862d021f01ec10b409d815e0272058c0b10c5a002c36340b18c5a0472011c023016104362ee82268213008c4354105824e3db207bc00b02f5000606e800081eb008c93440f18046054a074c47d000503767fb8002806b00d435640d78cca1eaa066c711034902c61058002814701cc3bd4095a58204541d58f2880eb049c0f481a7035a01d421f82f9131901d6115816f08ea000c08a82970071015e23a804b8006101201cc115205a45c41f8813f1d8d007e74483ab1855001e7aa810e800700e4001845f000e007c2d585b30082008c005806908a20e4c1ca8095011e176420b8d1d021a05740ca810507f20f3c23184471dbe03dc03a82ed0e12094a00fc0410046014c1c58192800700e4011801f00a6010484381930006037402b4003803e148400140218e6e067a00fc04b00821af401086bb0016008c047801f0bb241fc1da81f1045d008602080230042010401180a30bb2023a051c00700961ad435d8041007216cc005850f13be1062025c041014600e402585b30b56002c0f58121120a067493d40a38082008c0518007011e41fc030853b0046002c176808e814700e4020804b0b56008c0fd928501ad02760bb84a3099d01a6011808f20fe0102001c0230006015c020400380a6010401185bb0326002c04e81fb00d2421c06e83cb00063d3418782a48007014c020802303260edc1d883b51fba002c117838b210e023c1098002813b11dc029406980a611dc020802300a616ec0c983b1071e2efc0fd83fd079e03dc1a2405fa0fe117446b40538046014c01192410082002c02f808f20fe037c8a7904b0af646aa02fc00b0291015e20b808e80a714843668068809f183c35881848083002c029805f010a015c35d86b5014601041d1904b009e11040588007019e1794387902f236e08d2020c05300be021402b800b20960664220810901461ad435d86990046013c1f185ab030e1ba44e980b1019e03341fe8041004e1ba4011800b01d235ec6d98dad1a9a145447c879d0f3e3bbc38a8ce31b5e161404e82630bf643c43a88d9f0caa0ed429d40e981d242ca067c16503460232058c4412076429c7c981bd157e1a5a027c023001600e48cb84d70286070402740a380ae16cc05180391fee009c23883188147148c28d84ed09d2014c00583a3048640bc1a14057819e014c02f80850016412c2769115061e0c2c771914d0a46146c0118591033607cc021816708720ff40ee8a9d08ee11c449183a30346015c8ae80ff0146023c8f380b1097103a691782bd1229033e029805f010a008c2db85810336002c825844107f9021635e80ce80bf002c8d580530a42183c0678085087e110c02f84c107ce1d8a02fc0cf0b561adc011893d0a4207340c38b7d00bd033e011893d0a42460c39f91ec81171c5c2718d0e80eb002c121920500ba051a029c00b00a601d2043c471007101d6005837680af48bc5c9404b8046008606f808e800f012c02b800703ba01d2003c057000e008c843807500ae012c110800b014e0084512405780ae001c01185210d99015e003802300ae2efc0434057844a012c241809f0072051c21c81c500ae01748ad86e10dd2424420c929e810f089402582210016120c8b380ed088e10a400580ce809711ec0258069000f00e42d585b3044208b4112800b000e03b40b18087024209dc241808b087210a4067c29b0549022e223915b028d021e01c85b30b56001c0b1809f01da137c35e831703ae46943b14007807208940418167011205ac02586bd07fa1d8c35e80390b56008c0038f7f15fe))) (q (q (ReplayFast.packedGroup 6 0x8c00282a5045e03d4293814704de017618586030491010e0a38023045e149c03f826d19fe227200bc017008600a4007822b00ea017403f814704da2bcc38f405d81e201746154045808600a4007801701e20114115807500660d1402ece891b0e0eac0b48d1b058e207404b404580ba0114014814700ce006c293834501e228b40b28c0d04da214c0ec82490316063476840678046003c117405d8052057c022800f004600141a28a2c808b10f401440438052005c0218075011d010e1928029001e04140474029801e00a401ec0f100a900a600b803d00e623ca007c07f010e010c04f80ed001e08a40228013011a00a4188830b013604a2022c087001e0d12021c00f010e051c0788c8704da00a4188889a8053009c03380f11eb61002007c00f045210f2007c22d002e00a40228243010e005c014800f00860114037833b013e03b4114814701e2020484b805d1f0604046424081867603c40119185061600ac202811e80df027c116822901e2008c121806f190a092427980bb073901be01180d3017601761bd902f01e6267c054806f039500a6043809f045a08a400b8023010201742598029018a01660788edf02220d9437a80f9161500a60408087045203c402c802906163b7c642402980ba03b400b8023053e040c86b861322b600a202cc08100b2021c0a380ed01b612cc114802305d61ba413d81d32095029e04180891136059c05e818d0541025e0788d871962097473d408f8666246a043c0f11e2501fe0788c86802f26fc23980f1004626fc043807b0022005c115822900fe2ffc6a88db901ee19cc4ba407f937e021c03d8017045208ac0a382632486034419f801101e2081403f861d0562023c33e8f3d0f79023e0788023011e3cf407380f71b9501fe114814701e2008c03f808f04de035c76680f71bd1023e078802312ce03dc10c407f81e23b2c33e866f0cca0a2a00bc9bf010e01ec00880f1011e006c038807b024e005c07880111b02158c2b580232486264c6c6836101de0cfc79e81cf019a01fa00bc01b00f6270400880f12486005c04b8619057a3a4a04bc0f11e7a321415e831c802f05b400b408f937e021c011822f00f600440789243011e00ac04b8f3d01c236c204bcd8d1c860aec68d408f81e2008c05381270c7207744c9880c810f26fc047862d1382021c00c408f812e08a44df811d01e200440e28071811e36040388e6e81ef051c1318531162d025e4df80f1012e051c01d8263061a0346078802301623a2461580111b1a37743df87691711025e078801b0456060c00889c101e23b0c765869d137607844874087921e0ce44dd4023827e321c04b8023010d025e2388087827e000c64340238046014a02fc05f11d101be37b85970bcd017e02680270166236202dc0c900b5013e0648c1e808f02647e840419712014458e40138026011c2028023809e004c81d87051fee010435a802302ba17640a34023867a1ad42d985ab0082002c0df81bd028e025c83f85d90e1e03440fb802314e9013e009903b037a1c14238845d00be0104037868b1ebe3d94361804f092101be084804080bf004c02384048027004c010881300261c147fb806e8027021c02f8705008208840a38d43230a105c83f86890b1a004a02fc7050016135c0e0804100be18b405881b1083203dc276810c80bf1c1400584d70382010407d814700be08ba086c2e3082e051a07dc51b01f504260a3907f11ae02ea080c2a504e24332070cc850576065a064c3bb01920376078840481930edc1dd80f1028e41fc06e80c90041037608a802708ee048c4a7810d01aa3f244a840c9990e0f8c84d8f2a8133000406e83a30202006c04c8fb101c211140d6868d0d6610ec094908d0191026606e818f1026481c08a8027190e42cc04c84e48203051c1318001074604241b280dd15ea00040cc868d0202412a084c0dd102604541a38c87216500060008f5a81e3000c238806981e201a204cc0991ab503c6005800301e2051c02987050082105c206810903a246aa084c5470efe02ea078c00308e203c40a380030a1201a2078c00308e6051c68681090292002c0788aef029e23dc18583768293002c1764145891236c209fc26b028d04ce6ea8e5104663962098c075028900464e08597003100360068010824700344ab411f801a244a08cc00d02a9041e006811e8207003408c4101801a041a07dc00d24f903d600692ae81e7003413240ef801a24e205dc00d01750396006870c819700344a040c9801a2e64080922d020d031e0f69056818b024c172408f92c61c0c6de406f887e085a01dc325007500a6014803c80db31dc1578c4a80670d14019404991fa0c2c0dd833e807702c448e4021802a012438880f5138600844e2803b08fe1f2423889b4809301244e68015099600ec4e5806d12220c1c23f806f136a212c09f406f88e20052036c03b0192253a024c4730029008622e8015801a0314008c01100da2732008c8e90042271409989c9007601244e586ff03ce13543f387350fc21eec3f2878b0f9e1d0404783a30caa20d4008899505ea0b540ad909310c601441a8862b00de03f481981031f45004604789850426004401d89c911d200844e28a3d083a272c37f81e709aa1f943e7883506f6023c4c292e913861b2412591848023253c474803b1392) (ReplayFast.packedGroup 6 0x110400c801308e2014c115800d006200a67008f7d005100c62398019803611041168003028e08ac00c804d005e19d48d580cf129a060c373833f034206a413a85d912021792017c12301fe38040894019874600442b88a1a802b05a41d181990032013400a83e3061200bc8b8401588ea00540788019012a00be00d91aa80570e8c4274019887e0e8c034802b06ba011c09880191a6a0b1476440198d8e042c00c402b87460d740238e8900d210fc36381ad006200663d989430aa6032a006c00d0001005e8d388d880230034020802a801b051c13180f10192013c00683b50772006c115907f1e7e005c008801901e2008c08a802704ba03641198d9e8033032401e401181e23cfc0a382630046004403880191856308c33e8049054d0066099811500320af46f4401984660af475a401781e2124a008cd5117fe368c88d82331b35003607880111b62003421f8365002203c40cc81e4801b00440648023045e013c0a38263074600340178017003100be064814704c6013c008800d004608bc078867d005e3b2c1638beb03121ef2017c4431e7a2fb200bc0f1240e051c131802f1712005c3b6805d198900be0788023043200bc67b8f3d22d900be0788023043206246e582b10085005e0a3826322520452006c0f11d1230ac0068cba802303c402d8011240e10fc4ba401180220454008805b002e021c064814704c603c41d183b1087e3c5c07880550a6207e40788051171245443b6876b0b2614cc0138df51b3e06640a59267005e0d5c67580ad09ce1c6c740887d1b55005e078802301b2317a008c04f028e098c0118059002e004474482ab1a91004600b805901e2482401180c9045e051c13183a300220144155806304da09bc1a2833f062605fc4238c6f05924a5c01a4063828e098c02c83a300460324117801700220aac0788966802303c40118c5f0432004443f879d0f12051c137826d00460cfc1898f3d060205fc11e88471a8a0b240318cdd056603f46a9828f0c0e10dc6a740638af604ac049401780b2008c027814704c60974128801700320aac63a8f3d18ee01b415884431901006607889671e7a039c15782b100ce110c00c40179d120aac00b405d8f4a0a0202cc05900b70974013405981922fea027c325010d0106020804d8002051a020c099019203c40208021004e3cac05980b707720132023c22b003628b2020c0f1008d00ae01380118056051c0008479002100ae01580b3015e24440a3800106e20372015c147000200ac02080c900c602d4026c023045e051c00083a304c603c478b81b522420362021c4431bd101060a380010746098c078802304560ed41dc801b009e48cc4f18f3f026604d46a58ad8805705340a380010192008c177822f0ae202e40a3800105de008c1178571015e0192008c04d015e2342006c0f1004604b2004c8070485000603f80010036003c32a852701ea08ac136800906ee09bc011805c801303c44068f271da228b415b82f7062a188444e86c711e90006004801100020d5403f800d002203c4794802a8013004403f800d000203c4004402b802203c4014c4050041004603f80870002003c32a80f1002200a447e8f3d061643145078075002610040be4029887e1104622401981e222a46dd4011808601fa004c29719850006007865500b20064078805b000201e4004814300563b1a000c001003200a40088599136a004c00c80f100f226dc4dd83a107821002014c00f0caa016402d80f10082132c0148c8680b7003c115854b003203c402d4001801e195402c801901e200042a5822b00b701e400481431cca00ae01589ba8003105c0119185010e0c94007865500b2006403c800900b6132c0a180410022166400089b5121e3edc04e89b880b7008c01491848083152c007865500b2098c011805b045201048c2808700520c941188019001e195403c800900fa240c3f287e10fc61b4c41287910ef23bc413080e3170608c419d80011f960c9a020c019001e153437d865501e2008c0a28c411bca01045c48051029a1db424187ad0a66112486080770bce26da02dc00f0caa01640788e648053021c006826f04da008c01489bb00260cfc79e8345062608f418881ed108e076416e8ff10249016613180c280870034014402b8026004200bc0f1004631ec6a4400d810e005c136804300d600ac7ad824909f203ac114800f0caa03b402d829f001a0a94259813a801b03c421f8f2b08060032015c06b0086005c833822904de09b4007865501e205fc185833b1136039402d81dd03ee00ac02c801080d7010c00b847503da03b4035817f017d01ae009833e808708a4137826d068a23f457981c5067a004c152889b047e12943188162801f010c239800e8087010c23d800e80cf03c405540438086051c043800f004601ac033822f013e01fc137906700de1cfc152406f810e003c79e807b11f901ae0358087001e03c401181dd0cfa08bc33b8669019e0bec230825480d7008c0358043045e019e03f800f010e051c137806706261fe2033c00f010e051c13780d701e21c040874043801e03c41158121028e021c007833f025e01fc1378042808b006c82540438e62003a014c023045d005e05080a4801f03c47898017008a00a4007814701e2008c0218891000a019c57a827a80cf005c00780290086)) (q (ReplayFast.packedGroup 5 0x134005800f007100ae5e282af17950096000800f17d900660098344800f10fc00a8d410003000421f8006800300040ef8006800300540078ecf028e098c012821f0016001c35c802d05920bec00080110762048c00c875d1dde25644c4802b0a9a0b1c1068cf48003009401682f905f6051c000802f00260b7a016c0250dde001c35c8989004a051c00780070d72000401b8035129a34e4000812305de154c01682ff11b2046c47f807b0062142440f4035801e0094003814700020b1c01a894c806f0c2c50740358d720004091855302b200b417f815104de1184030402d85fa2562015d1191bcd009600a904a800f0094003801b045646aa00fc035028d001e0a38035005a00ac00f86ed21a23b7401e821f028e009438f826d000e11e42318036803f009400a801e807b0054012802b005a432c00f4037801e00f40308752805b051c015821f05f60be4016803580220002016c025005a0e8c42180350582005401b402d85de00940108013005a00f64219243006900b600a802c80570094007822f00460054015401f803e210c6454037801e33cc692880b17c100d60078814805b0094007855c803f003c884801f175100ae0078717183e343c1608e3d1d120eac8c84025802a0094042802d002218cc0158024805b0094042804d10260cda015c0850809009601283a300564152012c025009a210c82a4025804a013482a822b001600b41d58988805b003c7948308804b045401283a300570044421402592c601a46878071058e0094016402181fe00a2007c0c9002a08a43528069001e1c5c4068d0f0582355c010400f801e00ac0b58147011210f419e8345027205d41ed9258801f003c0268e01022201a49198308805701a44b180711a1e04441638025911632ba007c08b08f608b4110802b0c5a1954007803700d2481c769875d1dde3bcc0768147067e009479e8128804b0c0413191850252009c8e58237059240bc6e180251c0d00ae32a800f00d2258c91980208053044c09140218612044200cc1db1da5005600a800d0882015a00ac019001a059c0b28169024e11040138319088611ec231801506ee1794015896f01ea453200cc479001b0064005800d0022032408b844108be11dc238856f00be204c4b889691ad625b200cc00d0022110423b8471000600a2006c00d004200642218655001e1184220803503ba051c4a682ed00c2055a01ac4432356008600c8655001e0bbc2398021006701ec018c0d511b225344ad80a312a9008600c84430cee08a432a800f004202c406a88d9129a01cc019402180161b9a00cc441009a00bc0098053080a204c010400d828e) (q (ReplayFast.packedGroup 4 0x22005c47b000b002c002801b0051001600f80051c020042002c02b002611cc015801f005218b43318031002e003408c8e95004e00140e381bf0282027c09e80bf003900a6006904a8017002c00740018052000435c801b026e458200ec04b003900ae0748068805301840a340018002116a013d131028d00968c28146804703040a3402181be051a009c0c9001e051c11780230426004c23b9144802700040078d7a802300046bd400f8022003c0128027009a0bbc00980330041004e00080131b0e00540638334804301340104027801e0044013807b004a013417784730061009e0128011009a0bbc010800f0026005419f817f10650096007807500220066026894c801f000400c800f0076361a007c02700220134177800f0002009400cc029003204741a24029804e004402682ef00320082013c01105de11ec23a81af009a00a2008cfb1004e00443194027800200441b8831b129d009648e8d86803b00046d6802719d60c6c1d4400f80260082003c2ed028d000600a80070002242a003c22b043e001c00a800b0002003c00e8025005e00b409a802a805f0004007803e803b003c5a0800b240e0004016802f00223b4c3b287a5006a202c6e3806d2166497c00e4035800238a496090b2805f000402688431c52202c6e3402d8746) (ReplayFast.packedGroup 2 0x284750006003c00080150089000600284790016006400280150012224400f8123045e000408c8107004645140d781128003001c0004009800a02441148221045a0224041816b02c200640048025004207640c08af3014d002600a904b087e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29715 : (runProg 6 (evenMask 217) (s29715,get4 s29715 0) p29715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h40 h70 h82 h84 h86 h88 h96 h104 h106 h108 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5787,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u110 110),(R Z6763 u82 82),(R (R (R Z1974 u70 70) u104 104) u110 110),(R (R (R Z1974 u70 70) u104 104) u110 110)⟩,⟨(R u49 Z2927 49),Z7442,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z174,(R (R Z4516 u32 32) u96 96),Z174,Z174⟩,⟨(R u88 Z1218 88),(R Z6068 u70 70),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2287 108),(R Z6931 u70 70),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3136 63),Z7702,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z5078 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,(R (R Z6266 u40 40) u104 104),Z1447,Z1447⟩,⟨(R u113 Z2538 113),Z7096,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5443 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1786,Z6566,Z1786,Z1786⟩,⟨(R u113 Z2732 113),(R Z7236 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5868,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2105 u42 42),Z6826,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u26 Z2978 26),(R Z7584 u110 110),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4550 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1289 26),Z6120,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2351,(R Z6972 u70 70),Z2351,Z2351⟩,⟨Z3194,(R (R Z7753 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u106 Z489 106),Z5152,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1497,Z6404,Z1497,Z1497⟩,⟨(R u113 Z2572 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3328⟩,⟨⟨Z703,Z5623,Z703,Z703⟩,⟨Z1817,Z6628,Z1817,Z1817⟩,⟨Z2777,(R Z7262 u82 82),Z2777,Z2777⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,Z5970,Z1065,Z1065⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6867 u40 40) u104 104),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3045 127),(R Z7639 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z272,(R (R Z4854 u32 32) u96 96),Z272,Z272⟩,⟨(R u26 Z1305 26),(R Z6174 u82 82),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6997 u70 70) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3225,(R (R (R Z7827 u40 40) u104 104) u110 110),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z550 79),Z5191,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6450,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2633 113),Z7171,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3434⟩,⟨⟨(R u79 Z744 79),(R (R Z5716 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z6672,Z1871,Z1871⟩,⟨Z2806,Z7296,Z2806,Z2806⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4262 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1100 u24 24),(R Z6014 u110 110),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6902 u70 70) u82 82),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3099,(R (R (R Z7669 u40 40) u104 104) u110 110),Z3099,Z3099⟩⟩,⟨⟨Z349,(R (R Z4955 u32 32) u96 96),Z349,Z349⟩,⟨Z1382,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1382,Z1382⟩,⟨(R u49 Z2516 49),(R Z7040 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u108 Z600 108),(R Z5378 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6498,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2680 84),(R Z7201 u82 82),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3491⟩,⟨⟨(R u15 Z762 15),(R (R Z5743 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z6738,Z1923,Z1923⟩,⟨Z2870,(R (R Z7363 u40 40) u104 104),Z2870,Z2870⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3817,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5810,Z917,Z917⟩,⟨(R Z2001 u40 40),Z6782,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2940 113),(R (R (R Z7470 u40 40) u104 104) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4520 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u26 Z1236 26),(R (R (R Z6076 u40 40) u70 70) u104 104),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2303,(R Z6936 u70 70),Z2303,Z2303⟩,⟨(R u127 Z3153 127),(R (R Z7715 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5091 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R Z6280 u110 110),Z1471,Z1471⟩,⟨(R u49 Z2543 49),Z7105,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z5461 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1791,(R (R Z6574 u40 40) u104 104),Z1791,Z1791⟩,⟨(R u113 Z2743 113),(R (R Z7244 u82 82) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5886 u82 82),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u106 Z2112 106),Z6830,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z2997 106),Z7594,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4710,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1293 26),Z6136,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2358,(R (R Z6978 u70 70) u110 110),Z2358,Z2358⟩,⟨Z3198,(R (R Z7769 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u106 Z500 106),Z5160,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u26 Z1506 26),Z6412,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2594,Z7136,Z2594,Z2594⟩,Z3359⟩,⟨⟨(R Z720 u110 110),(R (R Z5655 u32 32) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1828,(R (R (R Z6638 u40 40) u104 104) u110 110),Z1828,Z1828⟩,⟨Z2782,(R (R Z7268 u82 82) u110 110),Z2782,Z2782⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4006 u32 32) u96 96),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1074 u86 86),Z5984,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2189,(R (R Z6884 u70 70) u82 82),Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z7644,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4859,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z6186 u82 82),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3229 u110 110),(R (R Z7831 u40 40) u104 104),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5341 u32 32) u86 86) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6460,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,(R Z7177 u82 82),Z2645,Z2645⟩,Z3452⟩,⟨⟨(R u79 Z748 79),(R (R Z5721 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,(R Z6716 u70 70),Z1896,Z1896⟩,⟨(R u127 Z2834 127),(R (R Z7325 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3701⟩⟩,⟨⟨⟨Z139,(R (R (R Z4272 u32 32) u86 86) u96 96),Z139,Z139⟩,⟨(R Z1154 u24 24),Z6028,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2275 108),(R (R Z6909 u70 70) u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3107 108),(R Z7683 u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z5003 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1390,(R (R Z6220 u82 82) u110 110),Z1390,Z1390⟩,⟨(R u113 Z2525 113),(R Z7044 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u108 Z607 108),(R Z5384 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1734 u42 42),Z6512,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u84 Z2686 84),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3498⟩,⟨⟨(R u79 Z785 79),(R (R Z5747 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1931,Z6745,Z1931,Z1931⟩,⟨(R (R Z2884 u24 24) u40 40),Z7397,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),Z5831,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2022,(R (R Z6811 u40 40) u104 104),Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R Z7485 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4534 u32 32) u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1273,(R Z6094 u70 70),Z1273,Z1273⟩,⟨Z2338,(R Z6943 u70 70),Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R Z7729 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5139 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1481,Z6306,Z1481,Z1481⟩,⟨(R u49 Z2547 49),(R Z7114 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3318⟩,⟨⟨Z684,Z5589,Z684,Z684⟩,⟨Z1801,(R Z6588 u110 110),Z1801,Z1801⟩,⟨Z2753,(R Z7248 u82 82),Z2753,Z2753⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5927 u40 40) u104 104),Z1023,Z1023⟩,⟨Z2125,Z6839,Z2125,Z2125⟩,⟨(R u106 Z3008 106),(R (R Z7615 u40 40) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z262,Z4766,Z262,Z262⟩,⟨(R u26 Z1297 26),(R (R Z6143 u40 40) u104 104),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2368,(R Z6982 u70 70),Z2368,Z2368⟩,⟨Z3208,(R (R Z7781 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z518 15),Z5182,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1510,(R (R Z6422 u40 40) u104 104),Z1510,Z1510⟩,⟨(R u49 Z2598 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3380⟩,⟨⟨(R u15 Z727 15),(R (R Z5661 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 Z1846 108),(R (R Z6643 u40 40) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2793,(R (R (R Z7276 u40 40) u82 82) u104 104),Z2793,Z2793⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4058 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1083,Z5992,Z1083,Z1083⟩,⟨(R u108 Z2217 108),(R Z6891 u70 70),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3063 127),Z7650,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4910 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1362,(R Z6194 u82 82),Z1362,Z1362⟩,⟨(R Z2477 u44 44),(R (R (R Z7021 u40 40) u70 70) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3238 63)⟩,⟨⟨Z573,(R (R (R Z5365 u32 32) u86 86) u96 96),Z573,Z573⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6468 u40 40) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2659,(R Z7186 u82 82),Z2659,Z2659⟩,Z3460⟩,⟨⟨(R u79 Z752 79),(R (R Z5728 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1905,(R Z6721 u70 70),Z1905,Z1905⟩,⟨(R u127 Z2846 127),Z7334,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3721⟩⟩,⟨⟨⟨Z154,(R Z4298 u86 86),Z154,Z154⟩,⟨(R u88 Z1161 88),(R Z6044 u70 70),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6915 u70 70) u82 82),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u108 Z3111 108),Z7688,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5009 u32 32) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1397 26),(R Z6230 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2529 113),(R Z7052 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3261 127)⟩,⟨⟨Z612,(R Z5388 u86 86),Z612,Z612⟩,⟨(R u106 Z1749 106),Z6534,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u84 Z2693 84),(R Z7226 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3517⟩,⟨⟨(R u79 Z791 79),(R (R Z5751 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1941,(R Z6751 u82 82),Z1941,Z1941⟩,⟨(R u88 Z2892 88),Z7424,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z951 84),Z5863,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2028 u104 104),Z6819,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),Z7576,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4542 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1283 u90 90),(R Z6104 u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2344 u110 110),(R (R (R Z6964 u40 40) u70 70) u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3177,(R (R Z7741 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z5145 u32 32) u96 96),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1492,(R (R Z6322 u40 40) u104 104),Z1492,Z1492⟩,⟨(R u49 Z2551 49),Z7118,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3324⟩,⟨⟨Z691,(R (R Z5604 u32 32) u96 96),Z691,Z691⟩,⟨Z1812,(R (R Z6602 u40 40) u104 104),Z1812,Z1812⟩,⟨Z2769,(R Z7254 u82 82),Z2769,Z2769⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,Z5959,Z1046,Z1046⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6855,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3025 63),Z7630,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z267,(R Z4797 u86 86),Z267,Z267⟩,⟨(R u26 Z1301 26),(R Z6156 u110 110),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2401,(R Z6989 u70 70),Z2401,Z2401⟩,⟨Z3216,(R (R Z7800 u40 40) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z539 79),Z5186,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1520,Z6438,Z1520,Z1520⟩,⟨(R u113 Z2622 113),(R (R Z7157 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3399⟩,⟨⟨(R u15 Z735 15),(R (R Z5712 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 Z1858 108),(R (R Z6648 u40 40) u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2802 u86 86),(R Z7290 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4146 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1093,Z6000,Z1093,Z1093⟩,⟨Z2235,(R (R Z6897 u70 70) u110 110),Z2235,Z2235⟩,⟨Z3086,Z7658,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4941 u32 32) u86 86) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R Z6202 u82 82),Z1370,Z1370⟩,⟨(R u49 Z2509 49),(R Z7035 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5371 u32 32) u86 86) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6490,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u20 20),(R Z7192 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3465⟩,⟨⟨(R u79 Z757 79),(R (R Z5739 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,(R Z6731 u82 82),Z1918,Z1918⟩,⟨(R u127 Z2852 127),Z7343,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3739⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4426 u32 32) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1171,(R Z6060 u70 70),Z1171,Z1171⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6920 u70 70),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3119,Z7694,Z3119,Z3119⟩⟩,⟨⟨Z406,Z5047,Z406,Z406⟩,⟨(R u84 Z1428 84),Z6248,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2534 113),Z7070,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z634 15),(R Z5414 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1761,(R (R Z6544 u40 40) u104 104),Z1761,Z1761⟩,⟨(R u49 Z2707 49),(R Z7230 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5779,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1956,(R Z6755 u82 82),Z1956,Z1956⟩,⟨(R Z2906 u104 104),Z7434,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5791,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1975 u70 70) u110 110),Z6768,(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨(R u49 Z2929 49),Z7443,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4517 u32 32) u96 96),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z6072 u70 70),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 Z2293 108),(R Z6933 u70 70),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3140 63),(R (R Z7705 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5083 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1466,(R (R Z6267 u40 40) u104 104),Z1466,Z1466⟩,⟨(R u113 Z2540 113),Z7097,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5454 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1787,Z6568,Z1787,Z1787⟩,⟨(R u113 Z2733 113),(R Z7237 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5870,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2107 u42 42),Z6827,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2986 u42 42),Z7587,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4552 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1290 26),Z6124,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2352,(R Z6973 u70 70),Z2352,Z2352⟩,⟨Z3195,(R Z7765 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u106 Z492 106),Z5153,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1499,Z6406,Z1499,Z1499⟩,⟨(R u113 Z2573 113),(R Z7133 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3351⟩,⟨⟨Z709,Z5647,Z709,Z709⟩,⟨Z1818,(R (R Z6630 u40 40) u104 104),Z1818,Z1818⟩,⟨Z2778,(R Z7263 u82 82),Z2778,Z2778⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),Z5972,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z6868 u40 40) u104 104),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3049 127),Z7641,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z273,(R (R Z4855 u32 32) u96 96),Z273,Z273⟩,⟨(R u26 Z1306 26),(R Z6176 u82 82),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6998 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3226 u110 110),(R (R (R Z7828 u40 40) u104 104) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z551 79),Z5192,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6452,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2634 113),(R Z7173 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3437⟩,⟨⟨(R u79 Z745 79),(R (R Z5717 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1873,Z6706,Z1873,Z1873⟩,⟨(R u63 Z2814 63),(R (R Z7300 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4266 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,Z6022,Z1129,Z1129⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6905 u70 70) u82 82),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3100 108),(R (R Z7670 u40 40) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z353,(R (R Z4980 u32 32) u96 96),Z353,Z353⟩,⟨Z1387,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1387,Z1387⟩,⟨(R u49 Z2517 49),(R Z7041 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u108 Z601 108),(R Z5379 u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6504,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2682 84),(R Z7215 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3493⟩,⟨⟨(R u15 Z763 15),(R (R Z5744 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1924,Z6739,Z1924,Z1924⟩,⟨(R Z2880 u40 40),(R (R Z7380 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),Z5813,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2002 u40 40),(R (R Z6786 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2943 113),(R (R Z7471 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4522 u32 32) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u26 Z1239 26),(R Z6080 u70 70),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2304,(R Z6938 u70 70),Z2304,Z2304⟩,⟨(R u127 Z3154 127),(R (R Z7716 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z441 65),Z5093,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,Z6292,Z1478,Z1478⟩,⟨(R u49 Z2544 49),Z7106,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5462 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1796,(R (R Z6575 u40 40) u104 104),Z1796,Z1796⟩,⟨(R u113 Z2744 113),(R Z7245 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5887 u82 82),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u106 Z2113 106),(R (R Z6832 u40 40) u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3002,Z7596,Z3002,Z3002⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4740 u32 32) u96 96),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1294 26),Z6138,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2362,(R Z6979 u70 70),Z2362,Z2362⟩,⟨Z3199,(R (R (R Z7778 u40 40) u104 104) u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u106 Z503 106),Z5161,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u26 Z1507 26),Z6414,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2595 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3372⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z5657 u32 32) u96 96),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1834,(R (R (R Z6639 u40 40) u104 104) u110 110),Z1834,Z1834⟩,⟨Z2787,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2787,Z2787⟩,Z3644⟩⟩,⟨⟨⟨Z88,(R (R Z4008 u32 32) u96 96),Z88,Z88⟩,⟨Z1075,Z5986,Z1075,Z1075⟩,⟨Z2203,(R Z6885 u70 70),Z2203,Z2203⟩,⟨(R u127 Z3057 127),(R (R Z7645 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4871,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1350,(R Z6188 u82 82),Z1350,Z1350⟩,⟨Z2454,(R (R (R (R Z7018 u40 40) u70 70) u104 104) u110 110),Z2454,Z2454⟩,⟨(R u63 Z3232 63),(R (R Z7832 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z562,(R (R (R Z5352 u32 32) u86 86) u96 96),Z562,Z562⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6462,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,(R Z7179 u82 82),Z2647,Z2647⟩,Z3454⟩,⟨⟨(R u79 Z749 79),(R (R Z5722 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1899,(R Z6718 u70 70),Z1899,Z1899⟩,⟨(R u127 Z2837 127),Z7330,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3703⟩⟩,⟨⟨⟨Z141,(R Z4278 u86 86),Z141,Z141⟩,⟨(R u88 Z1156 88),(R Z6032 u70 70),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2276 108),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3108,(R Z7684 u110 110),Z3108,Z3108⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5004 u32 32) u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1392,(R Z6222 u82 82),Z1392,Z1392⟩,⟨(R u113 Z2526 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u108 Z609 108),(R Z5385 u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1735,Z6522,Z1735,Z1735⟩,⟨(R u84 Z2688 84),(R (R Z7223 u82 82) u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3500⟩,⟨⟨(R u79 Z786 79),(R (R Z5748 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1932,Z6746,Z1932,Z1932⟩,⟨(R (R Z2885 u24 24) u40 40),Z7411,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z948 84),Z5832,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2024 u104 104),Z6816,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),Z7567,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z189,(R (R Z4536 u32 32) u96 96),Z189,Z189⟩,⟨Z1274,(R Z6096 u70 70),Z1274,Z1274⟩,⟨Z2339,(R Z6945 u70 70),Z2339,Z2339⟩,⟨(R u127 Z3165 127),Z7732,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5140 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,Z6312,Z1482,Z1482⟩,⟨(R u49 Z2548 49),Z7115,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3319⟩,⟨⟨Z688,(R (R Z5598 u32 32) u96 96),Z688,Z688⟩,⟨Z1808,Z6594,Z1808,Z1808⟩,⟨Z2757,(R Z7249 u82 82),Z2757,Z2757⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,(R Z5954 u70 70),Z1025,Z1025⟩,⟨Z2135,(R (R Z6841 u40 40) u104 104),Z2135,Z2135⟩,⟨(R Z3013 u90 90),(R (R Z7616 u40 40) u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z263,(R (R (R Z4788 u32 32) u86 86) u96 96),Z263,Z263⟩,⟨(R u26 Z1298 26),(R (R Z6144 u40 40) u104 104),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2369 u42 42),(R Z6984 u70 70),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3210,Z7795,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z519 15),Z5183,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1517 26),(R (R Z6423 u40 40) u104 104),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2609 49),(R (R (R Z7154 u40 40) u104 104) u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3392⟩,⟨⟨(R u15 Z728 15),(R (R Z5662 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1848,(R (R Z6644 u40 40) u104 104),Z1848,Z1848⟩,⟨Z2796,(R (R (R Z7277 u40 40) u82 82) u104 104),Z2796,Z2796⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4078 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1084,Z5994,Z1084,Z1084⟩,⟨(R u108 Z2223 108),(R Z6893 u70 70),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3068,Z7651,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z334 79),Z4916,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R Z6196 u82 82),Z1364,Z1364⟩,⟨(R Z2478 u40 40),(R (R Z7031 u70 70) u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3241 63)⟩,⟨⟨Z576,(R (R (R Z5367 u32 32) u86 86) u96 96),Z576,Z576⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6472,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2664,(R Z7187 u82 82),Z2664,Z2664⟩,Z3462⟩,⟨⟨(R u79 Z753 79),(R (R Z5729 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1906,(R (R (R Z6724 u40 40) u70 70) u104 104),Z1906,Z1906⟩,⟨(R u127 Z2847 127),(R (R Z7336 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3722⟩⟩,⟨⟨⟨Z159,(R Z4310 u86 86),Z159,Z159⟩,⟨(R u88 Z1162 88),(R Z6052 u70 70),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6916 u70 70) u82 82),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3113 108),Z7689,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z5010 u32 32) u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u26 Z1398 26),(R Z6232 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2530 113),Z7058,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3263 127)⟩,⟨⟨Z618,(R Z5389 u86 86),Z618,Z618⟩,⟨Z1751,Z6536,Z1751,Z1751⟩,⟨Z2694,(R Z7227 u82 82),Z2694,Z2694⟩,Z3519⟩,⟨⟨(R u79 Z793 79),(R (R Z5752 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1942,(R Z6752 u82 82),Z1942,Z1942⟩,⟨(R u88 Z2898 88),(R (R Z7427 u40 40) u104 104),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z952 84),Z5864,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2029,Z6820,Z2029,Z2029⟩,⟨Z2961,Z7577,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4544 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1285 u90 90),Z6107,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2345 u110 110),(R (R Z6967 u70 70) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3182,(R (R (R Z7750 u40 40) u104 104) u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z5146 u32 32) u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1494,(R (R Z6323 u40 40) u104 104),Z1494,Z1494⟩,⟨(R u113 Z2568 113),(R (R Z7121 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3325⟩,⟨⟨Z692,(R (R Z5605 u32 32) u96 96),Z692,Z692⟩,⟨Z1813,(R (R Z6603 u40 40) u104 104),Z1813,Z1813⟩,⟨Z2773,(R Z7255 u82 82),Z2773,Z2773⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1048,(R Z5962 u82 82),Z1048,Z1048⟩,⟨(R u106 Z2170 106),(R (R Z6856 u40 40) u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3035 63),Z7631,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z269,(R (R Z4827 u32 32) u96 96),Z269,Z269⟩,⟨(R u26 Z1302 26),Z6164,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6990 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3218,(R (R Z7801 u40 40) u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z543 79),Z5187,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1536,Z6442,Z1536,Z1536⟩,⟨(R u113 Z2623 113),(R Z7167 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3418⟩,⟨⟨(R u15 Z741 15),(R (R Z5713 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 Z1859 108),(R (R Z6650 u40 40) u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2803 u86 86),(R Z7291 u82 82),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4148 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1094,(R (R Z6002 u40 40) u104 104),Z1094,Z1094⟩,⟨Z2241,(R Z6898 u70 70),Z2241,Z2241⟩,⟨Z3089,(R (R Z7660 u40 40) u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z343 79),(R Z4942 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R Z6204 u82 82),Z1371,Z1371⟩,⟨(R u49 Z2510 49),(R Z7036 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5372 u32 32) u86 86) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6492,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u20 20),(R (R (R Z7195 u40 40) u82 82) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3467⟩,⟨⟨Z758,(R (R Z5740 u32 32) u96 96),Z758,Z758⟩,⟨Z1919,Z6735,Z1919,Z1919⟩,⟨Z2855,(R (R Z7346 u40 40) u104 104),Z2855,Z2855⟩,Z3745⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4428 u32 32) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1181,(R Z6062 u70 70),Z1181,Z1181⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6921 u70 70),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3124,Z7695,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z411 1),Z5050,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u84 Z1429 84),Z6256,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2535 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z645 79),(R Z5415 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,Z6548,Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3534⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5781,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z6757 u40 40) u82 82) u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2912,(R (R Z7437 u40 40) u104 104),Z2912,Z2912⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z882 26),Z5792,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u110 110),(R (R Z6772 u40 40) u104 104),(R (R (R Z1976 u70 70) u104 104) u110 110),(R (R (R Z1976 u70 70) u104 104) u110 110)⟩,⟨(R u49 Z2930 49),(R (R Z7446 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4518 u32 32) u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R Z6074 u40 40) u70 70) u104 104),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2300,(R Z6934 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R Z7708 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5084 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1468,(R (R Z6268 u40 40) u104 104),Z1468,Z1468⟩,⟨Z2541,(R (R Z7100 u40 40) u104 104),Z2541,Z2541⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5455 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1788,Z6570,Z1788,Z1788⟩,⟨(R u113 Z2738 113),(R Z7238 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1004 84),Z5871,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2108 u42 42),Z6828,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2992,(R (R Z7590 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z237 65),Z4634,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1291 26),Z6128,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2356,(R Z6974 u70 70),Z2356,Z2356⟩,⟨Z3196,Z7766,Z3196,Z3196⟩⟩,⟨⟨Z496,Z5156,Z496,Z496⟩,⟨Z1500,Z6408,Z1500,Z1500⟩,⟨(R u113 Z2575 113),Z7134,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3352⟩,⟨⟨(R Z718 u70 70),(R (R Z5653 u32 32) u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1821,(R (R Z6631 u40 40) u104 104),Z1821,Z1821⟩,⟨Z2779,(R Z7264 u82 82),Z2779,Z2779⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1071 u86 86),Z5978,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2182 106),Z6882,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3050 127),Z7642,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,(R (R Z4857 u32 32) u96 96),Z300,Z300⟩,⟨(R u26 Z1307 26),(R Z6182 u82 82),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6999 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3227 u110 110),(R (R (R Z7829 u40 40) u104 104) u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5316 u32 32) u86 86) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z6453,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2635 113),(R Z7175 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3439⟩,⟨⟨(R u79 Z746 79),(R (R Z5719 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1893,(R Z6713 u70 70),Z1893,Z1893⟩,⟨(R u63 Z2815 63),Z7305,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4270 u32 32) u86 86) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),Z6024,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2273 108),(R (R Z6906 u70 70) u82 82),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3101,(R (R Z7671 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z354,(R (R Z4991 u32 32) u96 96),Z354,Z354⟩,⟨Z1388,(R Z6212 u82 82),Z1388,Z1388⟩,⟨(R u49 Z2518 49),(R Z7042 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u108 Z604 108),(R Z5381 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1712,(R (R Z6506 u40 40) u104 104),Z1712,Z1712⟩,⟨(R u84 Z2683 84),(R Z7216 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3495⟩,⟨⟨(R u15 Z765 15),(R (R Z5745 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1929,(R (R Z6741 u40 40) u104 104),Z1929,Z1929⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7381 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z939 u20 20),Z5814,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2015,Z6791,Z2015,Z2015⟩,⟨(R u113 Z2946 113),(R (R Z7472 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4524 u32 32) u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u26 Z1242 26),(R (R Z6088 u70 70) u110 110),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2314,(R (R (R Z6939 u40 40) u70 70) u104 104),Z2314,Z2314⟩,⟨(R u127 Z3162 127),(R (R Z7717 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5127 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,Z6298,Z1479,Z1479⟩,⟨(R u49 Z2545 49),Z7107,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R Z3316 u96 96)⟩,⟨⟨Z669,Z5503,Z669,Z669⟩,⟨Z1797,(R (R Z6576 u40 40) u104 104),Z1797,Z1797⟩,⟨(R u113 Z2745 113),(R Z7246 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3578⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5890,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u106 Z2115 106),(R Z6835 u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3003 106),(R (R Z7598 u40 40) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z250,(R (R Z4757 u32 32) u96 96),Z250,Z250⟩,⟨(R u26 Z1295 26),Z6140,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2363,(R Z6980 u70 70),Z2363,Z2363⟩,⟨Z3200,(R (R Z7779 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R Z506 u90 90),Z5164,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1508,Z6416,Z1508,Z1508⟩,⟨(R u49 Z2596 49),Z7142,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3375⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z5659 u32 32) u96 96),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R (R Z6640 u40 40) u104 104) u110 110),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2790,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),Z2790,Z2790⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4018,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1081,Z5988,Z1081,Z1081⟩,⟨(R Z2212 u44 44),(R Z6886 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3061 127),(R Z7648 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4872,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,(R Z6190 u82 82),Z1355,Z1355⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R (R Z7019 u40 40) u70 70) u104 104),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3234 63),Z7852,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z565,(R (R (R Z5363 u32 32) u86 86) u96 96),Z565,Z565⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6466 u40 40) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,(R (R (R Z7181 u40 40) u82 82) u104 104),Z2652,Z2652⟩,Z3455⟩,⟨⟨(R u79 Z750 79),(R (R Z5723 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1900,(R Z6719 u70 70),Z1900,Z1900⟩,⟨(R u127 Z2840 127),Z7332,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3716⟩⟩,⟨⟨⟨Z146,(R Z4290 u86 86),Z146,Z146⟩,⟨(R u88 Z1158 88),(R (R Z6036 u70 70) u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2277 108),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u108 Z3109 108),Z7686,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5007 u32 32) u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1393,(R Z6226 u82 82),Z1393,Z1393⟩,⟨(R u113 Z2527 113),(R Z7050 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u108 Z610 108),(R Z5386 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1736 u42 42),Z6526,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u84 Z2691 84),(R Z7224 u82 82),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3505⟩,⟨⟨(R u79 Z788 79),(R (R Z5749 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1933,Z6747,Z1933,Z1933⟩,⟨Z2886,(R Z7419 u110 110),Z2886,Z2886⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z949 84),Z5856,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2025 u104 104),Z6817,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z7571 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z194,(R (R Z4538 u32 32) u96 96),Z194,Z194⟩,⟨Z1277,(R Z6100 u70 70),Z1277,Z1277⟩,⟨(R Z2342 u110 110),(R Z6959 u70 70),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3166 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R (R Z5142 u32 32) u96 96),Z455,Z455⟩,⟨Z1490,Z6314,Z1490,Z1490⟩,⟨(R u49 Z2549 49),Z7116,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3320⟩,⟨⟨Z689,(R (R Z5599 u32 32) u96 96),Z689,Z689⟩,⟨Z1809,Z6598,Z1809,Z1809⟩,⟨Z2767,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2767,Z2767⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1026,(R Z5956 u70 70),Z1026,Z1026⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6847,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3018,(R (R Z7617 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z264,(R Z4789 u86 86),Z264,Z264⟩,⟨(R u26 Z1299 26),Z6148,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2370 u42 42),(R (R (R Z6985 u40 40) u70 70) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3212,Z7796,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z525 15),Z5184,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u26 Z1518 26),Z6428,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2610 49),(R (R Z7155 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3395⟩,⟨⟨(R u15 Z731 15),(R (R Z5708 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 Z1852 108),(R (R Z6646 u40 40) u104 104),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2800,(R (R Z7288 u82 82) u110 110),Z2800,Z2800⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4080 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1085,Z5996,Z1085,Z1085⟩,⟨(R u108 Z2224 108),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,(R (R Z7653 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z335 79),Z4917,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R Z6198 u82 82),Z1366,Z1366⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7033 u70 70) u110 110),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u63 Z3247 63)⟩,⟨⟨Z579,(R (R (R Z5369 u32 32) u86 86) u96 96),Z579,Z579⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6482,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2669 u20 20),(R Z7190 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3463⟩,⟨⟨(R u79 Z754 79),(R (R Z5730 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R (R Z6727 u70 70) u110 110),Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z7341,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3724⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4326 u32 32) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1165 88),(R Z6056 u70 70),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6917 u70 70),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3114 108),(R (R Z7690 u40 40) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z5011 u32 32) u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1404,Z6236,Z1404,Z1404⟩,⟨(R u113 Z2531 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z621 15),(R Z5408 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1755 106),(R (R Z6542 u40 40) u104 104),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2700,(R Z7228 u82 82),Z2700,Z2700⟩,Z3521⟩,⟨⟨(R Z810 u96 96),Z5758,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1943,(R Z6753 u82 82),Z1943,Z1943⟩,⟨(R u88 Z2900 88),Z7432,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z5865,Z969,Z969⟩,⟨Z2083,Z6821,Z2083,Z2083⟩,⟨Z2965,Z7578,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4546 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1286 u90 90),Z6108,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2347,(R Z6968 u70 70),Z2347,Z2347⟩,⟨Z3183,(R (R Z7751 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z5147 u32 32) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1495,(R (R Z6324 u40 40) u104 104),Z1495,Z1495⟩,⟨(R u113 Z2569 113),Z7127,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3326⟩,⟨⟨Z694,(R (R Z5606 u32 32) u96 96),Z694,Z694⟩,⟨Z1814,(R (R Z6604 u40 40) u104 104),Z1814,Z1814⟩,⟨Z2774,(R Z7256 u82 82),Z2774,Z2774⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1063,(R Z5964 u82 82),Z1063,Z1063⟩,⟨(R u106 Z2171 106),(R (R (R Z6865 u40 40) u104 104) u110 110),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3036 63),Z7633,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z270,(R (R Z4849 u32 32) u96 96),Z270,Z270⟩,⟨(R u26 Z1303 26),Z6168,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6991 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3221,(R (R Z7802 u40 40) u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z544 79),Z5188,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z6446,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2624 113),(R Z7168 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3420⟩,⟨⟨(R u79 Z742 79),(R (R Z5714 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 Z1864 108),(R (R Z6651 u40 40) u104 104),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2804 u86 86),(R Z7292 u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4174,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R (R Z6003 u40 40) u104 104),Z1095,Z1095⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6899 u70 70),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3094 u44 44),(R Z7663 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4943 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1377,(R (R (R Z6205 u40 40) u82 82) u104 104),Z1377,Z1377⟩,⟨(R u49 Z2514 49),(R Z7037 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3251 127)⟩,⟨⟨Z593,(R Z5373 u86 86),Z593,Z593⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6494,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u20 20),(R (R Z7198 u82 82) u110 110),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3488⟩,⟨⟨(R u15 Z759 15),(R (R Z5741 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1920,Z6736,Z1920,Z1920⟩,⟨Z2859,Z7351,Z2859,Z2859⟩,Z3746⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4470 u32 32) u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z6064 u70 70),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 Z2285 108),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3127 63),Z7696,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),Z5053,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1440 84),Z6260,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2536 113),Z7080,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z646 79),(R Z5417 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1770,Z6558,Z1770,Z1770⟩,⟨(R u113 Z2727 113),(R (R Z7234 u82 82) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5782,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1972 u70 70) u104 104) u110 110),(R Z6761 u82 82),(R (R (R Z1972 u70 70) u104 104) u110 110),(R (R (R Z1972 u70 70) u104 104) u110 110)⟩,⟨(R u49 Z2920 49),(R Z7440 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3814,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z887 u20 20),Z5807,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1977,Z6781,Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R (R Z7454 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4519 u32 32) u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1235,(R (R (R Z6075 u40 40) u70 70) u104 104),Z1235,Z1235⟩,⟨Z2302,(R Z6935 u70 70),Z2302,Z2302⟩,⟨(R u127 Z3152 127),(R (R (R Z7714 u40 40) u104 104) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5087 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,Z6272,Z1470,Z1470⟩,⟨(R u49 Z2542 49),Z7104,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5460 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1789,Z6572,Z1789,Z1789⟩,⟨(R u113 Z2739 113),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1006 84),Z5872,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u106 Z2110 106),Z6829,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z2994 106),(R Z7593 u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z238 65),Z4698,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1292 26),Z6132,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2357,(R (R (R Z6975 u40 40) u70 70) u104 104),Z2357,Z2357⟩,⟨Z3197,Z7767,Z3197,Z3197⟩⟩,⟨⟨(R u106 Z498 106),Z5157,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u26 Z1505 26),Z6410,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2593 u82 82),Z7135,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3357⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z5654 u32 32) u96 96),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1822,(R (R Z6632 u40 40) u104 104),Z1822,Z1822⟩,⟨Z2781,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2781,Z2781⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3986 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),Z5980,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6883,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3051 127),Z7643,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4858 u32 32) u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1308 26),(R Z6184 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3228 u110 110),(R (R Z7830 u40 40) u104 104),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5318 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1553,Z6456,Z1553,Z1553⟩,⟨(R u113 Z2636 113),(R Z7176 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3451⟩,⟨⟨(R u79 Z747 79),(R (R Z5720 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,(R (R Z6714 u70 70) u82 82),Z1894,Z1894⟩,⟨(R u63 Z2826 63),Z7322,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4271 u32 32) u86 86) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),Z6026,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2274 108),(R (R Z6907 u70 70) u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3105 108),(R (R Z7672 u40 40) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z364,(R (R Z5002 u32 32) u96 96),Z364,Z364⟩,⟨Z1389,(R (R Z6218 u82 82) u110 110),Z1389,Z1389⟩,⟨(R u49 Z2524 49),(R Z7043 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u108 Z606 108),(R Z5382 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1733 u42 42),(R (R Z6507 u40 40) u104 104),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2684,(R Z7217 u82 82),Z2684,Z2684⟩,Z3496⟩,⟨⟨(R u15 Z767 15),(R (R Z5746 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1930,(R Z6744 u110 110),Z1930,Z1930⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7382 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),Z5816,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2016,Z6808,Z2016,Z2016⟩,⟨(R u113 Z2947 113),(R (R Z7473 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4532 u32 32) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1261,(R Z6092 u70 70),Z1261,Z1261⟩,⟨Z2319,(R (R Z6942 u70 70) u110 110),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R Z7727 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5138 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1480,Z6304,Z1480,Z1480⟩,⟨(R u49 Z2546 49),(R (R Z7111 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3317⟩,⟨⟨Z671,(R (R Z5587 u32 32) u96 96),Z671,Z671⟩,⟨Z1798,Z6580,Z1798,Z1798⟩,⟨Z2750,(R Z7247 u82 82),Z2750,Z2750⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5918,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u106 Z2116 106),Z6836,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3005 106),(R (R (R Z7614 u40 40) u104 104) u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z261,Z4758,Z261,Z261⟩,⟨(R u26 Z1296 26),(R (R Z6142 u40 40) u104 104),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2364,(R Z6981 u70 70),Z2364,Z2364⟩,⟨Z3201,(R (R Z7780 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z512,Z5171,Z512,Z512⟩,⟨Z1509,Z6420,Z1509,Z1509⟩,⟨(R u49 Z2597 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3378⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z5660 u32 32) u96 96),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z6642 u40 40) u104 104),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2791,(R (R (R Z7275 u40 40) u82 82) u104 104),Z2791,Z2791⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4034,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1082,Z5990,Z1082,Z1082⟩,⟨(R Z2214 u44 44),(R Z6889 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3062 127),Z7649,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4874,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,(R Z6192 u82 82),Z1356,Z1356⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R (R Z7020 u40 40) u70 70) u104 104),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u63 Z3237 63)⟩,⟨⟨Z567,(R (R (R Z5364 u32 32) u86 86) u96 96),Z567,Z567⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6467 u40 40) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,(R Z7182 u82 82),Z2658,Z2658⟩,Z3458⟩,⟨⟨(R u79 Z751 79),(R (R Z5724 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1901,(R Z6720 u70 70),Z1901,Z1901⟩,⟨(R u127 Z2841 127),Z7333,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3719⟩⟩,⟨⟨⟨Z152,(R Z4294 u86 86),Z152,Z152⟩,⟨(R u88 Z1159 88),(R Z6040 u70 70),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2278 108),(R (R Z6914 u70 70) u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3110,Z7687,Z3110,Z3110⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5008 u32 32) u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1394,(R Z6228 u82 82),Z1394,Z1394⟩,⟨(R u113 Z2528 113),(R Z7051 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u108 Z611 108),(R Z5387 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1737 u42 42),Z6528,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u84 Z2692 84),(R Z7225 u82 82),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3506⟩,⟨⟨(R u79 Z789 79),(R (R Z5750 u32 32) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1934,(R Z6749 u82 82),Z1934,Z1934⟩,⟨(R u88 Z2889 88),Z7423,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),Z5857,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2027 u104 104),Z6818,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),Z7575,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4540 u32 32) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1282 u90 90),(R Z6102 u82 82),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2343 u110 110),(R Z6960 u70 70),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3175,Z7740,Z3175,Z3175⟩⟩,⟨⟨Z459,(R (R Z5144 u32 32) u96 96),Z459,Z459⟩,⟨Z1491,Z6316,Z1491,Z1491⟩,⟨(R u49 Z2550 49),Z7117,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3323⟩,⟨⟨Z690,(R (R Z5600 u32 32) u96 96),Z690,Z690⟩,⟨Z1810,Z6600,Z1810,Z1810⟩,⟨Z2768,(R (R Z7253 u82 82) u110 110),Z2768,Z2768⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5958,Z1044,Z1044⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z6849 u40 40) u104 104),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3024 63),(R Z7628 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z266,(R Z4790 u86 86),Z266,Z266⟩,⟨(R u26 Z1300 26),(R Z6154 u110 110),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2373 u42 42),(R (R Z6988 u70 70) u110 110),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3214,(R (R (R Z7799 u40 40) u104 104) u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z531 15),Z5185,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1519 26),(R Z6434 u110 110),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2621 113),(R (R Z7156 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3397⟩,⟨⟨(R u15 Z732 15),(R (R Z5709 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 Z1853 108),(R (R Z6647 u40 40) u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2801 u86 86),(R (R Z7289 u82 82) u110 110),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4126 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1086,Z5998,Z1086,Z1086⟩,⟨(R u108 Z2225 108),(R Z6895 u70 70),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3082,Z7657,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z340 79),Z4920,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R Z6200 u82 82),Z1369,Z1369⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7034 u70 70),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,(R u127 Z3248 127)⟩,⟨⟨Z582,(R (R (R Z5370 u32 32) u86 86) u96 96),Z582,Z582⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6488,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u20 20),(R Z7191 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3464⟩,⟨⟨(R u79 Z755 79),(R (R Z5738 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,(R Z6729 u70 70),Z1912,Z1912⟩,⟨(R u127 Z2850 127),Z7342,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3735⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4328 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1168,(R Z6058 u70 70),Z1168,Z1168⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6919 u70 70),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3116 108),(R Z7693 u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5024,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u26 Z1410 26),Z6244,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2533 113),Z7066,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z622 15),(R Z5411 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1756 106),(R (R Z6543 u40 40) u104 104),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2706 49),(R Z7229 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3524⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5760,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1944,(R Z6754 u82 82),Z1944,Z1944⟩,⟨(R u88 Z2903 88),Z7433,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5867,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2104 u42 42),(R (R Z6822 u40 40) u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u26 Z2969 26),(R (R Z7581 u40 40) u104 104),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4548 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,Z6112,Z1287,Z1287⟩,⟨Z2350,(R Z6971 u70 70),Z2350,Z2350⟩,⟨Z3189,(R (R Z7752 u40 40) u104 104),Z3189,Z3189⟩⟩,⟨⟨Z486,Z5148,Z486,Z486⟩,⟨Z1496,Z6402,Z1496,Z1496⟩,⟨(R u113 Z2570 113),Z7128,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3327⟩,⟨⟨Z695,(R (R Z5607 u32 32) u96 96),Z695,Z695⟩,⟨Z1815,Z6608,Z1815,Z1815⟩,⟨Z2776,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2776,Z2776⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,Z5968,Z1064,Z1064⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z6866 u40 40) u104 104),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3037 63),(R (R Z7636 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z271,(R (R Z4850 u32 32) u96 96),Z271,Z271⟩,⟨(R u26 Z1304 26),(R Z6172 u82 82),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3224 u110 110),(R (R Z7822 u40 40) u104 104),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z545 79),Z5189,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6448,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2632 113),Z7170,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3432⟩,⟨⟨(R u79 Z743 79),(R (R Z5715 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1867 u104 104),(R (R Z6652 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2805 u86 86),Z7295,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4178,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R (R Z6004 u40 40) u104 104),Z1096,Z1096⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6901 u70 70) u82 82),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R Z3096 u44 44),(R (R Z7667 u40 40) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4948 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1381,Z1381⟩,⟨(R u49 Z2515 49),(R Z7038 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u108 Z595 108),(R Z5377 u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6496,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,(R Z7199 u82 82),Z2678,Z2678⟩,Z3489⟩,⟨⟨(R u15 Z760 15),(R (R Z5742 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1922,Z6737,Z1922,Z1922⟩,⟨Z2860,(R (R Z7355 u40 40) u104 104),Z2860,Z2860⟩,Z3756⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4472 u32 32) u96 96),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z6066 u70 70),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 Z2286 108),(R Z6930 u70 70),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3128 63),(R (R Z7698 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5077 u32 32) u86 86) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1443 u90 90) u96 96),Z6264,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z7095,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5432 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1782,Z6564,Z1782,Z1782⟩,⟨(R u113 Z2731 113),(R Z7235 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3538⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5785,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6762 u82 82),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u49 Z2921 49),Z7441,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29715 ok29715)
