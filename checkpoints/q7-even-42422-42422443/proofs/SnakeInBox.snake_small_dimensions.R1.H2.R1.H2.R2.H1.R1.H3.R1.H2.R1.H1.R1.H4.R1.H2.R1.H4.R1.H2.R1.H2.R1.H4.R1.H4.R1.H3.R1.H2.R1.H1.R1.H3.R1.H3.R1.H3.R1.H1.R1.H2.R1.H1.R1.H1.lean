import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s11642 : Store4 := (node (node (node (node (node (lf 90117) (lf 126458200178887) (lf 3326229) (lf 90117)) (node (lf 13892722831) (lf 14363033752) (lf 9298113862040845713436) (lf 13892722831)) (node (lf 14698373275) (lf 131957033582820) (lf 936853736994242598) (lf 14698373275)) (node (lf 3288719377) (lf 16443547861) (lf 1044926384021225508) (lf 3288719377))) (node (node (lf 172037) (lf 114912858300615) (lf 3178821) (lf 172037)) (node (lf 936836693155217544) (lf 8389369885) (lf 138552290541646) (lf 936836693155217544)) (node (lf 8117414157133615939724) (lf 15772246187) (lf 127558315556914) (lf 8117414157133615939724)) (node (lf 12013838485) (lf 16846119099) (lf 936849888703545382) (lf 12013838485))) (node (node (lf 11208417415) (lf 133605092925651) (lf 3514795) (lf 11208417415)) (node (lf 10182981046451145187332) (lf 1892581) (lf 860278797688422412) (lf 10182981046451145187332)) (node (lf 8191210140627507527822) (lf 16040714415) (lf 1004423677276291154) (lf 8191210140627507527822)) (node (lf 101717107859607) (lf 9445872513899808129212) (lf 990906273405468720) (lf 101717107859607))) (node (node (lf 10403029131) (lf 14295916693) (lf 3383707) (lf 10403029131)) (node (lf 10268893321) (lf 15638241445) (lf 1004423673115541524) (lf 10268893321)) (node (lf 2617548809) (lf 7852679219) (lf 127555697967112) (lf 2617548809)) (node (lf 138001260044443) (lf 1958111) (lf 138001260044443) (lf 138001260044443)))) (node (node (node (lf 1106053) (lf 1035945575865442438) (lf 3227941) (lf 1106053)) (node (lf 1187857) (lf 1736856) (lf 116559910174766) (lf 1187857)) (node (lf 51129237020685) (lf 16108036324) (lf 1062954526560845862) (lf 51129237020685)) (node (lf 925745) (lf 974935) (lf 1098968476816900132) (lf 925745))) (node (node (lf 11074084997) (lf 1712209) (lf 3342661) (lf 11074084997)) (node (lf 5570453523) (lf 138553297944732) (lf 1004379691844468744) (lf 5570453523)) (node (lf 1319063) (lf 1639378441399517284) (lf 1004413780866187334) (lf 1319063)) (node (lf 12416491669) (lf 68727329366077) (lf 1044949473899970598) (lf 12416491669))) (node (node (lf 204809) (lf 1744981) (lf 3244397) (lf 204809)) (node (lf 14295474325) (lf 1990887) (lf 122607895674892) (lf 14295474325)) (node (lf 160535408844804) (lf 132507192107217) (lf 1099000919389798492) (lf 160535408844804)) (node (lf 9076653869361651925142) (lf 974959) (lf 127557442355248) (lf 9076653869361651925142))) (node (node (lf 11476885643) (lf 14832803989) (lf 138548129792016) (lf 11476885643)) (node (lf 101715631349897) (lf 6912794663) (lf 1004396186398179364) (lf 101715631349897)) (node (lf 1400875) (lf 16443662547) (lf 1044949471886704648) (lf 1400875)) (node (lf 8389107741) (lf 17249042672) (lf 8389107741) (lf 8389107741)))) (node (node (node (lf 1204359) (lf 180325276237832) (lf 3506473) (lf 1204359)) (node (lf 88520417976457) (lf 9224371956933029675162) (lf 116560447045686) (lf 88520417976457)) (node (lf 103914386186381) (lf 7181262891) (lf 127558315491370) (lf 103914386186381)) (node (lf 12282388627) (lf 16577650871) (lf 1044943976207532068) (lf 12282388627))) (node (node (lf 1105927) (lf 132505178595473) (lf 3227987) (lf 1105927)) (node (lf 12013756563) (lf 1827023) (lf 122604673695752) (lf 12013756563)) (node (lf 1269911) (lf 131957302051044) (lf 127558315720774) (lf 1269911)) (node (lf 16443023509) (lf 141304224653533) (lf 7674755355251759988778) (lf 16443023509))) (node (node (lf 83572078723204) (lf 5704933397) (lf 3309941) (lf 83572078723204)) (node (lf 14429659287) (lf 7852630117) (lf 127558315245580) (lf 14429659287)) (node (lf 100617059360903) (lf 141303419314385) (lf 1044912088490803208) (lf 100617059360903)) (node (lf 12416630936) (lf 2105567) (lf 1044943977818144828) (lf 12416630936))) (node (node (lf 1206973497100812292) (lf 1761367) (lf 95667980976156) (lf 1206973497100812292)) (node (lf 10537361555) (lf 15638257831) (lf 1004423674189283364) (lf 10537361555)) (node (lf 128654538793098) (lf 9224480056519836713138) (lf 101164465389580) (lf 128654538793098)) (node (lf 1564859) (lf 3178765) (lf 1564859) (lf 1564859)))) (node (node (node (lf 1409392645) (lf 119860593516682) (lf 3350935) (lf 1409392645)) (node (lf 720655664502898824) (lf 8389369947) (lf 1966192) (lf 720655664502898824)) (node (lf 121508719730829) (lf 15906726091) (lf 122608834625584) (lf 121508719730829)) (node (lf 12416606373) (lf 16980599019) (lf 1062977066414997540) (lf 12416606373))) (node (node (lf 11208302727) (lf 50033618214931) (lf 3359063) (lf 11208302727)) (node (lf 83418980732527781374738436) (lf 876645) (lf 1004423672310235144) (lf 83418980732527781374738436)) (node (lf 1237135) (lf 16175194319) (lf 1062972121162809418) (lf 1237135)) (node (lf 1098981675118133396) (lf 139104127525053) (lf 15570763824) (lf 1098981675118133396))) (node (node (lf 2885787659) (lf 64327672045589) (lf 3449251) (lf 2885787659)) (node (lf 1253401) (lf 7852564517) (lf 1004396185324437524) (lf 1253401)) (node (lf 126455515504774) (lf 1153054011731804368) (lf 1044928581165465608) (lf 126455515504774)) (node (lf 138001394393259) (lf 2056415) (lf 1044956073788407888) (lf 138001394393259))) (node (node (lf 85771370446980) (lf 16577650887) (lf 116558702215196) (lf 85771370446980)) (node (lf 12550627475) (lf 16577781927) (lf 105015709843494) (lf 12550627475)) (node (lf 1071961176664260774) (lf 16443662549) (lf 1098959680723877908) (lf 1071961176664260774)) (node (lf 2621488) (lf 3326221) (lf 2621488) (lf 2621488))))) (node (node (node (node (lf 155653) (lf 117661570228358) (lf 3424537) (lf 155653)) (node (lf 11745222795) (lf 14363033752) (lf 9298140883638609985564) (lf 11745222795)) (node (lf 8043618171440365453450) (lf 131957033582820) (lf 945860936248999974) (lf 8043618171440365453450)) (node (lf 7583703087) (lf 1135041812513980628) (lf 101166076002340) (lf 7583703087))) (node (node (lf 303109) (lf 131405666967751) (lf 3227973) (lf 303109)) (node (lf 1204243) (lf 138553297944788) (lf 119860995244116) (lf 1204243)) (node (lf 8117414155484147122316) (lf 1941613) (lf 122608835559494) (lf 8117414155484147122316)) (node (lf 16443138197) (lf 9298289549712696230074) (lf 127555698212902) (lf 16443138197))) (node (node (lf 13355901063) (lf 1089990970954121427) (lf 3162467) (lf 13355901063)) (node (lf 10537345173) (lf 1925349) (lf 1004393985764278284) (lf 10537345173)) (node (lf 10805813401) (lf 8855513644349823500462) (lf 127558315819090) (lf 10805813401)) (node (lf 135802102669479) (lf 9335178535360133824700) (lf 127557308121136) (lf 135802102669479))) (node (node (lf 11476770955) (lf 134705007206611) (lf 85771570872336) (lf 11476770955)) (node (lf 88520954912905) (lf 16443613413) (lf 127558315311124) (lf 88520954912905)) (node (lf 3288653833) (lf 7718199347) (lf 1044938476770263048) (lf 3288653833)) (node (lf 9224227824150620029082) (lf 1958079) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 1138821) (lf 663623) (lf 3260709) (lf 1138821)) (node (lf 79724190736521) (lf 51133398278219) (lf 131953073193006) (lf 79724190736521)) (node (lf 51131384569877) (lf 1925227) (lf 1062972118746890278) (lf 51131384569877)) (node (lf 1378164161762451474) (lf 974903) (lf 936849888569327652) (lf 1378164161762451474))) (node (node (lf 10000375941) (lf 663631) (lf 3424585) (lf 10000375941)) (node (lf 10134659219) (lf 138553297895580) (lf 1004384089891045384) (lf 10134659219)) (node (lf 1319055) (lf 1639378441600868452) (lf 1004418178912763974) (lf 1319055)) (node (lf 16443187365) (lf 68726792364093) (lf 8707800042780114944038) (lf 16443187365))) (node (node (lf 84122371432583) (lf 6241820755) (lf 3342701) (lf 84122371432583)) (node (lf 3691192343) (lf 1990891) (lf 1004411577950584844) (lf 3691192343)) (node (lf 15302172804) (lf 132507192074449) (lf 129757943160940) (lf 15302172804)) (node (lf 9076653869361651826838) (lf 2105595) (lf 1098993765584617520) (lf 9076653869361651826838))) (node (node (lf 13624500363) (lf 16443416725) (lf 8855391997673941401616) (lf 13624500363)) (node (lf 10805780617) (lf 16040927463) (lf 105015709827108) (lf 10805780617)) (node (lf 1342130966160039946) (lf 16577880243) (lf 1044956068956569608) (lf 1342130966160039946)) (node (lf 16980091067) (lf 3162371) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 1204363) (lf 1663051) (lf 3162411) (lf 1204363)) (node (lf 114908697043081) (lf 9224371956382669815962) (lf 1687630) (lf 114908697043081)) (node (lf 121506572230797) (lf 109412288176133265261412394) (lf 1062972119015325738) (lf 121506572230797)) (node (lf 133603213631667) (lf 3080310) (lf 8117504231320823922724) (lf 133603213631667))) (node (node (lf 4765048839) (lf 16107839694) (lf 3277139) (lf 4765048839)) (node (lf 14161436819) (lf 2883676) (lf 105015709597704) (lf 14161436819)) (node (lf 1269903) (lf 138554371817700) (lf 1062972120894373958) (lf 1269903)) (node (lf 846777896962130068) (lf 139104664527069) (lf 8117504234619358806058) (lf 846777896962130068))) (node (node (lf 83572548509830) (lf 64327135158293) (lf 3252619) (lf 83572548509830)) (node (lf 12282159251) (lf 893029) (lf 1062972117002059788) (lf 12282159251)) (node (lf 127005875364007) (lf 1153054011731837160) (lf 1044916486537379848) (lf 127005875364007)) (node (lf 33539064487979) (lf 2105535) (lf 1044949476047454278) (lf 33539064487979))) (node (node (lf 1206980094170578948) (lf 1540295949585793046) (lf 1277980) (lf 1206980094170578948)) (node (lf 10537361547) (lf 16040911047) (lf 127558315442212) (lf 10537361547)) (node (lf 128655344099466) (lf 8389566549) (lf 1044943974596919308) (lf 128655344099466)) (node (lf 1564855) (lf 3244301) (lf 1564855) (lf 1564855)))) (node (node (node (lf 2483134469) (lf 128656686538890) (lf 3408193) (lf 2483134469)) (node (lf 936828446616682632) (lf 6241869853) (lf 2064508) (lf 936828446616682632)) (node (lf 6936696433977169445004) (lf 15906726059) (lf 15571083312) (lf 6936696433977169445004)) (node (lf 12416606357) (lf 16980598971) (lf 101166210220070) (lf 12416606357))) (node (node (lf 13355786375) (lf 12470512451469814947858) (lf 3318163) (lf 13355786375)) (node (lf 10182981046451145187346) (lf 942181) (lf 127556167729160) (lf 10182981046451145187346)) (node (lf 1826967) (lf 16175194287) (lf 1099000918181838922) (lf 1826967)) (node (lf 1098981675520786580) (lf 9445872513900345131228) (lf 129754720993328) (lf 1098981675520786580))) (node (node (lf 5033271307) (lf 7852433429) (lf 3506553) (lf 5033271307)) (node (lf 153933305790472) (lf 827429) (lf 1004411578487455764) (lf 153933305790472)) (node (lf 126456052375686) (lf 1153054011597586640) (lf 891787497708060680) (lf 126456052375686)) (node (lf 138001394393243) (lf 2056383) (lf 1099005867192123484) (lf 138001394393243))) (node (node (lf 9731956875) (lf 9076798001593970114710) (lf 119857237147676) (lf 9731956875)) (node (lf 14698111123) (lf 15503777959) (lf 860290894061338662) (lf 14698111123)) (node (lf 1071961176664260750) (lf 139104664461525) (lf 127555698065428) (lf 1071961176664260750)) (node (lf 178127595274244) (lf 3178773) (lf 178127595274244) (lf 178127595274244))))) (node (node (node (node (lf 155659) (lf 126457663250566) (lf 3490073) (lf 155659)) (node (lf 11745222791) (lf 14363033752) (lf 100067235512366) (lf 11745222791)) (node (lf 1286173) (lf 15638249700) (lf 990896932522786854) (lf 1286173)) (node (lf 62125695688721) (lf 974963) (lf 936838887815643172) (lf 62125695688721))) (node (node (lf 9463472261) (lf 8781650092566125297806) (lf 3260741) (lf 9463472261)) (node (lf 3422724115) (lf 121510666338460) (lf 138552693194836) (lf 3422724115)) (node (lf 8117414157133615890572) (lf 1639371844329750628) (lf 1004418178241675324) (lf 8117414157133615890572)) (node (lf 12685090981) (lf 2072701) (lf 7674692302657953431590) (lf 12685090981))) (node (node (lf 13356032135) (lf 981902380739747986) (lf 3309923) (lf 13356032135)) (node (lf 117108525703317) (lf 1990885) (lf 1004396184787566604) (lf 117108525703317)) (node (lf 10805813393) (lf 1974385) (lf 1062972121699680338) (lf 10805813393)) (node (lf 100617327796375) (lf 9445872510601273245884) (lf 1062963868517138480) (lf 100617327796375))) (node (node (lf 13624254603) (lf 121510330785941) (lf 95667175669776) (lf 13624254603)) (node (lf 10268876937) (lf 15906676901) (lf 1062972117538930708) (lf 10268876937)) (node (lf 3288637449) (lf 16577896691) (lf 1044943974328483848) (lf 3288637449)) (node (lf 1548349) (lf 9445859000902036996286) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1204357) (lf 581641) (lf 3309861) (lf 1204357)) (node (lf 114908697059469) (lf 138003542139035) (lf 138550143057966) (lf 114908697059469)) (node (lf 51131384569869) (lf 7315742795) (lf 1098983323579875366) (lf 51131384569869)) (node (lf 1378164162030886930) (lf 16577880247) (lf 127555698196516) (lf 1378164162030886930))) (node (node (lf 11074117765) (lf 925777) (lf 3162443) (lf 11074117765)) (node (lf 10403094675) (lf 1827035) (lf 1004392885984198664) (lf 10403094675)) (node (lf 1564833) (lf 139104396091627) (lf 1004423676470984774) (lf 1564833)) (node (lf 16443187349) (lf 139105067245805) (lf 101166478655530) (lf 16443187349))) (node (node (lf 84122371432581) (lf 64327672045651) (lf 3285391) (lf 84122371432581)) (node (lf 5838675991) (lf 133056612319460) (lf 1004413776973873164) (lf 5838675991)) (node (lf 1368103) (lf 132507057856721) (lf 134155989672052) (lf 1368103)) (node (lf 9076653868811560468630) (lf 2105591) (lf 134155988795440) (lf 9076653868811560468630))) (node (node (lf 1155085) (lf 134705007206549) (lf 95667712540696) (lf 1155085)) (node (lf 12416393353) (lf 16577798375) (lf 1004411579561197604) (lf 12416393353)) (node (lf 129205167055019) (lf 16846315699) (lf 1062977064535949320) (lf 129205167055019)) (node (lf 16980091037) (lf 3285391) (lf 16980091037) (lf 16980091037)))) (node (node (node (lf 80273610948740) (lf 1486246157188947978) (lf 3162419) (lf 80273610948740)) (node (lf 114909770817677) (lf 1810525) (lf 1736788) (lf 114909770817677)) (node (lf 121506572181645) (lf 16040960235) (lf 1099000916034355242) (lf 121506572181645)) (node (lf 1089973376620322962) (lf 3080308) (lf 1044949473765752868) (lf 1089973376620322962))) (node (node (lf 9597689991) (lf 14027440272) (lf 3293523) (lf 9597689991)) (node (lf 1220629) (lf 23623073872) (lf 122607895642120) (lf 1220629)) (node (lf 1564827) (lf 16175194347) (lf 1099000917913403462) (lf 1564827)) (node (lf 1098981675520901268) (lf 139104664527037) (lf 127555294609456) (lf 1098981675520901268))) (node (node (lf 83572548509828) (lf 7852499029) (lf 3375481) (lf 83572548509828)) (node (lf 12282159239) (lf 7315693605) (lf 1099000914021089292) (lf 12282159239)) (node (lf 100067236438150) (lf 1085498367919587536) (lf 1044925282630533128) (lf 100067236438150)) (node (lf 103916399648939) (lf 2056439) (lf 1062977068696698950) (lf 103916399648939))) (node (node (lf 86321394720907) (lf 14430134471) (lf 138548935098396) (lf 86321394720907)) (node (lf 12550643867) (lf 16040911015) (lf 860280998456541222) (lf 12550643867)) (node (lf 1053944579064422538) (lf 13724936101522781798484) (lf 936830091722620948) (lf 1053944579064422538)) (node (lf 1564847) (lf 3260685) (lf 1564847) (lf 1564847)))) (node (node (node (lf 106501) (lf 128657491845258) (lf 3440961) (lf 106501)) (node (lf 936836693155233932) (lf 8389369941) (lf 116562057658446) (lf 936836693155233932)) (node (lf 8117288054694580748428) (lf 16040943787) (lf 134155384815664) (lf 8117288054694580748428)) (node (lf 16443187379) (lf 16846315707) (lf 936839987327270950) (lf 16443187379))) (node (node (lf 11208351879) (lf 12470512453668838203410) (lf 3440993) (lf 11208351879)) (node (lf 10182981044251920580612) (lf 942187) (lf 1099000913752653832) (lf 10182981044251920580612)) (node (lf 1564815) (lf 16040943791) (lf 1004418179583852624) (lf 1564815)) (node (lf 1499191) (lf 9445872513900345131196) (lf 936857579513495600) (lf 1499191))) (node (node (lf 5033517067) (lf 14832804051) (lf 3187075) (lf 5033517067)) (node (lf 84122774184073) (lf 15906709733) (lf 1004413777510744084) (lf 84122774184073)) (node (lf 1035927981531652230) (lf 1990771) (lf 936823494652854280) (lf 1035927981531652230)) (node (lf 102816351084699) (lf 2023663) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 9731956871) (lf 14430150809) (lf 138548935098396) (lf 9731956871)) (node (lf 12550627467) (lf 9076870068535266164902) (lf 891817740720455718) (lf 12550627467)) (node (lf 1071961176664227982) (lf 16980549861) (lf 1044943975133790228) (lf 1071961176664227982)) (node (lf 1630279) (lf 3277077) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 1161938600137375748) (lf 126458200121478) (lf 3178789) (lf 1161938600137375748)) (node (lf 13892968591) (lf 1753240) (lf 1425454) (lf 13892968591)) (node (lf 33537050976269) (lf 16108036326) (lf 127556167974950) (lf 33537050976269)) (node (lf 401425) (lf 974951) (lf 127554355068964) (lf 401425))) (node (node (lf 10000343173) (lf 8781650092566125265038) (lf 3293509) (lf 10000343173)) (node (lf 5570207763) (lf 1135028616763703452) (lf 138553095848026) (lf 5570207763)) (node (lf 1319067) (lf 1639378441600868458) (lf 127558315638844) (lf 1319067)) (node (lf 16443220153) (lf 68727329366109) (lf 8117504232420335550502) (lf 16443220153))) (node (node (lf 1122313) (lf 1089990970954113170) (lf 3391851) (lf 1122313)) (node (lf 14295441557) (lf 1925351) (lf 1004400582834143244) (lf 14295441557)) (node (lf 10805780625) (lf 132507192107241) (lf 127558315901020) (lf 10805780625)) (node (lf 135801968320663) (lf 1007735) (lf 1098992666072973360) (lf 135801968320663))) (node (node (lf 11476787339) (lf 16443482325) (lf 1179664) (lf 11476787339)) (node (lf 12416393365) (lf 1099008067021611172) (lf 860278799299035172) (lf 12416393365)) (node (lf 162730271342600) (lf 16846332147) (lf 1044946173351772168) (lf 162730271342600)) (node (lf 4094124061) (lf 17249050865) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 1138823) (lf 663561) (lf 3326245) (lf 1138823)) (node (lf 114908697059465) (lf 138003407855771) (lf 1490998) (lf 114908697059465)) (node (lf 86322065875085) (lf 7315742763) (lf 1004411579963850794) (lf 86322065875085)) (node (lf 12550856883) (lf 16577781943) (lf 7674692301558441803812) (lf 12550856883))) (node (node (lf 11074183301) (lf 663569) (lf 3244363) (lf 11074183301)) (node (lf 14161191059) (lf 1827031) (lf 860278797419986952) (lf 14161191059)) (node (lf 1826977) (lf 139104396091621) (lf 127556637941830) (lf 1826977)) (node (lf 12684927125) (lf 139105067180221) (lf 1044943976610185258) (lf 12684927125))) (node (node (lf 79174032212100) (lf 7852433491) (lf 3277173) (lf 79174032212100)) (node (lf 12282175639) (lf 1876069) (lf 1004418175020449804) (lf 12282175639)) (node (lf 3691372583) (lf 141303419347153) (lf 1099008066416705644) (lf 3691372583)) (node (lf 12416639129) (lf 2105583) (lf 127557443190866) (lf 12416639129))) (node (node (lf 9887580933094851559428) (lf 1098999269653364884) (lf 1245208) (lf 9887580933094851559428)) (node (lf 6789122479188201341064) (lf 15638257863) (lf 1004413778584485924) (lf 6789122479188201341064)) (node (lf 128655344124075) (lf 16309182643) (lf 1099005861554978824) (lf 128655344124075)) (node (lf 138551150198940) (lf 3293443) (lf 138551150198940) (lf 138551150198940)))) (node (node (node (lf 1089541) (lf 128657491869899) (lf 3309875) (lf 1089541)) (node (lf 114909770817673) (lf 6241869909) (lf 1753174) (lf 114909770817673)) (node (lf 121508719730837) (lf 16846266603) (lf 12819300400) (lf 121508719730837)) (node (lf 12685090995) (lf 16980599027) (lf 8707800041680603316260) (lf 12685090995))) (node (node (lf 10134560903) (lf 50033618231379) (lf 3342675) (lf 10134560903)) (node (lf 10182728842672787832836) (lf 2883664) (lf 1004418174752014344) (lf 10182728842672787832836)) (node (lf 1826971) (lf 16175194343) (lf 127558315753546) (lf 1826971)) (node (lf 1098979476094877844) (lf 139104664395965) (lf 114361557975088) (lf 1098979476094877844))) (node (node (lf 1138699) (lf 6241820693) (lf 3424633) (lf 1138699)) (node (lf 14429905047) (lf 958565) (lf 860278798225293332) (lf 14429905047)) (node (lf 126456052433063) (lf 1153054011731837136) (lf 1044926382142177288) (lf 126456052433063)) (node (lf 103916399583387) (lf 2056431) (lf 8117504252211544850506) (lf 103916399583387))) (node (node (lf 86321394720901) (lf 16577650899) (lf 113260167282716) (lf 86321394720901)) (node (lf 14698127515) (lf 16577781959) (lf 860285396503117862) (lf 14698127515)) (node (lf 26941189349415) (lf 16980549875) (lf 945837291111579668) (lf 26941189349415)) (node (lf 2621500) (lf 3293453) (lf 2621500) (lf 2621500)))) (node (node (node (lf 2483200005) (lf 1053962173398212746) (lf 3506497) (lf 2483200005)) (node (lf 936836693155233928) (lf 6241820701) (lf 119860592590926) (lf 936836693155233928)) (node (lf 8117414157133615939732) (lf 16846250155) (lf 1004418177570586674) (lf 8117414157133615939732)) (node (lf 12685041829) (lf 16846250171) (lf 127554489286694) (lf 12685041829))) (node (node (lf 13355835527) (lf 120410953392339) (lf 3490145) (lf 13355835527)) (node (lf 10182981046450943836164) (lf 1594336947366314084) (lf 1004384090159480844) (lf 10182981046450943836164)) (node (lf 1826959) (lf 16040911023) (lf 1099000918584492112) (lf 1826959)) (node (lf 101717107957927) (lf 9445872513900345000124) (lf 127556636950576) (lf 101717107957927))) (node (node (lf 9597722763) (lf 16443416787) (lf 3416479) (lf 9597722763)) (node (lf 101715094462601) (lf 16443580645) (lf 1004417076045676564) (lf 101715094462601)) (node (lf 3288653861) (lf 7852679251) (lf 127552476020744) (lf 3288653861)) (node (lf 138001260109995) (lf 2023647) (lf 138001260109995) (lf 138001260109995))) (node (node (lf 11745239183) (lf 1753300) (lf 8043708243428550230044) (lf 11745239183)) (node (lf 14698111115) (lf 131957033582820) (lf 909832139229970470) (lf 14698111115)) (node (lf 401455) (lf 16980549845) (lf 1044949472692011028) (lf 401455)) (node (lf 5839118407) (lf 3293461) (lf 5839118407) (lf 5839118407))))))
set_option maxRecDepth 524288 in
private def p11642 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf1621b83b5880202f21c1c37d07790d8e1c88646865311541c9412d804604b2149c14f09110996054826483a70b6c0e9426586c608f2110c30f0651079e0fd85e7064906b616282c906090636006801100a1042e05380bc816f0e9c05b40a1814207cc0fa860b021505d6004814a8217042c050416f858e0cca085c4450976042c106852e827b0164038410b83e607d417d804502b902de16a81490be20f12050c0b70a0a028426b813d04aa042a09ec16f09ce04d601182db025b07ec214840f029102de05084d7016e1404105820f09fa02d425740b78142135c05b826909fa083425780e5051102de05084d7016e099413a827e821714340d684f8816f141c1ed81350216183411084ff052602da085c0a109ae0f6c09e812d026a0024007803b02160a4c11082350132045403c410b816e13fc1108218816f028426b816f09ce09a41528105022a0b6c01184c10292016c20683f700e502d601d860e814305d4050825b0a1902860ba80a104ae1412050c65302ea0924327816f09ce007c1da8407081a02841ff80b709ea02d40d3819d09f613dc0f381e9031a0aec1ae810b070513d616f8506840f09d40d9c03b040d02d60ba80b502de094428184f503660edc32885068ca703640ba850984920a221dac16f09ce007c16d814882eb05bc273801f05b605d4206814882eb05bc27382db003e109c0fd410b82de139c00f8149081211241da84fb021614141d98174876b0ed40bac50902ea0ca2328c24905be0e0c1b482510a05193e05380a50a0613dc27ac1f103e602cc1b7819483a7008c0a44175861e05d427a41a98462027a0b7c4f9034a06ac0cc81a909f6143427b84d70c9e13040838361014a096c20c83fb07fa0284212818d0c0e074c28484f503e207d40b7464f805a17f4283417583e207d4185830d02ea01ac27f43f387e61022222c1f303ea00e40aa436d846211121b5c36d06d50e861e683dd06a503ce08083a1052103c607980f10c9b013402580148c9708342df45618ac216340b285b88c93034c00a8191039102ae03180aa8c8f035c13d46458192046a321c00b001e01421cfc009001e01e207ac1f101ea0502184c3cb073a0e7c2f082cc860f0c1c16083088c7f0d0431f4641863e05ca31fc08702f918261128609089d03ee07d8140889f021c227463d87f210a231dc133013d18e607880f3002918de039863586520fe4225436b86d60f920b7c31b02dd10ce15784328c530adc31480da8c67034c0e5463187420a4a317c147013117d606781c88bdf033c0e5458980720562230c2f102b1111e0768052844f0ce404083590bc2111c113445f85f6081a20fc5ef0be20ca208ec143018a0472092c41f024a0ada22ec07f02f5114e03f845288b30b7c1824453867605ea227c34102f511361788614888f0bbc18243ef883e04941594035806a00dc0a04007800e0fba180c2dd0601111619c822688770b5c2c44411867605e2188c125082103560f980d481ff0ab407f405d8622017216cc01f05b1106601085f4881f106420743f988320fe2003c43b000d0fde21d83f6886b10ec21a442b88b210aa189c45f062510e6230843888871134227442f88a610ba1f9c45307e50afe22e82be87d711741f54313888e0c4a15fc443057d0fbe22282be800f0fbc00343eb87d6001a308c1f10c2117ee17d85fa8bff0dbc2ff45ef85aa17ba02ac1f500a905e60fa8178844f0ac411341cb83e6072a0e6c1f3039909ee157827a839307cc0e44293855a0a4a148c2ad052118b617285f6885b07cc216462b813e00f40ac4629887a100e22c84028c4f051c04f445187fe1142042c08501060052312c1f500fe0152311c2f10bfa00240ad40ff81fe01ec0a0462185ba0c1230fc14701dd1876157827e8c370bc418245cb866e0cd4166445788b2115a2bcc57904a2172a0f1c1f103c51866097813b01dd185e309861485070abc14146158072056a121c2ad055e090a309c2f905ea0f92308c39b03c5183e01380e500a103560e580cf01aa0142306c2ef0409182e17881568c130c84035817282fb07d40be433d867e0cf41664607803a181616981fa884f10ec213445b814e007c12982d908b602f21ffc43b07fd180e214840188321002300c2c3058a0e8a2efc2fb0bbd0b4616883a906511056209840682570ac4157820880bb01740b540a188ba105204dc0a10256026a2ffc0b3048d17f6170814a8bf706fc2ef45f985c217de016814a8733019410c439787320e5c166459d8b0a16740b0855c8883019410d42258562021c11242b583f20ad421fc41f024b110421f40ab805602ac00a41238246049c09245f584b6029405f45f387360f922f8c449081117be00d81488bdb0c3419245eb861e0c922f4c3290bcf108c224c453089110b61c880d70391038e216845d0841037607180dd0281179616b802104b607ea16cc2d90291116e20583fd889a0ff2202c0db07261014220845a80ab0cec0be405380aa0024029435b85e20cae0e083278082056a15cc32b05720c9a1aac355079e0d6a1e2c30d065102b6190806b043502ae05680ab028108961a0822482f707d40bd43c387860f2c1e245e385620892209c45d082510ce068814087db0fb421940d381aa034c00a45e186ae0b741ac45df808a056a1e9c3d307a2177601e80410281) (ReplayFast.packedGroup 6 0x122a1dbc1dd02810e2e1c580cb08090e5606b81ca86e70dcc1ca43b58ada08342ea438387ae0f3c1c143b386ba01141ccc341035d0e4e144828704ba09ea1b7c28903020a1a1b6c2cb00690d76022815886470d6c0a04321845609b201bc039006e0732184c0cb0c510b6631e860685a3088c02282048597018408880788593035c14342bb83ae05ca153c1f709fa1072151c13901310a2e159843f03ed09b609281f684d703940dd426587160e4a131c03b0c19097e1a0823284b3062424c4257844608ca12ac07f028a027a099c12702660262129c1450235093601d82048497051404c424787ae0c22122c4450c2d090e0f88434847b00740fd41818722060211cc0290bf908de040836c842b049c099809c825b0b6c12b812c8363018c02f817a81b7012406d41af85e608120d1c14500fa05020c5c18b041e08342e9418b8ad2082c2b24183856202040a0418184be191a07fc06302e503ee0a380ff0c9a0ab407d416f8a76087c28a412b86c2062a052c0a7014a147a036c2b100d9017616c841500b9047609e850e82330c2c0b9411780c605c208ac4dd043e1362086c115055a09a4152410b84c60da2083c31b02e5039e124861c81c70fbc0fc400581ce0012063c0e509f502e601c8050815f02bc2a0406d812608d200cc1050a01001613482828003000406c84fa8003045c29b8019061a01b42a380c70a860a2c1258001017215341af823d000a000c10a80e30c0902e6063854300da151c08b85370516092c00c800104ca148405c81a309c50006186843107da10bc21282150002181205cc06d0a8e031c2a1824b0032008405380b8818f01b42a38019055e0ab42ff8521015e138c0108257014a02e60908604815f0984057406d817210a420080c709c600840368249020d031e134806c817301b412480190c0a008413484e280db006419184c707b20f4415682a3054a041403684d1022a046427183bd00420dbc1b486050946150c2148239080202e2036c2ad054a0a8c00c82d3022e14dc186832300b600741db4031855e0ac425d40198062006412481170a6e097c13582670a86138c2a380a700420a2c03681fb05760f1411e406d803200c412f854304d6138c01080a704920482018c0190062151c13480310a8e006412e84e30a86029c0364073858205ba036c0210a9a006412481210bc900c614a801909f6031c2a68249055e0ab4271826f004217942ff84290a42100405280bc80330abc15680190a8617fc057824504860da429084e300220b241ae854d025614c4018854704b2131c15881ff093900c6156825b05460a941d2810505ae0dd422884188033006426882ad00da15341af80310a8e0a8c15283a5020a045416b824f09c6008427c80c0806301b42a681170a6e0a2c126803080db152c039806d0a8d01ce15684e680db045c29b828b049600c615684a28033152c08b8537055a0064039854700620da42a1828b0496128a018c03104be150a018c07304d6151c08b8537051613ec0368137023a092400e805b098e0abc15682b109c60424053847f01720fec0ff83eb0a6200c410140738766099c0c140198a96153400c854700e6042c057854306be13ec156801d05ae093c0fd842508860dd41d280c3054d042e13480738216138c03984fe821701b40978137055a0a94260811a820f0974085854280e70ab4082810705520ee429340198a9a045c29b805b003a0434271810900e60fd41fe8018821b007408b85370a9a016c16b825503f610a41fc840f00e6043429381af029213ca00cc019021209640604117822e150c009c2af055a0ac410c821700260b2c1234121876a10a208bc2ad0562045c1cc84d0822f13ec12984e3018613ec12984e309ae152c09081170a8e060406384c7055a06c40d7852683630eac0868481046e120a0c0c25309c6135c08b812107b20f440d783c0822f094c27184d702420ab40c0811703620a941d2824909ed06c615682a88303152c10f8511061e149c0c08183049209b42a686070bce0b420c0c3d907a206c41de4121843e144402c84fb04a6138c26b854b061e0ab427982d500360604063812106420a941dbc3a50a96041431b43218242031c0c1c2ad05450486293854b00da0f641e8812f026e151c1e081210756043423a418189f6094c27180c309ae152c16a821f0a220164187818107e20fe4209844b02d60c940c1851a843f0ab4158806b0642087a0c0c01b09ae152c09e82ad03020924125824f0a8e15341db82a68303016418786070842104c0b581810a35094e12984d70a95094e1298019014e094427a860684a70ab40828109020e151c29382530a9a0edc15442538212151c082825309ee0ab4280c3a5055113fe124826904ba099c27185430a9a00842f280a709e913f622b839289f70abc14344f988a20dd21ddc3c1034e0eea27bc2ad05620e6410b84d709a20c2c2a582d30bd2181a27ac6030171131e157849686df096c128854d06d2150a051c2af055a028c05380a5099e131c1b7824689cf0ecc15140af855e0ab4057436986d2090a057c0af0489135e15682b10632085a260c2ad07720a8a25dc03b0405079e18682d303cd117e022845e895f07ac308443587ce17ca20bc435082d122618d81eb02e51156190821c886f0d1411943f7811208d21edc0d90501)) (q (ReplayFast.packedGroup 6 0x3ac13a827d0bea050405880690c9a08b42bd82510b9d08b611681fe86db0fc401d863f035e05f403f836d00a50dc60c781cc83670bdc1c881b286db03b40c14369845207fa1b3c08104620272198c22b02fe07a4238431786720cc218ac315062e0f921b2c0b100290d0619d8340838b07141db4361862a0c6c22e435d81ee0e8a0c1c1830b190d0e1aa83f506660d061f38358867b061c2334337879a0f741ac432981020ce411885e286470c6c07f4319819e0c9a180c3f506a508461c8821081bb05040e4809701d2014a035c06b089e0862027c039004e162405c804f00fe03720cac36b032908b6117822d08d50ad615a860b06b10bd60398304829f0f7419f81ca81a30c6410e406f82fe034200dc01b02920fcc037411b8c72046a068c14f0b3502be00080af09e208e4068424f855e0ac417a40d1860212e2057c301097204d41ef82b1049202bc2a483690002098c06840af84b6093c05784e086030abc158820d00020bd429642ff807e021c02242f585de0802179c27501e50bae1c082cc83d70bbc0d94101820218c202fc05f00ca178a035c06b08a90156118807f00aa011602281ea858b0fd42f0415d8bba0572102c4050aa907ae17d820482f30cec02a81eb02f10a8e16382c3060908ee19180548107003c041815b00a9086e056823b043509ee0ec86408477020c0bd41eb810605ca0d5c2f102b504ae1b3836507c902a61b080a90256105c11d418988be05f41a082a2810b0054042803902f9060e0af85a28183033c07740bb8076013a001c0c1000602ea08cc2db071102ce1c88394807f0bec1ae403387ae0f3c0c181ab05d604641de81eb0066062401f830706720cec059411986fa0c12059c23907ba0cfc2f7833101ca03840db83d7079e0ef40f282eb07ba0c141628195016609ea01fc089074a06240c18033035608e432183ed07ae0f3c1de81eb007e0fd418085bb0b0615c4011841f0232120a142c2f50765060e0d58347030506ae21d8189831206ac1be848c84bf024c1aa41ab80660f5c1e7825f077a03b40c4833b0355097e0c4834900660d1c19b8339049a0fd42254189806603b41f6832903120f5c1e783bd068206ae019833f07ba097a0c4c03301da0624019837f06520a141bb837d03a2035c19e833f05e506260d5834303120bfc019833106d906ae1eb83cf06520ef40d5830708fe00cc0cb837085270a4c24843bb87d6170a198c03b035d0ca6198837d06510e0e014814a86630cc412c83d7079e0efc071c29501c50cfe01c838286630f7401980ed067e0c5419882c10b12097a1b8c0ed05120a1c1b8833c867f0964019833f068209340c1836d8466112a12fc48b050d088e12f84510af1052e172814a807f00cc04883e307c20094028803507ae0f3c01f842b077d00fe019802500a202441f183e106d900ce019803f04460fec21d403384460cec01981cf056a00fc1dd81ab07f6058a019c03f044600cc1fdc34b01350eee1a4809a8067088c01f8033069204a41dd81ab02c60cdc1ee83b307250bce1eb83cf07ba0bcc0e6819707790c0e0cc81cc85e70fec0e842b585ea055a0b1c16305e5088e15a822305d60b84181422384460ad40d5843b87ea16e215ac2b5060e158215ac03307ea088c1dd8229052a0ad21fdc19d0399019e0a3809900fe019a0d5c3d7079e06940d54033807e026a003c033000d058e0b183fb0aa90e660dd81bf03710e26169859887070bd40ac430185b610ea179c55f0b0e05842cf425f84b615e212bc35f06e900fe1fa803e841f1204107820b0ab500fe12f803f06020d2c12b833907de120213dc27b092e0e24153425f860e00fe1fa8301007e126412bc339070606bc0f6839e807f095c01f825f031100fe12b83e303160bcc01f814507310fb61bf8288873306241cf839884af027c12b849886030f8c111833706720d1c1a4818b007e0fb40d74223830609641118233013d088e0c182590602088c24c430184b2027a0c1c2eb0601027e2e1820f0abd00fe09c8435013e060c01f44998c96157a068c28904fe034413d438387ae0f3c1de8383091b0ddc2e5448b83a2065c10844838b5a15c418780590c6a01c2240c55d041a16f223fc37d05cd11d611684988897112c2e143bb87ae0f3c1dd44658536128a228c24f0aed112e10585be824b04940fc443f841a15ca0bbc0c9024501760bb805c887b0dfc1df42a385e60802094c12905450d0e1608342827304a409c434385860d0a21cc06100be050201fc03f040910660308418863b0c740b8410f821e01e221ac1270c7510b6094842c85a30bcc1684265887a115c132848e886317dc0a58029013510be1f7826c827304e404f442d827202721bcc18f03c50bfe17582fe86530c5419840cd865203320d5c1ab07790dc61eb83dd04820de41b8442b8012003c20cc11300f110560128050880b08342c84329871210e419443fd853a126a115c17f0919036e11584a08197032c06d43ed8012003c0a28078822f0a1c1f6828880cf045c0b8806701310fee0af855687eb096419d83f182fe121a1f7c22b09250fb611f836287d716540af85a8878b1624315416382c605942c043c1846a0d521dcc18702fe1192139c18f0859084606b81cc83ff0adc21e842b042107a615081e90515033606681ff071209ca0c4c18902fe) (ReplayFast.packedGroup 6 0xf40014021812a0082000c001025502660008314810f00040ca4071800208ea036c0010871016e000815c80af00040d140358002090a018c00106d5008e00080f480430004055401d800200d2009c0010c25001e0008244800b00041f24003828200060008003055e0ac410584bb01b6148a000c001055e0a1c002802309be00c4057861d04ba14f4053811f0a7e096c06c80c4800b000c06d82b107c204fc15680050046047c073806d00e2016c003853909a613942a7821f003a0b5c289817b0026085c02c804f0a8a0c2c285835f010d001e00180db0046047c073807100b6001403682d3000e007430384210852108c20983f90892008428e816f061e01640b5813d030a17aa010c0e7000a008c00180db023e0abc036807100b6001c3038425088610a42008135003a0b4c01880af00420af4064830f06ea0ea413f828704ba036408a80bd014a029c04c402181ce0014011800301b6047c158806d00e2016c00386070846112416984370649001e169800307c204fc15682b109aa12fc05184cd0042087c262817b00260864187804f099e015c261835f000d016e00280bf09920b6402d40bf800a134c272854f00b618f42f24071856205a202dc05b003a0ac41fb80708133067c292406d8562000c13180050996007411a823301120d141a685330c0e079c214852907f2087c08e404f80721182011c0c7000500662f885ec800b01b4001c099000612b4000824f0275000e061800301de00c405782af041a09fc143800104ce097406c824f026e14ac22d84da8007001400184a90216013c214840f03a500160618031015e00142554003813200c405782ad025e12b416d8023021a12ac085800304ce097425e84b7014e0414206840b07fe110c00c80be820b04bc04c81d30959000e01880af021a12ac0858099095a0ab41528105000610340e94003855e0ffc1ed8002821700c4057825b04a212f408584b6825f02640978000821b00c408680ae825f093c097813b841a13b2097c24f041a059428c40ef8062001405740198032095a061c4b50002093c1068522813313ec0618099006202bc1348618818700c405782af055a03bc061828081df026409d82af025e03bc14040c381860a9204cc00105c217dc097813f0132093c27d81cf02da05f2052c0a5018905f6258820d0a3105b61f0813f0c4605f41dc4137897a083429a41218012056208fc031015e099c30e40db81da13ea064c30d061e13bc10f84e8818b179401081208063060c0188295025e04dc06281a902d9031614a812f026e0ab415881af0192047c0f280db04d900c614a8137055a060c0c38183052a04bc09b80c5023e00c40f2826d055a0ac406dc0db05320c8424f41878062064a0c1c189030e0a541ec83d10306079421e41838642060a0d7c2ad032506a606482828327064c14e8297094d064e252829909450626156818908fa0a6423d418985360a842534187855a061c14f8464830f11ec14b847883070ab4158849f053611da0b6c1ed023d05a61a6823282cf00fc1128044821f00ac030c061021d053e1eb8358806307b4018414384ea117a040c081035104ae1a4834f025503a619d814e800f0ba400340dd81ae0e441c940bb841a158a043c2e9014e001a029c03306a5013e16d823c808f060c2dc40318286030c08f401787e205b418b81af03ea00c402381fd009e03a402285df036602ec1f281c506a2182413983f1035e013c074816d062e0114043816703ea00c42ef81b301760f940fe8047038a0d4430d82cf05fe035c1f381870c12014c10a803b01ba064c02880170bc6084c0b483450bf6078c0f28149080e10342048427089207dc20e845708360a9c1e383c9070a0e1c15f831305720dcc0fd405380a6062423481e908c506260a180f482cf05b418b80e905fe01140ef83f103ea00c42ef81b301760f941a885e30c120a8c0d780dd031205340238167052a0bcc10e416785660c440b340bb8bbe06cc18b80dd063e02ea0efc16d009e011c0fe81c586d20d52074c04f07e205b431f862504c60f0205dc31701ba06bc0fa80310175037620882ff02f502ee17f82fb0bbe035c0c48173048e077c0f080dc809f0fc40b683170062013c16382f705f605e41218072810f18fc2ef81b3089e021c0d7803b082a009405d404f80620fc4126863f0bbe06cc227831b035e021c0c4817301ae07d40e281e503aa075c0e48141009e03a40d38275051209bc116c295051507161f8824d089e0c6c31f85df036606bc043816d031205cc0e2831b04e605ca0e2c24d0c7e17ec01d80ed088e105402a8215048e078a0d7c45f0c7e12ea0b6c30702d9062601d800b0c8602ee0c980ba82db0fc40c4816c832707d40a3804d086603b403483650be9062601d8029017601fc0c4863f035e05f20c4c1f5007600a402880bb00fe06240a38433008a177c22781b3039e01a4324416d86da117c13a8045045a00ec02880270c86177c0d983f1089e0a1417d82ff03ea00c4144837702da0714093827b0326077c16683e507d20dec13783b105cd09ee0b681f5095e0fa41f2827b073a0bac0dc41c581ae07d40a081c503ae07840dc83e507da0fa21bbc36d008a0fc4304822903ff011c0fe81fe845b0fc41b68045089e117c2ef80d703660bfc0fa80310076011c0fe860f01da))) (q (q (ReplayFast.packedGroup 6 0xd440498643054602e40868173004e001402f81e103b2094a01cc0110036013c03f8039082a02740a2805e8037189400d803584520076243817f0249006e00d80b70c8618940088239001607cc01a80250122105403c816d0076007408983ef0512092401f80bd045500fe09a8584806b006c05b800b085a08540e5802b822207340cd825300bd006e032801180160044020803f0462011400d8353006a025402a836f00b217dc0168499058200ac0ac822b07a6106403083b507560ea42ed405983e615840df81c102f6047a02ac3a1001607cc143828902e2035c0c0811f09320ed4082813d08a608141158165014a0e9c2b54035808a002c094805500b20a1c144836304c200d402fc49b03d211ca02cc3a1027a002a02ac045001615840df8055050e0a241b1818104c206e202ac1e5085d006e01f82310082004400581f301120d3c03980550ac206fc0e18099000a000419981c10036047c07b817a803707cc1a785610386026400081bf008a006c0dc8287051209841b1405581de04840a5401b808a07cc143828902e20e441b18499022a0264002826102160ccc07e81d9059e0b94043820500b2059400d81090ad500fe008818b002200a42b08041001606fc04d8435025e011422f8167007e182402f806b03c6079402a823f045a03ca02ac0af05150106008800b02c605ac143402986aa18b404d4011801600441188041017201140148027085e0794143828903020e62020c0110452002c020838f03fe0bf2020c01100820634321808f0126025c118800b03e609341438289022e05c410880d702ee063c05f40498c8600a4069817501a90106005804107420b24088404180160e0c0238287032e0842008c35500e60d54097800b0c86004401885890172114c1b0802502e608541bc40318c860d541c1812f07760a1c1f78329046e00ec068801704ea049c07182908023002c19b816d004a10b4088858906aa0d84229864302e607540a181a7042a04bc0518027070606f4008823707de086c09b857f020204b42ec4011802e117c28480a8801b0fbc2ce400b80220124114800b069a0a8c092817f0306114c312813b0c360e6c16f814f03ca09b2005c0490452074400883e7024a05fc020818308a6189402a85610296002c244814b001a0cbc31280bb034200c202ac643000e0e6c083404983a200441f3805500de05fc162861b0c4a12142368049071501be00881d107ce16dc11383ee80ab0f9c1a082b500a90046008822904ca0ada008c1d10022020c198862500de06ac226839f013501be312806f06a9020e06581f880df03bc2b080eb0c29016e243806f091d01560c38354802307440b081e5028a016c114812507ea05fc0c1845300fe18940c282890046186c02a807f0742004412585f70ac100460a280930022183c322812302620e4a011c2c10586020c193802302e5016e0a2803b07de04940bf818300fe189412a8185013a016c12f4187808e0b94218418580e605f20c1c48508da0124184417d828a114c03f862501060c9c011810680b7113402d403b86ce08dc01d808082c307dc065c41d080611bc065848e80a307c402840c9814212cc0b084ea815f0ff424a405180a202bc064417b821e06e207bc1db03de03dc300417986760cfa054c2710b9a16d410380a90b9105be026816f0191019616e82f4808702cc0e5863300860194194820882eb0c0c0e8417181ba0a1a0b6c0b902d905be02580f1015e07ba06fc0a70789000e00e800301be10520b6c64301a6044201dc03b082905ae1c880d70396066410841698402080c0aec2c102e904f60cf81a5039103e607c81bb0372077403840f9827a075403881b6810b01a40b9817101f20cec042414f87ce0ef202dc435029a02840a2825500b50476196832f072e04720a1c1c902860f341ee85e0828703d40e4414181ea17d209fc2dd066504f603482ba827705cc0bc82f10105016e178805a826f1654105859080a70f9c029412f8796053a095c03d02a9047e04a808d0005047607a80048023003c0084115887e1542088c1cb032e0732080c1ef05560aa412e8100821b0e4414340a3867607d403f81450c4a000c01e815b01a6071c03b80a30009004600480108217042c11f82410745042e0a1827703160d3c002410583ae04440f740fd8aa608342be40f5871e0e34166402b812a00aa077c2e506c20cca05dc33b0296002c1c1862d05ca0d84199845d0266184408340878b5e08342ac40618176174201ac13304a500c619d814d01420cb41a083e7000206d401882cd05f2054c01a808680830f9c180402b805a01fc0a680a10bee0b0416183f50362117403c817300560104011402b82b618e40698002802300440424013812a00ac0108061007900061718333065e0f9c00083ad002503ae16082c70685039e17c803481b70cac0ac8023073d03660a3809c8193038407580028027004c166406d80da005205bc3cd07ba0d5a02ec01f05aa0524204844900ba16cc05b85b080bb0b5411083a70bae169c02e85c0817f040c00140bd817a057c05f40c78b1616dc0af85a0818b17bc1768304818707840b940bf8b5616941d585a6817b165c2c983ab0b1d02be07e80f90029015e02b839e815707cc0678002814f051c03f8002814b17340b2856e81470d3c216403d8082) (ReplayFast.packedGroup 5 0x5c1d080cf018206840e44013801a000c00981cf002f00040018147002e114c19d807f0c5e17dc0d8802d0039005e0ab815d02a9004e00181cf001a05340508003028e000404083450bbe006c229807f0c5e189c0568013002e006200ec02300f1006608c8205093203f41da8165003e159c00c8148802f0cec229801700e6039c191401b801a05340508003028e00040958035086900360008163001a00a2005c62d0015005e0ad817d073d001e2fc85fd0252001a005c1290296001e017861e8003000c0a3804b009a000401380210066189401083e7000e00d41ab40078002002c00b8239069a006a000c02107ce000c012801d088a05e41ac8353065e0cb4000800b000e00141d7826a800f0f5407a8006804b0e0c029402180060134025814700420094013c04f054606ac229807f010a02aa012c00b00421114001804d00960094067802708a601fc053806901f601440788103020e02c41d081c8804f000c0728147009601340108445004e024c047816f0236017a013c0250042002c2c482c700060b040a080cf028e012c0268445004e02ac06c80b100d9009e2c4838f00f61922012c021000603842228003009a012c0ad8155058e114c04280a68043007411c800b0042028428b815f09d50086312805b00060384072801d047203140e582df05ba02dc047816f0375005e0018625009a051c11b8367002e07ac13c82ef016a09d40218459044609f4149859a803b1894001800b008e0e0c1d085ef00b5006e1f780c6801703b4001c0030066002a00ac009007a106416583c28017006c00a82310006002c00e834d0c360b7c022846f09260334190849703ca03741e1401d802a006c114800307ce002c0f98353023a054c00e401b802a0036114800c802b000c1f3822700660d642f0861b00230fbc006c6250039000e008800d0696000c19c83f5001600541688498802b058c0b5816909310036001801107ea0034142820e801b000c00883f5013e026c2fc83390019000e008833b006a004419d8643063a002c1ee833f00920ce41fa833503e6005401280910116105406a8003006e00c40ce819b068e11041f784190b8a16142ba805d0b8d0056008833b00160f7419f842d042a00ac07440118022005415181ad06a2002c0f9801b011a17e404a80390c360b7c013845302a203fc01080f8807307cc14382890722084405980d7000a0dc40ce819b023e0e8c147828d04dd006e00d802700fe092c02f4027806a005600d801504aa017a00ac011054604fc05b801b013604e400581f3086a015c23081cd0322017c03a80770029006e008800b03e6006c02784530072)) (q (ReplayFast.packedGroup 2 0x186c0d682a30c420b7c007835106960014008845300fe01c40338063018500460a680a105e2051c230807d007a18bc06d839f002a0d72007c14d0142051c21a80de8013002c0008003028e06ac3058009001e01f4229862f00f2008c30d400d8006051c00080810021002e0008003028e003400985610016) (q (ReplayFast.packedGroup 1 0xc0a380010016001400380c9001a0bc400480c1001e043c099400f8632051c01e80a702b1001600580010006051c006814d05e20d6c05080090386) (ReplayFast.packedGroup 0 0xa0494001800108e9001612c80010679000e11784668003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11642 : (runProg 5 (evenMask 217) (s11642,get4 s11642 0) p11642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h38 h84 h86 h88 h90 h96 h98 h100 h102 h108 h112 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4277 u22 22) u38 38) u86 86) u102 102)
  have u81 := (R (R (R (R Z4278 u22 22) u38 38) u86 86) u102 102)
  have u33 := (R (R (R (R Z4279 u22 22) u38 38) u86 86) u102 102)
  have u97 := (R (R (R (R Z4280 u22 22) u38 38) u86 86) u102 102)
  have u20 := (R (R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86) u102 102)
  have u32 := (R (R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96) u102 102)
  have u48 := (R (R (R (R (R Z5386 u22 22) u38 38) u86 86) u102 102) u112 112)
  have u60 := (R (R (R (R (R Z5388 u22 22) u38 38) u86 86) u102 102) u124 124)
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u28 := (R u60 (R u32 (R u20 Z1412 20) 32) 60)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u52 := (R u60 (R u36 (R u20 Z2667 20) 36) 60)
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have good : Claims4 f s11642 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z1812 u97 97) u100 100),Z3420,(R u1 Z4 1)⟩,⟨(R u79 Z335 79),(R (R u108 (R Z2290 u100 100) 108) u112 112),Z5177,(R u79 Z335 79)⟩,⟨(R u79 Z660 79),(R (R Z2695 u84 84) u124 124),Z6266,(R u79 Z660 79)⟩,⟨(R u20 Z1188 20),(R u90 Z3011 90),(R Z7185 u52 52),(R u20 Z1188 20)⟩⟩,⟨⟨(R u34 (R u1 Z44 1) 34),Z2004,Z3632,(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z405 u88 88),(R u48 Z2364 48),(R (R Z5795 u38 38) u102 102),(R Z405 u88 88)⟩,⟨Z721,(R u113 Z2745 113),(R Z6440 u52 52),Z721⟩,⟨(R u90 Z1322 90),(R u127 Z3166 127),(R Z7336 u28 28),(R u90 Z1322 90)⟩⟩,⟨⟨(R u65 Z128 65),Z2112,Z3763,(R u65 Z128 65)⟩,⟨(R Z485 u26 26),(R u113 Z2525 113),Z6038,(R Z485 u26 26)⟩,⟨(R u79 Z757 79),(R u127 Z2852 127),Z6660,(R u79 Z757 79)⟩,⟨Z1375,Z3227,(R Z7548 u88 88),Z1375⟩⟩,⟨⟨(R u65 Z225 65),(R u108 Z2166 108),Z3881,(R u65 Z225 65)⟩,⟨(R u108 Z600 108),(R u113 Z2571 113),Z6156,(R u108 Z600 108)⟩,⟨(R u20 Z973 20),(R u49 Z2921 49),(R (R Z6826 u28 28) u52 52),(R u20 Z973 20)⟩,⟨Z1493,(R u127 Z3260 127),Z1493,Z1493⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1817 u97 97),Z3491,(R u65 Z19 65)⟩,⟨Z353,(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),(R (R Z5320 u22 22) u86 86),Z353⟩,⟨Z689,(R (R (R Z2699 u84 84) u100 100) u124 124),Z6286,Z689⟩,⟨(R u32 (R u20 Z1200 20) 32),(R u63 (R u60 Z3024 60) 63),(R Z7214 u88 88),(R u32 (R u20 Z1200 20) 32)⟩⟩,⟨⟨(R u65 Z64 65),Z2030,Z3641,(R u65 Z64 65)⟩,⟨(R u1 Z426 1),(R (R Z2398 u102 102) u112 112),Z5956,(R u1 Z426 1)⟩,⟨(R u79 Z743 79),(R (R Z2778 u22 22) u38 38),Z6572,(R u79 Z743 79)⟩,⟨(R u90 Z1328 90),Z3195,(R Z7380 u52 52),(R u90 Z1328 90)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z2136,Z3813,(R u36 (R u20 Z161 20) 36)⟩,⟨(R u90 Z504 90),(R u113 Z2531 113),(R Z6056 u28 28),(R u90 Z504 90)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z2888,Z6700,(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨Z1390,(R u63 Z3241 63),(R (R Z7554 u52 52) u88 88),Z1390⟩⟩,⟨⟨(R u65 Z237 65),(R u108 Z2175 108),(R (R Z4798 u22 22) u86 86),(R u65 Z237 65)⟩,⟨Z608,(R u49 Z2610 49),Z6176,Z608⟩,⟨Z1023,(R u113 Z2946 113),(R Z6866 u52 52),Z1023⟩,⟨(R u32 Z1516 32),(R (R (R Z3316 u96 96) u112 112) u124 124),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3514,(R u65 Z25 65)⟩,⟨Z390,Z2344,(R (R Z5345 u22 22) u86 86),Z390⟩,⟨Z705,(R u49 Z2719 49),(R Z6340 u52 52),Z705⟩,⟨(R u90 Z1264 90),(R u127 Z3063 127),(R Z7262 u52 52),(R u90 Z1264 90)⟩⟩,⟨⟨Z88,Z2066,Z3701,Z88⟩,⟨(R u65 Z449 65),(R u127 (R u79 Z2447 79) 127),(R Z5976 u88 88),(R u65 Z449 65)⟩,⟨(R u79 Z747 79),(R (R Z2802 u86 86) u102 102),(R Z6592 u52 52),(R u79 Z747 79)⟩,⟨(R u90 Z1334 90),Z3217,Z7461,(R u90 Z1334 90)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u34 Z2145 34),Z3848,(R (R Z191 u84 84) u100 100)⟩,⟨(R u79 Z545 79),(R u49 Z2546 49),(R Z6092 u52 52),(R u79 Z545 79)⟩,⟨Z960,Z2902,(R Z6728 u52 52),Z960⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R u127 Z3251 127),(R Z7702 u52 52),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z2189,(R (R Z5073 u22 22) u86 86),(R (R Z270 u22 22) u38 38)⟩,⟨(R u79 Z645 79),(R u113 Z2624 113),Z6220,(R u79 Z645 79)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2961,(R (R Z6947 u28 28) u88 88),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3372,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1919 u97 97) u102 102),Z3613,(R u1 Z40 1)⟩,⟨(R Z400 u88 88),(R u48 Z2351 48),(R (R (R (R Z5387 u22 22) u38 38) u86 86) u102 102),(R Z400 u88 88)⟩,⟨Z717,(R u113 Z2732 113),(R Z6368 u88 88),Z717⟩,⟨(R u90 Z1316 90),(R u127 Z3152 127),(R Z7290 u52 52),(R u90 Z1316 90)⟩⟩,⟨⟨(R u65 Z117 65),Z2096,Z3716,(R u65 Z117 65)⟩,⟨Z481,(R u49 Z2510 49),Z6016,Z481⟩,⟨(R u79 Z751 79),(R u127 Z2840 127),Z6624,(R u79 Z751 79)⟩,⟨(R u90 Z1339 90),Z3223,(R (R (R Z7509 u28 28) u52 52) u88 88),(R u90 Z1339 90)⟩⟩,⟨⟨(R u1 Z200 1),Z2155,Z3861,(R u1 Z200 1)⟩,⟨Z565,(R u49 Z2550 49),Z6112,Z565⟩,⟨(R (R Z966 u81 81) u84 84),(R Z2910 u88 88),(R Z6790 u52 52),(R (R Z966 u81 81) u84 84)⟩,⟨Z1482,(R u127 Z3255 127),(R Z7827 u52 52),Z1482⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R u108 Z2223 108),(R (R Z5158 u38 38) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u79 Z656 79),(R u113 Z2635 113),(R Z6246 u28 28),(R u79 Z656 79)⟩,⟨(R Z1177 u88 88),(R u90 Z3001 90),(R Z7094 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z3380,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1813 u97 97) u100 100),Z3434,(R u1 Z5 1)⟩,⟨(R u79 Z340 79),(R (R (R u108 Z2291 108) u112 112) u124 124),Z5186,(R u79 Z340 79)⟩,⟨Z669,(R (R Z2696 u84 84) u100 100),Z6270,Z669⟩,⟨(R u20 Z1189 20),(R Z3012 u124 124),(R (R Z7203 u28 28) u88 88),(R u20 Z1189 20)⟩⟩,⟨⟨(R u34 (R u1 Z45 1) 34),Z2009,Z3635,(R u34 (R u1 Z45 1) 34)⟩,⟨Z406,(R (R Z2395 u102 102) u112 112),(R (R Z5797 u38 38) u102 102),Z406⟩,⟨Z722,Z2753,(R Z6460 u28 28),Z722⟩,⟨(R u90 Z1324 90),Z3175,(R (R Z7340 u28 28) u52 52),(R u90 Z1324 90)⟩⟩,⟨⟨(R u65 Z129 65),(R Z2130 u97 97),Z3765,(R u65 Z129 65)⟩,⟨(R u90 Z497 90),(R u113 Z2526 113),Z6040,(R u90 Z497 90)⟩,⟨(R u79 Z785 79),Z2855,(R Z6664 u52 52),(R u79 Z785 79)⟩,⟨Z1376,Z3228,(R (R Z7549 u52 52) u88 88),Z1376⟩⟩,⟨⟨(R u65 Z226 65),Z2168,(R (R Z4752 u22 22) u86 86),(R u65 Z226 65)⟩,⟨Z602,(R u113 Z2572 113),(R Z6160 u52 52),Z602⟩,⟨(R u20 Z976 20),(R u49 Z2932 49),(R Z6836 u52 52),(R u20 Z976 20)⟩,⟨Z1496,(R u127 Z3261 127),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u36 (R u34 Z1819 34) 36),Z3493,(R u65 Z20 65)⟩,⟨Z380,Z2300,(R (R Z5324 u22 22) u86 86),Z380⟩,⟨Z690,Z2700,Z6288,Z690⟩,⟨(R (R Z1259 u17 17) u26 26),(R u63 (R u60 Z3025 60) 63),(R Z7231 u28 28),(R (R Z1259 u17 17) u26 26)⟩⟩,⟨⟨(R u65 Z66 65),(R u48 (R u36 Z2035 36) 48),Z3654,(R u65 Z66 65)⟩,⟨(R u65 Z434 65),(R (R Z2400 u102 102) u112 112),Z5960,(R u65 Z434 65)⟩,⟨(R u79 Z744 79),(R (R Z2779 u22 22) u38 38),Z6580,(R u79 Z744 79)⟩,⟨(R u90 Z1329 90),Z3197,Z7381,(R u90 Z1329 90)⟩⟩,⟨⟨Z172,(R u34 Z2141 34),Z3817,Z172⟩,⟨(R u15 Z518 15),(R u113 Z2534 113),Z6068,(R u15 Z518 15)⟩,⟨(R (R (R Z913 u81 81) u84 84) u86 86),Z2891,(R Z6704 u52 52),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨Z1392,(R u127 Z3248 127),(R Z7556 u88 88),Z1392⟩⟩,⟨⟨(R u65 Z239 65),(R u108 Z2178 108),Z4886,(R u65 Z239 65)⟩,⟨(R u108 Z609 108),(R u113 Z2621 113),(R Z6186 u28 28),(R u108 Z609 108)⟩,⟨(R (R Z1046 u17 17) u22 22),(R u113 Z2953 113),(R Z6878 u52 52),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u90 Z1533 90),Z3317,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1871,Z3517,(R u65 Z28 65)⟩,⟨Z392,Z2347,(R (R (R (R Z5382 u22 22) u38 38) u86 86) u102 102),Z392⟩,⟨Z706,Z2724,Z6344,Z706⟩,⟨Z1274,(R (R u60 (R (R (R Z3096 u28 28) u44 44) u52 52) 60) u64 64),Z7274,Z1274⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z2077 u100 100) u102 102) u112 112),Z3703,(R u1 Z104 1)⟩,⟨(R u65 Z452 65),(R (R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48) u64 64),(R Z5982 u28 28),(R u65 Z452 65)⟩,⟨(R u79 Z748 79),(R (R Z2804 u86 86) u102 102),Z6596,(R u79 Z748 79)⟩,⟨(R u90 Z1335 90),Z3220,Z7470,(R u90 Z1335 90)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z2146,Z3854,(R (R Z192 u84 84) u100 100)⟩,⟨(R u79 Z550 79),(R u49 (R u34 Z2547 34) 49),Z6096,(R u79 Z550 79)⟩,⟨Z961,(R Z2907 u88 88),(R Z6745 u52 52),Z961⟩,⟨Z1452,(R u127 Z3252 127),(R Z7779 u52 52),Z1452⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z2214 u44 44) u47 47),(R (R (R (R Z5079 u22 22) u38 38) u86 86) u102 102),(R (R Z272 u22 22) u38 38)⟩,⟨(R u79 Z646 79),(R u113 Z2632 113),(R Z6224 u52 52),(R u79 Z646 79)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u60 Z2977 60),(R Z7006 u52 52),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3375,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1920 u97 97) u102 102),Z3615,(R u1 Z41 1)⟩,⟨(R Z402 u88 88),(R u48 Z2352 48),(R (R (R (R Z5389 u22 22) u38 38) u86 86) u102 102),(R Z402 u88 88)⟩,⟨Z718,(R u113 Z2733 113),(R (R Z6392 u52 52) u88 88),Z718⟩,⟨(R u90 Z1317 90),(R u127 Z3154 127),(R (R Z7308 u28 28) u88 88),(R u90 Z1317 90)⟩⟩,⟨⟨(R u65 Z118 65),(R Z2107 u33 33),Z3756,(R u65 Z118 65)⟩,⟨(R Z482 u26 26),(R u49 Z2511 49),(R Z6018 u52 52),(R Z482 u26 26)⟩,⟨(R u79 Z753 79),(R u127 Z2841 127),Z6628,(R u79 Z753 79)⟩,⟨(R u90 Z1340 90),Z3224,(R (R Z7510 u28 28) u88 88),(R u90 Z1340 90)⟩⟩,⟨⟨(R u1 Z201 1),(R u34 Z2156 34),Z3863,(R u1 Z201 1)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u49 (R u34 Z2551 34) 49),Z6136,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z2911 u88 88),(R Z6797 u88 88),(R (R Z967 u81 81) u84 84)⟩,⟨Z1483,(R u127 Z3256 127),(R Z7850 u52 52),Z1483⟩⟩,⟨⟨(R u79 Z328 79),Z2241,(R (R Z5160 u38 38) u102 102),(R u79 Z328 79)⟩,⟨(R u79 Z657 79),(R u113 Z2636 113),Z6250,(R u79 Z657 79)⟩,⟨(R Z1179 u88 88),Z3008,(R (R Z7115 u28 28) u52 52),(R Z1179 u88 88)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z3412,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1814 u97 97) u100 100),Z3437,(R u1 Z12 1)⟩,⟨(R u79 Z343 79),(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R Z5314 u22 22) u86 86),(R u79 Z343 79)⟩,⟨Z671,(R (R (R Z2697 u84 84) u100 100) u124 124),Z6278,Z671⟩,⟨Z1192,(R u63 (R u60 Z3019 60) 63),(R Z7208 u88 88),Z1192⟩⟩,⟨⟨(R u65 Z62 65),Z2027,Z3637,(R u65 Z62 65)⟩,⟨(R u1 Z414 1),(R (R Z2396 u102 102) u112 112),(R (R Z5801 u38 38) u102 102),(R u1 Z414 1)⟩,⟨Z723,(R (R Z2776 u22 22) u38 38),Z6512,Z723⟩,⟨(R u90 Z1325 90),Z3177,Z7346,(R u90 Z1325 90)⟩⟩,⟨⟨(R u65 Z130 65),(R Z2131 u97 97),Z3773,(R u65 Z130 65)⟩,⟨Z498,(R u113 Z2527 113),Z6044,Z498⟩,⟨(R u79 Z786 79),Z2859,Z6668,(R u79 Z786 79)⟩,⟨Z1381,Z3229,(R Z7550 u88 88),Z1381⟩⟩,⟨⟨(R u65 Z227 65),Z2169,(R (R Z4784 u22 22) u86 86),(R u65 Z227 65)⟩,⟨(R u108 Z606 108),(R u113 Z2574 113),Z6164,(R u108 Z606 108)⟩,⟨(R u20 Z982 20),(R u113 Z2940 113),(R Z6853 u52 52),(R u20 Z982 20)⟩,⟨Z1500,(R u127 Z3263 127),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u36 (R u34 Z1822 34) 36),Z3495,(R u65 Z21 65)⟩,⟨Z383,Z2331,(R (R Z5326 u22 22) u86 86),Z383⟩,⟨Z691,(R u49 Z2706 49),Z6290,Z691⟩,⟨(R (R Z1260 u17 17) u26 26),(R u127 Z3057 127),(R (R Z7235 u28 28) u52 52),(R (R Z1260 u17 17) u26 26)⟩⟩,⟨⟨(R u65 Z67 65),(R u48 (R u36 Z2047 36) 48),Z3661,(R u65 Z67 65)⟩,⟨(R u65 Z437 65),(R u127 (R u79 Z2443 79) 127),Z5964,(R u65 Z437 65)⟩,⟨(R u79 Z745 79),Z2781,Z6588,(R u79 Z745 79)⟩,⟨(R u90 Z1330 90),Z3208,(R (R Z7399 u28 28) u88 88),(R u90 Z1330 90)⟩⟩,⟨⟨Z178,Z2142,Z3823,Z178⟩,⟨(R u15 Z519 15),(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6072,(R u15 Z519 15)⟩,⟨Z917,Z2897,(R Z6708 u52 52),Z917⟩,⟨Z1393,(R u127 Z3249 127),(R (R Z7565 u52 52) u88 88),Z1393⟩⟩,⟨⟨Z247,Z2181,(R (R Z4937 u22 22) u86 86),Z247⟩,⟨(R u108 Z611 108),(R u113 Z2622 113),Z6200,(R u108 Z611 108)⟩,⟨Z1064,(R u113 Z2956 113),(R Z6881 u52 52),Z1064⟩,⟨(R u90 Z1545 90),Z3324,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z1896 u33 33) u38 38),Z3553,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z394,Z2348,(R (R (R (R Z5383 u22 22) u38 38) u86 86) u102 102),Z394⟩,⟨Z715,(R u113 Z2727 113),Z6348,Z715⟩,⟨(R Z1287 u81 81),(R (R u60 (R (R (R Z3097 u28 28) u44 44) u52 52) 60) u64 64),(R Z7275 u52 52),(R Z1287 u81 81)⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z2078 u100 100) u102 102) u112 112),Z3704,(R u65 Z115 65)⟩,⟨Z459,(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),(R Z5984 u28 28),Z459⟩,⟨(R u79 Z749 79),(R u127 Z2834 127),Z6600,(R u79 Z749 79)⟩,⟨(R u90 Z1337 90),Z3221,(R (R Z7498 u52 52) u88 88),(R u90 Z1337 90)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R u34 Z2153 34),Z3858,(R (R Z193 u84 84) u100 100)⟩,⟨(R u79 Z555 79),(R u49 Z2548 49),Z6100,(R u79 Z555 79)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z2908 u88 88),(R Z6761 u52 52),(R (R Z964 u81 81) u84 84)⟩,⟨Z1478,(R u127 Z3253 127),(R Z7794 u52 52),Z1478⟩⟩,⟨⟨Z275,(R u108 Z2217 108),(R (R Z5087 u22 22) u86 86),Z275⟩,⟨(R u79 Z647 79),(R u113 Z2633 113),Z6234,(R u79 Z647 79)⟩,⟨(R Z1075 u81 81),(R Z2990 u26 26),(R Z7088 u88 88),(R Z1075 u81 81)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3376,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z1922 u97 97) u102 102),Z3616,(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z403 u88 88),(R u48 Z2360 48),(R (R Z5789 u38 38) u102 102),(R Z403 u88 88)⟩,⟨Z719,(R u113 Z2739 113),(R Z6400 u88 88),Z719⟩,⟨(R u90 Z1318 90),(R u127 Z3163 127),(R Z7313 u88 88),(R u90 Z1318 90)⟩⟩,⟨⟨(R u65 Z126 65),(R Z2108 u33 33),Z3760,(R u65 Z126 65)⟩,⟨(R Z483 u26 26),(R u49 Z2518 49),Z6028,(R Z483 u26 26)⟩,⟨(R u79 Z754 79),(R u127 Z2847 127),Z6632,(R u79 Z754 79)⟩,⟨Z1341,Z3225,(R Z7532 u88 88),Z1341⟩⟩,⟨⟨(R u1 Z213 1),(R u108 Z2163 108),Z3866,(R u1 Z213 1)⟩,⟨Z593,(R u113 Z2568 113),Z6140,Z593⟩,⟨(R Z969 u81 81),Z2912,(R Z6799 u88 88),(R Z969 u81 81)⟩,⟨Z1490,(R u127 Z3257 127),Z1490,Z1490⟩⟩,⟨⟨(R u79 Z331 79),(R u108 Z2272 108),(R (R Z5164 u38 38) u102 102),(R u79 Z331 79)⟩,⟨(R u79 Z658 79),Z2645,Z6258,(R u79 Z658 79)⟩,⟨(R Z1180 u88 88),(R u90 Z3009 90),(R Z7142 u52 52),(R Z1180 u88 88)⟩,⟨Z1765,Z3417,Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z1815 u97 97) u100 100),Z3488,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z346 79),(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),(R (R (R (R Z5318 u22 22) u38 38) u86 86) u102 102),(R u79 Z346 79)⟩,⟨Z688,(R (R (R Z2698 u84 84) u100 100) u124 124),(R Z6282 u52 52),Z688⟩,⟨(R u32 (R u20 Z1199 20) 32),(R u63 (R u60 Z3023 60) 63),(R (R Z7212 u52 52) u88 88),(R u32 (R u20 Z1199 20) 32)⟩⟩,⟨⟨(R u65 Z63 65),Z2028,Z3639,(R u65 Z63 65)⟩,⟨(R u1 Z415 1),(R Z2397 u112 112),(R (R Z5810 u38 38) u102 102),(R u1 Z415 1)⟩,⟨(R u79 Z742 79),(R (R Z2777 u22 22) u38 38),(R Z6524 u52 52),(R u79 Z742 79)⟩,⟨(R u90 Z1327 90),Z3194,Z7379,(R u90 Z1327 90)⟩⟩,⟨⟨Z141,(R Z2135 u97 97),Z3803,Z141⟩,⟨(R u90 Z501 90),(R u113 Z2530 113),Z6052,(R u90 Z501 90)⟩,⟨(R u79 Z789 79),Z2886,(R Z6692 u52 52),(R u79 Z789 79)⟩,⟨Z1387,(R u63 Z3237 63),(R Z7551 u88 88),Z1387⟩⟩,⟨⟨(R u65 Z232 65),(R u108 Z2174 108),(R (R (R (R Z4790 u22 22) u38 38) u86 86) u102 102),(R u65 Z232 65)⟩,⟨(R u108 Z607 108),(R Z2593 u98 98),Z6170,(R u108 Z607 108)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R u113 Z2943 113),(R Z6860 u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u32 Z1503 32),(R u127 Z3292 127),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u36 (R u34 Z1831 34) 36),Z3496,(R u65 Z24 65)⟩,⟨Z386,Z2340,(R (R (R (R Z5343 u22 22) u38 38) u86 86) u102 102),Z386⟩,⟨Z702,(R u49 Z2707 49),Z6316,Z702⟩,⟨(R u90 Z1262 90),(R u127 Z3062 127),Z7241,(R u90 Z1262 90)⟩⟩,⟨⟨(R u65 Z69 65),(R u48 (R u36 Z2048 36) 48),Z3665,(R u65 Z69 65)⟩,⟨(R u65 Z441 65),(R u127 (R u79 Z2446 79) 127),Z5966,(R u65 Z441 65)⟩,⟨(R u79 Z746 79),Z2790,(R Z6590 u52 52),(R u79 Z746 79)⟩,⟨(R u90 Z1331 90),Z3212,(R Z7458 u52 52),(R u90 Z1331 90)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u34 Z2144 34),Z3847,(R (R Z190 u84 84) u100 100)⟩,⟨(R u79 Z544 79),Z2541,Z6080,(R u79 Z544 79)⟩,⟨(R u20 Z922 20),Z2899,Z6712,(R u20 Z922 20)⟩,⟨(R u90 Z1423 90),(R u127 Z3250 127),(R (R Z7675 u28 28) u52 52),(R u90 Z1423 90)⟩⟩,⟨⟨(R Z268 u22 22),(R Z2187 u98 98),(R (R (R (R Z4943 u22 22) u38 38) u86 86) u102 102),(R Z268 u22 22)⟩,⟨Z612,(R u113 Z2623 113),Z6204,Z612⟩,⟨(R (R Z1071 u81 81) u86 86),(R u113 Z2958 113),(R Z6882 u52 52),(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R Z1550 u86 86) u96 96),Z3325,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1918 u97 97) u102 102),Z3560,Z35⟩,⟨Z397,(R u48 Z2349 48),(R (R (R (R Z5384 u22 22) u38 38) u86 86) u102 102),Z397⟩,⟨Z716,(R u113 Z2731 113),(R (R Z6354 u28 28) u88 88),Z716⟩,⟨(R u90 Z1315 90),(R u127 Z3151 127),Z7276,(R u90 Z1315 90)⟩⟩,⟨⟨(R u65 Z116 65),Z2084,Z3706,(R u65 Z116 65)⟩,⟨(R Z480 u26 26),(R (R u48 (R (R (R Z2479 u16 16) u44 44) u47 47) 48) u64 64),Z6008,(R Z480 u26 26)⟩,⟨(R u79 Z750 79),(R u127 Z2837 127),(R Z6620 u52 52),(R u79 Z750 79)⟩,⟨(R u90 Z1338 90),Z3222,(R (R Z7505 u28 28) u88 88),(R u90 Z1338 90)⟩⟩,⟨⟨Z194,(R u34 Z2154 34),Z3860,Z194⟩,⟨(R u79 Z557 79),(R u49 (R u34 Z2549 34) 49),Z6106,(R u79 Z557 79)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z2909 u88 88),(R Z6776 u52 52),(R (R Z965 u81 81) u84 84)⟩,⟨Z1481,(R u127 Z3254 127),Z7799,Z1481⟩⟩,⟨⟨Z284,(R u108 Z2218 108),(R (R Z5157 u38 38) u102 102),Z284⟩,⟨(R u79 Z648 79),(R u113 Z2634 113),Z6242,(R u79 Z648 79)⟩,⟨Z1130,(R u90 Z2998 90),(R Z7089 u88 88),Z1130⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z3378,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1923 u97 97),Z3618,(R u1 Z43 1)⟩,⟨(R Z404 u88 88),(R u48 Z2361 48),(R (R Z5791 u38 38) u102 102),(R Z404 u88 88)⟩,⟨Z720,(R u113 Z2744 113),Z6428,Z720⟩,⟨(R u90 Z1319 90),(R u127 Z3165 127),(R (R Z7317 u52 52) u88 88),(R u90 Z1319 90)⟩⟩,⟨⟨(R u65 Z127 65),Z2110,Z3762,(R u65 Z127 65)⟩,⟨(R Z484 u26 26),(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6032,(R Z484 u26 26)⟩,⟨(R u79 Z755 79),(R u127 Z2850 127),Z6652,(R u79 Z755 79)⟩,⟨Z1369,Z3226,(R (R Z7536 u52 52) u88 88),Z1369⟩⟩,⟨⟨(R u65 Z221 65),(R u108 Z2165 108),Z3875,(R u65 Z221 65)⟩,⟨Z599,(R u113 Z2569 113),Z6144,Z599⟩,⟨(R u20 Z971 20),(R u49 Z2920 49),(R (R Z6803 u52 52) u88 88),(R u20 Z971 20)⟩,⟨Z1491,(R u127 Z3258 127),Z1491,Z1491⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),Z5167,(R u79 Z334 79)⟩,⟨(R u79 Z659 79),(R (R Z2694 u100 100) u124 124),Z6262,(R u79 Z659 79)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R u90 Z3010 90),(R Z7155 u52 52),(R u32 (R u20 Z1187 20) 32)⟩,⟨(R u36 Z1770 36),Z3418,(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11642 ok11642)
