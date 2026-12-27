import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 7969822195638356869162) (lf 57349)) (node (lf 2214830097) (lf 13825064984) (lf 2214830097) (lf 2214830097)) (node (lf 13490495625) (lf 9298167932724164952142) (lf 13490495625) (lf 13490495625)) (node (lf 13282196226605860044872) (lf 5460866824533992112136) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 900799099506311300) (lf 3162467) (lf 8707836081472738623544) (lf 900799099506311300)) (node (lf 61026049810471) (lf 7084387479601361141788) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026183699) (lf 909804096918732812) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040714415) (lf 8560199052099731406856) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512712200) (lf 1008895937198424092) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772796967) (lf 12483231802) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159866687688) (lf 122609640030244) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980599003) (lf 972858889278357524) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378251) (lf 9297861653864642740240) (lf 1946378251) (lf 1946378251)) (node (lf 35738221977629) (lf 8855419039062914973748) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564942040) (lf 909834889686761540) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162371) (lf 101159096746020) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3408193) (lf 945849385739747370) (lf 1335431)) (node (lf 303139) (lf 900819985864507416) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 1080987063925211232) (lf 15772278987) (lf 15772278987)) (node (lf 8255266891) (lf 801715503818375176) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624254603) (lf 3441009) (lf 129749620490300) (lf 13624254603)) (node (lf 1974465) (lf 8855364982673246896156) (lf 1974465) (lf 1974465)) (node (lf 5570600981) (lf 860278798225293332) (lf 5570600981) (lf 5570600981)) (node (lf 1990771) (lf 7969660049559096819724) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 983075) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 138551887888456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 1004410480183771174) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389369917) (lf 7453313349478921994260) (lf 8389369917) (lf 8389369917))) (node (node (lf 1286173) (lf 7084360451406527102992) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 9298023806540972556346) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 1044942878508122180) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 129749620326436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3293515) (lf 882803388868755506) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 981902372551442456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906414733) (lf 860288693024784392) (lf 15906414733) (lf 15906414733)) (node (lf 13429788193594314408036) (lf 7969759126551875895304) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246859) (lf 3539325) (lf 7969939303522319876164) (lf 10537246859)) (node (lf 133603213615283) (lf 117659421818926) (lf 133603213615283) (lf 133603213615283)) (node (lf 16577667287) (lf 945860935041040404) (lf 16577667287) (lf 16577667287)) (node (lf 991285) (lf 828739301277106188) (lf 991285) (lf 991285))) (node (node (lf 98966516703378) (lf 1080966176089964602) (lf 98966516703378) (lf 98966516703378)) (node (lf 11511308769138242404404) (lf 138553498501216) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 8389369885) (lf 1004423674591936554) (lf 8389369885) (lf 8389369885)) (node (lf 115457138689183988937637950) (lf 7748515297854340235284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572181645) (lf 8043681215233716191248) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490495621) (lf 8043744292016778559552) (lf 13490495621) (lf 13490495621)) (node (lf 7315693605) (lf 115455096930384) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 972892974139195428) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 882806687403638840) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 117658213859356) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843434569) (lf 1044909887320743944) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 8560117987306438590472) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 1008895936393117712) (lf 1044953867785797712) (lf 5301985295)) (node (lf 4094107701) (lf 102266795671606) (lf 4094107701) (lf 4094107701)) (node (lf 66526426882073) (lf 105015306240036) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147497) (lf 945832893065330700) (lf 8121147497) (lf 8121147497))) (node (node (lf 963870385950048390) (lf 810727101253746704) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 9297996781644673400884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 990896933730746424) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 828753594659684388) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 1008885489422041104) (lf 1319067) (lf 1319067)) (node (lf 126458200178822) (lf 981894677983346760) (lf 126458200178822) (lf 126458200178822)) (node (lf 1908967) (lf 1044950569250971730) (lf 1908967) (lf 1908967)) (node (lf 3260709) (lf 91264834306086) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548869) (lf 3424567) (lf 882798990016872490) (lf 548869)) (node (lf 4362346521) (lf 16107044888) (lf 4362346521) (lf 4362346521)) (node (lf 128107668906181) (lf 8265123247394833252438) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 7231754255613330292744) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 109960827576452) (lf 3178857) (lf 909834881834975292) (lf 109960827576452)) (node (lf 11142328850567594819598) (lf 9297996768450533867548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605092909203) (lf 972882532268441612) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926084186217) (lf 1044909887320621064) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 720655664502898824) (lf 12214255651) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 30239992635415) (lf 117660629778496) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 120959097602084) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250203) (lf 7231871355800711905300) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 102264245534736) (lf 6107389979) (lf 6107389979)) (node (lf 11658630518499585720348) (lf 9298239976024551850036) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1153045214564909216) (lf 107764957970500) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227907) (lf 945857082320945188) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3522881) (lf 1062942977796210730) (lf 1089541)) (node (lf 1368227) (lf 1008911876090232856) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 107764958093380) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 74772159692808) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624369291) (lf 3539313) (lf 990910671452045372) (lf 13624369291)) (node (lf 32439284441139) (lf 981870488727535644) (lf 32439284441139) (lf 32439284441139)) (node (lf 729109) (lf 1004400583371014164) (lf 729109) (lf 729109)) (node (lf 8255332403) (lf 76971182948364) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161436819) (lf 16912769148) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 13825409102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 945860936248999974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 8117396136133673811988) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537050976269) (lf 8855247882485865283600) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 9298239979323086733370) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 111056043720767) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 972885277557686308) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 972875381953134642) (lf 13221666949)) (node (lf 127005875364007) (lf 119854821228568) (lf 127005875364007) (lf 127005875364007)) (node (lf 129755929673868) (lf 1004413776705437704) (lf 129755929673868) (lf 129755929673868)) (node (lf 1639378441399517284) (lf 7231925392399170682888) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537279629) (lf 3441023) (lf 8560262135479863541828) (lf 10537279629)) (node (lf 8929061900174174208146) (lf 138550143057966) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16577650839) (lf 972858889748545556) (lf 16577650839) (lf 16577650839)) (node (lf 8121147495) (lf 8117396131735627300876) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 1080969474624847936) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 6715425586424339398702) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709890977949) (lf 882810542271004722) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 8707745989688981749780) (lf 2105567) (lf 2105567))) (node (node (lf 990879889489084556) (lf 9298059812248247402512) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14430101705) (lf 9298167925027583557696) (lf 14430101705) (lf 14430101705)) (node (lf 15906709733) (lf 120952655151184) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 6789167522324991524902) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 8707746009480191049784) (lf 13745036271623)) (node (lf 15772016811) (lf 10469965852) (lf 15772016811) (lf 15772016811)) (node (lf 62127843434513) (lf 76972189581324) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 74772159889416) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 548888) (lf 1062977062656868432) (lf 11745222795)) (node (lf 33538661720085) (lf 119858981978166) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901705) (lf 6375833636) (lf 8120901705) (lf 8120901705)) (node (lf 8121032793) (lf 1062926485121794060) (lf 8121032793) (lf 8121032793))) (node (node (lf 31337759285257) (lf 1008885487810838544) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260044443) (lf 8855301945472603127860) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 107758515421244) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 93462515236900) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 10469212184) (lf 1826977) (lf 1826977)) (node (lf 44535120437257) (lf 9298167929425630068808) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023655) (lf 990910678095855704) (lf 2023655) (lf 2023655)) (node (lf 3211559) (lf 7748515307749944885286) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 990885382684377130) (lf 548875)) (node (lf 6510092321) (lf 837768490630152216) (lf 6510092321) (lf 6510092321)) (node (lf 1044953874296242312) (lf 1008923972329013334) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 131957033582792) (lf 666607514057605128) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 2885787659) (lf 3178861) (lf 990899676335603772) (lf 2885787659)) (node (lf 11745419407) (lf 864776898415689756) (lf 11745419407) (lf 11745419407)) (node (lf 133055538421906) (lf 1004423672578670604) (lf 133055538421906) (lf 133055538421906)) (node (lf 13577380161132323242064) (lf 8707836055084459556872) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5570224147) (lf 12886237248) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 12885884992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 127550328922148) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 765693304540315668) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 117657408552976) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 7896107283534492270646) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 945863680263340100) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 1062950674377408548) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 7969822200036403380274) (lf 4630585349)) (node (lf 1315106070263537698) (lf 1008916274136809496) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 14832722117) (lf 860264503768612872) (lf 14832722117) (lf 14832722117)) (node (lf 16040943787) (lf 6789149491433807593480) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559947) (lf 3375481) (lf 1062977062656868412) (lf 15944059559947)) (node (lf 92484965266054652776169490) (lf 9298167905236374257692) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 565269) (lf 122605479100436) (lf 565269) (lf 565269)) (node (lf 16846315731) (lf 1062926485121433612) (lf 16846315731) (lf 16846315731))) (node (node (lf 1946361877) (lf 1135006070465912884) (lf 1946361877) (lf 1946361877)) (node (lf 66524279136309) (lf 14362280022) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 1062954526560845862) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606910172) (lf 909808493555843092) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85835946946058649289785356) (lf 9297978747454954586128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17248559289) (lf 8855337980866691924032) (lf 17248559289) (lf 17248559289)) (node (lf 1089999768121016482) (lf 972888583004946506) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3490065) (lf 111056043720740) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3260753) (lf 8117540267814424346674) (lf 1543577607)) (node (lf 1035927981531652258) (lf 1135039055815114776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 945860934235734024) (lf 1695823) (lf 1695823)) (node (lf 1941739) (lf 8560090965708674318344) (lf 1941739) (lf 1941739))) (node (node (lf 10537246853) (lf 89619861889040) (lf 972888576092667978) (lf 10537246853)) (node (lf 31339638579237) (lf 109963242962996) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401673) (lf 1044916484390510612) (lf 5973401673) (lf 5973401673)) (node (lf 7986798647) (lf 76971183144972) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838675991) (lf 1008923975214694486) (lf 5838675991) (lf 5838675991)) (node (lf 12886417588) (lf 6863008549512073887796) (lf 12886417588) (lf 12886417588)) (node (lf 16980386013) (lf 105015708975160) (lf 16980386013) (lf 16980386013)) (node (lf 2056415) (lf 1044916484390387732) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 8855364976076177129488) (lf 270351) (lf 270351)) (node (lf 14430052487) (lf 8265069196502723313736) (lf 14430052487) (lf 14430052487)) (node (lf 1892455) (lf 129755190755408) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 7231925408891845099558) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 945857082321141816) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 6862999529118679597084) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192721) (lf 765688908842614796) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 1044909887320457224) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 131952334995480) (lf 8707854113463434182744) (lf 13892968591)) (node (lf 101716973740181) (lf 138550679928886) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287234073) (lf 111057050353700) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445145505848) (lf 8560280119092047478796) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84626873552489231146975240) (lf 6641530507245635469328) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126004372998013082) (lf 8265042163909842763828) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 106390194929471084095537232) (lf 6375997500) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657838145) (lf 945849385739436068) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 1080949679992307736) (lf 1826971) (lf 1826971)) (node (lf 57730333810761) (lf 8265105228598277226574) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642343) (lf 1044957723592818776) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162411) (lf 1044926379995037734) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 882798990822244394) (lf 1204357)) (node (lf 15100813457) (lf 1080962874132037656) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 9298167939321234718810) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255283307) (lf 666607517010395144) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033517067) (lf 3309933) (lf 115454224498748) (lf 5033517067)) (node (lf 1581231) (lf 8265042150715703230492) (lf 1581231) (lf 1581231)) (node (lf 5973368853) (lf 1062926485121916940) (lf 5973368853) (lf 5973368853)) (node (lf 16175194345) (lf 666609714691473420) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 119860189937736) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 860285396503117862) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067517) (lf 7231925398996240449556) (lf 8658067517) (lf 8658067517))) (node (node (lf 12550627467) (lf 9664659472) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 9298239977124063477814) (lf 516143) (lf 516143)) (node (lf 942115) (lf 1004421477313478724) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 115454224334884) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3539273) (lf 990889780730888242) (lf 2483200005)) (node (lf 1368103) (lf 981897974504865816) (lf 1368103) (lf 1368103)) (node (lf 14832722061) (lf 74773166325768) (lf 14832722061) (lf 14832722061)) (node (lf 9224444023324234301610) (lf 765686707470549000) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1206980094371930122) (lf 3187075) (lf 972885277557784644) (lf 1206980094371930122)) (node (lf 102816619602099) (lf 100067235512366) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 909808494965243924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991347) (lf 7231889365801174908940) (lf 991347) (lf 991347))) (node (node (lf 99516339626131) (lf 864793393975787578) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542169) (lf 14630715482) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 882810541734133802) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 990873288056471572) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 864770301345923088) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 8043708263219759530048) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1004423676739420234) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 118753162035236) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 972878680487854136) (lf 11208302727)) (node (lf 32438747488267) (lf 102265050841116) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893197967) (lf 1004421473286946824) (lf 13893197967) (lf 13893197967)) (node (lf 1974509) (lf 828737103596027912) (lf 1974509) (lf 1974509))) (node (node (lf 3154255887) (lf 734172510832263184) (lf 972892974139195472) (lf 3154255887)) (node (lf 29140480991253) (lf 123157382692916) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769431) (lf 1062972117538930708) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 1044912086343712780) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 1135030262339436640) (lf 14429642899) (lf 14429642899)) (node (lf 67624059232299) (lf 8855256909476329340980) (lf 67624059232299) (lf 67624059232299)) (node (lf 1135030266232520860) (lf 101161445752888) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 8560235087493820203028) (lf 1958111) (lf 1958111))) (node (node (lf 778267) (lf 8855419019271705673744) (lf 778267) (lf 778267)) (node (lf 126458200178888) (lf 8265105225299742343240) (lf 126458200178888) (lf 126458200178888)) (node (lf 7449927719) (lf 1004421478253002834) (lf 7449927719) (lf 7449927719)) (node (lf 3522847) (lf 7969822193439333613606) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205143287027277828) (lf 3473761) (lf 1062950674377605176) (lf 9740205143287027277828)) (node (lf 1941645) (lf 8043591149838238384156) (lf 1941645) (lf 1941645)) (node (lf 12396716473473078771728) (lf 105012756185100) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040943823) (lf 7969876220142187741192) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361898509) (lf 837759151358033948) (lf 44531361898509) (lf 44531361898509)) (node (lf 101167217918100) (lf 117660227125306) (lf 101167217918100) (lf 101167217918100)) (node (lf 123159866687688) (lf 6375997476) (lf 123159866687688) (lf 123159866687688)) (node (lf 8255332411) (lf 81367887282196) (lf 8255332411) (lf 8255332411))) (node (node (lf 84628054252200188107210760) (lf 7600761199080276983824) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723839311931) (lf 8855364995867386429492) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471083827036192) (lf 118760074313788) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17248952545) (lf 882803388063301668) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826959) (lf 12214255640) (lf 1826959) (lf 1826959)) (node (lf 12101532535098123517960) (lf 981897976518230094) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 108807751488355205487820872) (lf 1044956066809110620) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359023) (lf 828755793951522858) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3227955) (lf 8117396148228301717546) (lf 90117)) (node (lf 4362346525) (lf 14362001432) (lf 4362346525) (lf 4362346525)) (node (lf 15638143177) (lf 1080977168320561230) (lf 15638143177) (lf 15638143177)) (node (lf 13282196226605860028488) (lf 630578717038575624) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 900799099506311300) (lf 3228003) (lf 8560280143281303289912) (lf 900799099506311300)) (node (lf 61026049810447) (lf 8264979100320919928860) (lf 61026049810447) (lf 61026049810447)) (node (lf 102158438020456222074355730) (lf 76972189941772) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8855513644349823500462) (lf 945830694042075144) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956873) (lf 11678277678) (lf 9731956873) (lf 9731956873)) (node (lf 65424767508531) (lf 138550948364346) (lf 65424767508531) (lf 65424767508531)) (node (lf 15034163400) (lf 118760074313764) (lf 15034163400) (lf 15034163400)) (node (lf 16980598971) (lf 990873288056274964) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 95667175669776) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311925) (lf 9298140896832749518900) (lf 68723839311925) (lf 68723839311925)) (node (lf 1013431976714764448) (lf 909834883244310596) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3187075) (lf 882806686598234148) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3440961) (lf 972870983906623530) (lf 1204363)) (node (lf 319523) (lf 100063611633688) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 9298240000213807661152) (lf 13893197963) (lf 13893197963)) (node (lf 8255266859) (lf 828737101985251336) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476787339) (lf 3457393) (lf 972892974139195452) (lf 11476787339)) (node (lf 1974417) (lf 8043744272225569259548) (lf 1974417) (lf 1974417)) (node (lf 679957) (lf 1004393986301149204) (lf 679957) (lf 679957)) (node (lf 942163) (lf 828739301008506892) (lf 942163) (lf 942163))) (node (node (lf 14161207443) (lf 1335416) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 117661569302606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 909832139229970470) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68726792364093) (lf 828743700665794580) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237069837) (lf 7379508356586416799760) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581121) (lf 8265042167208377647162) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1044942872669577284) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 909834881834975268) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 8117450195821876772914) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 1008923970718318616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906611341) (lf 105012487749640) (lf 15906611341) (lf 15906611341)) (node (lf 13429788193594314408036) (lf 8560054936911655288840) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155211) (lf 3359103) (lf 8117513256112264724548) (lf 1155211)) (node (lf 133603213598867) (lf 123156980039726) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564384919) (lf 945837291984273428) (lf 14564384919) (lf 14564384919)) (node (lf 1024053) (lf 7231952416195958210572) (lf 1024053) (lf 1024053))) (node (node (lf 98966046916740) (lf 102265521111098) (lf 98966046916740) (lf 98966046916740)) (node (lf 11511308765289750364184) (lf 16107110512) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12839492374438441861148) (lf 1044928579018416170) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105595) (lf 7969876226739257507860) (lf 2105595) (lf 2105595))) (node (node (lf 720662262378037388) (lf 8265042144118633463824) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571875973) (lf 8265123235300205346880) (lf 125907571875973) (lf 125907571875973)) (node (lf 827461) (lf 118760074313808) (lf 827461) (lf 827461)) (node (lf 3522841) (lf 990907372917112868) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1237127) (lf 3490135) (lf 7748515317645549535288) (lf 1237127)) (node (lf 10994736881380117200906) (lf 119857237147676) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535523123217) (lf 1062924286098661384) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584211051) (lf 8707691939896383438856) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 1062968266563715152) (lf 9731956875)) (node (lf 31339638464533) (lf 105565330604086) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288969) (lf 122607492284452) (lf 6510288969) (lf 6510288969)) (node (lf 8121147449) (lf 972854491232206860) (lf 8121147449) (lf 8121147449))) (node (node (lf 13745439023113) (lf 819734300642705424) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 7379562419573154644020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1044940129259290680) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 91263491948580) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 9298167898639304491024) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 9298140907827865796680) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1044957723190165586) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 1044926379994873894) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3473719) (lf 909820588183748650) (lf 90119)) (node (lf 6509830169) (lf 983064) (lf 6509830169) (lf 6509830169)) (node (lf 119310502109321) (lf 981902374564741206) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957033582820) (lf 630578719991365640) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1138699) (lf 3211625) (lf 107757508788284) (lf 1138699)) (node (lf 11745452199) (lf 7379562406379015110684) (lf 11745452199) (lf 11745452199)) (node (lf 133055538446547) (lf 972854491702034444) (lf 133055538446547) (lf 133055538446547)) (node (lf 62129722695761) (lf 1062924286098538504) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 12215148598) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 119859653066816) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961290) (lf 120952655151140) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250171) (lf 747678907372978196) (lf 16846250171) (lf 16846250171))) (node (node (lf 85232590957988797898440714) (lf 105562780467216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11658900736126696767540) (lf 7379562420672666271798) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 843877) (lf 107758515519556) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 972878680487821348) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3547567) (lf 8117540263416377835562) (lf 872488965)) (node (lf 1400995) (lf 105561169854488) (lf 1400995) (lf 1400995)) (node (lf 129206509461643) (lf 115461539487826) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726091) (lf 945830694041714696) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3277173) (lf 1044953867785797692) (lf 13624500363)) (node (lf 32439284424723) (lf 9298140883638609985564) (lf 32439284424723) (lf 32439284424723)) (node (lf 761925) (lf 828743699524943892) (lf 761925) (lf 761925)) (node (lf 7718199347) (lf 945832893064970252) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 138552290541646) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 972882534013272102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910172) (lf 8560117993903508357140) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51129237020685) (lf 9297969740255699828752) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601568) (lf 1135009369001230394) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 111057050402890) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 990899676335603748) (lf 3375377) (lf 3375377)))) (node (node (node (lf 882786900221427845) (lf 3178833) (lf 1044932977064804402) (lf 882786900221427845)) (node (lf 127005338427527) (lf 1080987063388209176) (lf 127005338427527) (lf 127005338427527)) (node (lf 129757137682572) (lf 105012487913480) (lf 129757137682572) (lf 129757137682572)) (node (lf 1639378441600868452) (lf 801715505831755784) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10537279629) (lf 3473791) (lf 8707836088069808390212) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 100067638165556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 1004421474092253204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 8560117989505461846028) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910035) (lf 105564055994432) (lf 1677910035) (lf 1677910035)) (node (lf 105565532897460) (lf 9297969756748374245422) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353243) (lf 1004410480989077554) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 909808493958610964) (lf 2105535) (lf 2105535))) (node (node (lf 990878240020267148) (lf 7896134284241535614992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503843529) (lf 9298239982621621616704) (lf 15503843529) (lf 15503843529)) (node (lf 15638241477) (lf 122610311200848) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 7231889380094826070054) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133315338247) (lf 3490139) (lf 909828285167910968) (lf 40133315338247)) (node (lf 12550758539) (lf 138548935098396) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192777) (lf 122604942032908) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449960495) (lf 945830694041911304) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892706443) (lf 105564055535640) (lf 8117540285406610391122) (lf 13892706443)) (node (lf 4094074917) (lf 123157516910646) (lf 4094074917) (lf 4094074917)) (node (lf 5973286937) (lf 107764957872164) (lf 5973286937) (lf 5973286937)) (node (lf 8121032761) (lf 8117540246923703418892) (lf 8121032761) (lf 8121032761))) (node (node (lf 48929945329673) (lf 1080943082922508304) (lf 48929945329673) (lf 48929945329673)) (node (lf 855786745484361882) (lf 864790092555223092) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 122608700391484) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 882798990016725028) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 837755296490422296) (lf 1269911) (lf 1269911)) (node (lf 57730333745221) (lf 1080973869785677896) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 990910671653404760) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 7969876236634862157862) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 1044928579018129450) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 864790088797028376) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 9298167937122211463254) (lf 1663051) (lf 1663051)) (node (lf 131957033566408) (lf 6789068426640514777096) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 5033271307) (lf 3195245) (lf 1044942872669356092) (lf 5033271307)) (node (lf 16040452263) (lf 9298023790048298139676) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113170) (lf 1044940126306500620) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13577380161132323209296) (lf 8707908112678497615880) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3422773267) (lf 13825761358) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957927) (lf 138551351017536) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 129749620613156) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615725) (lf 765693305882492948) (lf 8389615725) (lf 8389615725))) (node (node (lf 14698127515) (lf 119856431841296) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 900819989085880374) (lf 532543) (lf 532543)) (node (lf 942183) (lf 1004418178778546244) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 107756703416356) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 882803388063383602) (lf 1409392645)) (node (lf 1315106069256880132) (lf 1080973869248479256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906463941) (lf 630578720997998600) (lf 15906463941) (lf 15906463941)) (node (lf 16846250187) (lf 7969741112153366380552) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 3424633) (lf 909834882237677636) (lf 15944059559941)) (node (lf 92487031319406406334308386) (lf 9298239962830412316700) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12544200349672228290580) (lf 882810540257738772) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16846315699) (lf 6789149493632830849036) (lf 16846315699) (lf 16846315699))) (node (node (lf 3556974613) (lf 864791194952532022) (lf 3556974613) (lf 3556974613)) (node (lf 35737953558553) (lf 138552827412566) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 828755794152849450) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105000063196) (lf 81369229656084) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 85837127537679366701088780) (lf 7084387473004291375120) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231119008) (lf 900825486644019264) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 972888576562495562) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 945866977925742628) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3293521) (lf 882806686598266936) (lf 2617319431)) (node (lf 1035923583015338118) (lf 95667980976156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929465358) (lf 945830694914506760) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 828737102253850632) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155205) (lf 89620667195420) (lf 990902974870585418) (lf 1155205)) (node (lf 3825639475) (lf 113261777895476) (lf 3825639475) (lf 3825639475)) (node (lf 8120901719) (lf 1044957719029415956) (lf 8120901719) (lf 8120901719)) (node (lf 7986667575) (lf 945832893065166860) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 1008926174237950042) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 7084369478396991160372) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 882810542673657912) (lf 15101304989) (lf 15101304989)) (node (lf 2056383) (lf 1062930883168305172) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 927820696129224720) (lf 778273) (lf 778273)) (node (lf 15503794311) (lf 8855365006862502707272) (lf 15503794311) (lf 15503794311)) (node (lf 7449944167) (lf 129749620613200) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 828753594928267302) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205138888510980100) (lf 3375457) (lf 972878680488017976) (lf 9740205138888510980100)) (node (lf 1400973) (lf 7084360458003596869660) (lf 1400973) (lf 1400973)) (node (lf 12396716473473078771784) (lf 860285394758287372) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16175194343) (lf 1062924286098374664) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 10469269532) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101167217918100) (lf 105565599039546) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526963769369) (lf 122609103093796) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056315) (lf 8707908114877520871436) (lf 2056315) (lf 2056315))) (node (node (lf 84628054144109948558278664) (lf 6862891436130552741904) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227823600260169882) (lf 8855337974269622157364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106389051217826615441096736) (lf 14965932092) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249050865) (lf 972870983906312228) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237135) (lf 1134992876326060056) (lf 1237135) (lf 1237135)) (node (lf 48933703852041) (lf 963883578008715342) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243913) (lf 1062968272133914712) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195179) (lf 1062940778772955174) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3326269) (lf 8560172049193664806954) (lf 1335429)) (node (lf 15101075617) (lf 98964099989528) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 1080983765390327898) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742795) (lf 7748299118475156291592) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 3342701) (lf 118753162035260) (lf 9597722763)) (node (lf 1433745) (lf 8855337961075482624028) (lf 1433745) (lf 1433745)) (node (lf 6241804357) (lf 105013292859412) (lf 6241804357) (lf 6241804357)) (node (lf 16175177961) (lf 7231790286609372577804) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403094675) (lf 16107044899) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 123158724870216) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139035) (lf 860288695038050342) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889492541) (lf 7969795161945964691476) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14698111115) (lf 138548129792016) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 8265006138411358617658) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 990899682979577924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 118753161871396) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 1044932977064640562) (lf 4630683653)) (node (lf 30239724199943) (lf 1008919572671741976) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906463885) (lf 122604673597448) (lf 15906463885) (lf 15906463885)) (node (lf 1941613) (lf 7231889363602151653384) (lf 1941613) (lf 1941613))) (node (node (lf 1206980094170578948) (lf 3219847) (lf 990899676335702084) (lf 1206980094170578948)) (node (lf 100617462112403) (lf 102266258800686) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104422856315822102) (lf 1004413777510744084) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1024121) (lf 6789203536828359393292) (lf 1024121) (lf 1024121))) (node (node (lf 99516339626117) (lf 927843788759089210) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023605) (lf 138553095848026) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389402717) (lf 1004410480452206634) (lf 8389402717) (lf 8389402717)) (node (lf 1007735) (lf 1044916484390223892) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 9298023783451228373008) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 8265069192104676802624) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1044946171204460618) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 120952453726244) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122439) (lf 3424597) (lf 990893079265771576) (lf 1122439)) (node (lf 58827831894059) (lf 105563585773596) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714383) (lf 990866691188293640) (lf 16040714383) (lf 16040714383)) (node (lf 16980484325) (lf 7748461248061741924360) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301739535) (lf 10939924496) (lf 1044950569250865232) (lf 5301739535)) (node (lf 3557187621) (lf 131953475846196) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348761) (lf 105014500835364) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 882782498147827724) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 131952335061104) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 819754096281436212) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 945860937456959544) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 8117540251321749930004) (lf 1958079) (lf 1958079))) (node (node (lf 188431) (lf 981863891657768976) (lf 188431) (lf 188431)) (node (lf 117661570236550) (lf 963880279473832008) (lf 117661570236550) (lf 117661570236550)) (node (lf 7986798631) (lf 990907379560972370) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 8707691956389057855526) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110510650499207) (lf 3490145) (lf 7969939296925250109496) (lf 110510650499207)) (node (lf 15839084684) (lf 8264952078723155656732) (lf 15839084684) (lf 15839084684)) (node (lf 12396716473473078722576) (lf 882810539720867852) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040943791) (lf 8707745983091911983112) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 864780749122306076) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148162708) (lf 119859250413626) (lf 12148162708) (lf 12148162708)) (node (lf 123159866687688) (lf 14965932068) (lf 123159866687688) (lf 123159866687688)) (node (lf 8255135803) (lf 882786895388770324) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107194376) (lf 8043483056850111528976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33539064504349) (lf 9298086853637220974644) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345474265) (lf 122610042732604) (lf 141302345474265) (lf 141302345474265)) (node (lf 17248952513) (lf 97861903990820) (lf 17248952513) (lf 17248952513))) (node (node (lf 8191210140627507527822) (lf 12482723864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99135754527527676485861384) (lf 9298140911126400680014) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196226605860044900) (lf 1062970465587028060) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 7231952432688632627242) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 8560118005998136262698) (lf 155653)) (node (lf 6509830173) (lf 14630469656) (lf 6509830173) (lf 6509830173)) (node (lf 14564270217) (lf 9298239990318203011150) (lf 14564270217) (lf 14564270217)) (node (lf 132506789404873) (lf 6789032397843495747592) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 109960357789828) (lf 3309923) (lf 8707854095871248138296) (lf 109960357789828)) (node (lf 11142328850567594852390) (lf 8855274910680699322396) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133605361377491) (lf 945860934504169484) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974385) (lf 972852292208951304) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 12080021539) (lf 9731940489) (lf 9731940489)) (node (lf 31339772698647) (lf 109964048269376) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 118753631862820) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 6789149498030877360148) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 98965710602256) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 8855446060660679245876) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005191840) (lf 1004413780731969604) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195139) (lf 909828284765110308) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3473729) (lf 990885382684540970) (lf 1335443)) (node (lf 352291) (lf 864793387331960856) (lf 352291) (lf 352291)) (node (lf 15772377291) (lf 1135030259722158176) (lf 15772377291) (lf 15772377291)) (node (lf 7181262891) (lf 74770817515528) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3482023) (lf 990907372917112892) (lf 13624270987)) (node (lf 131954281660560) (lf 8265123215508996046876) (lf 131954281660560) (lf 131954281660560)) (node (lf 761945) (lf 860280997248581652) (lf 761945) (lf 761945)) (node (lf 942131) (lf 76969840771084) (lf 942131) (lf 942131))) (node (node (lf 12013756563) (lf 983107) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 123159127523406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 1004413778718703654) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 7748461254658811691028) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537319477269) (lf 7600869285471334072336) (lf 33537319477269) (lf 33537319477269)) (node (lf 70922862567481) (lf 8855446063959214129210) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925351) (lf 1062957277017636932) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 107757508788260) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 8560172053591711318066) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 117655797940248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129757137682628) (lf 882780300131205128) (lf 129757137682628) (lf 129757137682628)) (node (lf 1639371844329750628) (lf 6789203534629336137736) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9731940485) (lf 3383707) (lf 8560235113882099269700) (lf 9731940485)) (node (lf 6863008549520194945170) (lf 131953073193006) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577650899) (lf 1004418175557320724) (lf 16577650899) (lf 16577650899)) (node (lf 13724936103172049240116) (lf 828739302619283468) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 810733704834072708) (lf 963875884313002048) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 138554572243056) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305051) (lf 1062942977796333610) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 8117450179329202356244) (lf 2105591) (lf 2105591))) (node (node (lf 8117288054694580748428) (lf 8855337954478412857360) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369543813) (lf 8855446067257749012544) (lf 15369543813) (lf 15369543813)) (node (lf 827429) (lf 118753631862864) (lf 827429) (lf 827429)) (node (lf 3277083) (lf 990910671452045348) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3539287) (lf 7969876246530466807864) (lf 1368199)) (node (lf 12550791339) (lf 123155772080156) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192783) (lf 666609717040283660) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 882780298319200264) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956871) (lf 286744) (lf 1044956066809086032) (lf 9731956871)) (node (lf 3825639461) (lf 109963377180726) (lf 3825639461) (lf 3825639461)) (node (lf 8120967257) (lf 105015708942372) (lf 8120967257) (lf 8120967257)) (node (lf 8658034793) (lf 990868890010124300) (lf 8658034793) (lf 8658034793))) (node (node (lf 48929945346069) (lf 864770297587499024) (lf 48929945346069) (lf 48929945346069)) (node (lf 102816351084699) (lf 7600923348458071916596) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 1062954527768805432) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 91264834125860) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 1080943083460100112) (lf 1319055) (lf 1319055)) (node (lf 48933703852101) (lf 8855446071655795523656) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958119) (lf 1062964968028889170) (lf 1958119) (lf 1958119)) (node (lf 3326245) (lf 1062940778772791334) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3277113) (lf 93463857561642) (lf 155655)) (node (lf 4362346513) (lf 16912449560) (lf 4362346513) (lf 4362346513)) (node (lf 128106595131529) (lf 9298140915524447191126) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 7969624018563054534664) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 3309929) (lf 945863679390810172) (lf 1006739467)) (node (lf 11745452175) (lf 8265006121918684200988) (lf 11745452175) (lf 11745452175)) (node (lf 119861130453138) (lf 1004421473555382284) (lf 119861130453138) (lf 119861130453138)) (node (lf 13577380161132323242088) (lf 8117540244724680163336) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422724115) (lf 12214362166) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258007) (lf 123158187999296) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357961242) (lf 122610311200804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 7748380189865518874644) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 109960827043856) (lf 10537361555) (lf 10537361555)) (node (lf 11658900736126696767516) (lf 8265006136212335362102) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 876645) (lf 122608700489796) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 990893079265738788) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 828760191998033970) (lf 1409359877)) (node (lf 1466531) (lf 1135012667535654936) (lf 1466531) (lf 1466531)) (node (lf 129207314768011) (lf 118760074371160) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726059) (lf 972852292208590856) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 1062968266563715132) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 8855446047466539712540) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241689621) (lf 105013293056020) (lf 6241689621) (lf 6241689621)) (node (lf 16577880275) (lf 972854491231846412) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946329107) (lf 1008905283517022260) (lf 1946329107) (lf 1946329107)) (node (lf 35737953558581) (lf 123159664394326) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 990896932522786854) (lf 1810525) (lf 1810525)) (node (lf 140754468946156) (lf 8707691946493453205524) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 51131384569877) (lf 7084369458605781860368) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568800) (lf 7600959383852160712768) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925283) (lf 122609103142986) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 1044942872669356068) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3211601) (lf 1062947375842721842) (lf 1105927)) (node (lf 127005875298439) (lf 123153356161048) (lf 127005875298439) (lf 127005875298439)) (node (lf 1062970471896088716) (lf 74773166686216) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484331) (lf 7748434226463977652232) (lf 16980484331) (lf 16980484331))) (node (node (lf 1187981) (lf 3506559) (lf 8560280149878373056580) (lf 1187981)) (node (lf 1482805) (lf 102266661453876) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 990873288258060308) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 8707691942095406694412) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910023) (lf 1008916278633300040) (lf 1677910023) (lf 1677910023)) (node (lf 12416630964) (lf 9297978763947629002798) (lf 12416630964) (lf 12416630964)) (node (lf 14832853149) (lf 972882534818578482) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 972858889278717972) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489035404) (lf 8043708236831480463376) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13893181575) (lf 1135012667536113728) (lf 13893181575) (lf 13893181575)) (node (lf 15906676933) (lf 127556167467088) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 7453250308979743342630) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271621) (lf 3277149) (lf 7969903268128231079992) (lf 13745036271621)) (node (lf 15772115115) (lf 6641611578635998052380) (lf 15772115115) (lf 15772115115)) (node (lf 53331750363153) (lf 860278797688422412) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449927727) (lf 972852292208787464) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222791) (lf 113260637044760) (lf 8560280157574954451026) (lf 11745222791)) (node (lf 4094074901) (lf 131953610063926) (lf 4094074901) (lf 4094074901)) (node (lf 8120901657) (lf 107758515421220) (lf 8120901657) (lf 8120901657)) (node (lf 8120901689) (lf 8560262104693537964044) (lf 8120901689) (lf 8120901689))) (node (node (lf 48932092846101) (lf 79172890460176) (lf 48932092846101) (lf 48932092846101)) (node (lf 1126004372998078634) (lf 9298023803242437673012) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 111057050353724) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 909820588183601188) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 864776894657298456) (lf 1269903) (lf 1269903)) (node (lf 48933166948361) (lf 9298239987019668127816) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892519) (lf 1004423677678944344) (lf 1892519) (lf 1892519)) (node (lf 3309863) (lf 8560172046994641551398) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1062942977796046890) (lf 1106053)) (node (lf 12953329821) (lf 927840484519739416) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 8855446081551400173658) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925227) (lf 666607515668217864) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 3244397) (lf 111056043720764) (lf 2885804043)) (node (lf 96218744414351) (lf 7600959364060951412764) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241853523) (lf 1044912086343999500) (lf 6241853523) (lf 6241853523)) (node (lf 13577380161132188991568) (lf 666609713080860684) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5570256915) (lf 14362632278) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957911) (lf 113263120072776) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 129757338239012) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615677) (lf 6789203541226405904404) (lf 8389615677) (lf 8389615677))) (node (node (lf 12550627475) (lf 123154966773776) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 8855401025763917086774) (lf 516155) (lf 516155)) (node (lf 942187) (lf 972885284470063172) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 111055640952868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 97861904072754) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 109959216431128) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13624713357) (lf 666607518017028104) (lf 13624713357) (lf 13624713357)) (node (lf 16846250155) (lf 8560036922513145774088) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3449251) (lf 7748542345840383574084) (lf 9887580933094851559428)) (node (lf 92487031301390908245950482) (lf 1134992876326813724) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 882786897200971796) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 747674509326467084) (lf 16309182643) (lf 16309182643))) (node (node (lf 3557007381) (lf 1008906383028650038) (lf 3557007381) (lf 3557007381)) (node (lf 66524816023607) (lf 123159932829786) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369947) (lf 860288695306485802) (lf 8389369947) (lf 8389369947)) (node (lf 140754468831452) (lf 945837291111677972) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 85837127663781805736280084) (lf 8264979093723850162192) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 9298059838636526469184) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1004421477716131914) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 972888576092618788) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3342673) (lf 909828284765143096) (lf 9597689991)) (node (lf 1035927981061849222) (lf 98966515908636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920488879407095822) (lf 1004418174752014344) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16980517101) (lf 7231952413996934955016) (lf 16980517101) (lf 16980517101))) (node (node (lf 1286285) (lf 1335363) (lf 1044946171204337738) (lf 1286285)) (node (lf 33538661834789) (lf 117659824472116) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401625) (lf 1062954525352886292) (lf 5973401625) (lf 5973401625)) (node (lf 16577880279) (lf 972854491232043020) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 1080987066810892384) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 7379517383576880857140) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 909832140437930040) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 7969939277134040809492) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 9298086833846011674640) (lf 221207) (lf 221207)) (node (lf 15503909071) (lf 927851482454802504) (lf 15503909071) (lf 15503909071)) (node (lf 7986815079) (lf 972892981051457618) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 7231952430489609371686) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205143286557491204) (lf 3408225) (lf 990893079265935416) (lf 9740205143286557491204)) (node (lf 1941675) (lf 7379508363183486566428) (lf 1941675) (lf 1941675)) (node (lf 12396644407632502259728) (lf 801717705861644300) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175194319) (lf 882780299124572168) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 10940022812) (lf 1187857) (lf 1187857)) (node (lf 12349513906) (lf 109963645616186) (lf 12349513906) (lf 12349513906)) (node (lf 66526426767385) (lf 5369225252) (lf 66526426767385) (lf 66526426767385)) (node (lf 8389615707) (lf 801722100888141844) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107210772) (lf 7084252365015470014480) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738222026805) (lf 9298059832039456702516) (lf 35738222026805) (lf 35738222026805)) (node (lf 106390194929471084095537184) (lf 115455096930364) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050849) (lf 828760191729549348) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564823) (lf 11677319192) (lf 1564823) (lf 1564823)) (node (lf 57729796874249) (lf 9298122896727891165262) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 1062968266563772504) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244331) (lf 801734196187250730) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 909820588586516522) (lf 1138823)) (node (lf 1008911880453062800) (lf 1135006070465789976) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291233317385788735498) (lf 9298239996915272777818) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 7969660047360073564168) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3285391) (lf 120952453726268) (lf 10403029131)) (node (lf 1974447) (lf 9298059818845317169180) (lf 1974447) (lf 1974447)) (node (lf 761939) (lf 81370236092436) (lf 761939) (lf 761939)) (node (lf 17248952553) (lf 666609716033650700) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013707411) (lf 16107462768) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 131954818023496) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855819) (lf 105014501015590) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389501021) (lf 828743699323617300) (lf 8389501021) (lf 8389501021))) (node (node (lf 14698373275) (lf 6641611572038928285712) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 8855301948771138011194) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 990899676537126980) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 120952453562404) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 1062947375842558002) (lf 4630814725)) (node (lf 56628540203047) (lf 113257751363608) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906611397) (lf 860278797419986952) (lf 15906611397) (lf 15906611397)) (node (lf 68727060930667) (lf 7453250292487068925960) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1206980094371930116) (lf 3391869) (lf 1044942872669454404) (lf 1206980094371930116)) (node (lf 133602945179827) (lf 105564793733166) (lf 133602945179827) (lf 133602945179827)) (node (lf 14564384979) (lf 81370236452884) (lf 14564384979) (lf 14564384979)) (node (lf 8389599285) (lf 7231925394598193938444) (lf 8389599285) (lf 8389599285))) (node (node (lf 810733704834072708) (lf 981886984287633466) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279119897) (lf 131956428636256) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321693) (lf 93464864358442) (lf 6510321693) (lf 6510321693)) (node (lf 974959) (lf 1062930883168141332) (lf 974959) (lf 974959))) (node (node (lf 88521223348365) (lf 7600959357463881646096) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940559313576148996) (lf 8855365002464456196160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893029) (lf 1062960569982378058) (lf 893029) (lf 893029)) (node (lf 3424537) (lf 127550328799268) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 1044936275599523896) (lf 11208351879)) (node (lf 10994520702000933650442) (lf 109961632350236) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1071978770998050958) (lf 1004423672310235144) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1941733) (lf 7969822176946659196936) (lf 1941733) (lf 1941733))) (node (node (lf 3154239499) (lf 837759150552727568) (lf 1062964968028782672) (lf 3154239499)) (node (lf 3557187605) (lf 12080578612) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882121) (lf 105014769303588) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577650871) (lf 7748515293456293724172) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 702640708586242064) (lf 14429642887) (lf 14429642887)) (node (lf 67623924949035) (lf 9297978767246163886132) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 972882535221231672) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 8560262109091584475156) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778263) (lf 9298140877041540218896) (lf 778263) (lf 778263)) (node (lf 126457663258758) (lf 8265123239698251857992) (lf 126457663258758) (lf 126457663258758)) (node (lf 16040927463) (lf 990907373118521426) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 882796790993616934) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110510650499205) (lf 3514795) (lf 8117540271112959230008) (lf 110510650499205)) (node (lf 1433647) (lf 8855247889082935050268) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 882782499154460684) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 909801896888844296) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512728588) (lf 927831143905607708) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12349513876) (lf 123157785346106) (lf 12349513876) (lf 12349513876)) (node (lf 15034163414) (lf 115461539381284) (lf 15034163414) (lf 15034163414)) (node (lf 16980599027) (lf 81369229459476) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 8264843985735028801552) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 9298122882434240004148) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890961569) (lf 127550328660028) (lf 123709890961569) (lf 123709890961569)) (node (lf 17248821441) (lf 972875381952888868) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 12885426200) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 8855446074954330406990) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960349040712) (lf 1062972122370768988) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506479) (lf 7453313361573549899818) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 8707691958588081111082) (lf 286725)) (node (lf 2214797329) (lf 15033171992) (lf 2214797329) (lf 2214797329)) (node (lf 15638012041) (lf 1135020364117508174) (lf 15638012041) (lf 15638012041)) (node (lf 132506789388489) (lf 630578718649188360) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 109960827576454) (lf 3342691) (lf 8707908139066776682552) (lf 109960827576454)) (node (lf 11142328850567594852366) (lf 837755300651417628) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410953375891) (lf 945832893937762316) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129856946281) (lf 990866690986868744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805715081) (lf 12080144436) (lf 10805715081) (lf 10805715081)) (node (lf 65424767508519) (lf 113262583201856) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 122610042732580) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 747678906030800916) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 100065222246416) (lf 3959644179) (lf 3959644179)) (node (lf 68723570810909) (lf 9298167918430513791028) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564941984) (lf 107757508788287) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 101160438923300) (lf 3219847) (lf 3219847)))) (node (node (node (lf 729663413244969092) (lf 3506497) (lf 1044928579018293290) (lf 729663413244969092)) (node (lf 417827) (lf 1135009369000722456) (lf 417827) (lf 417827)) (node (lf 14698504331) (lf 122605479125012) (lf 14698504331) (lf 14698504331)) (node (lf 16040960235) (lf 882780298319003656) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3506545) (lf 1044950569250865212) (lf 11476885643)) (node (lf 1466419) (lf 8855419025868775440412) (lf 1466419) (lf 1466419)) (node (lf 729157) (lf 860285395295158292) (lf 729157) (lf 729157)) (node (lf 7986896947) (lf 882782497342259212) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 16912449571) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 131955220676686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 105014501179430) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 7969822183543728963604) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537319477261) (lf 8264952072126085890064) (lf 33537319477261) (lf 33537319477261)) (node (lf 11806208975238779568160) (lf 9298167921729048674362) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 1062957271447494724) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 945863679390810148) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 909824986633027634) (lf 13221601413)) (node (lf 100617059360903) (lf 1008926169741606936) (lf 100617059360903) (lf 100617059360903)) (node (lf 120959836651660) (lf 909801897895477256) (lf 120959836651660) (lf 120959836651660)) (node (lf 1639378441600868458) (lf 801715504489578504) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731940485) (lf 3408255) (lf 8117540277710028996676) (lf 9731940485)) (node (lf 8929043885775664726162) (lf 11677925422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134423) (lf 972882532805312532) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 7969822179145682452492) (lf 2023543) (lf 2023543))) (node (node (lf 98966516703364) (lf 1008911880586788928) (lf 98966516703364) (lf 98966516703364)) (node (lf 105565532897460) (lf 16912449656) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103322218715) (lf 122607492366386) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 8560172037099036901396) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489084564) (lf 900799098364952592) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125357748953220) (lf 1008911877701107776) (lf 125357748953220) (lf 125357748953220)) (node (lf 6778560549) (lf 122610042732624) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 1062977062656868388) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3359067) (lf 8560172056890246201400) (lf 1122313)) (node (lf 11745452171) (lf 131951865233436) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412305) (lf 105012755988492) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 909801896486076424) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 1335320) (lf 1062970465587003472) (lf 13892722831)) (node (lf 3825639445) (lf 113261912113206) (lf 3825639445) (lf 3825639445)) (node (lf 6510288921) (lf 12818284580) (lf 6510288921) (lf 6510288921)) (node (lf 8658034745) (lf 1044912086343876620) (lf 8658034745) (lf 8658034745))) (node (node (lf 31337759301641) (lf 900799095143333904) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260109995) (lf 8265006135112823734324) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 107764957872188) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 828755793682972708) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 9298239956233342550032) (lf 1564833) (lf 1564833)) (node (lf 57729796874309) (lf 1008916275747618888) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1062972121699680338) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 882796791798988838) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 972870983906459690) (lf 155659)) (node (lf 6509830161) (lf 819754091852234776) (lf 6509830161) (lf 6509830161)) (node (lf 128107668906121) (lf 8855446079352376918102) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541542600) (lf 8117197971152999383048) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1812045835) (lf 3342697) (lf 972885277557686332) (lf 1812045835)) (node (lf 16040452267) (lf 8855301932278463594524) (lf 16040452267) (lf 16040452267)) (node (lf 133055269986450) (lf 990868890211549196) (lf 133055269986450) (lf 133055269986450)) (node (lf 13577312605488510992464) (lf 8560262102494514708488) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5570207763) (lf 12483584058) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 131954281152576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357895706) (lf 127556167467044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 6789167512429386874900) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 113259361976336) (lf 10537361547) (lf 10537361547)) (node (lf 11658900734477227950108) (lf 864791192066850870) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 942181) (lf 945863686705791044) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 1044936275599491108) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 7231952437086679138354) (lf 2483101701)) (node (lf 1315079680977813508) (lf 963880277192015896) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1053962173398212746) (lf 120959097626716) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943819) (lf 1044909887320260616) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3252619) (lf 1044956066809086012) (lf 1155085)) (node (lf 63225878437907) (lf 1008892086491807772) (lf 63225878437907) (lf 63225878437907)) (node (lf 761877) (lf 81370236289044) (lf 761877) (lf 761877)) (node (lf 16577880243) (lf 1044912086343516172) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 1080962877555081268) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 131955757547606) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321755) (lf 1044940128051331110) (lf 6510321755) (lf 6510321755)) (node (lf 140754468946140) (lf 882786895388966932) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 51131384569869) (lf 819734305072136208) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526433) (lf 8265042170506912530496) (lf 12953526433) (lf 12953526433)) (node (lf 1990819) (lf 945866978798223434) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 1062957271447273508) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 8117513246216660074546) (lf 1006706695)) (node (lf 819750800901554310) (lf 131949449314328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129757137633420) (lf 122604673957896) (lf 129757137633420) (lf 129757137633420)) (node (lf 16980484331) (lf 7969795155348894924808) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246853) (lf 3539327) (lf 8707908145663846449220) (lf 10537246853)) (node (lf 33538930286643) (lf 105565196386356) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510288983) (lf 1004423673115541524) (lf 6510288983) (lf 6510288983)) (node (lf 7986896951) (lf 882782497342455820) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691192343) (lf 113260637388878) (lf 3691192343) (lf 3691192343)) (node (lf 12886417590) (lf 9297996778346138517550) (lf 12886417590) (lf 12886417590)) (node (lf 139103053766813) (lf 1062947375842844722) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 990873288056635412) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 8265069165716397735952) (lf 270359) (lf 270359)) (node (lf 15503909065) (lf 8043708267617806041160) (lf 15503909065) (lf 15503909065)) (node (lf 129757943210180) (lf 129749620490303) (lf 129757943210180) (lf 129757943210180)) (node (lf 3522845) (lf 801731997163995174) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852274697) (lf 3342685) (lf 8117477220718175928376) (lf 40133852274697)) (node (lf 15771984011) (lf 6715425576528734748700) (lf 15771984011) (lf 15771984011)) (node (lf 62127843385361) (lf 860280996711710732) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449731119) (lf 990866690986704904) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 123156241842200) (lf 8560280160873489334360) (lf 13892706439)) (node (lf 3557072917) (lf 12214796342) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769417) (lf 122608700391460) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 8707836057283482812428) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48932092846089) (lf 85771570872336) (lf 48932092846089) (lf 48932092846089)) (node (lf 1126004372998078618) (lf 7600959377255090946100) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555800657) (lf 5369225276) (lf 53332555800657) (lf 53332555800657)) (node (lf 8657969217) (lf 93463857414180) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 1008892084880637976) (lf 1564827) (lf 1564827)) (node (lf 57729259970569) (lf 1135017065582624840) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1044953867785855064) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 972868784883367974) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3244349) (lf 7453367404769078444074) (lf 1138821)) (node (lf 15100813469) (lf 1008905279020367896) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 1008926171352268890) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449976939) (lf 7231790284410349322248) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885902347) (lf 3260781) (lf 1044946171204288572) (lf 2885902347)) (node (lf 8781505959233624260750) (lf 8043681221830785957916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 729171) (lf 1062954524816015372) (lf 729171) (lf 729171)) (node (lf 132507192107241) (lf 6789068428839538032652) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570453523) (lf 14631067738) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 117661166649416) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 860280998456541222) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732019261) (lf 801722101559345172) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698111123) (lf 131951059927056) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 1008906380142968886) (lf 516151) (lf 516151)) (node (lf 942147) (lf 972885278027612228) (lf 942147) (lf 942147)) (node (lf 3178761) (lf 5369200676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 972875381952970802) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 963883575726948376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906611403) (lf 1004384089891045384) (lf 15906611403) (lf 15906611403)) (node (lf 15772246187) (lf 6789167505832317108232) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206973497100812292) (lf 3506553) (lf 945863679390908484) (lf 1206973497100812292)) (node (lf 92487031319405306755432466) (lf 98967723868206) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12617996333166656897046) (lf 1004410478975811604) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1126035163082014898) (lf 7969741114352389636108) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 83417800140907063963435012) (lf 1080963977066709046) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 131956025983066) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869853) (lf 122606955495466) (lf 6241869853) (lf 6241869853)) (node (lf 1056879) (lf 972858889278554132) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280076) (lf 7379562399781945344016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 7896134310629814681664) (lf 614467) (lf 614467)) (node (lf 860261) (lf 990902975072010314) (lf 860261) (lf 860261)) (node (lf 3293461) (lf 115454224498724) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 101160438956088) (lf 10134560903)) (node (lf 1400875) (lf 100066027552796) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 972852292678778888) (lf 16040714443) (lf 16040714443)) (node (lf 16980517101) (lf 7453313342881852227592) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 105564055560256) (lf 1062960569982255178) (lf 1171471)) (node (lf 4094074931) (lf 119858847760436) (lf 4094074931) (lf 4094074931)) (node (lf 53332287348809) (lf 1062930883168428052) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880247) (lf 990868890009960460) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 123156242038880) (lf 12282159251) (lf 12282159251)) (node (lf 33539064422427) (lf 8264961099116549947444) (lf 33539064422427) (lf 33539064422427)) (node (lf 16980353181) (lf 105015709139000) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 8117513229723985657876) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 8265123208911926280208) (lf 221199) (lf 221199)) (node (lf 14430101639) (lf 9298086864632337252424) (lf 14430101639) (lf 14430101639)) (node (lf 7047274535) (lf 972892974609006674) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 828753596270444582) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205143287027277830) (lf 3440993) (lf 1044936275599687736) (lf 9740205143287027277830)) (node (lf 15906201741) (lf 7600869292068403839004) (lf 15906201741) (lf 15906201741)) (node (lf 12396716465226540187664) (lf 860288693293219852) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194287) (lf 7748515291257270468616) (lf 16175194287) (lf 16175194287))) (node (node (lf 9346855575561) (lf 10469531676) (lf 9346855575561) (lf 9346855575561)) (node (lf 101167217918100) (lf 113262180548666) (lf 101167217918100) (lf 101167217918100)) (node (lf 123709622509769) (lf 12818448420) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389615675) (lf 828743699055018004) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252196339615170568) (lf 7379400270195359711248) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738222026781) (lf 8265069185507607035956) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 122609640030268) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050817) (lf 97860561813540) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564815) (lf 12080021528) (lf 1564815) (lf 1564815)) (node (lf 57730333745161) (lf 8265123242996786741326) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642313) (lf 1062972122102333528) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309867) (lf 801734197529428010) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 8560199070791429079082) (lf 1204359)) (node (lf 1335331) (lf 864791188308672536) (lf 1335331) (lf 1335331)) (node (lf 14698537163) (lf 1135026961187274842) (lf 14698537163) (lf 14698537163)) (node (lf 7449960491) (lf 8117233999950018412552) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 3375473) (lf 127550328799292) (lf 11476770955)) (node (lf 1581201) (lf 8265069172313467502620) (lf 1581201) (lf 1581201)) (node (lf 680005) (lf 122605478903828) (lf 680005) (lf 680005)) (node (lf 1153054011731837160) (lf 7748299120674179547148) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161191059) (lf 16107044931) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 13422755912) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 882810541465698342) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389500989) (lf 7231952420594004721684) (lf 8389500989) (lf 8389500989))) (node (node (lf 8043618171440365453450) (lf 6715425569931664982032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 864793391090106426) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1004423676336767044) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 127550328635428) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3260747) (lf 7453367409167124955186) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 1135020364117164056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14832672909) (lf 860285394489851912) (lf 14832672909) (lf 14832672909)) (node (lf 68727060930661) (lf 765686708812726280) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940491) (lf 3416479) (lf 1062957271447371844) (lf 9731940491)) (node (lf 102816485367955) (lf 109962840309806) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415315) (lf 122605479264276) (lf 135804250415315) (lf 135804250415315)) (node (lf 991333) (lf 801717704855011340) (lf 991333) (lf 991333))) (node (node (lf 85771907383428) (lf 1008908582051905594) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023577) (lf 15033368672) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057693) (lf 972882534281707562) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 882786896194338836) (lf 974943) (lf 974943))) (node (node (lf 121506840682645) (lf 7896107262643771342864) (lf 121506840682645) (lf 121506840682645)) (node (lf 15369576645) (lf 9298086860234290741312) (lf 15369576645) (lf 15369576645)) (node (lf 7315693637) (lf 115461539381328) (lf 7315693637) (lf 7315693637)) (node (lf 3473689) (lf 129749620490276) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1171591) (lf 3408215) (lf 1062950674377441336) (lf 1171591)) (node (lf 10994736881380318601250) (lf 113260167282716) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 53331750412361) (lf 1044940126038065160) (lf 53331750412361) (lf 53331750412361)) (node (lf 2072813) (lf 8117396129536604045320) (lf 2072813) (lf 2072813))) (node (node (lf 3154239495) (lf 864780748316999696) (lf 990910671452045392) (lf 3154239495)) (node (lf 33538930286629) (lf 138550545711156) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106505241) (lf 122606955348004) (lf 48934106505241) (lf 48934106505241)) (node (lf 1112522164304265398) (lf 909804095912099852) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429905047) (lf 9663873040) (lf 14429905047) (lf 14429905047)) (node (lf 67623924883483) (lf 8264979113515059462196) (lf 67623924883483) (lf 67623924883483)) (node (lf 778331) (lf 1004421476508172344) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 8707836061681529323540) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 8855446040869469945872) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 126458200129670) (lf 8855419050058031251528) (lf 126458200129670) (lf 126458200129670)) (node (lf 16577798375) (lf 1004423677276291154) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 909818389160493094) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79174032212100) (lf 3539297) (lf 8560262128882793775160) (lf 79174032212100)) (node (lf 25841409253391) (lf 9297969746852769595420) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107619411) (lf 909832137485139980) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 7969903241739952013320) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512728584) (lf 981874339434151964) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1499191) (lf 131953878499386) (lf 1499191) (lf 1499191)) (node (lf 14564376776) (lf 115455096930340) (lf 14564376776) (lf 14564376776)) (node (lf 16980599019) (lf 945837291111481364) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378259) (lf 8855139796094808195088) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860061) (lf 8265123228703135580212) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474209) (lf 127550328922172) (lf 141302345474209) (lf 141302345474209)) (node (lf 1157563658807279808) (lf 990889780730806308) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 2214830105) (lf 13422362648) (lf 2214830105) (lf 2214830105)) (node (lf 15638012101) (lf 1008919574282502222) (lf 15638012101) (lf 15638012101)) (node (lf 13282196222757368004680) (lf 1062977062656868447) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522863) (lf 828755795293700138) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p32324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45e61899102a2e7207c8b4c8c50ff1458e0f381f7021145862ae85770366455e43a9127917e1f22422d12710891bf637f86fd0b6145561148252a20708a4881515387360eca39ac56b01e21cd28a6c55d0422450c2bb9149904e21ee43e887aa28708441d651418df606241b0513f873a1c2c6aec6710eb9073635a8129058d072e0e581e1039922562cd917d0c9108d62dd82348f330654013479184661e2e03987878fba1e0e45d8798846f16cc11b907f0b963e2c8328221007a455482c87df0f16225411b907f0b9641942e490810b661c7c32487830c3641b22ccd1531f1508de11b8e5d0f0e166483687910b9a42042d98f8b04661f7c3c588950c3635743c885cd22c242026aed1430c851e4611b8e5d1f161e1c2d98233046e397483283ef0f0e166483683b70b661f8c3c888330779222e381875c8f0f00bc7c545998b6616641da90650b9a3e2c6ae90808b3316cc2cc90650b9a3e2c840823320e61a2c11b8e5d07ea16cc3ee87df0f0e1e2c4458895206317f4793c5910c893576218907d20e61c74345823310b3191c41dd15b0fbd166611b8e5d07de166441987910fc616cc7c5822122a91fc642e88c50f711e0e25884ab093e3c9c83e907b023e21622ccc5b30779165e01580fb016d08de2d185a10b3a35748b4801d0046022c11b85950b321a8c352907b206220ec83285cd1f1642042cb906d015602848008ec7006a455c3ed87830fe2098c8bc8353059610041ef84c7098a0c9a2cbd169107641942e69081046e1a8c83d85970b2a022c01185b30b42124483985050d16106c88b8644907720ec255907c907745a4011883b10b241b241dd169046e1a8c83d85970b2a022c01185b30b42453489f882d0f0620ec20d85050921357e13c8ec690b3168424f9148846f450484085cd20ca0ed47c5822122d2022c011801d0b6616746af914d227e20b43c1883b110208dc76380a1013e41b480086250b36106c20c85d70a0a11447ec83e10b4616842ce8255092244e211bc5b322d21734832914d227e20cc3c887e310621e2c3d28f8b22c608840458023002e02ec89d82370342216479351418c7645a42f785cf22e610048a0517d912222e444051418c3645028b9d17320d945e68b4906d0156400430e8221011600742d1859d04c209f41295173a2d217bc31d85cf003a1674200842307b945a67c5917d1e4e00e402d9173044216cc11a87df0f1622548b490650b9a4204257917920f945f602d85a31f1645cc8b490650086009c08582210b66167c08e90310d4a08c43ed878310020adc1a9917d200209c48bf828b1fb145fe02d8f8b22e6168c8b490650086009c08e903104421a942d985cd210208c43ed8783023e41ec24e907d11020ee42eb859b0c3610c4836517d9f16088402d85a322e645a48328043004e047481886a5021616cc2e6908104621f6c3c18801056a0bfc08f907b11020ee42ce861d0b36175c12a8fd884630884118517b844200d411b5179886241cc83691778d1645d630d8644a2e7168c17782db1e4e40c40209171823a009a8b4d169008245be2588f26a2d3016c2d19169004d45b6110916b85d608da8b4c4b11e4e127c08f907aa2cf187432251658e3e191a8b1c5cd1f1600f483251618e3e41628afc3bd0c924576418915b915e22528a2d1450fe145361f1914ca2b320cc3c887e30465455e11085b322ab08dc8a9c2eb20b1454636e815f0649453e1f3907ea29b12c4255849f1e4e41f483d85a1004612440cd848f0b3a007400b8d5d1abe0f7426380eb03f606fc09f514b844208da8a4d07b0a2212428a3c83b228b22e441651438d1641ca8a0c5cd2102172c83f85b30b3a022c1db90730d16450432291170831450600e845107b944fe1da84b11e4e008c00b83bd095600dc83e8ec7227b070409f513b8b8a0bbc11b51398dba057c2655137840a077c2ba87d1118a21ca3dac7e1113a1ed289ac83b11721e8245bc1ab0179103e0bc86f1028f1f0443e88b68283103c0434089828e00640a040878112005404351338aca1622325c5e30632018412a46478c96163432351318c361922897c409078d44b62c885fca243046c08c81fa8fcf17fc89087e68e6b1a0422e47338e661d0c39a47ef8ad611723cac7950fdd44ae32286850c1944a63a086931186449e462889ea24b22e441d5123823a050a890c8b91111447e30e861b1ed9447645c87f090b30b340a24007800e000c30e82608f1b1e3442c511b8f0e222a402c78d100944663249117907622e444847e991761fa288ac02f00563aa2889c11d028921063c888408fe71fa445d87f2a22322e43f348039006443e45787f4a21b047c0a2510b90f2442645287ae82bb05640ae8026a20f056c0ab8026a20b036407f510380ca09525c7c567083e11721d5c3930755288e178811d058d287e5118b8f067a0cc450f4b8f94462e3c1978a2a94470cec19683391445133e27384e5099e2912880c1e303d6072287ec1e503da072287dc3f1212508ce11082329eeb3dd487e90faa1ff1d2c3a1826b06e13dd61708f74a1fb0b4c1728f76a1f743ec7bac2d705d63dd287dcf8105b640b287cd05d0d16417a87bd0f709ca134c60450f7982e133c60550f5808a051274ad0f521ee00ac0178e94a1ef43d470880351c0143d601680330072380a879c2110751) (ReplayFast.packedGroup 6 0xeb61c983ac850f0e64143425f844a097a131c22504c509861128260883b0edc20e486b841a44122bbc55d0aed090e11182428483088c120423f844608fa122c22304890a261cc828888330edc20c430f872e0c3a142c39905090976112825c856f089c15b42b3844e0aca415c39321e50ea61c983a8874f0e4c1d343bd876a0ef2241c3b90905143e2af850e88a7158c229450b8abe142a3e8c82b0fa120a64158828902b20ac40a47ff90561ffa3e1c82b0f851ece41587b283bf21f40ef47cd90fa1f32424c87d1091207643e886a8f6321f43d847c190fa1f02009c81d0025206e40e881a8fcb20743f247a9903a1ea23cfc81d0f3d1e3e438878e90a721c442947a790e21e9a451c8a51145211e4528846906f229441b47fb914a1fea42dc8b510b5218645a8860913b22fc45e4869917e21a2408c8bf10211f6646287d88f2723143c94867918a219a42ec8c510b9203e462880e900f2314403418b913a062a455c89d115521b644e886c9033227440c480d913a2032427c8af109d205e45788168f4b22bc3d2484d917621322cdc8b90b351e0645c878090af22e442b474191961d02461c8cf0e81221e4638740910b23343a0488191921d023ecc8c30e81166e440859a8faf221c2cd47d5910a166a0efc7d703bd1f4e3ea81de8fa31f640ef47c58fa6077a3c9c7d103bd062e3e2818a80271e4c009478f8f1e004a3c4c78900251e163c280128f031e0400947c9840a15742bb8875117e1f240c181b50dee21cc462880f05ba0d828b5c2210b7a45aa1b0c39506c10d8e1ca83628a1b157c28644b98ac212e225bc561096d12ee2b084ba88ab158c22a4417876e105a20dc3b7083510561db84148aeb15742ba45718aba15c22b9c55d0ae547b610891eca3bb0e748ee45898aca16221d9c39b076546fe11591bea3630e748d851798bda45e28cbc20f232d450e3b89142a34b18948d2424b81da092a249c6b5092547fe2e0917aa2830e548a0512f8b9644ba14bc3a1052d148e2b38522944708b45114323873e0c8a193c39f064d0ca61cf832886e70e741b9436d873a0db21b5c39d06d50956114825484a308a412842c5845a0b12163c22d058d093e114824e899715a42654321873e0c82192c39f06490b2e11682ca859308b41644271845609c22c2c5650b0947f633a8b8e8a57159c29545278ace149a292c5670a4914a62b385288b0715942c145818aca16022c3c5650b0d44e62b49138839b08b40e65151873e4542325c2290c9547ee02091b9027947e60ba91f790ee1ef645a87bca3eb1a2c7c342538bda094a431c87d10c5202645a8808a3e709941b551f18322070a8f7c0650bda0f82074c0ed01d2009a8f6c55d0ee215d287fc19921fd479e3b884e70a7a04c470f915723cd47ae8f584970952129c7a051e986ee47a28f5d1eb0946127c7a151eb9eaa12c48604f0d960a27fc1998ae49e133c2478684b11fd13c26251849f1e1147a629e91c0a3cf080c1bb91e5830606d28f1c4a32185431625884a32189217e3b4856123be11fc4338869118a22fc439885f1106073c25c51e18b92183a3e7c82b0f9d470610891c0a3bf062437d847f0a194776381836c8af315742bc51db80860f1a8ecc5690aca13e28ebc5e30c1d475627684e509a6290a7aed0c91eba12b487751d38ce619c42d851cf90ee22ce45a88b29c3f1574102853d0ae9383e70789fd066a27e2707c33f066e2b8a700d1cf1c1e06b40d78e009c1f387c0d48e0ea3a3178c30551cf9c2a381c0d58e6ea39b01648e5c04100fd47261bb8b00a3871ad48e151bda37a282a8e3c18f0182070a8e2c7730cae1cb28e1c129091d47062ae87710aea45241d551bf8c6e16c21b7c39d06dd46f6588833315dd43de26790f708fe30428ddc11f092146e600f807e892b125468651b78ad2159427e44959a02125468351b58ace15a424545eb8bd6179c3ae42b5844e0ad28d9c11f091d46c6381836e9abb1dcc6ae43b38eee0eca8d7c88d0f3b21c43ce51ad808202128d5c5e107b946a611485e304a11e5606c82888bb7176c353830b0b36090c3ca888686e30e741b851a7873a1c0c1b84b6b8322072233fc67f0cf616c25adc2250122098a2c4c7790b11287e27a8bd889bf138426d84df17cd283e50f8a0f14362d4c19f8b5a94370ccc19b8b6a941f287c50d8a0f066a284a8d2c2250132098a419c87110651ede43887b6a3471a7434c875ca34316942d3870ea20717b4881519f826a06d28cec7530e9e1d34124832903e60a5a125c7530e9e092c14b488389ca15d222ec56501ce11723fcc39b0efa086c1d947f58efa161a3f5c7770e611ebe238820f0eda1574334839901b20d4c4398879118a22943e887f911861ebc451919b051203f407f86910d26095c2eb8053012200ac30e85b504c61fdc3fa8871115e1e3c44187eb0026166c12181530d9e077c3a0817d0de60dc28cdc6690732036414351998eca0ea28cbc55d0eda11c42bb5195876a16fc1de51938b7a00bc8b651918122165a8c7c5bd0e3e19228c6d11d0fb5462e2b5856907c1461e3be9186a31302641304801917220028c3c565043616228c2c0e70211460e2e285bd1f5d124e094849286230e5c18851818f0620ba8a1c393228545fe01883bca2fb017c07883e09fef08941138ff684a708a4032829304a5)) (q (ReplayFast.packedGroup 6 0x4c560e1843f038d4bce254843f1a5610c463684091a4e348c97980930b2e30f2989c39f07360d3a988c39d073e4bf609486b5059544be024912e9a2f187497e8d16a61f0d54579530da2b6190a985d307045d4c26001800504c6200c15b53078fc61e9c05b5305a3fe1f7c8ad85c10c894c0e1bb8b60a60349cc05d52ff812202ea97ec39d0742185430d82710156348a97dc35516b718745ad52f98f4a1f7a97bc1c121e929c65398a7106f229fa97ac4bd23654bbe25e8403259f17841ef4d19823e050a5f2c40b23b50d1e1cf8347259e34645f28acaa59f336c1cf839b259e0d1c68e839f07362d4c1ce8b510ea61d2c1aa837906ee345c5ae8a6f04ea155c3984a1b881a4bca1a3c39f07360d1c50d4d1b8fca452a50dd2ef0736286c68d52f38b96476a50dca1b13ed4bc61cf839b068d4bbe5f28d19073e0e6c66d92cf85a20d1c68d4be5873a0e7c95c8ca105de336a5e9c6690d21271627092ce93870e5437b87d8937b27144de8bd108d2270a4dec47108ca26f24e2c9c517a6119c5f2526b8d6649aa392c6f70e494bb679182ef1f0d4bae01c822ea5d319a42378692a5cf08642c452e583d614aa229c20f01b6114c2bc52e38196084c0e452e180ea1e1c8a552df833a1c3429340e381c60394013528d8eea4a32903d20707594b760c186f706c11fd610d87f4a5b7197c39852d98db60ca296bc7630a6215da96ac21922654b4e3b892d0a503083c2339280a5a3083c2368578a59f054436584b898071f943eb4a9b854e0bea3e5c8a30f95290e235845f1541287e2328a9a89bf42bc76c81ab1e75137626f8a4d1462137452144df89be287c60844db89ca138c51a44d789ae136a5f5c5f7168d135e27884d689b7136c5ed84f3145d136e26c84db1469135e27784d71489049e093812303f527968908041027d274e0c88370938f271c4e98beb08d22f524e9c46308de300a4e3c9e513a611844e352cd83261094294527b80de49ea965c53b09ce47024f0c9e1184227942338c0293c32784238846917fd27864f0846513a548860759220a5930b3495c8f74a58f01240a148119022208290bc211242d48f637d923ca4f30cb44d746138fb249e2308c6110b3a184a962d10b01f91f4e3e980fca26f157426d8151226e15e20b8c7c50f7a05c2961c05304854b060378178a57f1bd43924813902606d295ec04101014aee0ab832088a7114c423c84710f14ae608e82c4a56b107c95a52b785920c9295ac7430e8e14a4959c1ed0fdd1f3e3e781b690271f3440952b18f7a1f123e4c53f0f914abe0c38360a55b00dc1de92ab816e4aa63d48834a54f098c029878f0fed4a9688d882ea5471d4c39852a189ce47b294fc21724a52dae06a8b6aa53b016c8d6529b8e1609b41b852998082441401352979e6e12c4847516da2da15d294ac7bd10460eb2914c701245149de10284e7026249dc70f5293a242050a948c1930a92072225bc15108fe12da947c86110ed4a362a88586a51704c40d9528990d221d2943c2170aa6494a942c3ab036e4a0e3e68826a503036c07e45558eea155293fc4a302e949560c19254a4fb06340c78026a4ab0dfc92a527b829e05e241cc19303911ece3d988388fa744243e95279913e1a4293bd1f702f549d63a2874d0e6149ce3d4889aa4e3035432f8b6b03921cc40c786ff24df09c413d526d8daa1d72935c6af0eb919be3378286a4d317fc933d11b0fb92106413887b0af11f5642087d4a4cb00dc05d526380b60202930c63504e1497e38085470e6149763c0925b8fb6452a91ac3852469496606c80fca4af14fc3b18576a4ab1bdc1b152538ef2161a928c765113b0eac392889d1041493e4248884a49b01bc07f52138422484a904d2090d2145fe3b6917f232d492e2098452a4931dd42a8920ca48f1f9441a410180de13c4080910b0af149168b487aaa487441c19352418e1a14aa91fc13102e91b4e36981550975230623892128f9f1f3c460523d8312143a91dc05922a948e633b869ea46f178c8aa52358eca0eaa905d20b02e548ce0c98528a463128c85b522f8bda0f7a916c1ed021148ae0c285390dea143a914c41f0a51489e2e09225a3fe488e41d8648a2af08148ab5221884602b290fc41f0e69487610b85530b0d1cde0ce870d0a511a5609881b48d1f1a5439b868ea437080c90cc76f0755481e3d888268aab155490352178ee20eaa8abd19722ae06da90ac87b0ff9484e3b883ab229215da908c8a30d25483e32f80cd089d22a641488a8a41b08642c3520ba24e1eea904d1f30af1481e10b85868f831f044135205830a1bd4901c47f0a1948062bb91f390f6229a8efcd5d01fd46f614f8086a333178430751898dea14328bfc72522db227443a5161a32e457e88580fea29b085c899513b889e112420f8558a26f1e4c439510580aa015c0fd50f78b92182a879c1df110935763d988a8919f19d434f4815902a21fa466c1290d6a0b223d7c39d0f5d232e2ae913691930ed48af485f8d96217a463d1d521ed176e11185da918b08148b04791805e1e42441c769110522de01988b6917f0e4c8a648bd873a47ca45dc55f23bd22e637f8d5c8f2b0e643ca48b59c1e46f23fac5650fe922be1c99198914b0ed48bf487d8c4a4622438c03922750ac62e2916c846b088411a4227844e0ac2117c221045d) (ReplayFast.packedGroup 6 0x4e3e9b684a5271d4e4607d89c0a71f12746ec4d258ad215ac2eb8d24a71b37b4255938c9a4b47bc69253778ad215ac9bb538da6da12746c94d218ad215ac2eb91ef1a414e2e020805901094e2608e82c89a8f0b6c6a353878aca15a41f185009bdb02bc225936d1bbe4e1c6cf80490b9a0f1c24b83fd1bd94e1e05783bb088d4e16024938387fa0f1a658c1af19614e062dd917aa6ff22cc44048c7a36e231a9bec5650ad2102c27d51cfa39e1bc29bdc769119546d62b4856b00b610041ed518b8ace15ac6f8c0ab0c6e10ba6f1c7110ab1334e2b391b50ad212342d3801f2315231e9bd8cd326da378c2b285690ace13f44638df0a6f712a46f853798ad2159c249466f81c219ba9bbc40526d14dd61029373a6de15da908d21107594dc63b68471232e4dbe8f98692a4234844412536d8ad2159c9b5c11f09194da602d83daa45f1c340ce8370944b0e141bf8a24913b1d9437a889c948701949174a1f9486287c54a488b8ee6222a952d2a50bf948b60f0922ca64f024c30d9326a2574494448912aa6cf1d5434f5365844221c29b1c28b22a94d8607d80bca6bf002c05a535d812602da08ac3b9022a023c3c0535b832614aa9acc0930c3610629abc31304a94d56381872ca6a7175c961534b87ea1a2c2fe53098e9a1d14396528587b20f8402d84109c13024c30d91190831205e8a5838f102e1f7a6cdc035005e382267ec26b03320daa402c11705aa0adc633914a8b1f20142c782310fb644744008cfc900b0acc98488050fc208ba698c5c7007a08ca684c2430fd31fa43ee4cfd8566089c2ca800f04c533563b885769983171c01e914a994b1714352914b056a319e40087da8faf1014040471b84064a1204fc09f1ace12c4656409f859e32140f381ef013e31cc0e182d505f61c6a353c34704460e741d086a68e370d1c537830125e231da353c23d04761f5c3c086150317022c138409f859e321404f818b190a352416a839d04e6319c69c418b996600e46a482d518520bcc13c8da50b82452c3ed87e30fc21f7c88e88010f6e456c6cd8819065604341a3839106aa187466082b7044e097c131871b0e2e1a9c184828104fe025c4428ca503be07fc0c54cc1821a0d1c1c883550c3a097c13182b707160e3c1138643050209fc04b86a70d521dbc0d2830921e5027e17d809e994f003c15b418b86aa20641c482090eca0eb4413881f03be1f6408980970dea062a652c2cd073a0e6c6608136813f027c2588ca699371874324409f85aa326c25885c7007a32949a5809f19aa1854673d14b0fbe456c8c74c9b85aa0e74633c35515990b3e6428ceb18ce0b3c6988ce71936011424f84ab19fa342408f913c99cf04ac17d4ce1897a13fa66ec76b07590b3e6338ce10656339c17a82cf068e0c041ce839f16a20d541398cdc94df0e741cf839b16a22d4c1bb8a6ea6a34444120534f8b4e16843074d5b87c6021a660c38515e5321668b934f190a330498893130942356a660d31119814d3e6428cb32622128c6c74d9b84e634e2642d311023a321463d8d8f008a127489e8d9a9bb70de43624c85a622376c24f8c849bb704749888dda813f0e741d0809e9bb7011424f84ab227a376a6dfc49f1b7d330624f8cc0a69b00fc0828080a6970e741d0862d013d4d261d0839b05494d1e41d8644a35f01cc8d785fca68b03341524c7f86aa4c22637cc6f1a4e31fa9a1c7a1224a10629a0c3a10736458c34f82a4a67f00541e347f78fee1e9c97f533d87420e6c8b182a4a6771c7489853398e464cc299bc091012634e46938d80a66b0b948a547c590121f12636c3ef11490d1e6368346a65f0e741cf932d823a0b2a992c14702e945661cf839b116a0d3c6724d61807205a4970434b873e0e6c507834b1aa534c69788ce49a5f499c2fd409f813e09c2696c091016d34ae88d85fc9a5345641de4d27873a0e84691c637015609c268fd2670bf9347630e859a9a2f0e7c1cd88b499b7189420c4ca18b7649a411a47878f0e08ca4b1c963066a2592636c39f074230f62f68250881b37a43768d60868f4c9468f8cdb068e00d463684411a62170468b932d22324c9468f8cdb068e00d463684411a62345c0f78d270ea610d42948d23005e30f40018d2d1a56328420d85071a5210048dd85a123b50d1e9928d1f1a4e34b49978d31088210cc6368d2301260d1c3f187a7017606bc68e4347a64a347c2e68cdb068e0b341d0839b229616ec697869b054a10348b153338802476a997d3251a3e336c1a382cd265e31b421a8d23265a4cc62e0914b107644c2996cd27265a34b2997cd1719b617046938d2d068e0b348ff87df22b61924996c7231a394cae322932991361f941184d279a4e336c1a382cd264a347c21e8431087e34c46918c6d0b82345c01a91ff01264c9e3ed87e30fbe44943d3915b083202dc2348644a64b349c6958ca119b60d1c16685c7007a452c3f18833077a0f8c1f4929d18794c8e94181b4a5e7024c975c7e30f4e02ea695cd270962347c69585cd1a62345c2578d2d25d61f8c3d392f31a5e1f7c8ad8cdb0b8a4c6e34586449a5712c468f84a91a562f9461e84af1a5a10fc63692eb0fc61e9c98d5321897a4c7e02d83dea63b0264312841aa63710c46918d270126165a206c40d23b54c6604980baa5d7336c1a382cd25d54c5e3f088ab0d89))) (q (q (ReplayFast.packedGroup 6 0xf729d2d2a507794e8e0d68a6aa70f003c05d5361821a35ca9abc5a10b3a0c4c9ab801f05951e1e0178786a657170499548058d56201289bc20b226d04061038100919316fc46451778b8245da24ac0910929328e01b8ca2994b0b6c652527b80564d82229c46708a535861718d6090bf081c93d44d989b2217a3e4c37d0f9147562ee9386982347546084de3841e378a9d0c035046535ae01c8d6a91170e74445539f8b7e44c29cec5b522ed496610692589183083c46052058a6e4812441c55d11054e6e2e3939a9b3700f46cd52dd86fe4b72966c54d259948d61019234a523085c9485257840a495a914c54b245121f6112887c90571dc4415539b807a0ef2636c5b918d94e66048861d04c14e5e2d7939587a2009a950c52f25414e4e02d840523594d8e2ee85df0eb945fe2f19362939f14fc8bf43118d9a0c42423c265245d11562bb884708a926f64e789bca723064c293538f842e160a5fec7550e9e1adc8e949d18e0a27424efc06307b527460c984850a9a149a4e7c9d1139e118c2378bfc939f27444e7846113bd4e36317842ea70f189c2e485b093a311b4235845f13a14df62a68490a6f3017c0fd5377842603940fd534b8bae09023c3c78700e14c6e93582c8a5c315ac07381faa56b08240ba52a9845217b437e524f89ce14f47ad4a7394e604d40988a1294e727b40998a72a3b30dd41bb8a7a9823133c52684cf09aa30428c6cf4f05de3eea6f6c6790b61379e2a2841f256a161c0f081e50a521d3c3f74de381b211c49629196917f1dc445f4dd981b611a433384549b5b1c0c15c836f03d60c826c9c213019646126c6c21522a5361643f8829228535ce35282b491630bbc16e8ce290bb21744584d6b85c6452a438c22110e2463443e4d47805e32fa69dcd1f229534de30d918e9a3b0f8c0424d1585e2448a67dc78700e933be888879699bf0bc4669c11d008a050a665c5690ad64da265dc10500fd32c602992e0987700f46944621808e0f1a283c2250b6a34721f5cd47156507e646385670ad6141c8c58cb107d610dc3158433085e022c65d81f91a8234ec6698d37106a1ea424a41f983f2159c2b5862b085e007400b8433118e33bc66988350f5234b407a807f187507e62198437015e231c0fc856503d207c42b58067021218843d4883519a6367c6c680fb1ad607240d7897d12f21964232897e8c43159c2b5862b085e022c21b8d2d01f6372c6b98495835e02ea1f5c3eb1962327a1f5cd151962141c46383eb26da1254463918b19be0fac686862119de18742da8cfb263622643d39191199518869b6849b1a010fae8c58cdf086233bc01b85b507d6187404880370c4134566588d149a97014c3c84d47983a14cc6114cb18a0e462c6588cf3815e09ea65bc2cd011132c601a88c70b7632c441a83eb196d32c62b385070ad618ac21780230116005c21b8035118e1ea43f280bb27020b340d0813d1962333a65bc5670a0e15ac315842f0046022c00b8433086e231c65b8d9f19e61e9c3f193811a430b340a14cf3806a02ec0d78d6a99b30bac9c04ccba6fa30ea624c117056d309e95480ba981f200415946218aca159c6a345078a0e18846138ccb1892186c0498cd9118e16d49b680af0eb21d246908cf31a961c4432488990f4e4d7467d869f089203ec8da8c0e9a97141c3108c271996231c2da8cd91892024c30d8d2119e615942b38559034202ec3d4889b22ee33ea690c5650ace1f8c3ef87a71a41349602091b9028533ce66588c70b6a33641194c4999b2231c66585b519e608cc46387e3106634946248d4b236a36126a5c5b507d534963ee911b1a4a16d49a58dac9a8f20d441887a91a43456c05d864918ab06846f14c4f8bae014c1204c0f8b6a15942b48c4918aa313c049861b0d1645dc4488899224a1e9c9ac841b26ba119c23f8c0e99b300d4015803719de46d461d4cd38b720faa665d36d1bce125c8db8df6997700dc6774c278a0e1884613843d26da32ea613d36d184d0fae1de83ef07d60f9c62793771b8d309e01a88c70b76332c21e8cd3184e20d43f2938105d6351a669c8c70b760884665843d1b0a364c6908d4b076e1aac16d93810fb6166c31282751a75332e21e88c726f209d465d82210b7600d466587db0fc620cc6138d851b26348469d83b70d4618942cd4c27984e231a665c035197f16ec1194cbb99de127c6804c2799460ef49c38c2699470fac1de4c3784221dc41d6914923d9309e6cc849f1bb1222695483bc8c4332ec28388c70c42309c65b8889087a3362444c56b0ad247bc65191b5186e014c0158cd3198a088c04983b7271a16d430d8ccb11124d2c65f4ccb8f0212042cd4c27918e309c2dc8037077a20bc88d938d0bfe1ba48db8cca984f15a42b583e307de0f6c02d8c368c43188465b91b5186e02bc463875903f21d240f48567087a32fc0848cd90d3e03ec34589d88c43231c31084a7199518862b5856923de328c9c68c270ab64ddc61b91d9196e16dc029802b01260fbc1de882d106a20bc88891250f3e446c12182410836105c03985ff0bfa1b3407086690c4203ec372924f08a9141e6f68ccf1976141c2558cb6a71b15a42b585d723de328a283c8c70a0e1294665450799a6331428391d9815e07e40f48567197e0ff48da8c3702120fd49c84ded9bda4e349c783fd23b1) (ReplayFast.packedGroup 6 0xfbc83b501b963e139458d4e43a03638ec72183e71c7d406ea0383f520355246a488e711cca0f9c7345491a9220fd41f7908aa923424c1f4909e8f17014c3c5548f8b6a16fc864548d80a617043c5548b9e0205a47c5478b805e1e2c8a55181914a00c48c049658d6a2592985c091261552262e0914aa7cb171c9ea44d189a228d24f7c9ef27c9521e3b6936ea8af060c38d4a2b84120cfca414a29945613b451453e5948a515a3acc75b0eb22f6e093848c977b4fb42fb936e976317dc3494a35946a13b426a8bda975f3d5c24f8f44975b2ef45d78bad17612ef65de846b27c952162dd93d4949b136ca228a3109d22932a41c76f075952062e38c3a9453139451451f38ede1a42347d1f30d1d51fe1048172a8fb21048a1528b823a04fa80dc3e920352eb62328baca4131db4904524f8262493a450c1ff25151a36450868ca8f708443b885792292485aa3cc443021151de3b7868d11524862a3ad45f0d6d4f8e0f181f3021127be5228209040627ba92ad25506f20e145415255974e0ddc5584bab819a112240ad257102a4952543cbab06f20e145434bab956a0ddc5d549bb8bca4f8a4b9c973137551ce4d2845f13454b6e27a92daa8e326ec1c389a0a5b701bc0bb49b38e9e1d1c2ab92da8d2b150434a497392e625d41bf89b2a8df010408d813e95270f3c2d8437d86f60df4549497386f20e144b9546d87ce16e461d54478dd241da9e6d0730dd6438293cc2110af126e632f87ea935f196c2d8496d8cae05ea4b2c129092125864b0896d13720cf44b2496d86720cec4b6496195ba268419f8960933f267c9e689b8933f26bc19d8335133d26be93c8adc935b0ae4a23836e92c726bc4b1833f066e26b24d7c9b912da0ccc4d7546ba8d60e0c1c28970a8d726041c089aaa8d307842c3544589da51125cece85173a41caa33c2bd0d6d31263528c48a8cb04e40e147258a7e1c92a31c2b919f909ae13580ac97932a345cd837f179151867cb82db2069517e08f813e861f053c187545d8bca0f82a2dc3c909f92f163b4876b17895166015802d1d4140b6017878b045d2e5636586cd172929161088205041627b251aca2f09a628d2268c4eb09d2134452246318c6209c25e5ce8521720fbc8704b9d82d23d32547cbcb151e0dfc5ce44dd9e3a0b7481644d789ae13725c8c151029e2e42544c37507020e0c5445457945207fc5465455803a09c25c9c33b1725514e2e49422a8a316fc9d5544f813a026c0fd544d932a117c4c7544b80be0f7250bc9ef026a285aa24c2b92362511e0f58324a88b139c2758be6a887057ca0d8328a883008c09f543f867e50faa1bd4370f7150fe27688aea76b19549da5325a64a1bc2a15c53d285550f63aa815f0cfe08a41168328a87700841ee5439890a1adaa1bc1850f254f462d385ab0d050ea60ff93d1075122be0988209070a150445793d19046209c3de87cd27a150d619c8adca8670c94191815b22a91cae32a872aa3f3053c8fc519f83060dec8cf5431832250be15c836ea85b08a41168322a85707fc2ba887710ea1ef489393d1a7a205d2902c561240a1bd4a14c869110d509e2ee860aa84b1504409d2dd06fe060c40954238bba18226f6c67d1bd95086160836e8ae714f4098857323ee05caa0fc75b0eb2448409f4147828e4ad2a0ec045027d506e11686b50b61506615e8324a82f44e41a7541585ba3df28fcc4e7041604c48fc8e1e8a1b1bec0c4850ca82703cc0fd54118a9614a25f7cbef0d822dd2a05c20b029e502a8b6c6c315b91c968b68724a81f064c2a68528a467153c919540d8ed215e2a05d1f90ae5502615c9150a80f409c1f79018a80b057c194540384364a32a00c131026629f29ffc20b040e26529fec76916854fee3758ee6a7f3382c77383ef1db54fde15c82faa7eb11fc25c53f38fe205e29f0c53f070a20aa05ec14f066e4f8405e53f1857246c23c2c2b9236207ac1944311829e0c423c1c7830f094fbe36584baa7db1db42bc53eb829e05d22b8c76d0ae14fa62a38528a7cf38a47d283ef1f794f962308bbaa7c70f2434152b1a56205d29f0c14702f11c4e38987d8a7bf06740ca8490a7bb057c1935351a6a21f6a9edc9a908c62de2810c49f20414f6627892d0a61b4c343ef40079122226c88e87e5000e08ca9ebc203070a22ba410c86910414f5601a92bf1a594f4e01a80b9257f4be411947cf830a1f3c95f41cf832a4b820bdc74f0e8e1cb20bbc17b039e05da9e8c1d503691f263b187c8a79f2de44d4846717094f364d6833113414f2e296844ea793265c4c793c788ca26529e2ca09161e0ccc57653c39f06388c1f48f86a783233419451cf8ed2473a9ddd3bb27820fcc1f28e26a7833e941f68e28a77738b47dc83e91f51293e9dd8a4f09ce3082515ca2b09ce2f1a9dfc06522a92ef65de845f178946068c08078a77b014c9d553bb89da139452553b980c6130c1ef44db89ce136a9dbc20b09e6053c3b4857910ee1ef4404831105ba05d29dac74f0e8e154439553b3802e007404253b18ed2082c27985788fe71fcc12053af84224eba8f6c11d058d20ae8f6914910554ebe3b888411055473e27791cf0af102f636686f0817302f400180b8a75700c49d553ad880e016c8d553ab80e64604452537fa6fe1bc2450c8b3114133be6778072a753084c0e153a780b6)) (q (ReplayFast.packedGroup 6 0x9de2b1855f0a2236ec452882d224a556420b8dff0126026464a82771a8532be03b805b2ad2472c65784b1193932beab5803d273620d43f2916b273620d43f29365195d55aeab489e5273620d43f2956b0b92016c8e5936519ad55ae4f2939b106a1f949b28cd100b6127c6f0939b105a4494ab5956d895637e2ab5c5a30b42158c2af8041023e46ec01385110116105c6dd49e593ca3442ab4c0f50b42129c258849f2a7e327467f9567a5ea3412ab2cdfb193210e46de49e58b92344a03bc59d07c601dc4f283e907ce0f946308def263e12f4616c49f1bc1279603b83e31b460fd4622808707c601dc6d183f5188a0fc46cb859d263e12f46c893a700b64ee40738c2d020e30a42ad84a313ca32d294ed393196930b661485a30ab6084c0fd927d008244f2050c03522d635a203bc077185a3644050913d894632d2050c077185a36442e48da719da0f8c94e8c452aca31f4050801f008a127489e8d9caacb00bc351855f0ac203eca4387db0fc6215c3d38483001e02da050c6a3008a02843ed91931ad1558e02d934c8143168c2af8561224a215caac84831b06042c0508026985b01dc1f18c2d1b2e0fcc622805b2ac646b68d68cb4aac701dc1f18c2d0952365aaafc71f1ad130b62d0859d2ac501de1f185a30b4216742ad83e907ca557c62b8c2d275a016c24f8dd700ee12c42558cc9237637ac020811f0a2a009c07581fb037e517aaafc5a10b3a557c24f8c532ac712f41ef9561803e123aaafc59d263e12f424f84b12726330aaaec49f1bc9556e04d80a10fdd55662b1855f0c361052aabc6852aab0ffc308555388020212aa8c093082d553e23c954d81ea498aaa5c5630aba214423c80f5010555262e5804907fe0f1aaa3d12511224e72aa2c3bf1525550e3bc8580aa831de4467553f8ac615749cd884f08e91e1e01782330fc61e74029807508de1e1a0c3d11d012e098c0c38780856b1aac15a553d8aae53e2a9dc61b083554e60158072aa6f1f946a344bba7da4a3c25d46438e3e16f43214c0f860208bc2c787db0b2a303aa99c47108d22ddaa98c0652a653c66a9882ef05b63c62a9ac98500de27daa99c5ed07b954c677d82dd1ef154be2d2859f0c1d2fbe5f7916d8d7645b2a96c6b10d5a1d72a95c49d1f4d3f0e24f8fc29e0712ac2588f0284ab178c12a484f909e20c2a94c139027603a2a93c33f0ee208441d688230fe321849f744b9826213540ba87f1097151f63b7821108d651f26aec46f0ede21ac6ae92e8aa4b0eb40ed88230f7a4b02a91c20d06664a5442f49af8c9e26baa90c66708d21a4207fc20d01fd41ee83d849f20c9547e36584e10de1481e9ae913526b103fe90380fe938b05443b583ad10461ef443092b5094627129f7c15109c24fba960c20725811f063e09482aa371db4a8d551d8e7a1a4aa8dc20f08e215e2263c33f228501e63239273017101de263806307bd000603c800100ed546602395178b960f1a068c13b01a2072aa8ac62b085d544e2f4875caa234d8c304550b8d82542aa87c44b088e54362e683c6aa172b743618b46aa1317dc56d550784520a5a9edd3db2a0e268c23089a4aa0f11bc2348b6ea7b74f6c5b955058aa64e3aa81c6691761540610683aa97631d9c5d854ffa40e03f23dac03922961ed409b54fd8bc21822a1dc5a9287553ee1ef805f0fdd53e632f8732a8cb07940f680c92752519409d80e2a9ef1d3c3a1869ea9eb181430386fc977b1d9c2358bbca783057c89c93bf278153ce1d182a490831dac108914309de2102a78c5e1080e18329bac76d26e953be1bc8a58a9db2bd452e83771609495652d8b1306fe2bca559c37915652f2692a8bc8a9d72cd45a0853914c952ce29e94b2994716e465144d98a5e13627e3c5c71f8d527e0e0949e978b1d9c5e253e98e024fa2a0cc6d728310c4619b8310a9d300bc11a54878b824e82919c70124654f7636e93dca77f17b49df52cd8e124b32895c5c1225549c62ab9270a8a7521c9f646978d2e514aa73c7690ae94c2e01a930aa9cb006400f8084a9c708ac13d5443a88644e2a70c01b00420212a6fd0ab07ce423aa6ed08f248e3e6a341cfb91dc6408ca4290e08bbb177434154db8cfa4c7aa6cc041283d535e2e691da874f05e43e083a6a9ab179422b93a68a3f147c0cf54d389463b7277fc49f09623bfaa68c53d0a6e2cd2a67d40707ca0fcc72a54cd84324612a65c18503062beaa64c4e51479531e2f38250a4031db49008690a98b2c1458f833f13fd530e32f817a915322a4a4154c185724772a5fc5e50b615266a4c8b0ea97b2c1445f8b1aa97704c41d454b9a0e639741fa907ea96f22a490c54b596862c3c19f8a08915322a48f94cdb8132336a7abc4a9094a125c7ab4f7186aa20127b5cf6b093e3dc2a59c52f14c533be0298ceea95b52b41a74f259e3e127c79252479982491c9cd54b185fa4a2c17a54af85fa52b618982faa95710fc3984fc78b7e16e47e350cf8b7617042e390cea953179c8aa54a78bae3282a52c4b10946418aa51c54b033d393635186a51c99386ea518e17093e386aa51c4b1094639daa50c3271169527e022945e8833451c20c549d9f4e128c77d549b8b921832a4ccaff06ee299aa4bc0530f0d515e1bb9456a92b2c34532837715f9524e48c891111ea47a448753738eda4dcaa03d0611cb2) (q (ReplayFast.packedGroup 6 0x110421e843318ca322c6d98caf107a21346388cb9a666315a632c0771a9e212c8928cb9195e323c2578c64997336dc25793851971353e03b8be51a8a12bc6328c71270a30d2632d38518c935166478c5b18e3158c2ae83f518e132666a18df500ee351464c80472705351603b8d431bea2f9463183f50ac6157407d8475109644946578dbd07fa10c41e38dfb009212bc66b4d4380ee158c2ae83f11a8612946fd843f086232646de8caf107a213423a80fb2666318a6a1c441087a10cc1f880770ac615742528c8f1b6e32bc41e884d08ea03ec9998c5a9a3b18a4315852299ff33342548dea90db12944364c7181f611d220ec2790b6e3364253841d114a12c424f8c86883b20b4892841d04ea31c266cc037195e451c1de4c8184f233646404ce9909e0ef266cc5b7006e0ef441a87e519e233646b64c87990e351461985a719163326202932097bf32046db8daf293e32e2428c035056110762b1855f0132189420e478d8ac6157c2b0855d18120f245fb45438eea4b52091c10b1b22128c94e410b80b630a499084bd0b4e4da4245848f032e0064091808109f60864970407780ee172c2e68851021637fc1fa8c6300b6010c68e410b8b96042c3c68def0a8610c42528df8907f12f4247478d8b96042c2d08543086237e424e8de1095e4bd466845439b76186c6bf955882170f8c2d983f507e21a2c08585430f1a311c6d984a3272632e23c6c6a30abe1584aac8cc9108620fc38f87e50f1a120c3618005291233a22a1c59d17be150c67f9559224a22448bb4cff988e4c846d94cc98c36556488b86408a8736bc1e2d5472ab1042e1f883f507c610d4085859d17be16841e284310a852f7e61c8d05264233fa2a1c86f083e150a437c3d9274e315c25e8c528a87150c62b955118a5150e98f85a30a86375c8dd886d895e33222a1c71d00b61a2c2af855d097a321c323954b113621b43f2854326ca47fc0d08cb71985168e6ee84bd1bd5042e34583f507c6168c2ce855f0ac21a8c1e2849d0862316c02d93a72a96108c3c6810b004d214603b85b310de21445ef8d431a9d1af634585630aba11cc42a884d10a61f94449888d0d7a53a28bdc5630aba5564239884d1079446634585630aba1c74239884d1126191a6a1c68b0ac6157421a84731096215442991250fca2234aac8cf11a8653a26a7c86f00ee2f7c34588510ac615746a7843f086a11cc42591252ab212946db4d4f90a22f7c3458d4f0ac6157421a84731b66212c89295589a9f2f7c34588510b3a158c2ae83bf087e10d4239884b224a55646238db7263e127425e8dae8217042c2414d1380b6554a63ac01f027d2f7e2e688510b4210fc63a4a958816021a428c5cd0b422a54428868b17be55b463acdfb095e129424e953e97bf1734428868b1932344c01a8a950342100463180fb0ac6157423a88550f3e1ea49af953890a32a540d085cd0b66158c2af855d077e11ccab6885510a21f944368c7517be32646fd85430d8645ea5efc55f0aba32545ef8c8e98eb157c2ae8d131a162f7e38e8542952b17342d085630abe157454a8d1318d21a2c239884b10a244944368caf19e210c4685849d0e3a150c67f81ab094a559c64e4a958b9a172c2d9859d152a0f1464c868b0ac6157c2ae8c751a9e11cc4258855224a1f94aac94e9190230cc9d394d5083e2f745ef87790d3d353e2008c33005e52243ee911b0c061ba41fe8c8a98eb0bbc63282cd05b6051408e8c74952b17342d98c950ac6157454a87e310a611d407a80fb18c6010c2009262952b16cc64a85cd0b6645ec16682ef05b6335c54a8d4e9a231164a254c958ac61574345847310aa213442987e5112622348ff86bd8c8a191c2c886bd0bf121be03b911910dd2a56024911290df172c6888c950b9a37fc2d9855f0aba0efc1e28a95034255b46fc871d0a8621bc3d4927b01725534630556d8abe15742a6855317b92a5664a80351bfe2a542188dbb264e47fc9b282cd0112334254acc950ac6157c6fc844b093a3784ab68a95083e2a5aab6c1ab28be334288cc0770b9617346ff85b3087e10d46fc8dbb0e3a44626bfd1251122463c6bf441785e2022203bd56f082e01dcab68d6919da17246d18cd90fb6449465784371b0501deab784171b4e01dcabd88910872360c30d918f1ad155ee89295592aeb10e46c14077882e01dc63e40a1a2ca35a203bc4171b4e01dc2b1855d2aea11d442a87e5014233b2abac4172aea173aabcc01700fd55de70486c323fd55d607a80fb188a55ce2038086a233556430d9118aae312742578d9125ea32d2ab7c4171b3a55bc2528d96aadf3674ab7849d1b2155be6ce84af2ad632d2ab6c27918f955ae2d092f4aad3158c2ae868b08e555969cd84ab1a15554625e848aaa7f379466b92f51be9105e20b85ef0cba173a6a1c6c10c0532be2b1855f2aa1105e03b85a1195e350c2e4956b105a20d4ab491250fca105c6318c392ab2127c6238c530a2246ec9b28c34882f14b4417884d105a44942b1855d082e556423a80fb2a7e31a421c8cf0aa7f16cc61d4d45990e319497a8c8a93cb1a9416d82b2882f158c2af89e52a7e03ec64c9565082e02641398d44aad716cc4528c63187200f48ca55698b42127c25384ab096237ac6ee92f51999350e630956d0b6601dc24f8de10b4209dc8dd84b119a1) (ReplayFast.packedGroup 6 0x6d41fc920a8e73086c09180a10a9615742b19233153e1c0429481e10aba158c2668a3b02622ffc39c832b067e0ecc5dd47bf8aba1eee2af8b348e5712146f6440f9bce2fd21fcc3e91ad1086e1fc84cd0142157c2b0840f1816290435d8c0d0aaa1dd455181310e720cac19f8bc10436454a207c3f90246103c6f385630ac230b2207c77511d90fe6050807709ee0fe463e861100ee0284266812309ee103c39583f918fa1eec08587790b0e078425e85248f771fbc0f283d50b0e1de430443f98e5601dc05084cd024613dc207855f0a8a154c5f0810b08ba12f44a780a10abe07640e981dd183e292455489db026211bc0378c1b02e61eec3df9127106e1a541fc871f077619644e5472b80ee0284266812309ee103c2af8747243a1cac63e857d0a8a2f840858675129e306c5248aa908de04c44ed8cd101ce507ca6c80450211253e2af86bb1675042e2b1855f02151cae34c9422881f156c2a89249251a1fd463e81e50e56103c62d87ee881f158c2af8bcf139a2fe451c8bb900de0cfc20748ed8a8e51a49f44813854e204a446c7ef097a0f540f6873f8e0a14aa384cbd50d762f5a382c7050e1216c22d1c6750fdd051e2b0855d1659048e2b18561028e107c2d18bf30246028439f8df9028e107c2b085a30ac615745f887f5176e1334476473f828e107c2b085a30ac6048c2ae8bf10fea2edc26680a117e6253c2048a370e7e22324a7c5630ac2168c0a3841f02462fcc2ae8bf100ee156c3958c2a91db15842b184af146e223619f87388b47051c20f812300ee158c2ad85a311da321c27b872b180e2234255849d095e1c846408d68911b168c2b18147083e321c4a784f711da109409180770ab630bc51f8ddd111a1de43084c878b46051c20f85630aba2ffa51fc49f094636748978ccc911b1474242888c91db168c0a3841f0246028403b85630aba28fc5ff45a3828e107c09180a100ee168c4768a3f89ee31f2476cdf90ac6157435d84ab191630022d1c147083e158c2ae85a316491cfe25884af1b39168e0a3841f084a048c26684f70ab601dc39587f50142158c35d873f177e0cfc2d187388e574a343ba870103ce1caca88473f8ac6156c51f88ed251a1dd438083c503ce1d749da9510828f048c03b8147190e13dc8cc8c8e8e731cfc0e981dd0e724c922d1c4af0946168a647c123028e321c27b80a100ee31f2645cda308661cca643c55f0aba305c09186bb29f23062640d12f097a330a63ecdf9095612bc638cda319a2314e02483c6828f15842af855d18121fd45e084cd0142302c2af855d0ac2302439f81dd0e721aec606855514822a8c098833f028e1bc2091c55f0ac215740918c5318121544634cc0d18cb1aec6054c538ac615842ae8545083e2fc2616cbf318571aec5fa4bfb87fa100c6168da2939755746d34123824602842188da30806048c05084311b4601dc8cc41238abe272c5fd84f71856048c2a88be107d2154c25e8c338962127c661946f18a52fee4e58bfa9857272c2be8bfb8f1a140a207c73f03a6077439c840e824712f40914be197c61aec5f0412397f6272c09185630abe156c2ae849f185631946198bf698cb154c2398c33085d316e33a94229867130c6194c358962330a619c45903f52f7e3eb83c5027e04742f08bde97f712c424f8cc29397272c28885630aba10dc2a2854b083e300424f8de50e3e35d25efc6b70b61272e2b1855d086210dc2a2854b083e369caaf8c00911b4d8c2d847d78036009409f4473802e51021e2c5df0daa16c2091c4250ac6157c2ae842117ee1544085cbf90d762fea050c4730fae042c09180a118fa0f14aba40a188e6042c09185b701423254676483d85164efa050c4730216048c0508cec8d7b0a6c9df40a182460fd4622805b07c646b409183f5188a02841f1868b0ac615749b287e310a6553a050c1230d16010465a93650fbe456c05044738fae11cc08585b700ee0ff4999843f078e10c401480490d7a20f41fa8c47186a30e49939364907b1a2c2db917b192a33c235ec5b7186631a41fa86bc8faf1f5c446810b0b6e01dc9998c5b07ea20f2446c47307fa042c2db8077111a0fd435e84af078e012464e488d88e60ff403b84af26660f1c0248c348faf11cc08581231b3a12746c887d707ea311466485a72ae11f5e88c810a88e7042c34585b70ac615743eb83f10dd211cc42688531126223479385f8907b1af468547d78216048c6cb80771972042c2db83f50d7a341220ec71d0c8d048e34585b707ce55a48bd84a7109a20bc2589195114a12ac24f8037190e2f7c21c9564821731940858da7094e37d425584b1093e37ec66b8de5097a047c2468511293e1122085c27919163194085812307ce10741f38c80824731f46c18caf107a21346388c45080a048a085cc8b18ca10dc3eb8d9d093a36442578cb5023e31f42b185610aba042c25e92f5091a169c20f8cc913962fc410c810900be0f82085c0fb188a101408547d78b6e158c2ae83e7095612c46478ccd006e0ef4417884d1a8a11d4020805b01ea1f5a645cc6504f2322c21b8c991b2e12ac6f54c99894e12946ce4c8b8b6e158c2ae844719160fc42538c7d1b0632bc41e884d18e211d42548497188a03d465a8d910082016ca2f80810a9a154c3c64c8b9b2e322c6d983e719b1319603b8d431932))))) (q (q (q (ReplayFast.packedGroup 6 0x333a395cc910b8a1ce46dc918b1a821cac9ea478da556229239cc5c51922024c01a82330fc61e9c05b872b81f6372a384c3e30ad215ac1f78415118d106620c939a8d2f4db46ef464d8b8e0fb461d455b8ab616342c587f304c1156e11985490fb6164488e82608a934d441194547aa364524a4144fb8a5e4a8494488ba82e701bc0b944c981b21f4a22bd43702e910b606a844e8853195434f44158bc20f62207c549271d065e0cd819684370f1c02481ca83bb2ab4237897c828f516c28141238432160a085c3450ff1031e0ce870d06dd02860f3858680ef031c0858123028e103c091810b018e028403b874303ba10a49c7858303c214a429383cf07a2086c20a83ff0fae10b2214c10b0a8a048a0eec0c7024610a43ba80a10ac6115c38481dd275a132222bc0c70852028403b83c7002a01248d5842c8853048c6f3810a881f048c08585630ac2103c6f38bf2881f048c08580c70ac6158421486bb081e1604899854703ca2e3c5fa440f8d76048c08585630ac21dd420744298246042c0638747028f15142c041238852048c1e48146885b37bc2548cd0832f065c01344298aba158c5924415890e121428885b1085a009c024886d19fd086e10d84a7094a125c6ce85111b21086e6cb849f0956375c2888dea83bb07746f741238aba158c0918bd10436031c05080770bc237bc27d83f30ab5086e2ae856302462f44063807707ba005410d8bff0aba158c5e883c709d2375c24f8d9684370f7400a93a7018e01dc23e83c708ae21bc1f48d968247042c03b855d02461934242821b129a37b41ea85b108521fbc0f6922917d21aec5f3421b8216107c32683d50246042c24280c7014201dc2b1855f0436476c1e3801b1bda1c142d887ef0c2a07b4294843d0d2e0fcc6f78db31a0a10546fa46978ac6157c6238c611872318c20ad12b0829086e27d821b0c9b031c2b0855d17b2193427d85e1263e1322326c0c7014201dc3268def0bc21a5a326c5610aba2f641f980a100ee193434bd33f07bd19362f0855ba3b63182091c10b083e048a264c4571b2e0fa462b445787e60f9462241238216028403b84570a5607b43f786752846048a22bc10b0ac2157422b8951014201dc38285e10245115e08580c709921d543a7845725ca132a264c10b099207cc5c744c9818e042c265874d03a62e3a10dc3d500ee183a0e9c1ed08b214aa085c0c7014201dc2b1855f0ac2157410d810b18122fdc4a981d30f1a0f545ee869709921cac26580e70e8a1b544eb85b108de3054326855a8d2f042c063878d014201dc34b472b8aba042c2af80c704361584604856317ee0f540e98953014201dc3f784c909961b540ec455b8c1e1a7a264c55f0aba254c2b08c090ac62fdc1ea86fd0f1a2f742ad81f50992291c3ae8c1709ea1dcc3048dee83a715742af810b03a6306234bc55f0aba305c5ee856317ee19d4a118a4709ea37ba0e9c55f0aba1aec60b410b8abe158434b8c690d2e086c06380a100ee042c1e483d50e56048c30485890ef219d40f182170b021fbc265842108621d341e281d300362f7a34bc0c70afd086e063855f0ac21efc10d86970afe303234bc5610abe319410dc21b0792042c06387bf0aff1dd42a8858089f7031c05084fa84371efc39580c7014201dc2af855b04364b54973924904321d1c3a58583024e2f84085849108ba169c218860909f737bc1f28da284371efc063855f043616043bc87750d2e2f8213bc04128bd086e3df80c7043644cc0f385510e5601dc2af855b17c2042c13b846f0afe19d427d457faa5a1fbc245849107aa108401285b084371efc2a8872b018e028403b855b0e8e1d2c2bf87790216049c3f7848d07aa182410d472b818e157c0f291330ef21dd45f0810b01ce1a5e13b846f09f7306c35d8c1c84ef276c35d89dc843731f46f7843103bb129c6d141d9884216c20e9c1d3186a36420e9c49f2279048e6f0849f094631c2063c55d018e086c3dd40c78142031c5fd80c707c6028420183fd080a368c63085c3095609dc6fc40c78e72086c09180770ac215740e980c703b2077460989590e55077609187390436074c06381d90cfa028403b84bd07be00541e3854b088a1a5c63e41d98ac215743f781ed097a48a460940c783a61ce410d812300ee15740ec80c70fde22340f689590e0214aa063c7390246086c0e988370aba031c2a58be8818f048c3a7852b26b61ce410d81d303b219d41eb8837014201dc2ae81dd08de152c4f18959018d077609187390cea086c0e988370aba152c61141d9906e15842ae854b1825074e10d84fb024623b40ee807704361ce44a784cd0aba074c446801b129a24fc1e388ef03b2153448041d382461ce447684c103ba086c03b81d30aba1d3c9ad8813129a2a645d18ded0d6e28c415381312849204e03b821b0e720284091894f0a5a23b40ee84c10e9e4d6c409852b0cea0f5c266855d08de26d4063801b127e24041e381d911dd031e0cb819b03c2009c063918500ce476c61994f11b45204e33a874f03a615744aa8ba5155a37b44098a4a936b1d3c0e9855d11c225f44da8ded12d2204e35b8131102523b610d88ec929f20dc476c4bd09f520de29185250e9e4aca39cc21b0ac6157439c8c010d762ffa0ecc541026207621fcd32723fd07760ce924083b307640e981dd06fe) (ReplayFast.packedGroup 6 0x213c23b4c1385720d42607c5e90dba4c7a135c19904d5303685c84b11e99302e054842e9813117c5c246278c4e18a43ae4bfba7c225ba5fcd44f28251fc63f8887697eb0cf45674bf3879e1b74a214bf19e020b6c78d4be78cba19442d84be196222ea65808379168d2ace2728ad893e350044f8813514312a3e7a690d11f7221c481149db93b63c02542ca8f15662a141c28ba895670ddc5594b27964e119c59e4bdf8146029431c442b81d610aa5ecd0cf1f8e3ebc2da8fac97ab2d0c19e8ada97a34a5c25484a71e5d2f3e5328a6909e627a25e0c77726a92eee24b9062977312947a24bb78962129c7af4ba7a236204a5d2c03707792e8e1f085a5085d2e863a2832889130f3c0ac84cb091216c25c7c03716c316e42eb93a4969f0d546538262885710ac3f744e189c205449f993ee969719d4a2e4ae1840a14cc2bb4aa3841e5032540c6dd28091fde28889648e171fdc5ad437384da1c2c1b94a7186de348a524d52d092124c616d82eb05de3c5a437c2cd2a151f160a787c506211f3e1bb921a8b0b14e43e742ab9af2292408981e703de0aac66393150b0a06a40d68c89087e37a22c2c58514aa0aac66382e91a050df65388a8906fa2a02155cd030b0a2924089804903ce07bc4378dd5023e051415586a781aa0722155ca49022621bc6ea811f0b8a0e742c2839f2572353435282d50ea61d2c1d0843d25ee37cc3968c890e3e2d8401a82b1154624c45ae8b4b05561f6c3f286a71a7d21be1ce8585073e4ae46a682d51492044c0fa87530e961d5c1d0839b08fa132c24e8de9087a37cc396871f16c22db45be837708fe21bc53f8b831a464d6a2c2c5851a9a4c446ea8ae1093a37a2570c2cd1492044c21f8c891a0610f42188df315c236c22c2cd03169e1614437ca49022610f421f827a8b0b16146f481e71af22d3c69f835503de331c0e381ad10dd16165c7802f025637a40f3874b0b0a35e45a78d3f06aa0a9c3a9839d07360bd4397872106562e845d38a270ee222225c7cde903ce1d2c2c28d79169e34fc1aa82cd0ea60e7439782b10e421f845d388190a7a0e3a5a7cb4f006a09cc6444b4f87420e746918db104ea37cc30d8d79059a17046734ae18696370a554c0f5054929266818d79149237cc55482751a7d2aa601e82b1095637a43ed911d155235345248df306aa469421b8db095534c4424f8dd495474bec16a911d0fb647fa524cd791a0600f424f8dd52622353452486a50b7e18ec1da834704461d4c1ce874b07421c7c8b5872d0fb61f7c400915b273e36c46938d3f0c3a0d544a6859b047a2d3a524c2d71af1291e413884908d2199c06d924b01b611a441388250f62228c07e9521015e18ec2254a418ad249b251fc469296d28ee148915494731d9c41188251166228ca8e86f0946f0e5c0a787d093b712bc2548fc4939b07ac1b749cb8eca061429c871a936b1b5c1938329057a0d424acc70728411a3e238868f232d25562ab8732929f0d149ee494d8d4a0d54159457989e215e2477c6690eda546c238936e869717041a548eda94a3c92455c6bb15bd22361788350911305dc1049294856b045c15a47f3822e319c15a47878b7608c2315c2091389188e2239515089d187e4b282f487230f9c1c8458f8b8e16ec83343f9806e465205ac037111202d21d2c03522964be405a4391911202e21c4c03719d211ea1a5c03507f10d062d2859f0c150c1e2d2859f0c1109761159506847744e488141a78c5609ea0b8d3bf27b9054e15d8320822b172c2f083ff0c1d044e6b3834b059a33ac1ce83a1022634e4691827504e636046d28c7b0c36170438f92248227095c08983551a923214057827b19d600d41cf839d25fa363c1a582cd0b8a0ac435187e1115620342518cb305e24cbc6a985a70fe6365408a81530dd6368434d84032935054e6ed8340822b33ac08983551a9232141cf839d25fa363c01a82b1094632cc1a582cd05e2354c1a387e111561f6c88e86a30b8a0ee499b8223111a04542cd823d04c104561d0839b04b62af2089d313073e0e740898d4925fa363c6758c85006a4cdc1a582cd068e088c61483911aa608bc3ed87e30fc244743d3881904ba098c140827f0c46054c11d8307060a04540b881a703be22141d28719071505c61c780b507121c6410690f282a70e741cf8ae082270d2c1668ceb068e044c9898d53060208c42c6858e82270d2c1668ceb068e1f6c40081530226354a0a9c301181e001411341138fb6054c2c6811282a7200488e834b059a098c00786a5056d044e19587db100244741a582cd18520d1c1ce83910736165430f86230c3a0adc159800f02a60434089830b04ba09fc579878713f608240b8478787360e745798da504f231ec6758c29068e0e443c38aff0546262407d8d888f0f1dbc3a088851146077c34882090f0d22361bc83350d8921be1ce8a5890db00cc0d480ba906f17049a394869027175c2fe47f3873a0e7c97e84971b1d1f4e1ce839f05e20b123dfc209041a25a23ddc9af0e591a5e34b8d0c8e1349cc97f46979b961eec46387091b3e46d462e8d470fbe456c34b84351b724e742208dfc8f771c246cf85690ad60ffc20a47098f76317438494808f77171c01e82330fc620cc1de83e319951ce600e95788e5711c459246978e56317434b91b51b3d1a5e258849f0d2e)) (q (ReplayFast.packedGroup 6 0x38648e82291ec60974388821f0542195c46b88d51fc9037e1168229004a3f3c154891706ba0d6c010825b123223442ae839901be038414487fd0362077c1d9814f054223aa0d8c7fd0ff6077c186874081c3097432f82290042245c0708f6304ba1c44115827b1fca17043248891113644943f28cdb19823f7c21a8fdc81bf08b411480251f9e0ab448b835d06b6008412c825b123215741cc8771242e08f4413881f01b2037c3e687d90da20a047f282291ec6170448c88d1122e0974388821f112a06c446942818cbe097211ed21722e60a22012c9170042096c48c88d10aba09743888399045a087c140827f047a0c247bb802512221dc490b881f06c2060c1af865f11a61f6481e86cf11ab170444a4361a42e207c4078021047a09741b086f90cbe08b47bb825d0e22087c81e85c111aa2252012c8d10aba0a7c150891d11b61db423880248613008413f82810aba0e641ad83090ee20ecc46cc2a112212346108820f040a23ec14f88d887671da43b6895a83a30ecc0e88947120208b41148a8112a21584101822b04ba477449f81830042197c13d80af019a238406c88d1104e54043b5895691a309740108399045a08a43e681df036e052468241d1876608b4115825d23ba07440be871b0cbe09ec05780cd242e209c3d888d111f223640c4928111fe48a447e48d182fa08b4115825d23ba060c0c288dd127a4a04914893a8e3724e40c188fa83a30ecc010871b01b2074446888de83a3008438d80d90766074446c88d1854635d20e8c021122e1c6c90b88270f9a09fc06e80df01b207440d8c2291ec608b47e7825d0e22087c115865f04f63f9405780cd0c3a17040d888d10c92043401c915b0f111c6e1d9822d045609748ee8a4511f224e43b8865f04f602bc614871b0ee635b2522c3b3148935b612e852d0e62254e3808952948b097452282a31ad929164888771148a23d42ae825d00420e6413e822d045208ac15292170cae209c13d81df015e0524a2b8d05865214b493a43b3845a08a4540822b04ba47740108399053e0a8448788f51232247448a88e711b6060c3b680d908e244da179c25d045a0ecc17949179a0a0a84682825d004223d448c891d053e19a43b688db08e2466c3fe916910f6227c8cb8ae10d2214b448b863b1ae31c043f54d05922235c4682837711e934166b889190422485c41387cd1a0a35d66b6825c9a0b08ac7b4822d1fea097438886850cae09ec80a80af0b82191c44d87e511ea08c40c18d049ae308b4115825d23ba243a6b6c65f1851209641288a3104e1ec4010822b23e6244c92c45db91462f4a1b1c3610bb60d8a6b4c0771ae1359e2738c369aa7064c2a692e29a9f035413d4d0da5c60a92614c02104fa08ac9a2827a936700dc97f492981aa20e610a8838922718ec67949038a8a1fd22edc25b0bb5155e54084fc861708b41148a811821008648180210536236a012c397045a08a41159035201a0c2c7f040218042240c14c8910804300844818d0d1aa6009490b8d4f12250096012890306ee0de449488f5045208ac2ab89b301aa30a26a9c29d1239009601289029a9f209c4248dd8804b0094487402180422462185c35b06130d74184830b21e510a63b984289a9b24041bb893e9a93237c46e837711b130be1088c2e92a735244a985371201352629e852f11fd351610694829a872a0427f4d398aa643f2010c0210eea097649486bb12450096116822b06d60db40f6874f04b900864818d39004234342d480251a8313dc1f040259a1a16bc01280210b521604899854503c607941f0849104ba1d542654d3f8a8a10ba69ccd0d287528fe1068a3e9a1b03c4340825c9a1711b44204d0585b206c2681cf9d05b640e267fc65f01aa538a1d9c3b30fad33c6116822b23b919ee33d8296985b1d343a28c2d06dd330e66192d299db053c3de880902ea0c4454dc12b1535164e1218593056533ae25e8a4290bb547c42e93ee99d32fa454c853917b9020e021808299cf129c24b90c2983314dc2a0853d18313366768909d03563cca66bc76f2421334691681c2999f01bc07f4ccd84121f0495a4c898ee23222664c53d233d331e0f1915290d721ac92287949987442c4354cb98c762eaa65ac7630ae9115e2af813108ad0036006813699671c0c8e24ca7a122127c8524c9d8e3e425264cc1e10e86161a3c1c78300e922ee365942911753256104948299231dac19f94ba991f3b6c24f8ee099170cd48a14c899b0a49e2643c465183d32068fb94e698fb083c8af4c7b85720bca638c669177931a61bf91e498cb07841b84bbb81aa072a51fc667147d272e1c289ca8d57129c5dd42b78d560ada631c76501fd318612b827a98bb4c8ca804c5b840606140da481190224b72401c1f10eb90ade08b8355056e200c8d24c5785be3302601c221006a024c92e4a898442170430d8c0322950df61be8a88988f00bc2e093470465311615c832306421d344e64c3b81b230e610780fc986b083c96285769867083c2389200985f11949004c2d83c2454a615c20f24110ece10a83b2985343f414b4c1f8cce482224dd0a7215e126c8494bbd89de2ef260ed0eb093e431a0e3c2eb1ef906360c68139038d0df61c2837c95130df4544930298370bac17682d71de9305ea5994ea909f1d7428e8a488e531ca4393875c88ef) (ReplayFast.packedGroup 6 0x2aa63918646954b4364824902321360adc8684a979f7e3eec3918f96949326342338b14948b1c14294436986d209c2512c0930d2d27b634d861093d7065c21380ac935b0bbc5f8495b96e62dbc2328b7092af14fc2988a9692a75134231846d1649153e235854e92a313c42368c88929b038c08444c7898e4ec2498d22f12c9235649888d51df1252e273813306721dc41c0942a91c70ae4471462da37e18b4224494987fa33aa4a3c021052d2516030805d03f5159e018856685bb0b749b049438046050a4a0cbaf093a12ac7a0493f89da48fa49ec0a703f524ee49d893d02de05ac77b493d9c4605b4708493ba91638b2386c5c1046107a60f4870c8bcb07a42f248d783d2235a49cc1e917f1189e0f48626909f07a4427493783d22922394c1e90e5124d60f49292926707a45ed492f83d24c6a496c1e9289d24760f4952c923307a49bb491783d24d8a48ac1e92345222e0f4888a922307a4935412783d2049a487c1e9220922e60f488b88bd707a42f5490b83d244fa480c1e922411d760f4875c83f707a40fd48f1807e32ea463c1e90e1a0f72002c00f000a02da356c5a70d5a48ec19448b18d16459a353d30727011a5e8ff8035260d07e615189a283d346dc35388b11b32371c68381e90d2e231c64681f9086236d20fcc1f903d21a5c1a5843d1bed231e4588d9903d210fc34b48b19162341c0fc924691630f8c47888c71162371a478c3e311e123fe2f0860a91fb0a2c13d48f98b42182a2b5c02f196115a62338b068a0f1a8c28345658bc223e2249d237053a474223ed537111d07e62b2856903f211f427e8d7a88fb125c23e41f991fa0b340f4869705d60bb46718c9f023a124c0fc92f718d5124e24980150ad5232638f88c889270bac1768c9f11fa338c08e8d2088fb11f468082eb1aed11f623e936d092523f616b91b70d4e35ea2b5c5690ad623ee2f083e08c1b178c30648f98d3643da478c5690ad61052458c3f5199631623a8c53114c5159e07d878c8927159c2b488b1092623c466247498bee29a2353c5650ad230420f4c1e90a5a1d443a487310cbe07a60f485650ace3064353852f0a6a2ac2353c5670aca3064555853b154907c601c8ca083d314b40f481f10d4d23d629d89dc91e30bbc68048b19162327c16d8ca891d7139470f48e7944a27ac1bc89ec90570de441548e3868a30b44d683250e86331a470c8e109ca139c50548e1940e13b459f48df89da139c5ff48dda45e0b2a46dc7a125fd236606c87fc904b14e4412470d80c64de222ed4cd08ba1c343a3840525a91c36a6694db08b906760ce870d285d235e94c81c484b350c415c910704b1131e43f8829098d235616e8f7681df03bc01348d383b605e2468c9af261120960c2918910424f5a401d3bf0e6a54c23fec471041e45823fdc469278d1f6614e8d228fa73a4486583e921c51f167f78e3307d23faa3dfc7010e59180e103806f23be2ec2300c0491a31162e301858b0c0117962f29512831744449a5878104fa062a3a0d19124e61912392d2f91a591c6e20f821e8e230f9c5d243a784120e9a11ec23d08911b460f7880285070814141428189ce0a02367c20d07591a561028cc88cf31294673437d87460df22bcc20b0af119b616b894c8a8f08442a345738b764cd22a7c77124f110ae3809410876708443df415382ae054a1b0c67908550d7e08e87d280ef01dc65e435d80ee362a1adc07718990d5e03b8dc8861b01dc6ac430b80ee33e2184c07719050bce03b8dd2855b01dc6d542a980ee3702074c0771b89008613e802101d10a0e3b18724850307fc2b9425d83fe1a52003c5c1000d0406236810084b70cf49db42598e9a0ca211ec44f0a9a10ba004c00919fe097210fc0e70fdd07462a792e283630a841a740e189e64ec419b8ced10ed002647a80e111b60a8c14f8009045a08ac12e91dd0362243c488891d04061f3c41387cd03061dd4906852d036a04c447341b1853e0974116822b23ba243c1bb891081c30384004940304b903860d8825d0012195c2a8873281bf1dd492f402580ee34f2004c91903a223442ae80e1053e009406f8009122e08b4115825d23ba00841cc894111c60d5c1aa80d912b61f1447841d181c20a7c1158021050209ec05781d11bc6236a0e8c0e104ba14b44a989b881c3038400488fb045a08ac12e91dd128e00944a480210cbe09ec05780cd1a9214f46f140e184560974070865f04f50386116822b04ba47740048d4d004a037c01088f506ee250433480cd1a9211c44128c8b12850096004822d045609748ee88d9004a23d206fc22d045609748ee8021073208a406f81d101c20a843b98657054624cc47d871b11be2a0406c89451ada0c2c475894b02a24dea0e8c0df001208b4115825d23ba24fc4808935128e0dec0e8892c81c3037c004822d045609748ee88f501c2250449b894906f624bc0e8c34505e503860708d748363008413e8aa881c3002448b822d045609748ee829f121608b41148a8111b61db4010839901b211c4487891511ce0d5c89b40df91ea08ac12e8009045a4774012c377121d00260e8890b045a08ac12e91dd121e2464468855d122e09743888021073208b410f822904b600947e78f6306b60ab415480df0cd219b414180e1242e209c0ef814f11e2195c7f285c10c92225444d80091a35))) (q (q (ReplayFast.packedGroup 6 0x28045738333160d2de61bc8afc955b27ec1bc8a0c83df084c0e581c303de1ca46c84a998b764f4a50fca1f15322de45564f039772491c78150c7a18e491c7e247498e92299a85cd397079e2f9a550caa112fe119c5564b2794ce2d1459e828315fd1fee85c92471f711cae9e48b2727921fec395451d8a3a144c223517385760ca28b0c5f716210dbe15c836f22bf1d34609514fa8322f9a8a4d13912ca3a6a8a3c0192371276e4ed9247177144fe175924687d715b41f5513d87ce32822b3c3e90acd22c62da88b0938b08244e244b983fe12e26a6c4a91a9944ae2379502a243170464d50398e0e40e2475c76911d517ae11c85ea98bb080462e445783fe115a3c6c0310f19300e1db8c02830f08940c349c589a6271225cc151097130be3338c2e992313b464843918b720e4288cc6dd2781445e39a93be83e3175c0f84f43a2a20924a0d426d832a09b25dccf4309522ee27a1d0c7095e3d0a69fcd3f089118e60048638998711b46614cc5998a4bb2882d06109623c8a7bfc2eb05ae3dfa19ccb0d15b20ce450350ef864a50b488350cf867e296a865cb0d167e0cfc50350c38d6a4f7c46650a786420c9c1168d48972750b49214b8b97160cb45c950a5923a132a680cd0120b909b6004826d06e140f609281faa0730b041b65015a6ba49cc8ba4ff58012038a5cdca5d16420e145824b0396063fd2546cdef05852a0e5418a8d16ce0dec5cd4a8da3b20e045af4a83951a47645414b03a4aa0e141bb8b029feb29aca778a5a85872d045038b0d115e2992136c26d05860dba7f5cd2312b246fa7efc91d19053f3e0ae84ca8c73474c31c4fc7814e09c25e3cbc723c625027bbca7516c60e145ba437d86fa4952746ce8d218e0fbc8774f5f8a060aaa36cc6d90eb90a0e1bf82829ebb3dec7db8fb11ede0adc7cb4f45a4ce34c27a0c7730e613c9e30385b09b23064c6c84f258e021d7278dc773085219543a78730927f07fc49f46ad92ca1ab42484ef5827204ec0134d9183de1b440c88d908213084c06581089de74b8c065922c9d7f39b485583f521350e4601b83909c9339dc15a8e488d4f00d43534eb1a61a452a2f5c3470bd53abe4ef93bf25b20f6274fc0492a1d2a261db8a889d374efc5404e7b96422c6c29f8a5c9c6708640844e11801207240e5804124f937fe6a48c129bfb065c2924c4d83de31320ccc5a70332146c0138195234137ee0f580ad220d37e60f581990d660ca26fbd3ef161137d617d819ba38647aa0ccc19b03321c3a6f9c39f220e009c0fd81250651348669081fa838b48b40e243a7829e0e9a6f7ca07161a0ccc5754d8fa45a458c8c28d8e9bd7240409f4de98a7a14ec5354de58ed6515a315cb47141a2c4c599833f0c55378600e83e09a27010c6894ddf87ca453a311c5590c45272e4f48a0d13fa272c5024ce98ee61a7c3a794aa89f3233c3bc84f892af33a44ab853d153937763a58ddb8eb61a7a555c52f1555375ea038dd39ba60fd41f490669bab1d149b34cc987d233226e9ce5507ce3982609c32718260ca26e5c03d16c13726480941c9b8f441c1a74dc594022ca419f8b06885f02a40cb842e9b870fa46e04dbd87d236f223bc477232937062e393bc9b7b014ca284dbb82e230426dcc009004d36de1cf85b11a922444a194db5960a322458d4db3814e009a6d8c9f713fa0cec5054daf82be1b7415c832893e7239c4f94dab92220bea662c2e51989369e19b89869b4b0124a864da3a4623cfa6d0c44f1b3f15146f84d079a920ca2553c12f15b918e631c85b0891312249cb4a418ece1bc21f5c3eb0a7e14c4553490b9a0e398a3e9c39d0eba242c52043ed8fa60fb473d83e51d150fb61f683f3217d36766ce8e5507ca39626cec3ed07e641826cac74d1b2936664ff8b1b249e29726cbc6eb20c1365631c8d489b23189c3874d21803a34826c7c1e907c1362e48e848e8847108c3f74d8988b207ea6c2c1e907bd360e4a2824e838b084c0e24d819a921d726bfc56913152fc610e834f063207ea5e3c4b1128118a63148a418e0e16c236cca410db216c25c6cb8d178d26b65f889ad282935ee387875c91eb14bc47a4d799eba30341f383f51cf135de37590e89aeb1c14a1c4d6d8a2237c26accdf10a96113a55ace9b093e3a7a557cab50a762aba6a6c4b1095e431a6a4c6db0dae16c2319c6330eb934f65db90ca9a43008c0b04d1b85b63afa68cc91114452ece359870e97172e2c1988bb29a0f41a41f490789a0b38dc7ff83e91ff533b667686eb0dda42aa680c3e720a533fe82e8e5307ea415a67cd3fb1d8933b682e86e920b1339e261841099c70024665c77329ea1cb218fc239068e244418f86270b6133262df84771149331e9f38cc71c4e0fd47d64cc787ce0fa47174cc585ce3bf265ed4ad06a132ee1778f1c85870b0c2d84cb1936a0d3a654c5b9274932862dc92a51749327e02985d7235d32362368b669917322c75885b51d5d322e2dd85c11de52e361988b8c8a4f065c2934c838e0a148a635c1ad0e4629fa62cd2eb045d182619385df0c1131363a98528985b06ac2e093d298534be45fc4c09907610725ffc035257e2fe601a935c97b751cc4d34bb185de3cca163c911058d2ebe11082231ec9117e230845f18452de62308a9e92b7256c5bc846118112de64ad8b7908d62dda558c633085d) (ReplayFast.packedGroup 6 0x1a6434e82a10012497c45a8db70b563654316c62d04f536560698273018610e46ca8b92a4bf0f8c4708a87a0ca52047c54639854209cc06a84390c722c0c516d05329023e0231cc009073a1f4c3a6863912220db2513c0f3120127ce5e488e709e61ab2473c8e713e628b41bb8a268d5b2a1c356520b803e482a92ece5902d63c8a92cc98d160a2c5451f8b1ca4ab18d4387524f93fe13b458f523989d613a450549dfaa62277a5dac779247116665da8598a4971dec4674a4994922c6a922c5e11b09490e7c7924720cd49069df8fd8a47f3a147dc948d1fdd48ee7c5924720c948ce5488b42a463172c8e8521b9a920c9a4efd3dd07b2277c90d50c982d227a2340d3ff183d03c634080f097972f2c8648e8f07ce39e2864c3f507d24322910d22113fd45f68be8296a45303ec4c647f18fe24ec2078c0f1052d48964af8999067e262a910cae5066e2c7a8bed3dd03e645f490dc6db064d0c7e124831e8c5f131431752118eba179436f520b803a067c4a24c75802a31d2900c5e121ed47de2dc85bf210d00ee018803b1c2547ce09082caa3cb067c0f451e38092545a8efc41114992116a9088451bb143ee17590569dff1084222432f865e282c19889f8865f0cf41974ab395662b7265dcded043d30865058c198bee28225e6c66924112ed617282e11f352d7e65d8f80955704841644a9d8d7629aa548cb3f08e22662545d483075a2f1461049db983214ec555479996be0de45c346ad95222e7c1bf8bcc8d07518c3cc836a8a3f057c3568bc68a2b2a745da83871515073e0e7839f069d07be2538bb8839f073ca7293b329c207bc020805b004d07be1a882fb06a20d3c0e7832b062e0c549fb8087053604149d981ef0086476ca86859f24dd07be04393f7053604149d981ef04f6348c3188271043e16949d341ef810e040c08381fb057a4fdca7293b30a3e07bc0919505033e145428c91391b6107be32f8a4d04ea021c1518611020a53949d994e10efe189c16682a301ea2f9c34181ef033e43ec22389db083e3bfc80450fb8a3617920f7c65d297e07ba28fc0870206041c0fd810529ca4ecc87d81cb088e147c4a050fb8a0615ec2a28503010e040c08381fb29ca4ecc90e819ea1572c84582837915e92a761c1838115394236691827aa0672c841c28a5ca013537c1f290fa9dff1a0c5d68a1f070a117c602947d1801209623f882497c714bc29d8be29b4336842244ecfa15a42ac345909a97632ec47cb4df99dfe527269dc5d71a7525b68e182fa8caf195c4b6869e93cf42ec9238fba93ab279c4ea89e308d230024eac46508e227526d9c4ed140535660f88f528cdb1f6c400866c9947491c60dc49f1f6d23565a5869e8e53306c46a41cf880a344c02d834f039e1ca465181050206041c03e829b25aa4efc3a284490012356413d4ca38e52073c02d807f007e09ec6898407069e0d4402d807f007e472c224844f1b3e0f2c2e782fb057a46fa15ad033056a4232394c1cf06a20b341a78407080a344c02d83e304f209d4004872901ea040c083807d0536541496a93bf0e8a1dd46f9808b28c636cc5818ca29b67491c5818db2994753747528f9f1f2600dc6514db3a0124c2c7674729801209d40e791df06a20d3c2028d1300b60a948e58db30c9e1dd432d85171a92160433f87289b670d441a7865d0ca2541465e8bf323e20a5c0f681f306de2c0c5e84a91950e2a426acc0ab1be5073e8ef8351069e101c689805b23c637e40e785cf00123564082829b04f61124691917b0f0935661a880091a26101c2e7834f00b60a9403f91cb007e09ec13485170b620f2c6ac84488a2f0af417d41cf9bf20d3c689805b0a2e0414081810700fa0a6c004827b1b6611246c88d230156441c0e780268a2f477c3bf8d13080e37e48f18351069e101402d8009054a1ce403f91cb007e09ec134828f1b564794224844f0a2e0f2c2e785b0a3cb173c5f94df9a3be478c1a8834f080a016c13c827500124794081810700fa197432f86511a922fcc3bf8df328c637e40f58dfb2442109c1f091a10bc937e61a78d49136a0ca4a5f831502420c5c0fd80270c4e37e43ae51e584ea477c8f1834f080a016c152865d0ca22fcc8f98009069e352402d91cb1a2647928f9c29723e31a04a2e51e583e6066c19451e386a20d3c02d93bf06260a6c8e582fa9b670c540908db303f5477e02d82a300fe00fc1a8834f080e344c14e8659277e11246ea94f704f61f644e6c2b9139a304a7a7cfbb1e9e434c438902483b30f2c0ec51d98fb209ea8dccdef278a119457344b988fe12e28dbc7551b29308e56e8acb066e27da4f3c9e71846119c602503d804e0486090903c978f101489c4941978e12bc4a051b58b7649a41194f2595ba5424568432f865e2bba319c7771e4918be31786329747261456d847115b11446288848c8a2f2e8c94285170bc926969e79533134a11944d351af842647c27bdc2d705d63dea8d6cad915a6119456d4db1a6d24c7c33e821e97eb36c45fa91a3867e50d25facbf51621328e9558ca2a33f43642518f4ca2c345845874d81873e36028c5d09d1dca06a47a75189a9861ca28c2c5a50b3e16ac31640798e4606bc03c517b8db61b746a4842107c136466c88d22a2ef1c7c42c4d91818e37c26b6c4491ada113a69fcd3f089d23e62d388f895cf)) (q (ReplayFast.packedGroup 6 0x1216328865d001209d413c84fd0a3e2f1c91784850a3a23345f38d810bce2a027c2d10301e13d668de81ce9b13073c6c491bc9e371274860493192624bf278bc19b0e5136260e7829f1b1237d602d91ca9bc33e7477c81ab1d493626202834d05320ec41cd8d889b6f341491792fd05f536266fa83cf001219445f389bb1b5534164b282fa97632cfc35d8b4097532ec417582ed1df9285656e8a15067e2d9249cc9390c892b365668a5506ee2b3a5cbd0c51eb2127c7a34b8d90de22ae4558adc956b2ad425894d29717418424f907096af150453249d1a46a2c1a19ad2cd13a216c2196c32d15ba2d9c19a8b5685a70b9c1698f16918f07a40fd88c701d6009a196cb8d065a0cec5cb4b618da62c225aacb1f0d762c825a5d021203124f675c80fb1c7524be29e8c368c5b2e2c316483b814624f2316cadd16aa0cd45b1460f8c8e20ec38641e78c36489a0cac11d125d00ee32c862d07c600ec0ca81e70ef2233c4ef860e8c5b06540f387790d3e19cc6ea88cf0c5a00ec15094c48c5b00ec0ca81e7082213dc1f08015003a2e4c307c2a1116907361b08de08077196401d819503ce0a846eb92870d0a49e43078b9a807706540f387790d3e19c46eb88cf29ee4a1c342841109ee2d2c00e801f1a7e5074150827324f22f645b0803b22ce1874448911d0c1e2c0c0e68353245e0b348d2938d26563e12307c5511e3507361be837106da430c47641958d360a840ca88b503ce1de434c860f27ba13fc30380090c0a0a746db85ab039a18b2485cea7114a380a0cac60f214a13fc0e681e7250e242c044804b0c1e113c2be8449001209ec6d08d2701561f641eb815d004e06546c4490b839a429430784ff269e0b345d493dd04f60bd46118367098224520e6c2a1039a2fd40f3928701a652c20e6c60f214a13fc9ee827303ce1a1494380d3296202244858f75039a23b2485cad112164f0c682861d2655323664689a09f23123c4764f77961a0e0c5a04ea18e3e1c848424e1d9336262c1bc89889aff0d9c92a4bfb80de27f25d4c1131aae31041f4924719c92e3e30e8d9c950712c470e4a4989623a82415c9951316266c4158988850726544b7899b0506262212dc0e104b525d64c593af13291cc64c5899517f6266a355d46b28e225d228ac5151eed11f64c5896f070a266a12dc25b1309079e39886ab0542079ca6288b527ba1404307869b1795079e32c81e70e621aac342850308f9079e398869b0a06079a4a9c9531491276ea3d8aad067e2ea249cd15d07791cc632c82a11f222fd48e283e30d561cc49e58b8e8e631a141f191c505423e445fa927929ee3774307829d0d560a8c00489db0ee61cc4467852d09fa035406180d327ba339c1e8821d1272009c0ca8a83186e2c444fe8acf15c635fc12d49db8c1e2fd44ed4f918cb23e425c7c2a30d0a3f5c5c7898b186e26527c8c60f05424a048e2865717b20b3415083e30d560a8c342927924864a4c7eb9289171e08c44c5899513363e443918c36a527471432b82a12525195e3b98656a5271a141f192790c1e276e35580d513b62c0a942c1f31bf52e3e949928501f639545c78e30a50b38147618031250a3aca949ce6101f63b2a944c7e30fba20cc88d85fd0bae3f545d28eb2a50b175c7658ca91d8545168a291a49faf41dc8308fd7171e3b12940c8b524df4f7427e4f1585ae0bb478a403ba00a3fec01d8fc896c3421c8348fdb007700ec5b049db89fa4f7425e82c324de14b496f89daa4f33e0482e90531b963f4a937c8b5186e49ae58891df8d762c4a8e2c69b214b100c307495d841e08144ae507ba0c2491c7c347518a7e1d426cacf81248e414a355c6ab0d3613348ef46ab899a183e307862f853a4efa307c1e70d0a1044307841105420a7445a94c502e213445e5460f88fa533c927447da0fe39748408fd920ca175ca4783ef0bfa11f47c545df80121bf48e24425955a27f20f3c4250ef24534307808903ce0f7e02494b083cf0a74150842503ce22d40b88779229a183c044913303c6160434c80090d0a177c30384d107bd177ea0c93bf1b2a0c9c22485df237e09ea0f3c4250ef21a6489981e70b02151431786390d5518be31784250ef244cc0f1869903ce16042a2860f00120f142d591bb0d571aac83d43c58bc216c41e290a48c1f04543074d9d8b824d1c8a5460f853a4efc15084250c1e0a7445a81710ef244cc0f1819b0641183e21287790d3244cc0f385810a8a183c4768639923a122a307d1eb0c1e18be30382371b3a493a307c699084a1de489981e7123a17842c080090c1e16c431786389a130b941698e2098470bd499682fc865f0cbc61147c580ca2e4a212c42505420a74342926b23c629341efd1990b3a08dc45a94c517ea0bfc0b883ed27760b341ef93bf265601343e2870d0b223422604c5c1181208ca935c11524d549b630e8c46a4d7109434c869d05420a7452682ab24d622d40b885e107be007c6c591eaa4d708dc8cc4415a9f61052665c9db21bd11fe23f90988c73181430383e30d321a740048449199618e2212c3ff084949a607d879080f301e482c47418c3a1d0292fc5c122cd47969868232884b0a749df86050c0e1a6434e82a105460024934844f088a034c06a80c3043a497c45a8bf5073e36dc5c98153188a10948f2917aa4d30a749df86050c0e) (q (ReplayFast.packedGroup 6 0x1714a4087db1422447440291a51c763ae407d8d4a900b40fc85a88052111202e5a58ca31eba410484590b71b3617147b845db859a3a5417d82a71262386c55a8df91e122e5c029822f0b8a529c2eb87910a921f6c3ee856b01f6444488d92c30bfa0c443b385db1015214e4f288531ed6242c15bcf931ef23e8c15b8fa69217170c49e8cdb224a20b45d2890a927b127c7d948539b3608bc2e287db0fc64494429948108ea24f4509ccdb211240fc7b890b494233f447ee8fe91ee23f2a4f2cb4b1eba366c11787db224a328c66d90b28f3337e470d83e30b8a45e42b58f088af7197c242834f073e15ec17d94af057a0aec13c804b001209d43cc82a5128e197433f49af8bae15223ccc00904f20a6c0718e3309fa1dfc78b457b869e09341788c75135e0a9400482750f3213dc2bd91f10cba194421b8d810e6a46741f049af849a121414d800904f21e6427b857d1b1e4f8c9df92d88f3313f43cc8558922f245c87b48e791ce13b435646b38d66274a446d107065120fe25e8638907306a477847998cba13041e78d7517cd094e07d930a849b094c3fa824c8eeb284c255952a849b09e412681cb111a09e412681cb04a6085c0e491010012085c1a8834f027649f42c3874500ca0ca2124c351069e04ec12483288dfb46741524683a99a03c415246799d4a03ec7cb4447923a46ca126c2530fea093220bcbeb1689093613a8417088e1a0c1268f7309b7136c33c424d9fae0ae412646838d063dcc7e0468385e23f5c15d82bd107e2502223c44706a1126e5ba854114e9093624d8b030499126e581900a888f105c13a84470d06136c24d824c8d0719e4805849b8c462c0a223c41704a6121413a8683088e0bec166834f14220bfc41c849b06da32641b5449b8dfa2c0c24d8e211a8e1f6c3f18801106631b415a4447869e09d49178683059a105c1298485001209e417f87751a3a1e6427f89af0b924744a138d49065207cc9f18446935f0f8c37e8b03093638846cd8d470fb61f8c40088330b760ef415a479989ee2a046f395308eeb0bec63a87748d070d3c3cc82fb18ea0b3420b800904ea0bfc41c8ca7142226bc58183530d0600a450985bb22961f6c40089e52086127c8274a139f863eaa508c4030c2120e608f84bd09191e6620b87991072329a4d7d0cd093e43b241cc275245e2c0a3ccc2fb18ea094c3bacde7097a46cc2d383e08cdb3e749239090882f094c3ba872f0e0219b44b2841712811bf6255849d1ced19b612987750e5e196c00486fd04ea19b41a746d99f0a0a92336d19d241a0a9226dc4a509563c6a267c52f0a762e0a129c2531071111e14b82a484a7133c223825305e212ac5dc4253899e111c36c827505f6197c26d8139027609e413a86d9088e133c26d90fd00120d3c3bf825318222ec429d862a84a70e7c89c86dd15020194129802724fa213c05644db849a37a47da424d894a12ac847424980120934124927d1a19133e13a84470cf2188c80586d90656197c2678f731a0619b426d84e7142228741bc8a128cdb1e645b344cf84f219b40e58275088e19e4311900b0db218ec16682f1099e307226dd02b186e4c3c82844cf865626bc26d84e7099e13945148a4f079230bc51e49afa05630dc82889af06aa1aec5cf4c1d8cbe2ec25bccb4116f22c324d7ceeb20563f1461b905110a20d543f08819071519b613a84470cf2188c80586d916061b641a8864f0cb6111c33c900b0db2121433682f10336506c1e785e1149a35e46cc466d85f611cc13a8279069e0bfc4d78c111dd640ac7e290510cda2142311d22f12ca188a33cc6791839402e85484a7212126be13a91dd1d360a6c4d746b18d6214f429d865f14fd1ac653d85410cbe2e1a311c36d06d61ac49ef44478cbe133436c848504f20cac3118bb124d630dc644852f0a762cec2238ef3083e1caa746caeb140e2cf4586814f1999188e36c82750c460a6c9df83511d1a155e2ab834e9f6b2f2491794ea9d1b00241788fd7057a0aec4a08be7091e0f3c28146238ca2197436c8485001209d413c82a506a23a347da8d49062652bc12484fd0a0611cc5f383c91aea188a7dac6d9069d3a36004834f09fa057c54089b505e20aec33f804b128d26be540815f0012196c3278d49073e0a9410e8249052226bc48081fb1aea067a41cc3510db312147da86d9059a09e432f856511c22ec441c8e8d218d20e6297853b0a7a2cec5a3883915391b667da8345059a0ec41d782751fae0a7c13c86d89817127485b46d980120e6c27e865d0ca21b6432f850307c60f241e7872b17ce111c4f38d751816072460b46d98e9a1d5436c4fd785e224c44a04fc1811225027b9cf7312c93ed632f8299053e18ec4378f7f91c230aa7bec3ef29013dce91788cc9e2f19441e789bb12222f9a681cf7f1a0538862558f9298572e8c56d8ad9130a2adc3348c2a85af0b5c7104d89a9da4962264c39909912f1e7e08f731f6a0adc7be4485839e12148c384051eb12a7e82090b3056e42da0ccc00906da0dac0cc862892fb4bfc05d809320151d5e01b8ea8838f1d5c16b81c68eaf40dc16d8f9a8bcf2a844be8469153d121624281ce8a3f1d343aa87570db1121624283e3237912167ac8d89090a14761a281ce890b073c14f8d891a4a451c14c83b10cba194424293bf17e6304478b8ba30ff5) (ReplayFast.packedGroup 6 0x94c09f897307d7173400485b1086604fca2f81190236147c2928c110e1e0aac2f2425385e20b343bf8029086609d413c80090b9a40e45eb877f00120cac63a813f28be472c08c851f182228441f58e6d1daa094c80743eb87d62a145e4847111e9092e1788029134e197c3bf82750012092c3a7875b06da245c1fe843304ea30545f586ad13e62a145e490df21c217c42978bee849700a41fe82f100520f0432889a70cbe10cc13a80090b9a30543ea903906da0dac67e85b10236009c12582a4982b0b341e0827504f2173409c90fd17ee42e4608829515492fde0c780ac8fab2fb42d885d10faa14148dd8bc713e6129484e47d59fee2fbc4f990351f2e40343ea909497df3fdc86890231f7241243eac3b70c4a4c742e286a50fa92fb63bf85a721ee2f5c5f589f319962f225f5d09d17a228a25ebc5a7189a3f7a313c39f062e189a5b9cf3705de3e6a4d3c43d005112164d3848516e5020e02c808297a3426c374909e979703ac4ebcded0fdd264e4c98033806600e475449939dfa00d474e4989947e336226cc995132613644c4493d9eb6128c8754295a6d6064c49e424f852a093a4a1d5310e6a250a47ac8f513ad2f1e86f849d21b12f0e2e285c30b6e3eb25c2cee51f764c2c81249a7934e26a42368b84934f11bc23589a6973f0e741624b838e9e1d54178947496fb11cca2f8fce8847009c075842296eb3e5c0d78ea896d7437c5d486b096974c5c118480b8702202a572c02f00e12b5615c915f06d92abe9059154953f2a047574a7586ce06522edcadd22da176a522c0fb27a9290602f80f2947f06b40d78e9c93c72acc4f14a3d94f625c42388a7c93c70a6461549d793c614d44eb4a29955e14f42a08c2481c3082c07044bb8d9612ea50ec2170aa62daa509c2f1018d28465e38f9a8ea32d045898b47098e283239bcb0314ca29ac39b875092f306ec63a40cf8182033c013497382360daa4a1ca43227230f21bac37514b124f68d9936b0b4e2912498c4bd238521960f681e503851bf61a7800904ea40e415c836d0dfa2f9a429c39b073a0df241fcbed17d211945eb45398a7e14e460a8bc317ee28fc4eb480b870e2c4a3e1c98d163a11c458d472788da11ac4cb43eb950a2f242388c3712e503be23883ea81d703ac07746fd8dfa0d3a330d2391795196e23289788c9f0a7c1a8451f8a3e132a2bdc3990cd21b343b39204890b268c2388b70849b19e471240e39ef65182014c0e300520d32071c7c31016038c014848504ea1d6430884d11796202c2bd9187005215ec07183b1053e0934296800917de196c32787271b02198441f86c1163d20fe5b98f2513464dc45b8480b8052202c14c8350837706fc0dd81fa9017038c27f80e305fe00a4126848504f2202c32f85530c22022474a8bef198e4efc25e85c504661f6c8888e1b172e4d4c784480b8a06038e07187c3853215ee014835081c7038c2bd4759a232188c89c45db96da2df44e28a1c874b005c4a140e3890a09d41268029277e0d4414f83af07c609e419580e309ee0adc1d2872917523dcc7848e1b1bf22ad402985c524d10e9656e89f7156e261456a8207073203642b0815127de21943e187d1127e05f40e18a54856f154c04440e386a20ec41cf800909fa3c5c5404029849a121413a80e3053e00a415b83450c2214b419589310256461c5268bcb1636263458e8ae513fe11c4a0542b781c600a427f84bd05320d149df824d0c220a7c166848504ea09e431d893d05e20adca488cc71c86366c2e2822f0fb644744009125086e0e942ed8a1308c611844cb45db94520fa41f386251c9a2d3c72843a593ca2a7c51483ef0c4a392c7268b4e856f197c5aa4029890a0e942018028833326645948469168500a61f180e30762093450884f70cbe19743288437243a15142b680e305324efc1a283b1075e0e6c1268485001209d413c863b00521d543a794bf0eb24f42014c2cd04ea09e431d883f147a176c1788c751016214c22883e123420d4c0cc8029056d28f62f292111b56244463a83e108a2214a3acc45b0eb21adc178893c8d1b1d9c3468a409423038c14c848507c60ec414f839b059a0934004827504f213f425e83c9086e3c5c395880a921706ec09d81fb0fd302b40ae440fa62e452a071c0e30c2228443f4824d090a002413a8279069e0e7c5a58a75081e28f409d88051215103e17d8bd123d64fdc4b2840f149a2f2c8554a75869e18441668a7509a2293454091390a8a259253acbcb14e92d2e1cf80090cb6193c6a4918892630bec49891ea94eb2e6ca6e4a3d837e06ec40281fa945328a41f383e91d0128a686a83ef1cf9279685e849f21b5214e1668852927b0bec2ed893113c91fa6071848504f2284449e8e950c220b341a784ff05fe12f470d8df91e122e5c9a985c50fd2452a508c0e3049a10dc40149e59c362e5c1fa83ef1b4524f617887999a860d3a071c0e30af712141d2d2010821038e126857b127a0bec166834f295e0af415d80e30aa613f2071c279090a012c0d0824d001209d407182a504fa251ca1e85b323aa3a5402583d1097a009c70d8ab51bf22e5c3cc8f0901160e9403489ae81c7002410980e328f124f6004827504f206fc0dd813b069e0e7c40281fb121710dc6fd4805a8ca54a415242b7900a3dac15b85c3127a45141de4805845e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d432e865f031e18ec00482a517ea09f439a84d3049a176c1be8583079e18a463244dd8cba0a4c0c783e3005215941738f028527063c1499187087a18ec32e8275053200a426e82fd0acb23fc4b944dd89ba36343a189d31efe0b9c9648dbb0b3113763ea82e713c50a4e21e8437031e197c1528275005209f4149950509ba0bf42b2897289bb02245fa84dd09a50a4e21b82a50e6a10f4014865d031e0a4c3fd94b105fa00544b9860b079e23ea149c437054a1cd432e86510cbe10f40c783e30a9a238414947fb97ea1f5417389a522090a4e3bf8029054a00242cc87fb2476269445a829305e91a068688fb90d023b8a402d5450d6a147a18fd0fd126a072a126c24d0cfe27bc4d2831f20e51dd61e684228d03024c2464295852a16848d9467f95660b9c8918f74849b0b9c8898f74837f0b9c8f68f74831f197c0c7419981aa50720c7c1bf09ee093416684cd07c60024328865d04ea063c3ba82a501de0bd4160867f01e2066415e89888cff17b43409102833322d483d862b0d760662149c3a1057a0a4c6a48c450cfe35ea3bac7f9052f269c3fa418f84ea09e40df84f7049a0b3426683e30012068410b8553243a2eec0688d3903921acc94887f50e8e4dac0c7804d079a0a9407782972a2a473412388b50eea20144a788dd1f02242c816494f893a396a46ec7210c5520168378f8d20063b2404c848c8eeb41d424e90708d030af45f342c1878252c20dfc775049a197c13a829907fa4efc01482f5126206fc3408b8a837f093417a893108060ff40df82cd07c60b044028681a8b61caa160c24d05fa0bd408e8775037e133431d852d11ba13f415e82c1079205bc1418b270e561a04375868e900b20144f39247217a365c51448dd89fa15644a788dc8eeb197c3bf80ef0cba19441fe824d07c60bd41668009054a09d44f988b51f0a1dd24f9c2bd05262626a5f917c8fd307ac0f987e88cb735244f945e79542179c238865a92c30ce40d781ad1d2d196e550865b0bcd242e24e82be900b306c7d2448d806a31620dfc48d037e085406a84fd049a002417e813b100a0f443594805849a13f4266863b087a15341e4861f08061cac5c589e50dd61a020dfc24d09fa06fc5dd80d521fa034407782f50272002427e80d504ea20145fb9394900b13f41e48433059a0f8c00483cf17ce0af445a87758e5641ea0dfc43701de035417e81bf001209d415288050742242a359d27d03910fae4c4918a86733c7482d81ab1d810c7e56e833907d6307c50a424d87fa2864014865f07c609e418f84f70ff20224692855325224dac12688aa863f18ec18f82991efe286404480291eea0c7c14c827514320b149df926e8d03282c5948b430d022cfa18fc275143200a432e865f00120a943ba80890efe0a945fa83e300120c7c359907b1f0a26923bac65f0efe09d4014865d1eea022418fc2c524de0a4e149831e858b0474162424d849a28b41758774849b258451e82e5049928f616f87748d67454427e42c5a3da1acc1624a198052197c1f1827504f20b9c50c87f917ea284426e8d94943300a4173863b13c600a45fa910528b62692508c5530395012e069804a93e74a14192416f967e2bac19b8a0682db05b40b78e1893c32594245849115020a4409349c78b4e1b5ca1949bda77e253a173c9bd05ca0b841738ef8937b2d7c17582ed1ded25f601b8c26922f245c17082e51f2d25ce6fa84108ddb4f34376944692bb27d4563833f1579245e87d8f8690e309949c447d5a3f61ca647f84108dfb18a41b846839b2e42f2311ce550bcb127c72d44dd86fa188c47644d39f023c747fc887120a90b4e16984dc891b0ff401443eb96d20cfc50c43d396e60bac1768f0084a7094c59884d51415094e2698db284934ffc4ae40ef801200a413c80ef04a64a4410b8433087a541490e8bbb220207243a287430092046c1a8950f05e213dc24686b704922f9a129c35104a618ec13c827501de197c1e98f59295a0fac1a793f70d0636244e386bb133611bc5a245398bea352a1f5c27907a6094c7ac8e950c2200a421e843304ea0fac7688e691f2e427c66c897d25f2351a1f5c65f0dfa2c0a1e9c029087a10cc12982791d3d094e01483fd04a50afe73580fb1da5094e014843301de09d413c80090b9a094a155ced701f639ba129c43d0ca20f042c1858103c207943a28747015a1fbc12984891525094e15291ef052d07d6a2f8db681df00a407782750b9a0f1c219843d00920a9413e8735137a140c0fa424b9e720bbc7ce41f5951e12947a741c784f2072c39486b116d6071c7758f5b035228f2077c35100520ff412580290ca2173407782fb001252fc15e834e81df092c13c89a70052194432f827505f6072c1e0877f086600242e6863b04a607d48e18c11055640e491782bf1796275449e88f501de179c7da853883eb0f3c549941b1b5607d428f42aba38630441558dab0b6217941e98dfd2341094e17d81cb086617341298a9320722fb2129d1c31822467a125c24b06a1071e0e386b12151092e01483fd05e200a41e08651134e197c219827504f200242e6824b0eaa1d3c129813921fa2fdc85c94bf052a1ada129c77f0e9e0bc41b68b8307d5092e1258029134e197c219827904a643f43f786ad93c21aec4ea425384960bc401483c10ca2269c32f877f04ea) (ReplayFast.packedGroup 6 0xf2410f845d0eaa1d1c3a785e923121cba2f4c9730fd105860b093dd0bd20c9a0b0d1f325fa169c35784cb07c104f6083810301ea04141918d1300fa01ec37d8a9f045a048401380a903f6101421b858313d61af414d829f0cba197c70887e90dfa0f3c0b08c45027a36ec54747e99606305c82d478b806a4c1ca4346fb845a349c055903c8ac3419c7c194851ff510961738adc875704c40998a5486470a7c35e88b517ea01f4195815300f6002401394630df610945a38b0105362c4415194b50ec2282c10483790756207c407832b116a4f74598856112ba19a44e186c706460a9c408914114d2354c59c442580fa0cac45a8bf502a601ec00480270df64f7415194b50ece10944fe8b0916261584365829b28c6257457983990cd21bdc442886327dd109615194b50ece01f419588b517ea054c03d8009004e1bec9ee833f140615843658a0d17ea0a8ca5a88b5020a041c14d946312ba10944fd86691386207c3e7921713d2432c2a98e108df7002432f86fb020a09ea2afc3950abd1bee03e832b116a2fd40a9807b004e041405582751a2611222ffc2bd138d0986005804d04c209f48aa45eb87ea48a218dc74d0e8a17ac18d42c78e8a0c5c163455f8df6157c45d441b815e31821a6d1ff0fc61e9c3ed9125006a186c049841b244e02ec2828c5486633db419886bd1f990cc61988b4b203e344c80b946d20390cc671e8053203a0cc480f834d01ea1fa21a6c2a307c60fa480b85cb29f90cc6017805301ea175c2dd83f50f1601cc16687970f3e444444793530bfe0bfc198834d1ff906de01a82e5036e16549134be58b9a2f92607cc0f0645313607d8dc2987b2d2c2039262985f0104615c3e324c530a65a59572984f050ca4d4c258286021a60fc7a70b2d1e369d5800b0f1905065a58140931303ec4c44c1d8cb200a260acf59157a050a5f7c091221e1e948ad8b5b01760dfc64d4bed97da0e1c1c28ace97db29541c18a5a97d720641c74bd7874a471a5e5d2152335128677b8f8309423e22137c26f004d2f2633094c4974b0d445d243b387660eb25e3c1430c212f0e14e92369473014c51c4bb18ee61a7a5d2cbf5182213f411b4b9f8b824792207c03525e64e820dbc5c505ca103a07cc1d701f206da5cbc48f09b5141e34583e712710ee61dc85068a9f13c42a74b9188de2daa5c5c18524052e0e151808696ff1c4c6a24b7381b219a414a4b6b840e01bc27a876b067e549407f4b6196c21db49fe4b61967a1d9c59f4b5f89e6082c640817491f723ec2084b5788ae2c625a5c40711a12b8e30e8262957b0a7c0e74811902248d2552cded08452a862e28b4a953f044c63b8ce527ca34d2549c30119492a3e8b79064950b30a4a434a3d9bde3a3251cc02f19f528be0f08528944f016c95e431b86360942510cc7507b928665b08ae2942b2c3c61b8b3c93e7140c747497ba77e2a7a0e4c213039204e409d897a93cf46dc194473d8e7a473a4f1c669296d2756220843f0e65274e7f78fb90f163a124ddc21319a10f766a083dc934b173401449898d16327a4bec9111afe1d720aacb91145e0554510426f84de09ea4bdcff5037525ce4f58558929f170491194868da32a0496c83e0831f063c53443698a6e420a053c0a70da218d41b447498e9229722e1c5c32305242e204951891ff08a4032802691bb1ccc8ee94a28dfb002437e48d185461842402c74b25450b5e17582d68ff74b3c33047e98b8a1e42389c5f714711a1e3438712849309249ff8a068fa71f4c0ca45e98bd20f823eacee91ea606a485046278c4e506a394cdf91c3600bc39447bb9d520bbc74e472997861ca2163cb9f058d1d660ab83288ad330dc2b4409b813603ca394cdf9172e34ec78446d98e9a43ba358cde916ae2d02356c53512f51a062eb913c8cff3ddc56c465b869e00ea051c2711f8e028c6904633873e214c5078d508c53428c2518f368c0725f45d241438cb2050a2f3c29d0bb74efc01d45999e763be47888e151d3216ec5224565846a16ec68f451f88e6289c09f44cf899e2e1c29a8b7e89bb4b2417341ef899a07ba0e8c19303a1134e19f89c4849f01741274489873618ca1e9c0c9235d0e9e11691708317088c0c543638e760d8a18fc5a109110a562378602852733c4468428380121eea126cf4327b907d619983a6838f10f4394418f967214cc59f4143831e0024328865d04f209d40e3802901de0f04219839b230e0a641d8814318221fa44dd9545123a147a0a1c1c7028618ec0c782930cbe194432e827904ea00a407783450866461c1d883af03ea0bc41e082cd049a517c09f8aa502360dac593828308e22ec2126c433078209e432f8009182a1acc1e686ac83eb0f040048bbb05f607d41268c110fd22012126c2cd049a0a541f58680852b179c4ea85411279093600483cb1906305c49e41c7828609d413c8293031e002417e82f5023a071c1e084330582541487e8bf72172009c6088295079a1cac5e341c782860bf432e818f0ac9050e13a82790526063c26e83c102860d441d7834d0736461c14c8759063e304404481c707a63dcc358893c8287137421983c104ea09e432e86510526063c004824d0c0234940448143267a541408e831f0cfe3dd432d8aa5042a1b644d2424d831e18ec173824d230e278a126c2e705262eec26e84330782)) (q (ReplayFast.packedGroup 6 0x54f45ae412d93c20e741d0812d14621a6c13d83079a461122096d313025a17bc0898347047200ec1cf839d09ba33043f187a70fb620046218c41068e0e841cd913f093e314498882f5187e0c045a48d7316a62d646ae8004828b0e6c0e7412da626044c1a38c4d025a37441a3823900ce00ec4f089eb178d04b61a3823900ce00ec0898c4d146628d43a587530c760d1ca4083e3290e1cb43f18053007a0c1c3d383b5068e088c00b808b004649943c781a1025a214c0a28cac946b0bd49888dbe860f0e741d0830704e128ce31d89e104f51f2e100916727322d6c4d98c9b0a821d8463487cb25d128c61d0839b16960a923f3c3e30fcd27ae5a5916293c302bc1c8809e93bb4e6c1de85b91f1d016602c938b00f6472a4edc3970d9a4dfa4e9c2a31411271e0bd8bb0934b39bc2188e66930310c484a48398d1620e24b9c2ff069d20e607d90148163186c049918f24e621b2009c0b100d2004a20bc417164106b641c81ad03563b6241cc839215d25862c4855892b73b5438f8eee8c6712bc319493b9db606a4845407f80f601fa49cc2a3005124d61f1861091ab447440088d492530fa445248d58d4a2d3a45dc9810a6e277218cc3191b0522c61e58efd005a38a2447c669051122161fa947690c703244dd431f8b560c7a1afc35f1a3121762df9174907f14dc5c545af8dae519a22ec5af08b9204603d84108fe301ec6d844e18a761382163c755058d017602e8a3a8fd301ec08447e79696021a329c65313491f5e4ed8c888e6f14b439b462b84a618aa3d1d14315151e361cf89e08e4f1f5c5be46f98b7e24e218fc5af063d1ace00486b288bb169c22e44158bc2105233ec54d125117ae75194811d8517462a894f88b53032c6c98d13089d07e65b88b6f12b6119c0fc44e18416139c65a44d18092443215fc2bf213112ee5f68b1315be0e04535433992c20ce476481a91e51117e41f845f180a11ac60040818086102c04043d5888200a21e5c02f0072386212dc68b188d090e518896708e228ca0aac3d5079613442d4832b0e4e19f43f781e507aa17842f6821f07961cd42e886f902aa090c742825b0976282c5038841054227f225dc06f132a26443f8899884b727fc4c68b17163e2c6c9f7928f1545090e195824313fe2c5c58f8b1b2a4e0a8458242438486096c27084bb07ea01bc42e8769132913864af846d140d12ee9ff84e084b726642368b3e848726442368b2c82ab0cac1528b6102aa1abc91987c3140e2cb459e85f710b9055674290e11fde3d347dc909b00a6351c2dd82e90fb63c9488883450486096c4e989ff02aa2c5c58f8b1b163a081c25d425b984201bc9ff899904b626522d4c7270cfa1fbc0f281f307aa17842f6821f07961cd42d485a50b3a114490d85eb0df2135c83990e1173a22d49108a0b054230622f5c7a30bd628d41f8c3f307e239822f5c7a30f1a24ec72e907f20da17ac6a38ec70fb609cc8928cdb20011e8e45a82a1230e1abc0b7478d93fe257ca5c846f116a0a84504472f8e5e3ef42dc8fa48e5f16ec2e390bc8e4f19f410f83cb010d1bee3bc88d48df316248c382a48d5f1c9c3e14633895224f22fcc5052a7517a61f785b90f19159666d9135015915861fa85078b761a2c8968836894303ec1f98790893303ec9de44778bae159222ec6d51ae910be5ed846308da2dda206d0cf14d10e461c883a107364d121c8c42f022a1d2c3a9842f04f21cb41c88685073a0e7c1cd80af02263214167931309ba0bd46608a0f0c662b743ef8d65038210348ad841c885f1d2c13c8dda87230d1c11c839f07360504897865a864701ec0a1430d9d42416c38e905e85b31d843b7838a855f1f9c9a941618df20abc957415da2ea024c980413d84e60dc2083c2db1c8901ee55e807a820710c47e2407d832e124203dcd1300f60c8c0828b4b01ea0f8c03e8ecb1f1e419c9cd88350f5202b413a9004815b00d4696407d815a0c8c0828107020601f41f1815d1d763a8c761813d248d057603d832301ea0f8c0ae8f83006e16e41de88350f5209d46968f6682bb03d4a42807b0646052413a8ffa82930f8ca40413d98ee0b3416c89351d2d01ee68986bd064604145a583e300f63b2c7628ecd1d663b0c345845c811f47d47c7407b864602b435e807b00fa0f8c0a4810702062d2c047822b027a022c013809302ba049c4808003094247dc694415d9a4e35520a4c6bd015a01f41f18b4b00f6040c0838323011e08ac09e808b004e40bc0898901024e3c7c8318f8305b2101424c923a827b03d42b0906920ce3f542f485b50bae04f405b8d2b0f4504f601a8f82811f03d4047856120c241a48178ffb20ce22c4448911d25f6414a047c30d054603d4001808b0126023c04680911a6a3ffc8028fc91a660cc47fd90070b72175c1de83910d16141c417838908ee185430c86170012446c1028451085e009c2fc81fb25761da40a4815d172a43ca056c6bd06460414083810300f601f45a580f507c608b468980ad027a1bec0b0808b004e048463b80911a6905860b085e90ac23b2c762868b1d9917a683090690d16419a2b0d1f7255905865ec81611d963acc761845d9b963a8a0b0d2ad0ac104f60828d13089202b66898405045a1af41918105020e040c03d807d01ea04f414f8275153e0484013826b17ee02b40f5819702c2) (ReplayFast.packedGroup 6 0x943c942f3804a1f42156c02511850aa6012888684ef0e9c87741ef83de2ee46a684ab1eb503a6017823281030ccc667407785d24e02012c3010612009404082a901d20d74258949f00ed03a61808309087e0092040c49f087e0d72012c357004a0bcc38e83010612127425584a5095e0aa41ae80e900ee0c2c156835b04ee032c0dc81bd0eb60202156c02f086a0ab430d893c86030094179830106ae12fc2578076897f129407484ab06ba164c154830787fa0c1a180c02505e6164c154830101d20c2c268835d096201dc08f84bf055a12f428844bf8ac612fa268c43109a20ab2180c3010ac610c42ae82ac89a3158c9ac88430fca1ea42c982a9006a4d948ff931909a201da2c9c49f06ba164c156849d08620d5a2c9c5630abb12fc18544d1859a068426844bfa6b2210c3f285bd2aed06de37581b6888f1f2c22391bb097e144c39e402584f20092180c4a706b9009613a8309004a0c2c6b4803510a21f6c3f191250f4e32bc24a82ad086e0d5a168c30105a2164a1b1c66901b218f431f855d1bc61ff48cb802b10e645a4407919b111e1c2c97f805313861e840c3836293d7461c8a68779054927861458d2286630244049833093af3954a408e228c5302b425486288ae71bac697857293670834a7f49af8ff20a924bec06f040e21dc43c87bd221205e44bcc1db0bb9121e01384870a4d24f62e09223046518ce7ab8633127a12747aa412f825e02b236fcb1119122cfa18cc6df0e79027e04f8318928b027c6f5483b813e20ea0e4c09f039124e604f8dc8926f027c4be47d3813e1f4a28fc09f0a3d028e04f80a29267027c5574447813e111a496c09f12f106ee04f81ba832b027c0ca43c5813e0f1231cc09f0c71231e04f88c6923b027c9084919813e362a48ac09f1555244604f92448243027c090490f813e36aa480c09f1b09235e04f8bf09173027c4a241e9813e07a2438c09f11ad213e04f884e90a7027c49b4817813e24ca402c09f12591f2e04f891c8f87027c48c47c1813e24523aec09f1221049e04f81268eb7027c4874753813e22e23a5c09f12011cf604f875c83f7027c0fd4711828609ea357c47128f51a864c58b0508c62c1a340c09f107609c22eec207249916663e186af132a11bc59e416d82da2e722b5c30d15bd116e1a8803a86cb4584582435f83fe4faa147c09f05e20474163856b06be0c542cc828f0d0223e41a0938906ce0d943ae81fb08b61772340c09f0d3229d448a459985e2193c34e83b111f221c4152435f85e20d7c1d883488ad70ebc1a8428f813e0994147819486bf288c1af869911f115865de85f708d61cf21cfc5bb135d0e760ec89d687370ba401c8816815b0e6c79d839f1e5e0ffc1cd8f3b073e3cbca8c839b1e760e7c7978e99015a286c70a40ad9df202b479e9487015a3cf477c85c10fc61e9c79980fb0b2e002c1ce83e30f210e763f187a7015a3cf479991911e223be42cb800b0b8200d49938f3101f6001493d87db10ae0e7c797839b1e76172c2508f370bc246fc350933f07363cec1cf8f2f259e4bbc25a8f35090614dc2188f3887373ccc77c839d1c2a351c1ce80ad1e7a385477c83f50d1617043ef87dd22b6446c8b3881307350f1e2b09267290d0e761ce839f9e660e7c79d83e729023be21d0c68b1b950e7e1d08e15073e55ca1d0cef929020fa4799439f8742385414d80ad1e7a0e7c79780f5277e3c1c6de8f3287433be41cf8f2f16963ccca368f3a873f0a8c1cf95551e750e7e1cf8d131c290e7e0568f3d1e661a2c2da80f507ea033474c829b0056327c9df8f0687373c1c41e8f10815b02b41cd827904ea1664799439b87360e766898f2e87373ccc0568f3b1df216ec13c8e9904ea3c4404883e7255a03d461240ad9e6602b413c8e98815b02b4797869b0b9209d47888ef90122171c2b394f11c2902b61ff8f330d36286c70a85cd0c1a3c1c02984411d320e6c77c802f01f601cc3cd87a5015a09d4788439b87c627b21a3c93902850b3e33a8414855f01ec9f141f7840e1f04960412d8bae0aba050c9e9026a27da04fc74b0eb6027c16780a1025a10f421f9340825b04b404f91db0b3a07dc3ad80a108621fbc9d340a1825a02845268f5e81431d2c0504307aad6314a167c2cf060e458c1cd809f0862027c2e5812d0eb607dc1a383c687374d241d0839d059e1a6c1c8d08d08950d1e00a87ef23550c1e50d809e859f027c2e58621025b027c1ff9313025a0b3c1c882fc859f0b3c0968307013e10fc4024307825a0b3c6ee839f07364bc49a48a0f019212ec6a842cf825a110404f41458b8215aa096c09f0eb61d2c1ff84012682027c20091630285044e2e3803704661f8ca4087df22b61e9c3ed911d27aa1f2c4d9409f825a051404f8dcd025a051404f81131efa33da04fc11307d20c1c167809f072244fc63c430782260d1c62680fb0bd2343a0a2c307025a044c1a38d1704f21c440148685028a317c618868118950516089812d060e345c0a2871184f233946b18c77007a32fc3f188331aae0ed62dc8710860f04b40898347060e3214167809f007a0e4463c8c9318e6325c13d82eb0bae1a9412b8a8918dd0c1e1838cf286f3103c0d094b0860f02bc1d0839d060d04b68ac89e1068e0e741cf839b025a31e46428c7305b64c4c63b82f5060229bc5a98b5106f2))) (q (q (ReplayFast.packedGroup 6 0x21aa3d6c55517c239a20fbc46f00de318c0ed81f6820311bc2fb8101149a2d8459f92d110f244244cf897c820304045268b610bee2cfc968887f105225f4103806f22c2254490c8cc3234654f445a895d117a2f82080ca4d16c217dc59f92d110fe20a443c910910ee1ef4237897d040e01bc3a487ad22c2486408085dd0352076ca3f47ad92fa17dc5b08b3f149a4b4443c910908de267a0bbc46f12fa17dc3fc899f0f5a1ef4195897d00de48e442f817715de04cc1a28f24933f177406c8299158d25f64be8a089313282c5538a6892fb282c2fb89fe92db28244cb806f16392516a9a8ad0923b48d41c2928304b922f60c882b9117923e60248944838f13dc0e348c38f5e465a45dc27b0e224782443c203041a25c2440d13911f5210e3028f26907734f45db84a91e911d5e3ab803d006a3b6a3abc7571f49149e9c88c750a4d20b614d821c8f0f1e1c6cd8e2700563a9a280d23729521a7a26bc4d70a0201e23ffccff1a2634023f3c4f108da25f49ec47d18a0601e213fc27f03bd1f2e7688f97213e521480647c5957a2a52242c2e705fa1212212c2fd08490d261508348884b33b4212470980aa01fa02fd2f50b4e1c24977805f1259174e25e840325de007c9a7848e86b7174c2ea835a80ff01fc042416d973a05b492e479f853209c438846218d4e4c2c80943c78a06293403c4237811229cc02742298112013a03cc0791cba416411b879f045218840428043078e1f123cfc0791cba1e7c1f18401150d1f167c580791cba010c020923b05d2013a3cfc079010e3972310c07900b639721e3d06520e6377c11bc0791cba08dc50d9064846f41647c5913f046e0f8c8cc4079878e41fc033807900ce1e7c54343c78f8a42042f7806720e652e47c5802f078e351c76387e30fbe20cc8ad9195273a188483247c59abe41cc07d82751f1652148004793805616d41fa898880f341cc72e8f8b005e01e4139827920b2400484082b10e3e1f7c8ad912080f301e47638793178e420472e8f8b0f3e1d6a03cc3ff00f1188621a906c80f301e43108ec680f341cc34d908100f241b472e802b0d0a03ec80a85c11f1501e6839869b2102397407d8685086201e483e479f8f3e0454a5c479f87c6397483285e70f3d188611b86208f271e4c839479f846e0fbca7e907e8f2739743c9906507d22a1a3c9c29b1cba03d47c5879311a241fca5c85bb1a9649023c9c3ff0451095631d8c60845341fc7c5807b1cba0f8c07a85bb1a961af47ec415780c209540ab815f0f2608a4325923111f23e423c9c061178508a62f18061246e45fc08c81f303c608a414d829d184e09ec06789388e13100c9dc4107820e388a080c77102011ab615195548c83047417892c68c0728bc92945b9886a148a165c0e31a2a245a090c2fd05f6048418a82ca8acf00e417493388a0f521c9338506838f050c0e3807b082210f409141c78b921a6c0a1807b038e048a1f3c8bb0a821ab21dac1ab21910dee1ff95188673517c4b642ad8e3a427212dc70922cd03a62e0840e816b1ffc156404f9e46013c78f80e90b9602d474b83ff0c4103a605a8e97009e3c7c2208ef71e563cb42da868b016a3a5c0278f1f086a10fc3e28f211e52186c38e86411126446c07482731e1e096c7098105010503a67958f2d0b6a1a2c0278f1f1e0a180c40940b5816a384c0278d131e3d02d605a8f2d1dee03a4790804f1e3e03ec05787930fc61e9c05c8431067103a605a8f2d1dee03a479580fb0056013c78f85c12aae405205acef70b8a02d2074c0e91e5a0f1c77b40e99dee16ec05aca4504ea3c3a027c04f1e5a0dec709827504f23c3c1da8e96809f16fc0278e1307d2229441a87e501d23bda027c0b5009e1a2c3f38f2a809f0f9c787804f04e63a5a1f3cef7007a013c74b82791e5a0b9c5c743b59dee068e04885c70acd013e0278e1307d202d677b913f1e39013e0278c291e55013e1da883122b6013c1bd8f2d22ca3c72027ccab1c260f9c2dc80fb07120ed4417911b106a1e7c2c595392302002c027805109e62d7c10580b503460d5a3e2cf291e5a3c84222861b08021f147098ef7005e24f23e2c7231e39180e7958f2307ea344c70943a187ce0e821bdc37b0f8a3c7a1bdc2791d2e09d478780911dee00d43e88f2b0b763c743e5860313ba491c19c882d06f610dc88e91a51e411f2e3e887cb1e551f465a58c248f970f9c79147c58646535a3c9c5c101d1096e312825a8f0f00dc018803d1c051d6e07d85c127421e443f1800b183d1c2e38f90e68d87283419f8b128d0f05449fa45738bae15ca31fc76b09ea222231eca6714be25bc532820f190d088e30d83b70b6e175c111859b112a1f6c3618786890f2c1c5948a0109a62c8a02bd1ef00ca121a02ac05500ae24b2316cb1b160a406c8e0433181ea0cc405b4613803a1f121d5cad116420e0c58240a1875602822c9c4b11e01040e0818fa88b1b067c0fd44238012108a2b1d1fd0ab115768508f971da20d3484a432d8c5a267c236832c885f20ec0cf41f9885e07e2288c093081e4c642c6934289a30a6455b4375959a0dd452d837b15e50dd61c083748983130448e44c9a216546a25fc00923a5009601289da874f0094343435d804a13221adc0250c250d5e01292b086670094894430b804a28da184c0251101077e01281de8603) (ReplayFast.packedGroup 6 0x167c2d585ad039a009c00a804707c232ec31b81a6839b16940e640278b5a169403d86bd053605c414f82a301ea0f8c5c991070e8a0c8496a8c1100f22fd486594b5059a0aec01383cd019a363c0fe848708ca48fc643423985e20474163823888bb3ee4175909a88471d142c343fb8dde03421e9c6ed01a10ea633b8946874f3f4c82e8e5320be1e4c82b439380de17743d983fa87031354343436f8cea108a1b1c4711875027e0f5809e85c30b8478a431f8daa0c7a187c0150c250a4e2d0845c84ff100c39685cf255109764aa88dc847308b43e9421598ea147a0efc8e315a90726471836e837f1a241d3419188de2dfa0c7c1c9275106361f187fa82fb0b340df4177894e29220b2cbf5116a0ae4190412d883e445a084cbe50646021c14f82a31eb205049c982e705fa3c945fa9067020312c402740f98d7a021a073c7f909f9034607c8b3f01a21df450580e715ba1fe41a2829f05320cac5778999158e0e5c0a780d9243a461c53484cd0fea115c2a28b3881cf21bc06880f928062cfa068c0f9167e174407c8b3f01ce034409681772a0a154c50e80d509ee2f845dd929116624dac23f8b3881cf03e459f85d1025a03e459f817701ce28745f040e781f22cfc09681770aa603e459f812d1686184458f80d1271e427c080899901963bcc9c98a1081a304b45a18b1101f22cfc49180d1163e11bc2308999165208649248de701ce282c5a381771672042410480cb0aa64ecca7288710b52064431d8be10a6a2272068c0f9167e034456e81650aaa21ba0b2cadd162229a41c08089131202b2068c12d01a229a40bb80f9167e282c0988b11025a2d0c3b79249251a15fc4cc81e1099a13dc2348b31165205446f38ccd167222d40c2853727e2472462e40d1825a2d0c07c8b3f1246085c90e85530e8e03440c68775165211a44cc807b1de504b607c825d167d03e607c856d025a28a45a38a6902ca2c040be818f1686077c14f899883bf1bdc0c1837f22ae273c23880af0c76318440a418f854205f609680f9162205dc07c856d025a28a45a3817d14d1059607c856d025a28a45a38a6902ca2c440bb817d8caa160459c416582ca2b1c07c856d025a28a44928921053e266446182a11685059609680f905320a740bb412d81f229a42b68165168604b40be8a9103be2c4410a884704ca063c45f921307022b74a6088b4842b077c0b2817d0549077e0be8999025a1c0c0b28b43124a248414c8ac70f5e465c29689b882fb0a7c5888a0b01f229a40be894b15b905f6505829f162205945a180f914d208142b6812d03661e8c413887b0a9e2c7c40f91691046218414d8ac70cd205f414281df04720d3c3c2831d0db626d4149417d85362b1c4118809104e06cc14f8b110726282c12b91a723ba53040be82a715de0c3c0a7827e83bf0a143378239165236b41e48aef1662304436941b3853e0cac5fa88b50313512436d86d7052504b607c8a690a7a2c040b28b43031226648cb887f105204b45888377242d04b607c8a69040a14f45808165168606244cc919710f2228c884887322d221fc2b68a9103062d8450588e105322b1c06c88ef111e2f4c3fe85dd061616d40964189960203e4534829f1416479c588416581f229a450582a11622479c0ef41118ee2387c43f88290ada0eca07cc1a1124a2484a9e8b470ec6059407c8b4303660a7c14c8999158e083c1cc80d90cd219f459c853125ae378c3fe9373186621cc3d7802b0b6a0d8c8b488671602466c44781890a1a02445f78053060204443c441b382ca54f45a38b1103662b741c1853b242506ce07c81b3054a26645888b4302ca54f45a3853b118222fc5f088bd116906ce58881652a7a15b44918213141606cc1958bf5116a51943f494450fae0f4c0c88c4528c622e477a4165aa7a2d1c2b6821515222d0c1508b110a7605941d4421585462d0c2358465163e2ca403d8d9283ef08543bb829924e106ce47086de81f315b41508b1101f214eca9e8b4681f303e40b283a9168d03e607c81f682eb21dc43a87bd224e05d40ea81b287530ea412ed28704b90ea659f92cb1415059607c8b4707462cfc1c1838517c22b7453481650276238461b832b116a0ae4a3186d9286105961d188e1186e0cac63d88b481f30ea459c80f902ca0ddc0efccb3160103e659f9213242e470441380f902cb54f453440f98f9a0a8c4cc8b3f0726083c0c28c5b01f2077c0b28a0a8cab06143b882a313320e148e084a918b9160659f82a313320ea45a38385242647042368467163e2ca41e48c10875319542a587011e8109765348a0b0ef209740c1818516022ce42a285810fea133458883a9168e21bc4578add033a22d212eca691416097459c85450fea2c4448e8b470753195406f425d84ba17445a3425d94d2282c3d681f785422c420bbc177168e29a442f8177168e2c445349235104e1f345058b47162229a41c282030eca07dc09181310a8213344378c690752316c12e8adc90bf282c5a18b1104061d944cc923510be1eb459c485f8a8a379c5238b288f5b061448e425d916a2c040ce8b3883ef151459c818504b905de5a18b47162229a41c28b3f145247049098a4d182211941e48b28820317dc080817722c225f42aa841709d61dbc07a808708de01bca918aef03ee0cac8d187ad188a22f411c8ac70cd2)) (q (ReplayFast.packedGroup 6 0x29ac4b78761108909361258029131e2c9432c80130eda0cac3f38a008497050c60e8441086610f432c802908a21cd41c38659043e092c009824d07860f862fb80d087873b9c7de90e51d12435488a81af0a210e1e009863b1636263455f865f0cd22c846198531054a39ec33e8b1886e32c6c4c68b150eda21121afc3af04390cc6a48948084971a6c0148bc6843f050c01486590b3100a614f81cf054600a421e83d5245a4b8c32f8433066209d410f835f04950dae62983ea84970a7c0e780f5245a1f2c25d8b03059a0dac5c282f1147e1cda10fc01b053e0cc40e782a3005210f41ea922d25c6197c219865304ea18ec308829f13de073c91682a318a6092c29486f30e9e087c1b88bad143e117c05681ad1c0249441fa8e7a8497002491682a301ea004c1c3824b09760dc458189591975092e12590111f3a4c2c76b43879cf611aca754371975a287c1c2845e86630e1c00d829f039e0a8c1ea80290ca609d47199249241a19442198351069e07b40f98743059a4b8c1b8852900120f0c5818d0705e2259474a80ad07c208bc3f187a709460cc476943e18c2237843a48f9e8787006c14f82a30052369465e43878546269a097c387025d0dce58a898d08d22c72126ce69213e0fdc75f41d1a77e440c521824d22710546004884282234eec45240df829e0d5a009c013017f1aec068401380262c3c5048b452a7a299c05f80d1296a13b40888b3d0afe282405f8013161e2d14a9e8a67296a03442768111167a1dac098888909a625b427b8b2e802728245a2953d14ce04c405f8997040e037c59e8a4f0a7a07440f0837301a22d84441801310ee1ef41378aed27e22bfc1ca818305322b1406c88cb02a205c45974373968a54f40448a0914ce04c40688bd50026013a0e8cb450eee454c068801386562d14a9e8a6701be2cf429e8a4f141204c405f8997040e247c48d876911062d7c93b8175029e052c03680fb15da004c32f8345113602243238f5281bf02fc4cb8299158a03641cc87f9065603440e88adb02162bb4504814f09da1aec22b8b45166e197c06f41d1859a500c4378ada817f02fc14f8b0e817f074459e80d1017e155435d8b44817f074459e80d10746492405f41d183a20e8ca5a41d186e614ec29e852f03a10dce6b389d283a32d1453381d1166d0d1e101853319a90b16a438d4721d10abe8b4841b050d091e00a801d048e2e4a02ac0552579076e333876d08a5071e17e8a0e838712f4ab092ee8287006c0a14127824e11b42378a4a824f25ac235896880fb07ec093807c803709d431d83e300f60d7c1a3865f0ca21974066829f00120abc91686bd24360f0c0e3801b0dfa13741b984cd07fa076c109818f058a070a0edc2a301ea1ac458187cb164e2a34336846503b5006e1e7829f09fa006a0e3c29f0cbe071c1edc0d107b31aec31543c386be0d1c03d829f0d7a002432e8651019a0abc90d922d04ea0dac32f801b116a0ff403d922d07c628b4581818f17190e061e0831f2a890d1e1a3865f06be0ff41b9c29f00350d7e15192008643304403c42e187b20f6c2d3956085a7067c0f4401b8d7a006a163c5e3054a0a2c45d4281823a4b1a137c33706bd09b629e8541170d08b617082d284572dac50341fd82861cca0d9d235104248aa013c2a3053e009c2968a4f296a2852013c29f0a5a11ac23281db0a96009c0d98b052036531461b41b3819a0a7c03d922d03660f242738a0083670a8c1e48a5f160e28048f4894b186e2bdc56993f12371009e3b6829f13de30442ba887710e621fc430886710520a7c0fe81b313fa2c2c0138b08836730dc3e781b315f62be401389fa83fb296c53189e914c213ec61b81b314b1076e14f852d0ab2076c0fe83c91656297c5838a01070a4b2a0fecb9b0c59076e3b6829f13de30442ba887710fe218441481fd083e076a0fecb2b13a2297a0edc0cd053e04b438d87f10eaa1d3c91693e30a56470c06383291606486450c41cd8f2a4a9c14341a788e20a040ed87fc804f20fc39d83808037009c09f834f00f6033440883c1077e006c00480d111c2094c10c92d5079e25343a1826d160633b200dc07b0822032491693e31376006c0c780492246193c09f8f752a0a2aca00dc07b245a4f8c0c7801a827f22d41a78078817f0a8c4e98b0f14ce50fc5a2401b8c9e006a013c07b019a0abc916829f053602fc74d832925b21d143a68d8f25aa084c608802704560dc4a494027819a01ec14d80bf1d360abc96c8d8f03ca0a7c4da8411077e0e7401340bf819a0abc03d829f136a006c1a8841107820efc11682bb004e0f34552402780f6033414f82af08220f0400d8351004e4b5410c874522e62532013c0cd055e01ec14f89b500360d44208829b245a0f0415180bf0e8a1dfc3c283290cbe54f413d8d150576348c013842b092244e205fc0cd055e01ec14f89b508220a6c91683c1077e0a8c05f8e9b1a0e1b441b9801f0f8604fc01340bf819a0abc03d829f136a006c1a8841107820efc1518d1505720aec431802722722fcc1e783d10c4e09ba013c48f1822121c8cf8629292a1194a4c401b80f6104435e8027034e006c14d8171053e032405f827904e610d45c98009236e1d1496a94b11749069e9f18321064e08b41df8d48803701ec00d804707864f8c90d402780f60a6c0b884110b4a) (q (ReplayFast.packedGroup 6 0x545a030c5cb23ad013604b90bf00c242f403890191f4a09cc8458edb290e1f6c3f191110f4e02dc13e828b016a3f9c2eb82410016013424880dd808201fa05bd08b012e42fc38f8071203209cc04b84491a460d4c05b80ef034224ec79f8cb700e2406413980970892348c85f8fa51db6521c1a980b701ea1f8440c908b01ba53cc1c540b7812e42fc7d28071203209cc76d894f0b2a521c3ef915b0c8e1f8c3d3875700c242f454c80b7034224ec0058f3f01fa025c85f8fa500e240641398edb290e1f8440c908b00c242f417581b7071641841d181ce81fb025c85f8fa500e240641398edb290e1f8c3ce8061217a39d4a9c85f701120b3455040ef81ea025c85f8fa500e240641398edb290e1f8440c908b01ba53cc1c640b580c201c405a901881bb3e9403090bd01ba39d403890190542351c3ed9111107a3f9c01d897326a50376038901904e61d5c7d28061217a32fc3ee911b0d0a3b6c04b82a3217e1cbc41b85911ab617f205ac27d051603ba030cc290bc23e9473a8097217e422c38f82eb016a182c7d280712032025c85f908b05d61c7c8c980b50fb644442e285ef0026184406883e301ba018414c828b1fce014c51c823f05fe0cdc1a7906080c3422c38f8fa5005e171456480611fce014c2a4859112790376334825d113e45a4142919b1a9502d6342860e812f01c413a901880e3422c03890bf012e09e476d40979f4a21443ed911d016a469485987e30f4e00d40388097217d02d605a801300e242fc7d288510fc61e9c01a809700e242fc01483591f4a21443ed911d20c2361c859887d0cd2135406840b59f4a21443ee911b0b8a01c485f80290d0a1a6c85e86830bf6175c3178fe6812f10dc24a90ba812b1a9463f88d524b501c604a8e7504aa01c406a842e812b422c7d28355005e170407e906104661f6c88e80970c3a097c33487e110322004888807101ba3b6c6c382df05b20254820811d20c23e9416f802f0b8208cc3f08819026e1c7c1c781a121e9025616f8263012a003c005825f169e089c16883030d5202d41444137a0c23e9416f802f0b8208cc3f088190e3e0e3c0d083b881fb3e9401780710c3a170484580fd059a0bc48a5904111aa1f6a07ec07101ba3b6c84580d5008a3e94017861d05620bac3ed88d52226410206ecfa5005e0d545ad911d0fb60ac48454097a4da3e92038c3550c3a3e942e08f3f0072135c73a81a520c20b8c141914b0fb61f8c3f087df223a1edc3ce880d22b62d6c131825f0016003c06e80971ac201c409b820106ba03f43d587b122d2229c322912b111e0c141a141a59e7e069485e84d71cea3e9423f8d46834b0cac1aa861d1f4a17042f782ef26ca1f6c3f087df223a20648ad825f21161c7c321839b071619a40d28cd689af3cfc1aa8fa50072170484582e922961f6c88e8b5b1db6132e01f805b00fd0ee602283b928be302c85d43559f4a0d5483082e50e1a11fe3ef915b0c3a463c84543b983820114a58435586aa132c76d8cdf1e7e0d541a984a3216e4bf406882ff1f4a4d943ef915b0c3a0d541a984a3216e233484586430ece0d643ed880125fa11fc7f3851d1cea44446c383b925861764364833287733e949b287db100244441aa835308fe3f9c2eb9353077239d485b851d11990d5682083552115135637186e70dd60cca265c257122512464368f3e8913262c5fd8b0488ff0bfc18982dd2081117ea5a8457a19611aca624453894e12a477d429787fa0a5a217c04118ea01fa1e1cf19094e26b2192c8170c650abe06c86cf13660abc40f42c993ea23bc4af4133942e04c40998a7a858f17047584203841a080c4bf42839cea05a479f425d8cd21d9c3494199823e06620cac05f00f105ee7318d4b1fb5055e5cb84db023e07ba030c17b00c20b1c0ab417b80c217242e5819502f6034ca9e94b082f709ec4f0844882af01842f1805d0b921ccc0ca953d0c964d5c17d82830a96174410e81fb0e9610bc13d80c304b9018619285a1032a17240bd930900c2178c02e953d02ae0b2448a801f246e17444164157832a16842e4817b261201840ab9102864b17242d0819502f64c241a880618bc654f414c8489246e46a4499801f00c20ebc95b42c785320d148d442838c960a0a0abc32517ea055a141c5e300ba0a6c4969236832b32cc2e48bc10bc616840ca8703050609cc8d3836d024a43fc06988fe85071af416341958e060a0a090c62f07c604842e8850282431a6421583c30d360f8c984869b0ee61ccc21f803b269e0a8c445873d0e0254f4150834f06a204842a8835e8243178421f803b024207b40f989010652132c0ca8d04824324e417d8121057620142c6442b87c62e0a20dcbf509ad0f562be835e8787045434d84490546178465987d911750e7e04489f1009d0e1e10584f128a506561788194843711042e6843d04350dc67768ead08ee3ada1b5cf971cd23f8484f802f00a60e7a170c13101590a5e25e82e0849b346c754421f894e3032077d0bd1fce313c73a40298cb2087c014829701dd092e6ff834e843f305432c83d50cb2269c0a1824b043e072c6d28c1c843f196410f8029183a1334009863b0b9a10cc62983eb0c7a25bc5328735041e2f34529424b82861964014863b0026092c1b8863b0052196410f80130cbe050c60e8441087a1734126821b06d6) (ReplayFast.packedGroup 6 0xf40268001001e03d40628ee91f7e43a47a98a990b7606ac5ff80e921cd03165a5803d009a03d4062843101923b9c7de8a8521a9032601e8001001e032414f8f59022e3e1a064c03d0002003c064829f1eb23b1408bc2fd17e9032601e8001001e01342da80c5086203d45ff8a991e9606a484a40c5969600f4000800f01ea02140628ee501923eea062c001007a003c06284af1df90316000803d001e2d2c04280f5018a3a74064c3eb15310316000803d001e2d2c04282a3002600040078993197e1f8c3d380f5116e0a7c7ac8ec507c25312042c0f51dce3ef48728c2d1ea100f601e83bb00023d6402d80850082087c27f910500821af414f93dd038d00f6714803d05d639a201ec0c5077600f47458e0b053648b471480f523fe289434b87e31cfa024424f84ab0f4e38fc7418e870172348c6b687f7034246c4a66913a807b03147058e29007a03d401482751cb238fc734872518ad031606280c9093e3a0c258945f1c31031e0268fbf1f2e447c4644001819a000205ad3bf1fe5000603d801b07c603d414d80c7022e00047a98e190b82352c039d3bf1e15000608b80b500f6031c458829b00360f8c15180f52aaa0ff49df81e702921f8c3ce80730002014c0b58fee83cf01ec05a8117018e22c400d80f51d16382ca4387e30f4e4d7445b8e7d08623a1a0a4c233058a322a08bc0b500f6031c45880f51d523bf408b879b0f4a4d7445b8fb108623eea08bc07b1c520f8c07a800102d60ff47dc40b580f6031c458801b07c603d402685c3077a20d43d481171d523bf405a80b8822f052402640c78036031c2e1804d05364efc03d83e301ea520471493bd1ec9031e03d801b0776015413d80fd04ae0eec004805500920a7c08b80c715be12ec7bd8213023a2532063c3bb022e0154024829f27c648b40c78b0325164f8c916818f14d60a8c009829b159219a414f8b130ede283410482f5018e0cac59d83ad104e207c43d9169068e0a1c5a080d71c6506fe0e794cc82670224099804e836f00a417e41b5926e0bea0ccc40309ee1bea08bc04d001e050c08b418ba962022208bc9d50ba20ff4399843111c23b8c86890e308ba0d347dc40fd828603f41fe909a81fb3e5c1f18d131cd242841ff909f005e16d46a387df0fba456c88d80fd022e46d4890900d09da20f451c8fe0822f17c406840fd8b6a44b45cf405580aa003c0a1806180c2025611382ac80c3089c8504055801e013402a8061012903a621890d6812b025421e8fbf21c6428421f8ee90b764e843ee911b006a373c1f187190e2a1ba48da835b0b1501860268055087e018421880e880c3018402481a128be1c7c24b909881d31c7c768909501d23e5a04ac43d012a0ffc38f909e812b0ffc87440618e3e426a02ac04d00230ff4007c04d009201848978c532a1a16cc2cf85a1059606d40078227087e10c438f8ee91f7e43a486b82310126103c3ed86a703420dfc88e9111100203d48d2805520523a2c0088095209a031c62481e6812b012432082230501003e02681b500c201241658c530b661674007843f0862025407e8ea91f62382422885030aa6288207ec04d00c2012416581b5001e0254218852d18a616cc89784cd02561c343ed87df1002215c8ad86490b2a185c30d8619154236a486a86e50dd61b8483583090552190442d8869208e13fc2598117096a312491e8482812b0124a86843f0862314c2d0859f0b6644bc7748fbf21d2435c118840f01261f6c0d086a72222200407a80551d160254814801106a60c1c89780fd21ba35dc62490790c82413204ac2310fb644948978625012a4c7482685050c8246ec83c8d7701f9004689790e9002209f41458c4f1fe500462398270801f06d403080490596314c2cf950d225e066422581bf036e439c7df90e910a206bc01a87db0fc2123440c800b001e0044048838f20520d4c691818b05163fca0dbc061009254340cc8733036a0b2c62985a10b6644bc0db8fbb1f7a2dd41008353071e206440d8897115a19242ca849d0d8a3edc37586012376284c7c3420180c20124165950d0e6606640db912f1f7a112c13d87d9082d06de3078685225e0c1c20b81b6837f3b9424e83071dc106660df819883cf46ec86e419980925434873849d033243720dfc43500920b2c62985b3037e3eec0cc849d1f6d06fe38687df22b64484324861b04e640720dac06100920b2ca86912f1f2e42840da81bf0e66427c850860f0d0a105a0dfc43f08623b440f39094836b01847cb80490596344c734912f213e53a43ef915b0fc61e9c3ed9125005e54348508d6f18a616842d9812b0e3a427421f84310aba3b4484a854501d24d74049953b22ea46ec10082bf0a121a8c0da8a890f8e17540df42239dd2435c1bc8fbe81fb2a843518ee1154200d42ca86a3127a4372030c06101f906de872849d21b501860148061036e03448f18a4d17a211747f78fb921c2438c38f86b90c1e088c34290d1082e10c439942278e421c2a0dbc0492a2e03448c3802900c22f440db85530ba212ec5cd82cd09d23ee487090e30d7617dc30741b7a30e00a43998583271e07840f1834f06a20724581406180c204dc01481a5907a09ea09bc4351005018603080d081fb478c1e9406180c21bb2077c5b51f7d02de745871f1cd102d60d48f96812f0c5c1a74071802e))))) (q (q (q (ReplayFast.packedGroup 6 0x8d40168659044641e405a8227009a17bc151840b0106003c6bb8cc51ab23fca016c659044641e4113804d0b760a8c34283e3001e3d4c01c802d1d16020c2b98ff2805b19641119079044e16ec1f1800f03e21f8c3d38f5305c602d40268169005a03a400a402d8cb2089c1f1800f1ea600b405a40e9807208040d590e70862435c5ff806b01d2043c0868144844702d4113804d0b7619643e28e8b005e08f41f1800f044632fc3f187a7047d03a610081ab21ce300c074423f802a3d4c01790a10faa0ba405cc0b900de0802111c659044e08f41f1800f1ea602d402687c51d1600b6111802d1fe508f632c80b5044e01343e282359d1600bc2dd86590d0a32fc3ee911b102618bc7f940b58b76196434290e3046a005414e81e7006a3a2c1fb8cbf016a1f7211ac2270cb2438c0268231887e550c47042278cb2089c11883fb21c508c6113832b03860eec317803b00b610149a642278cb241e47df80ef046218bc113423187c60fbc7ac8e8a844f19647f986851e8a204a111c3e307de33ac02690dd087e1274873402d8cb217bc01683e307de013421f90e7093a437414b84bd09f100b632c802d0d0a11dc17490a0828b4374498904c80e71a140f381c30442005414e805500e62ea4068875f290e1f6c888832b1d124efc41b8ff10b22186430b8145258605ac0124221802a2164a434073802a521c3ee911b0b820a743428f51102601ca0e1c1c30cb21a1400a80d1044212c47a942218b8e4e843ef915b0d76191a0e1c3bb03ce0a742ed83bb0cb2070c2e781e7001252041f18661138e140c5c684ff0ef20bc425e8bfd0d3d02d65d380b4838752041f1934f0b8e0eec00a803503ce196434282212296129c24f87df22b6088c8b283ed03864372111d09b25ea4262110c22105d617bc0958659002a038c80681132141088614e83bb03ce176a101c6bb0c1d079e1518d5b03cd038e5d4828f01c5079e10181e71436087ea40804c8407079c50d804d0cb21a1400a8fbf07f220c48ad91651f2d08069c387b481df16ec07741f19f7e35ac7a941e78856005432c868503ce00dc0f894811f7e1be42c88ca883e352047de41e79a2601320e3c65904f5029e20689e8802b00cc32c8ee90d0a00541dd87571d523b448bb916a8067029c3088ee7006625f2053c3e3014d06de00080868067034400a83bb1d521d5c2e380331d8a0cf48a587e3106606dc9cd41c580821c220dbc01501a20eec0198ec509da3b8c1f181b71c164fe40b4934f1d3a4bd464741b781a200cc2768ee3028233e2019c0331c16034400a83bb014e0f8c9fc806f0c22234409086bb133500ce7548f5907c600ca053cea90067520400ac0331d3a00542548ee280673b6c00781431dd216f476880151dc63aa417582310fbe456c2528ee5086234dc76f40159d523b6c00a8ee1006644bc2518e9c80673b6c77381b700660b3414087ba80673b9c05380331db506de0538edb049a00ce01980111d39005676d80151dce029c0db8033060e3a720dbc2cd0c021eea00acedb0812545c00a92ee814f0f8c0078e9d0946338477040339db612a477184a3095e3b847728033087a3ba2019cedb006608d43ed85bb044212bc77284311dbe0edc30d89491d6a175c0f886b90b35027e04f80a703f506ce70d80fb1569045e32f811682c7049c121414b86e61184237898e822f050c0148da5090a050c6d281b7028617348ed8da5087a00a41738116829313f419041178fea11040e584330c764f6c39a8117029226a44d089710d5626744438e010cd222120a4c1cb0c7611bc5c48b6914fa080c6f38765070a38045c080fb0b09045e0e589a30a2a126c15540d785f208b456840c9a30a08f2062c977136e27240d989c0810b0eec0074043829605343c7403d807a385c2548e78807b129c541400b88a6164c7d44001854600043088043009a00f406680f500160fbca40804d0bd23aa2005c08521d203340218fbd1dce1cbc01e804d00ce0a6c91680f5290234c49e98bff27aa1e2c33087e303424354813800b0f3a348c57281311ea202244ac92f513c90216021804d007a019c066829b053e4f8c91680010c7609d432f80c507de0212062c2a3002627fc5828abf0412278c819818f0755021606680430e5e03d47738fbd27aa409a021c03d019a000407a8043010a10f41dd800f1f7a3b9c03388b102921f8c3d3935d08624352042c043019a00f407a8085018a351c3f187a7087a10c47748bf921ad031621e8fbe810b16d402180010776003c06680f5010a3bf474e8bff08623d2a042c5b5007a0334151801301ea021475486bd1d6a0f846a54085808614b401e80670002033414f808519ea03144ff816902d6058ca5e8e330aa6151406b8b5714b903162da8043007a019c15183bb0026000400788b101ea17cc1fb8fb90d7a2ebc7b2843100a63ec41db92070c36024c9ae84510f420a5c892859b0f023edc240953a810b16d407a8a9917fe06a44c04043800203341dd80c5001e00a4042803d00ce03340008042810b021487440c580020eec007803d00ce03340e280c51dce41dc7a883b521c9031601e80cd00ce00041dd8043801e071415183eb0e9100f6066803d0002003c07a80431c32382c0628e29153206a473440c5807a0a8c021804d2aaa3a22021c03d00020134021950d1696) (ReplayFast.packedGroup 6 0x8cc3ef915b00b210fc21a90af2676425a041c05901ea02bc7cf8083216217040028bff27a602b484b84310359024ea408f9e80b3424c07a80591fc6024c73894911b823e7a049d09301ea041476c809304ea404c9f28f9e812704148498005012d023614f94c480b303d402c9097011a024c04a8e71020a3b642248f9f04ea15948094095a13e016484b808d0126424c1f48cb9216209d48098625013210647cf409388a254c202cc059011b01ec0498e7080b3424c84f80951db202348588275086e404c85780591ce2068c7cf405980b212b4056408da12602347388059012f12c40564095820a10ec738808d2161024e8498031213e0fa400d90b1232a20d43d480cd213e3b648c8883d2025023684985bf213e24a441a87a900ce023441e90af202610e48c88ed8811b54c431d852d089e032c2229491213e424c7388031232a20bc42680f508a2107c23a856d0e66255a045c2732025020e0148d131f3e39c482e8433212e427c04980fb04ea0b9431040059f3e42c42e08ed90256427c0029013148a044c7388d13212500168588ed9213e3e7ca4387e31066170441e8fe3010600148498929290239c41f18abd144d0016195909f290e1f8c3d385c1006a04ac6be8d131ce203ec93d859700a6525c0028181011a12840ff864106ae40ec0a78ca48107427c76c8f9f2162521c3f187a70106344c0248e7124f606840c540839db2427c7cf94870fc620cc2e09093125252047389393201101c60388083005a0a8c1508d2517ea01e41738ab281070a8c004873905fa016c77a4071880a2e0a030c6591ba9015632c88ce807f196477f402d970600b49d687790cb21a7c33882a30e7200b402a805b00fe00fc69f405588022e0a016c7790cb2101c467401581f218440db80150026021c14f802d0072048c2a2896523d500e6526845700f100b60828109175613fc9ee80d11c1e113c3fb88ec802b0bdc00a822d1e4a419c7d68f471fda411401c810d1525005617b81b700ce08b479280d707ca303c0098acb08d611bc56c898524920a7c1978adf13ee04fc0848acf210e1c7c0fa400d80aa0034004865900c200b414e82a10d321a7400a837b05f6243c13d80970f820d9c31a9261108601c200ac2a1053a00b4195806100aa2ea40068659143600541518685130a2adc56788bf15b217449438adf097602dc3b28f9721420abc3358c46805b01840068083081213341dd8055005a0a8c14e8ba905fa26145688ab701b20e4c4fb4083801a286c02a816d17520bf44fb4061809a12c432c805500c203445d4868504063d4a030c04d00aa12c477e4055802a003403086990d3a015402681c31f76306c25384471f7101860458055001a020c026806111361f94698849f0ba63eda030c6590d0a2174323806108723272045c659001a020c02a804d093e174c86e408380aa0134022800d0cb2020c7df9481187a0fb2041c055009a16fc04181c108720114342808b10ba226444d88330fca34c4217804d022238a2045c00d1f6243443268c3d1cf9020e02a804d008a00540068fbb21be193461e8e8680ab00341dd83ff001d0056255804d002a0dec0064015802a079c02a8073806a00ac714405580aa196429680610d0a020c03987a90f4e226c3f1841d045e3efa041c0150cb21a140d78b7518124282039c0550cb209ec14e8015263202ec045808306a602547cb8beb00e5025602a86590d0a17148a587e10c1e20641c790a08107196434287d904e23ec486b8615058d01ce00a86590d0a1f8444b885122ca3efa02ac65904f600340718916801b1964016800d1f7a09ec84f8055059a0ba416a8f5119a6412a02ac02d001a196487490270c3a3ef4342932a801b196401690e91f7a17043428273002a079c0e1909f006a3a2411987e30f6e020c1f18073044241dc02a82df1ea206a40b4800d1ac1020e32c829d005a43a47de85c104e6070c00a803504661f7c8ad808321aa348c1a987e11032013484f800f1ea20ba40d4838f0e4610c487240838cb200b4874868522e900b60418095016a020c01686850172043c0748f1324da3862074c10f01aa17bc15080b5010600b434280e9010600b42f786590d0a0134007805519d203f4535880b0c1d03a61dd80e8817317bc05a8083005a1a1408780b901d2013205cc65901de020c01c82330fbe456c05a8659010600b40778685086a02e2087cd1301060a8c0269481007e30aa074cd310fbe456ca40925f1c8502e68ba925f203902d61398083012b00b432c80ef0d0a00549d087df0fba456c88d9031016a19640418015038603bc01693a10fbe456c02686850862025432340b58106070c1f1800f0d0a1964077802d002a4e843ef915b22ea1f8c3d3803503ce3d2c73e909505d206a405c4083810600540f38e29005600b434280b50bde3e5c041801501d23bf40d4865903ce38a4015802d01de53dc342804d02ba3ec42188bbb152e3d0453540e98cb20a7401680ef0d0a03a4007805507c6191c449911b10264efc7b240e9810600540f38e29005600b434280b587de1be42c88ca0810717bc32c8083016a013467483e3016a003c77e804d1f2e10fc06a8fbb152e4e8a05ac3e30bde0eecab18cc6810700b41398f6f0cb203bc34291671126446c32c80ef0d0a204c3178f64805b19647df8659005a)) (q (ReplayFast.packedGroup 6 0x2432e86510bda440c0e893b9229d00ce0138029028609d403f8659002601cc15287f9011600cc4c18669010100ce014808b0ff21964019806b1586281c06c8659002619a414a80d080d71964009820f011a19a4035408d8cb2004c31d808c811700a43fc81430cb2004c31d8abf131a2c6c334820f149a4822040c659002618ec4ca876d0d22229c43d857912bd01ce32c8027028609d403f80130c760a640788081011601cc4c5898f132a199c108808d89c64822039c27d0cb200cc009806b87c201cc7de90271d123fc4048806b0ab5022e0a18659002618ec045408181e2050c32c80130c760204045cb05162a26341068667298a22a2040c27d06d603c40a180290116020404a8dd6810303c40a18659002600a41dd85d1001e10f40e583eb1606296c52f8c450ede036c4f4808114ad022e04585d1043611f2045c0291bae277c4b1407f8cb2004c01485990ff20a94078814a80b710c472b4039872e037a013c6bd0072009c02d802904f6005414d829f27c648b40c7800105460d3c0e48d2300fe004c06880b50052000400a80f5000a1a2c2fa83e11ce63e846a58fe480ff0a6c13d8d230546182c2e58baa80b700a413d801505360a7c9f1922d00b60864151834f06820724340405b8546004c014801527c648b40c7805b25aa150c1a7874503920ca458182f101163b3a02dc0151c6603940df83dc804f00e4014827b002a0a6c14f93e3001216742d280270432092c34040278b4a1674014827b002a0a6c14f93e3245a063c004824b0b4a00046918271089611cc0138a0714ca5254170403980b6178402d829f00fe09ec35e8039002a4f8c916818f0b3a1694004921b011a53341608da0811b0054a6682a30026000404690f924922e6c2308a5f16560e145834039802a16742d2800927c6486c14f808f0546004c00085030071023e1e78c1109fa04fa03fc6bd0036016c2d2859d053e00549f1922d031e0004004921b0cbe023403f8c5305f90236151801300020054786846108d62b9ca668dee80ff374c5cd8a2c80b701fc0048be700fe005414d93e3245a063c004808d253616c402d825122aa31d463d405b853e00549f181650b6600549f1922d031e0a8c16680130132016c03dc3df05f9016e000801500b6374c03d9247011d02662d98001002a0a8c07a85cb0c220f8c2f589d701321d6c0bd40999ec212647c1408d84f6005414d829f27c648b40c78d23011a167c34082190131023600a829b04f6348c03f829f27c648b40c782a30012182c65d80b7011a017471980998002034422580270a5a2994a4a8a0719222c32046c2ff0546182c00a93e3245a063c00080f527ba0c9c009809901722c0c00283e10d1639cc7d08fe5005e023205cc2a30026000424384652492432a04cc2a30026000487c8b032492026493a40b780020a8c45a801321f22c0c92480b588960266013949480ff005414d829f27c648b40c782a30b4e16844ac807f013217fc12888b50c1603441c882a3002602d432f8b02816b005407a80051ca63e047e98cff0a71026600a922d12b216ac2d3829b053e4f8c04c407f802a48b44ac85ab0b4e0a6c14f93e300fe0266014827b04e200748aa8cb080ff005491689590b4e0a6c14f93e3031e0a8c2ff807f04f6006c32f843d29362c0ca488f0d145901fe00a829b245a25642d593e3031e09c400b94b080f7000400a8ec31caa3f543c9906680b700546eb9069002a03d473193bd1fb501061d38ec0802b344c03d8abd0546016c03f80410029025e00082a308bd02564ef88b481274ca48c7408d99de4d4a02ccd131c4a01647cd80931f4200a432c8f811f2e0fcc08b801b0119024e02c8f9b1a26389405a809700b23e6c6898e25012600142e58095087e314c33c80ad02d61ab44b3409380b23e6c0498f970132025c02c8d131c4a10fc2188ea50f26250c7b14099812e01647cd8099015a0124629811f0b42123c262809326fa1c9a05ac3f31f2d026602c84a91f35025e1ff8005012e3a946898e251f2e026401585b5107210c47ca4099812e3a941ff800507c601647cd8d131c4a3e747cb86790d161e4c2b78f6308f621543d49191107a3da204bc43f012b01647cd8093894a3e72045c4a9015901660458ea5087e3e7402c808b1d4a10fc7ce8307093a3e62045cf9701263e8432c843d0b9a045c045801b18a5024e7cb8115000a02bc6898e250c761e4c0d28f6281173e7402cc4af015900160028d1321263e7ca4080051a26424c02c8c2f012d001602c8095213e00148588117012500167388093000a10d47cf85c1013239c401782330fb644940498095002600147f1909f212e02d42348cdb011502d67cf802f04661f6c892909f1a9609cc2308cdb202500167cf85c10c7600bc84f8ed901f60014a439327212d0266049863b012a427c04c83e3026e200c0098ed908de001204cc0931f3e170404a8e71005e427c00980b504e6404c30e82330fb6447489280990f2211a466d8435212d02d67cf909f0eb63b6204cc5ed04c1025604a8093a126524404940958cb242c47388f9f012a3b6413990130c3a1a1462340959f3e196485885c10d0a39c4017909f01f6405484b8005815e3e7c85885c1000a4f4c21884de8107196408b405980b2020c76c844101063b648588f9f0b8201646898e71005e) (q (ReplayFast.packedGroup 6 0x12a08cc9592536035a069c39901b20bca05dc8e1001a008c9ee82a100e31ac40d58569151900ee20380d2804719641e680bb0076550492583c9004601c43178c1100f204fc5fa815307820dba038c03b00460f342f3807111e21964aa08675176244ea011c0bb0076196492581cf08220cacaa083c900460f3400683e306a20d3c166803f1d2a19643428c110c5e027e0688371013e03ec7168e8f0a0e3a4204fc0a101be2714078403f8cb2375433a955b008e36e408482bb0c5e0ca201dc023079a00ec1508351069e027c01f82fb0576033a01fc03b022a02ec150834f0792046404f811d0c0e181401181ef0cb215642b18117243e04b40f981d3007e470c5d0411daa8616240f284390b45027e01d82a106a20d3c011809f0a2e054204fc6590b56027a08cc6070c0a177a06ecfc51b3a43c201dc115079a181c2038493007502ee20186592a82051a011c3cd01ba02ec3bc8141079230443bd87430e8a0f340ae8049077e0dbc0118119023e047409f827706520d4488b85af032d057605d81410d3a10420a0c0bb0ef2051a092c62f064d02ee05d86590cea1a7c1e680dd01a704542f340bb8cb219d434f81150176196415086750d3e181c3028239053a0d3c1e68493024a07cc22c81dd04e6034a092c3510cb2168c09280d502223fac13d41258b460d3c239815d03e102ee32c82a106a20b3433a869f0c0e181411c829d069e3a6c1e680dd19c60f8c00c8045009204ec48c80ba81a7196422c844881770bfc0068685028244ea04fc15108420454224403f879a140433a869f0806556c0408607079a0a8413980d301aa0dbc0a2803f013e32c40a8409f8842027a01fc6070c0a19d43ae81250252054405d8197007e07940b589608317100c02e41418ada1e1c2e18141031603ec1c4847b1096215442688010fca224c15a914b22ca3eba0c5c5c30316491c8a58ebd0fe63b720c5cea7093e3aaa0a0c7870b860504713849f1c550506923914b18ce392202ec2a102820d44178834f09fe140c3cc815f0bc601740c581bb253d062e0a0835105e21e6434e8c75053a14020a0c141225e00ec27f8503046a0864022818b03824a7a11ad287011108662f1952f053a086412891552812515204fc1dd069d0006000809e8107000404140c5800203120b1c00102c508ce0008488845f0004164422d80022902113c0011289088e00083d4844300041b9421d80020d7a093c001024d0026004838080fb002403e41fd800207f210dc0090a4d086600088ba842b00043cf4213800226ba04dc0010135033e00480ce80af002402b421180021c420fcc00103f10836000832c840700044f5420180021a820fac0091de907c6004888c83cf00041d941dd8012279a0ecc0011055074600082148387000412441bf800223d20dbc00103b906be00084d881d7002407541ad800216620d5c0010e6106a60048334834b00241e241a3800232320cbc00903b1063e0008974830300041f3417b8012231a0b6c00112a505ae004873e82d3000470e4165800248920aec00922f5053e0008ba2829700246f941458012371a09bc00111ad04ce0008da68247000439541218012096208bc0090e09044e00481968223002493e410f8002258a086c00127fd0426004910681e70004079410580020a9207ec001043903e600089aa81eb00044d040f180022642077c001130503a6000898481cb00044c340e3800225ba06fc0011315035e00485b0819b00044c740cb800226da064c001139102e6000898c816f00044e040b5800226fa056c00113290286000895e813300044b840978002266a047c0011361009e000897e803700044bb401593b200060668001053e009c1a84001811e000400a82a3053e006c1f180970c220fc43e84097853e006c1f1808f012d006e066801b0196026200dc0b517ea006c05c80890142013a00dc099016e02d45fa801b011e000415180d70192022411b8133073e0b9c23280ad14ee09b461b40d7811e00041518f752359032600a821313762f5c14080c88197006c13d40bb80120e7205cc0151b2502de05b80b517e902dea9e8099016a08dc04781492a7a0a8c1cf808f026602dc1e480ac816f54f4047813300f230dc29683fd241d02d60668026815b000423288df29910266a62808f078d02568f79531079e0f72047c6bd011e0a8c009829f01a222d40669249012a02648ef8c9510461ef4056814f127e2a72056caf1287e295a04cc0151a7238ca04ac6bb1419023e06893dd053e49241ec4087802a021a02fce25012a39940478e690962520405683e50956127c7368e6f00be39aa04ac08f1cd2172c04c80b51ce600a432c8083012a394c01393e30c1a182419740b58132381c73485c1006a02d40569365264e12bc4d240b5aa92023a04cc37b011f39a404c80b504e609d47398e07006a001434585bb011e4c9c7338431181239ba04cc099016b0cc473240999c72001473480991ce6020c07a8441290a381a04cc0051c721874734868b01324caa04fc28b06360a941a283af0762093ca63809e81330b3468982ef05b602b41408e46812b006c041408f8b76351c9d08e0681030a8432b81210cb2338c05780810a5a54f4659808d94ba03445828de515e9022e19d80d081031964399407f853a4522039cbe317ba14d45f4406b8052) (ReplayFast.packedGroup 6 0x4a1c2e8856d00761964342818108f221543f2801b011a46ec4b2885300320564a8b84490826031405b81a507da00f42d98cc907e651640818f19229502de3bc80470ba60152046c01b008e0594043877900aa174401d8659013a017408a844f011a23b204ec1150139006e0b280870ef2011c02a934f1bce4a1c2e8821909fe122c00d95430862063405acc7523d502a619594a08037032c00d80c9016e209405a4047801a4a1c02380a901c6118c52f40a9808e0a84052800d0ba202a423180c300de04c40758c0702ba2efa075c201287e2ca2061c463140102a6050809702ca22bc1004047a50e2974150800d0ba20804068804713fd029691c924e813b44e411d865a812b00ec32c86851d22383473f8e2d0c364c12040c0a5015204da032c2d700bd018e0e3803b899600ea022c37d084900fe18b893680770a8406a803b007e018c032802308060d3c040804528be31d44404081807e018c303803b06a20d3c17d82bd097e0aec18b84030c0a020434e87c1022e214ca0b83da80cb0dec01f4063807e018c48582a101aa00fc34e86990076018c04a865900ca088c1a8834f088a0bec15d8317109e2502032c065007e018c04a803b0cb20d441a782fb062a0ae415d8317100a07ec0cf87c10a3614842224065807e00ec031809501020794032816105420236a97934f06a20d3c17d82b9062e1f042a2870e80cb140c031c29d277e0a8401d8351069e018ca3182b905f60114139814503bd018e01f803b06a20dec1a780630102023417d8065008a035413981ed013a046c0cf83a923fa25ea046d52f062e0bc43e08bb3033644e428981ee80cb0d3c54080d501fa2442031c03b007e02043bc9543226607840f1952f069e0d440e4869900c62a0421c841480c70c5c3e08545176500fe317803b05420d4408f803f00c619840e98061082202bc4e6829d00ca550c101852d011901960408063007e1044330803b023e0a840e9806106a227341668a4d21565372031c03b007e030c3bc81d703ba19cc03283dd00c60a8432c834f136a173c25f40658186075c03240c38c5e0a84061803b020e03ac1a8410780460034266832b0102035403840eb807e030c01d84fd059a0f8c3428a81097a0bc439440c3801a054c0b6403f81aa0a8421f803f24a6078408381d3086a180caa181d7001a020405783fd1606017c00283f50402272c0688a5d008f50fc590403f81860a8402381d3001a10fc21a803b007e007c04d80eb025216e41a8816d07a20ce2094c01f043a0b4a075c047023e030c08482a104e6074c030803b06da0c4c609409b81d6168a01fc2a1023e00ec04d803f06a1026e08f8047018600ec10e829d00c2026c317814a823f06c401d410783a604f201dc5e700760a8406a807b17e9040601180b08077179c02381010076545a080c1010bce000c0408659001a074c083843f060e0ff406a8435061a148c5aa8a6b16760fd41b44107820e179a080c1010bcd041e11880788203020432c843f05ce0bf42b540b182ca432c2338dc48107432c236816480fb00ec1e340778cb204a435a941b1b7212fc5ef807c80b704141458d4e800f000c01b80870646419c8348f830b1e0f8c02685071d861a2c1398ffb24be001c449827d2236204c9df8fd4806f344c001ce59006e39540418e6300ee395c30d805b1cbe017c3918e230ace0bac8c7804f093a4cc44488e5b0006449430085f90c3d01de02f80371caa01dc02784351c0a040473080371caa020c731805b1cbe1a2c55480b11135040602d8e5f006e395489784a500f102c63f288511c4501de01b8e5500ee39841bd805f05da00dc72a80831cc6016c3998e5f0256072c17e8c6a80ef017c02d8e5f006e39540418e630d1610d47028aa911361f9403b8e2280b700dc72a843f016200dc72a804900b60b34891810680b7388c70280371caa020c731834b00b502c602780371caa040402d8e05006e39540418e630162017a080c037087e395201bc0371cc6040432f8b8d059a388c72c83bb248e12c425386231ba606540274037806e04062558e5e806f1794080811f077600dc0228135018623fa01bce590776040471180371c620e842538e61032a188a080c3bb020104d609a8e55020212ac72f8623094e0652080c1011ca904d67188e611caa39641d08e22806f395401b8685026a017c49a913e826b39843458e58806f381472a8e23006e20f471b4037806e16fc12d8b8f03420b3409a822882c3494c308406d89d605ca034c66901b20e6410793ed02822f34477806b10e621fc034806d22d2466c3ca861d0122010c0c3816111b5010e185830126a6010c3f6416181b2060c0bf81cc80eb1874048802b00ea1e0c3cb879b223a166c5f7816115c503d607a85d122da2db207acb6703462d8c00680f508ce11c45b2802316d1068e0d1800c846b059c465421980460b3a0c5c65f1781025632c818a80cb019404a41ff801a04120fac6591769077632c869e83af1964aa041d38cb253da0dbc65f04fd05d60ff817482d7130439e41079a12041a0aec33f0c7d054e011850281e70a740794027836e11ac01340338cbe00cc5c6406b88e2132461c4033828601ac043865904f218440194147845e281a0a0c47118fa546a096c7ef06c20f5c0fa8864823b23140eb8c34804f11b4013404b8782)))) (q (q (ReplayFast.packedGroup 6 0x110c21c8273018d004602d83bb008a004202dc045087e016c77e84af1f75016e0228435087e11042e2805b00c24634869861b01264272030c71d095e3d2c30d9131127a226c1e587e50f8a3314386405b9ea612bc873404580b610d402e83fd0026011423784610199017639a800c80b70ff421f87f500690166076800c80af09a433d405184fa0032021c4710eda2b8443c88a3221221cc407916910fe0614299820f073219a406c80d3111e466c1b188d917a64dc402885d7012202cc2da804300e9015610483ad10461ef446980fe8097004c532847101c501261f08012800f001c02d4001800e0002023c00702c5011600382208027001c0094041800e049a01fc007042500f60038b608077001c1b24027800e009a01bc007147900d600381ac805f001c0a7402d800e048a015c0071789008e0038610803b001c5254019800e294200bc007173100560038014801b001c082400b8e3e0012004d4b5000f006432b82a1001a0064005800703ea00b42ed806107fa4efc2c481e3015201e41298007001616240f2800d003207d401685db2a8610c41e080610ef20774338801700760024393826b05fa0112006c00b0032001c3bc81dd0ce2008c01d8659039e00342088d3f003a0662006c00b000e0d3c1a8877900320774338867303a6005c1e083bf01ae0af42d7945f05f5001e00b80fd0cb200ec0058007089e11242ac8519003200340e781e90822109c01184fd19ce03cc0fd400d802e002c00681490c5e02ea006c00b02020032003c8e1000e14b40058017001a008c05882c30ad206aa003c00b078200640e98017001a008c003802b01fa02c40e8945f11f200dc10d828d182e0064006803b0cb21a148418ec9210a400c2db87408057001c00b80fd00160f0400c8061002e008c1a7847303a24a2c47c829103e1001e005800d004602c401584fd0076002c32c80071d2a00ac00c800d00460f8c342832123de30441a882cd013d001e1dd801900ce073c003402b8056057c00c8061024a00ac017800b07a2057c1e791390076196422583bf078200640e98017004603f403b8a811d36020402b831f0f1900be1fe800a8057002c00b800d00460d3c01584cd00e100ae4708078803f03440d780f080330a8400586050c0e00641a886590806007c2c481e102320d3c14e95430a8a45243bc85df059a073c00b803b0d0a1a6401a844900c600fc17d847304e2185401e802b005e01646ce8253215900be00b8b028057005c01d802f005601644738eac807b005c02f88e7012900d600580190806007c302860706a216240f0811900761f64108401f80161814303801906a2196401d801f03da04648ec800b007619641ff8448803f006400586050c0e0d442ef8035002e03f4011803b0cb207ec00f82f111f200f4224401f8032002c302860706a2177c01a829d039e0d3c00b803b1d2a012c9fb8041003a007c0cf81170f820c5c17d404180160d44166865908060d3c00b8685246e044c65885592292305c0a88c110c2a037201ac01701fa002c0e78403069e1814303802303e60c740ad815f0f8223ec08b88f90ab20c9200cc019008200d403e4041801600640068023016200d601685e680330ffc005401780324a1c150801711c204fa00cc00b00324a1c0068023002e0a8414e80b102e20c8200bc00b07fa005a00cc2a106a2005c00583fd001601040e78047027e00d40e994312a7a0cac943865900760034108829d0fb2112ca07852d2292076400c862a808f002c00b83bf250e1334608834f079e06a403f404180160ffc00b401981f6256a00bc00b0cb200ec2248023089e15346f8827a8017006400b800b078d006615094c50016020c006401783620a7432c803b002e11242278019001609ec3ec80ab033a32cc9fb855902764efc0904017801600340b68017008218bc54084310016140c20f8047269e478c2458632808f010414e80170c5e01840e9832903d629c4031404180160034020911702d9010600b80412a2e011c03087588083005c540800b0a060034024816d0cea0554a7d4017801600645268041001a0d14195803b0cb20aec18b82b904f60a743ec844b0a5a011c00b863104e216943a9816d046653ec61b812d0585011e006800b013605b2020c0190a3a002c0208503006b0bfc166803b0cb21a1404a8e0d1c5a3a440238035171e0ae43ec8e40808f00ec32c8685012a38347168e911c9e47fc01a8d9d171e1f6c2ca8e4110020acc1a987d88083002c526401b949a03441198c89045602b200cc00b0032006c317804700aa1dec0204047801605b4006404186a24f7420d403d8076196414e8d9104f5006e31781150542021c22d4019810e440c00d8019001a0d24005803b0cb205b433a805508521dec106803d0756010201ec0030ffe0fd41758f8e8037003400c800b15ba07e402a877b041a03d456c80e91a162b4200cc00d0692002c9a7817d0542083404382270005002e15080870ef2011c02a800d0076196400d800b0032017408a81b28033002c0438779008e01549439543013a086421880b5259d002e00d80870ef2011c02a934f1bce19d400685d10076196434286392376259442980b70032545c41d803d1d2a0f0c00580fb098a089c5c78177036a3ae200dc0870ef2011c02a934f2a5e379c33a8451001a) (ReplayFast.packedGroup 6 0x2aec1ca806103062b2418091370eee059c5608079003a013a008c0ef001e294c29e80130eda11c4098820f0aee21dc3de84e704de0342007c0bf03ee2b22002c1c50036004400a84390382110c13983e3001e0b34002832b0032008c2e884f70a8a034405f8b330d96009a002c015000a005c011d45b0059005e00d8011002e00541f1821f0089007600793dd00f606da00dc0150046034400d800500660f8c296800f059a1334095827b04ae00a414c801d281200941e4802d07fa41ea00ec0150036001400e812b099a14b401180d100520a6463a8473001e08542d285ab22aa4f746114025802605bc01280a100ce27d2014c033001a00ec47e93dd006e383c61b402581a2004c0b78133066e019c55c4023802a006c00284fc8037007400b8015001e0cac01482f1044611cc01183450762009427b854504f64dac00d802b07fa1122015c5450ba210c46cf85cf032e1c1c35b86c7017e009e5998a6b167612e4506401b8052016413d84f7003618c493085a50b560c62012c01d00460ec42398029002a00945e0872d0dfe0852012c00f003a008c27e83b1068a11cc17880290ab2284c149829904f64984318816a8047003c1788029002a003403180590aad00762a984fd0a9a00541e4803304f637c41fe80330891006e02c84f7001a09ec08580a2803301349238e290062031a00bc403002b140c00185d116a9003e00782b7001e022400a81bb098613f200ac503001e02240e083a50066516c116828d04f5003e044800f006610b2007c01107fa00cc629859d002a003c04492c70896085c688874a801f0ff41dd800f002a0ff4019828100224e4c017816d0896107c04480472a7a0194681807300de06fa00ac3fd0776003c04485530069002e00180b8800b016401f4003802a17440688017002a006c00183e30046004c1f080d10016006401d85d1172211bc50690770012029c1c28004803300ec068801307c60cac00c80a5032100662e880178d76025a005c0130ece174414c87f9000a042c195800b0142025c07280ef09ea1b3433480250e2e1a32005c0130ece01bc2378a0d13ea27e41cc86690d9a1c54199400381a20f8c04380150046012400e800300523a4c7178017001a00ec1a7827d004e002c01d80a10ba200642748190804f0bfc3b5800309ea0574104936519ba1f6c411911110021ef445982dd02f21bc4728814d0d920c4c1228e34802f01241f18023010e007400180291d26006c00a85d1068a017c38f8299141a005c1038096802f012427a8017017a1d9c0094017802e023c5b98b4c803b00541f18087065617443fc805f007600243618385014d006e028801587c6008c02480870056005400e80d100920f8c0098299038629340a3806f015a31c4077401587c600740688049001a0054865801b07c6010200ac03b09de0054263884128f60cac5fa88b5014e0e141bb8751031227ea00ac03b07c6009c041816d08d611b490f8c370a66005203bc2991591007600e804907c60a640208013006a29340a3806f015a03bc33483868083008c043802b949a27ca00ec0d107c600ec015800903ce01dc05080411a160074526871280ef0f8c01180490012021c00d84f513e5006e01a801a80b30a6402bc0d10ba213dc1ec4021802600ec9d7818f1bb22c92004c07d004200ec045802f065604e409d88b50012140c27f82170dba4f740af830f0bda04440bd400980120084a62816508de02140108023010e2f22010c03b011600bc45a807d027204ec01081b9018206f4067810900b207ea010c07f0076022c0178143116a01dc1958021220243f4a0c800d11fa015c85383bf02ad008601d808b005e01f445a800d027604e401081bb0212099c108407f8076022c017807d116a01dc19584fd00fe154c09d800d042e1acc211824680ff00ec045802f00ee13f410b807d027206e40f480ce80fb03540e585530076022c01781cb0a5a22d400688bd00120594a9e90cb08e2230406884c7155901de45a832b22a20aec9ee803300c60f4406740718e6a07fa036c13100d900ee068803b161a17448ef403b807601c429d8b1280e300ec29e953d14b500ee4fe801301be465c43b88610076034403b801301be11c410780d10ece01c203bc3c91bed01c658380db0cce115201dc0df00262c14237803b004608cc0438e8880db081c4bc806c80cf2f2ca8d406391fa0032030d25710ea449c439880f0a7e1f2496e8c69153600ba02dc33b0a8d01462e88b8c805f016c56c8051159e01840178bf5117d014614c8051156d01860318ad90a5a14ec297806100fa01c2030cab315b214bc29d805100c6004c5678061013229b453c86af108e0dd2030cad9002600cca9e80f9099e03540308413083e076c5bd405180c62b64033852d0a5e014403b807d93721c040fb8a7880ef014456c80670a76018c038ca7f0cfa133a033c013005e2b7456c84e50ae221cc8b480e923360894483806913ed018e56e80e915b2004c017853d00ce1aec35f806280cf17c4332937480c72b64009802f00c6241c482853d0d721bac34793750cc62252031c0e900262b6410280631156158448389050eee2b6400980330f7e2b5c02184d080c72b642728acf125e2b62030c54d0326072c2928601089900be017805b8ba222aa022c0110996331c714804d0062)) (q (ReplayFast.packedGroup 5 0x2de406a80071a8a207c8b4800d04f5001e019832b000e37ba007c03b0006003c26380d0801f0024019803b0002000c0098471012e05a429d84e7070630dc017832b021e001e0038c44801300ec00080030026003c00484712596025a004c8e1001e00b400480011682004c01d800304124864413881d10461ef402e8413083e2cd437a85350a1e142c0ea927e801f004c01d80030412486441188610ede0024470947b031e01540378db5001e01c41e4841f165a12dc59a400f802600ec1049219104e2124010400d84ae09948cd800c800354f4008803b001e0cac00e85d10006004c068834f000229940718bcf0a8d000601d832b000213cc49740018076174401980131456209c3e684d3165a00042a58732800304c42e8803b166a534462d94951b5e0ae400091dc8023003c195801d00061744086803300220d1447080d1002a00640568b3515d60614098803901b2006a00cc03d068a0cac009801908e247e4072401981a20d1419580132762038443b890d12122ba407287bd02624b6c00c401594ca012c0708a56801f1744001801300460344279801501c6546c43f88291456003c01d40158046000c06884f30ba200cc00a8079003e004407383c70a7a04c4475804f02ea001423980af0fd60f24558844a803f000c06884f3125e00ea00cc0430035005600e800301a20cfc01d85d10066004401182990006034419f803b09e6004c3b6800d0732006447189bd2996005400f40198006034419b84f3002604cc00c890d121201a2011c01d0ba200cc001801314ca00f406881310046432c0b780110532238c59a94d1001a2bf4334855f137a2cb2011c5d111c20f1c03c804f000a07f200ec0d10d8200ba007c00f00370a64006400f8026038c47b88f3009601a2001c003001e034401d801b140e028400988e100b6151c35d802f0656002445a8a0d13d206241bb89fa801f00ec00980a10036281c23888e128f5000e14c800f0005006e2e880bf1419000e00189fe8033004c238816e802f1ac48cb400f802e0f8c00680a101b2004c50388e511d219a4007847101a22384117951b028201ac03392090b6a17c44399169101e223c0298074802f00343be85d1230e240c90e84f713d228348b6810b002603445028a030af627e200ad51b10ea449c29e88a1034e03dc11a40118a9635c2007c20f04160282006c00d158603442e886bb1591003600689f501de004c238820f0eda003c529853d0aee21d48938011005e022434a8abb025e062c564401181de003c529853d00261db42388131023a069c07b820f0aee21e488488770f7a01b455f84e710e6004455c834511c6) (q (ReplayFast.packedGroup 3 0x1da002c00b00a2001c00480010006042c06886bb09da04c4578826f0f72201c18882a7230e001417d400b800e1df400080bf243a29aa004c7f5000f002400580090002000c0688007001e00ec04b943f01c500260048007001a003e02b9504801b0344001803b00262e440008b5480130344001803b002628ac41388491722002452e84d314c20f246ec8a5e80130344001803b287e0344001803b002628ac413884917220004590862b079237645954007800600ec000800700122d04532943f01a1002601d8009067e0342004c03b0412004ca41882710f6005c2708096800f00cc01d80010026002400780ad0cfe) (ReplayFast.packedGroup 0 0xbf000200145a08003000e0344009809708e2249c49584f300d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32324 : (runProg 6 (evenMask 217) (s32324,get4 s32324 0) p32324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 39] [30] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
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
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h20 h38 h42 h58 h76 h82 h84 h86 h88 h94 h99 h102 h104 h106 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u35 := (R u99 Z1765 99)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s32324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,Z7429,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u99 Z1848 99),Z5834,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2672 u20 20),Z6713,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R Z189 u76 76),Z3765,Z7680,(R Z189 u76 76)⟩,⟨Z1142,Z5127,Z1142,Z1142⟩,⟨Z2102,Z6071,Z2102,Z2102⟩,⟨(R u127 Z2852 127),Z6860,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4174,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1343,(R (R (R Z5256 u20 20) u84 84) u124 124),Z1343,Z1343⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6212 u82 82),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3153 127),(R Z7048 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4767,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1512,Z5578,Z1512,Z1512⟩,⟨(R Z2501 u104 104),Z6538,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3317,(R (R Z7227 u82 82) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3615,(R Z7468 u104 104),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4981 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1900 102),(R Z5869 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2717 49),(R Z6751 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3828,(R (R Z7716 u94 94) u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5169,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u42 Z2145 42),Z6106,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2912,Z6896,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4245 u20 20) u84 84) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R (R Z5276 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2341,Z6256,Z2341,Z2341⟩,⟨(R u58 Z3196 58),Z7110,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z671,Z4815,Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5662,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6558,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R (R Z7246 u82 82) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R Z7590 u104 104),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R Z5042 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1969 102),Z5982,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2774 u38 38),Z6788,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u86 Z281 86),Z3879,Z7754,(R u86 Z281 86)⟩,⟨Z1268,(R (R Z5216 u20 20) u84 84),Z1268,Z1268⟩,⟨(R u99 Z2223 99),Z6146,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u58 (R u42 Z2981 42) 58),(R Z6971 u94 94),(R u58 (R u42 Z2981 42) 58),(R u58 (R u42 Z2981 42) 58)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4502,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1416 u20 20),(R (R Z5309 u20 20) u84 84),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u42 Z2367 42),Z6336,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3247 63),Z7131,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z715,Z4863,Z715,Z715⟩,⟨(R u102 Z1751 102),Z5738,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2548 49),(R Z6631 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,(R Z7278 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R Z7645 u104 104),(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),(R (R Z5067 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2036,Z6019,Z2036,Z2036⟩,⟨Z2806,Z6826,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z4034,(R Z7824 u104 104),(R u15 Z320 15)⟩,⟨(R u58 Z1301 58),(R (R Z5235 u20 20) u84 84),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2252,(R Z6182 u82 82),Z2252,Z2252⟩,⟨(R u58 Z3073 58),(R Z7016 u104 104),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4737 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1470,Z5531,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6478,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7176 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4899 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z5781 u124 124),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u113 (R u99 Z2623 99) 113),Z6663,(R u113 (R u99 Z2623 99) 113),(R u113 (R u99 Z2623 99) 113)⟩,⟨Z3493,(R (R Z7346 u94 94) u104 104),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R Z7434 u94 94),(R u1 Z7 1)⟩,⟨(R u15 Z764 15),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1858,Z5853,Z1858,Z1858⟩,⟨(R Z2694 u124 124),Z6721,(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3793,(R Z7689 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),Z5137,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2125,Z6082,Z2125,Z2125⟩,⟨Z2870,(R Z6866 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4201 u20 20) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1355,(R (R Z5262 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2313,(R Z6218 u82 82),Z2313,Z2313⟩,⟨(R u127 Z3164 127),Z7058,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4772 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1521 u22 22),Z5585,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2505 u104 104),(R Z6542 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3321,(R Z7232 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R Z7472 u104 104),Z35⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5008 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z5915,Z1911,Z1911⟩,⟨(R u113 Z2731 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3832,(R Z7723 u94 94),(R u65 Z238 65)⟩,⟨Z1236,(R Z5185 u124 124),Z1236,Z1236⟩,⟨(R u58 (R u42 Z2152 42) 58),Z6120,(R u58 (R u42 Z2152 42) 58),(R u58 (R u42 Z2152 42) 58)⟩,⟨(R u49 Z2930 49),(R (R Z6910 u82 82) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4250 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R (R (R Z5290 u20 20) u84 84) u124 124),Z1393,Z1393⟩,⟨Z2345,Z6270,Z2345,Z2345⟩,⟨Z3217,Z7114,Z3217,Z3217⟩⟩,⟨⟨Z688,Z4823,Z688,Z688⟩,⟨Z1629,Z5706,Z1629,Z1629⟩,⟨(R u113 Z2533 113),(R Z6601 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,(R Z7252 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R Z7613 u104 104),(R u65 Z70 65)⟩,⟨Z961,(R (R Z5049 u76 76) u124 124),Z961,Z961⟩,⟨(R (R u102 Z1973 102) u104 104),Z6000,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6808,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z287 86),Z3883,Z7760,(R u86 Z287 86)⟩,⟨Z1286,(R (R Z5221 u20 20) u84 84),Z1286,Z1286⟩,⟨(R u99 Z2235 99),Z6151,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u63 Z3023 63),Z6978,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z512,Z4542,Z512,Z512⟩,⟨(R (R Z1442 u84 84) u124 124),Z5418,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2378,Z6410,Z2378,Z2378⟩,⟨(R u127 Z3251 127),Z7135,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4867,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u99 Z1796 99),Z5749,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 Z2568 113),(R Z6639 u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3452,Z7295,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z146,Z3735,Z7650,Z146⟩,⟨(R u86 Z1053 86),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2040,(R Z6035 u82 82),Z2040,Z2040⟩,⟨(R u63 Z2815 63),(R (R Z6832 u94 94) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4055 u20 20) u76 76) u84 84),(R Z7830 u104 104),(R u79 Z340 79)⟩,⟨Z1305,(R (R Z5242 u20 20) u84 84),Z1305,Z1305⟩,⟨(R u42 Z2256 42),(R (R Z6191 u82 82) u94 94),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u58 Z3085 58),(R Z7020 u104 104),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨Z579,(R Z4747 u76 76),Z579,Z579⟩,⟨Z1493,Z5539,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6495 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7191 u82 82) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1831,Z5785,Z1831,Z1831⟩,⟨(R u113 (R u99 Z2634 99) 113),Z6674,(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,⟨Z3500,Z7356,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R Z7440 u94 94),(R u1 Z14 1)⟩,⟨(R u15 Z768 15),(R Z4967 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1870 u104 104),(R Z5858 u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6731 u82 82),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R Z7693 u94 94),(R u1 Z200 1)⟩,⟨(R u88 Z1161 88),(R Z5146 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6088,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R Z2883 u24 24),Z6876,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4210 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1364,(R (R (R Z5266 u20 20) u84 84) u124 124),Z1364,Z1364⟩,⟨Z2326,(R Z6223 u82 82),Z2326,Z2326⟩,⟨Z3177,(R Z7071 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4778 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1553,Z5611,Z1553,Z1553⟩,⟨(R u49 Z2514 49),Z6547,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R Z7236 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z7573,(R u1 Z39 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z5017 u76 76),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u102 Z1955 102),Z5954,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2739 113),Z6767,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z249,Z3858,(R Z7730 u94 94),Z249⟩,⟨Z1256,Z5189,Z1256,Z1256⟩,⟨(R u58 (R u42 Z2156 42) 58),(R Z6128 u94 94),(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨(R u113 Z2955 113),(R Z6915 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u42 Z472 42),Z4419,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1398,(R (R (R Z5301 u20 20) u84 84) u124 124),Z1398,Z1398⟩,⟨Z2351,Z6286,Z2351,Z2351⟩,⟨(R Z3227 u94 94),(R Z7120 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z692,Z4837,Z692,Z692⟩,⟨(R u88 Z1650 88),Z5714,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6610,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3397,(R (R Z7265 u82 82) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3692,Z7623,(R u1 Z90 1)⟩,⟨(R Z965 u84 84),(R Z5055 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1977,Z6006,Z1977,Z1977⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6815,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3895,(R Z7798 u104 104),(R u102 Z291 102)⟩,⟨Z1290,(R (R Z5225 u20 20) u84 84),Z1290,Z1290⟩,⟨(R u42 Z2244 42),Z6159,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u63 Z3036 63),(R (R Z6985 u94 94) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4678,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5509,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u102 Z2388 102),(R Z6450 u94 94),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3255 127),(R Z7155 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4880,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u99 Z1800 99),Z5764,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2594,(R Z6646 u104 104),Z2594,Z2594⟩,⟨Z3460,Z7322,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3756,(R Z7667 u104 104),(R Z162 u20 20)⟩,⟨Z1075,Z5103,Z1075,Z1075⟩,⟨Z2050,Z6043,Z2050,Z2050⟩,⟨(R u127 Z2834 127),(R Z6836 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4110 u76 76),Z7844,(R u79 Z346 79)⟩,⟨Z1317,(R (R Z5246 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2260,(R Z6203 u82 82),Z2260,Z2260⟩,⟨Z3096,Z7031,Z3096,Z3096⟩⟩,⟨⟨Z586,Z4754,Z586,Z586⟩,⟨(R Z1497 u94 94),Z5547,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2475,(R (R Z6507 u94 94) u104 104),Z2475,Z2475⟩,⟨(R u63 Z3274 63),(R Z7196 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4918 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1835,Z5824,Z1835,Z1835⟩,⟨Z2652,Z6680,Z2652,Z2652⟩,⟨Z3517,(R Z7380 u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R Z7446 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),(R Z4976 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),Z5865,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6741 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3816,(R (R Z7712 u94 94) u104 104),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5153,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u42 Z2140 42),Z6095,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u88 Z2892 88),(R Z6890 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4238 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R (R Z5272 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2330,Z6242,Z2330,Z2330⟩,⟨(R u58 Z3190 58),Z7097,(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4782 u20 20) u84 84) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5651,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2522 49),Z6552,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3352,(R (R Z7242 u82 82) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3660,(R Z7584 u94 94),(R u1 Z43 1)⟩,⟨Z917,(R Z5031 u76 76),Z917,Z917⟩,⟨(R u102 Z1959 102),(R Z5963 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2750,(R Z6782 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3866,(R Z7749 u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1262,(R (R Z5209 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2212,Z6139,Z2212,Z2212⟩,⟨(R u58 (R u42 Z2968 42) 58),Z6936,(R u58 (R u42 Z2968 42) 58),(R u58 (R u42 Z2968 42) 58)⟩⟩,⟨⟨Z491,Z4470,Z491,Z491⟩,⟨Z1406,(R (R (R Z5305 u20 20) u84 84) u124 124),Z1406,Z1406⟩,⟨Z2358,Z6310,Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R Z7124 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,(R Z4857 u124 124),Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5727,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),Z6616,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,(R (R Z7273 u82 82) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R Z7638 u94 94),(R u65 Z117 65)⟩,⟨Z1037,(R (R Z5061 u20 20) u84 84),Z1037,Z1037⟩,⟨(R u99 Z2016 99),Z6012,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6822 u104 104),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3978,(R Z7818 u104 104),(R u15 Z308 15)⟩,⟨Z1296,(R (R Z5231 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2248,Z6164,Z2248,Z2248⟩,⟨(R u127 Z3061 127),(R Z6989 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4718,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1456,Z5518,Z1456,Z1456⟩,⟨(R Z2397 u106 106),(R Z6467 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3260 127),Z7160,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4895,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5775,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u49 Z2607 49),Z6656,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3467,Z7338,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3761,(R Z7671 u104 104),(R Z167 u20 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5110,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2054 u38 38),(R Z6058 u94 94),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2846 127),Z6843,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z357,Z4142,Z357,Z357⟩,⟨(R (R Z1338 u82 82) u122 122),(R (R Z5252 u20 20) u84 84),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6207 u82 82) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u63 Z3137 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z590,Z4760,Z590,Z590⟩,⟨Z1504,Z5563,Z1504,Z1504⟩,⟨Z2479,(R Z6514 u94 94),Z2479,Z2479⟩,⟨(R u127 Z3298 127),(R Z7217 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1842 u35 35),(R Z5830 u124 124),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2668,Z6691,Z2668,Z2668⟩,⟨Z3536,(R Z7423 u94 94),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3557,Z7430,(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u99 Z1852 99),(R Z5835 u124 124),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2673 u20 20),(R Z6714 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R Z190 u84 84),Z3769,Z7682,(R Z190 u84 84)⟩,⟨Z1145,Z5134,Z1145,Z1145⟩,⟨Z2109,(R Z6075 u104 104),Z2109,Z2109⟩,⟨Z2855,(R Z6863 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4194 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1345,(R (R Z5257 u20 20) u84 84),Z1345,Z1345⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6214 u82 82),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3154 127),(R Z7049 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4769 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1513,Z5580,Z1513,Z1513⟩,⟨(R Z2502 u104 104),Z6539,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3318,(R Z7228 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7469 u104 104),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4989 u76 76) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1901 102),Z5870,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2718 49),(R Z6752 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R Z7718 u94 94),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5178,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u58 (R u42 Z2146 42) 58),Z6108,(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6905 u82 82),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4246 u20 20) u84 84) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R (R Z5286 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2342,Z6262,Z2342,Z2342⟩,⟨Z3197,(R Z7111 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z680,Z4816,Z680,Z680⟩,⟨Z1606,Z5668,Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z6559,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3373,(R Z7249 u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,Z7593,(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R Z5043 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1970 102),(R Z5986 u94 94),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2775 u22 22),Z6790,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3880,Z7755,(R u102 (R u86 Z283 86) 102)⟩,⟨Z1280,(R (R Z5218 u20 20) u84 84),Z1280,Z1280⟩,⟨(R u99 Z2224 99),Z6147,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u58 (R u42 Z2984 42) 58),Z6972,(R u58 (R u42 Z2984 42) 58),(R u58 (R u42 Z2984 42) 58)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4506 u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1418 u20 20),(R (R (R Z5310 u20 20) u84 84) u124 124),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2372 u38 38),Z6339,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3248 127),Z7132,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4864,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1754,Z5743,Z1754,Z1754⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z6634 u104 104),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3439,(R Z7279 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3722,Z7646,(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1048 u22 22),(R (R Z5068 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2037,Z6023,Z2037,Z2037⟩,⟨(R u63 Z2808 63),Z6827,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4038,(R Z7825 u104 104),(R u79 Z328 79)⟩,⟨Z1302,(R (R Z5236 u20 20) u84 84),Z1302,Z1302⟩,⟨(R u42 Z2253 42),(R Z6184 u82 82),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u58 Z3075 58),(R Z7017 u104 104),(R u58 Z3075 58),(R u58 Z3075 58)⟩⟩,⟨⟨Z567,(R Z4738 u76 76),Z567,Z567⟩,⟨Z1471,Z5532,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6482,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z7177 u82 82) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4900,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,Z5782,Z1818,Z1818⟩,⟨(R u113 Z2624 113),Z6664,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R Z7350 u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3577,(R Z7436 u94 94),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1859,(R Z5855 u124 124),Z1859,Z1859⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6724 u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨Z194,Z3794,(R (R Z7690 u94 94) u104 104),Z194⟩,⟨(R u88 Z1156 88),Z5138,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6083,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z2871,(R Z6867 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z406,(R (R Z4202 u20 20) u84 84),Z406,Z406⟩,⟨Z1356,(R (R Z5263 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2316,(R Z6219 u82 82),Z2316,Z2316⟩,⟨(R u127 Z3165 127),(R Z7061 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z643,(R (R Z4773 u20 20) u84 84),Z643,Z643⟩,⟨(R Z1522 u22 22),Z5598,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2509 49),(R Z6543 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,(R Z7233 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7479,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5010 u76 76) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1913,Z5931,Z1913,Z1913⟩,⟨(R u113 Z2732 113),(R Z6758 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R Z7724 u94 94),(R u65 Z239 65)⟩,⟨Z1247,Z5186,Z1247,Z1247⟩,⟨(R u58 (R u42 Z2153 42) 58),Z6121,(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,⟨(R u49 Z2932 49),(R Z6911 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,(R (R Z4251 u20 20) u84 84),Z459,Z459⟩,⟨Z1394,(R (R Z5291 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2347,Z6274,Z2347,Z2347⟩,⟨(R Z3224 u122 122),Z7115,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z689,Z4825,Z689,Z689⟩,⟨(R Z1630 u24 24),(R Z5707 u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2534 113),(R Z6603 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R Z7253 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3689,(R Z7615 u104 104),(R Z87 u82 82)⟩,⟨Z962,(R Z5051 u76 76),Z962,Z962⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6002 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6811 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3884,Z7761,(R u102 Z288 102)⟩,⟨Z1287,(R (R Z5222 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2238,Z6152,Z2238,Z2238⟩,⟨(R u63 Z3024 63),Z6979,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4546 u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5430,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u102 Z2382 102),Z6412,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3252 127),(R Z7145 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4877,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u99 Z1797 99),Z5751,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u113 Z2570 113),(R Z6640 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,Z7297,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z148,Z3739,(R Z7660 u104 104),Z148⟩,⟨(R u86 Z1057 86),(R (R Z5072 u20 20) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2047,(R Z6036 u82 82),Z2047,Z2047⟩,⟨(R u63 Z2821 63),(R Z6833 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4078 u76 76),Z7833,(R u79 Z341 79)⟩,⟨(R u58 Z1306 58),(R (R Z5243 u20 20) u84 84),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨(R u42 Z2257 42),(R Z6194 u82 82),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u58 Z3086 58),Z7027,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨Z580,(R Z4748 u76 76),Z580,Z580⟩,⟨(R Z1494 u94 94),(R Z5540 u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6496 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7192 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4909 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1832,(R Z5786 u124 124),Z1832,Z1832⟩,⟨(R u113 Z2635 113),Z6675,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3501,Z7357,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z7441 u94 94),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R Z4968 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨(R (R Z2699 u84 84) u124 124),Z6736,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3811,(R Z7694 u94 94),(R u1 Z201 1)⟩,⟨(R u88 Z1162 88),Z5147,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2135 u97 97),Z6090,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z2884 u24 24),Z6881,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4222 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1369,(R (R Z5267 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2327,(R Z6227 u82 82),Z2327,Z2327⟩,⟨(R u58 Z3182 58),(R Z7075 u104 104),(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4779 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5615 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),Z6548,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R (R Z7238 u82 82) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R Z7578 u94 94),(R u1 Z40 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5018 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 Z1956 102),Z5955,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2743 113),Z6774,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z3860,(R Z7741 u104 104),Z258⟩,⟨Z1257,Z5191,Z1257,Z1257⟩,⟨(R u42 Z2158 42),Z6130,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u113 Z2956 113),Z6920,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u42 Z475 42),Z4426,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1400,(R (R Z5302 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2352,Z6301,Z2352,Z2352⟩,⟨(R (R Z3228 u94 94) u122 122),(R (R Z7121 u94 94) u104 104),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨Z693,Z4838,Z693,Z693⟩,⟨(R Z1655 u94 94),(R Z5715 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2541,Z6611,Z2541,Z2541⟩,⟨Z3399,(R Z7266 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3694,(R Z7633 u94 94),(R u1 Z91 1)⟩,⟨(R Z966 u84 84),(R (R Z5058 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2001,Z6007,Z2001,Z2001⟩,⟨(R u86 Z2792 86),(R Z6818 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3903,(R Z7799 u104 104),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u58 Z1292 58),(R (R Z5227 u20 20) u84 84),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨(R u42 Z2245 42),Z6160,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3037 63),(R Z6986 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4694,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,Z5510,Z1447,Z1447⟩,⟨(R u102 Z2389 102),Z6454,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3256 127),(R Z7156 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4881 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u99 Z1801 99),Z5765,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u49 Z2595 49),(R Z6647 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,(R Z7332 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3758,(R Z7668 u104 104),(R Z164 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5104,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2051 u38 38),Z6050,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6837 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z349,(R (R Z4121 u20 20) u84 84),Z349,Z349⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5247 u20 20) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2261,(R Z6204 u82 82),Z2261,Z2261⟩,⟨Z3124,Z7034,Z3124,Z3124⟩⟩,⟨⟨Z587,Z4756,Z587,Z587⟩,⟨Z1499,Z5548,Z1499,Z1499⟩,⟨Z2476,(R (R Z6508 u94 94) u104 104),Z2476,Z2476⟩,⟨(R u127 Z3292 127),(R Z7197 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4920 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1836,(R Z5826 u124 124),Z1836,Z1836⟩,⟨Z2653,Z6682,Z2653,Z2653⟩,⟨Z3519,(R Z7381 u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3604,Z7450,(R u65 Z22 65)⟩,⟨(R u79 Z794 79),(R (R Z4977 u76 76) u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),(R Z5866 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2706 49),Z6742,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R (R Z7713 u94 94) u104 104),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5154,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u42 Z2141 42),(R Z6102 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u88 Z2898 88),Z6891,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4241 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R (R Z5273 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2331,Z6246,Z2331,Z2331⟩,⟨Z3192,Z7102,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4783 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5659,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),Z6554,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R (R Z7243 u82 82) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z7585 u94 94),(R u1 Z44 1)⟩,⟨Z934,(R Z5032 u76 76),Z934,Z934⟩,⟨(R u102 Z1960 102),(R Z5964 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2753,Z6783,Z2753,Z2753⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3868,(R Z7750 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1264,(R (R Z5210 u20 20) u84 84),Z1264,Z1264⟩,⟨(R Z2214 u35 35),Z6140,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u58 (R u42 Z2977 42) 58),Z6959,(R u58 (R u42 Z2977 42) 58),(R u58 (R u42 Z2977 42) 58)⟩⟩,⟨⟨Z502,Z4482,Z502,Z502⟩,⟨Z1407,(R (R Z5306 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u42 Z2360 42),Z6312,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3237 63),(R Z7125 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,Z4858,Z704,Z704⟩,⟨Z1712,Z5728,Z1712,Z1712⟩,⟨(R u49 Z2545 49),Z6619,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3433,(R (R Z7274 u82 82) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3710,(R Z7639 u94 94),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1038,(R (R Z5062 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u99 Z2022 99),Z6015,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R u86 Z2797 86),Z6823,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3982 u20 20) u84 84),(R Z7820 u104 104),(R u15 Z309 15)⟩,⟨(R u58 Z1297 58),(R (R Z5232 u20 20) u84 84),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨Z2249,(R Z6170 u82 82),Z2249,Z2249⟩,⟨(R u127 Z3062 127),(R Z6994 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4722 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,(R Z5519 u124 124),Z1464,Z1464⟩,⟨Z2401,Z6470,Z2401,Z2401⟩,⟨(R u127 Z3261 127),Z7163,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4896 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z5777 u124 124),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u49 Z2609 49),Z6658,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3488,Z7341,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z174,Z3762,Z7673,Z174⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5111,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2056 u38 38),Z6062,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u127 Z2847 127),Z6846,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z366,Z4146,Z366,Z366⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5253 u20 20) u84 84),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6208 u82 82) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3140 63),(R Z7043 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z591,Z4763,Z591,Z591⟩,⟨Z1506,Z5565,Z1506,Z1506⟩,⟨Z2492,(R Z6516 u94 94),Z2492,Z2492⟩,⟨(R u127 Z3299 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1844,Z5831,Z1844,Z1844⟩,⟨(R Z2669 u20 20),Z6695,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3540,Z7424,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,Z7431,(R u1 Z5 1)⟩,⟨(R u15 Z762 15),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u99 Z1853 99),Z5836,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2679,Z6719,Z2679,Z2679⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3773,Z7683,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1151 u24 24),Z5135,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2121,Z6078,Z2121,Z2121⟩,⟨Z2859,(R Z6864 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4197 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1349,(R (R Z5258 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2295,(R Z6215 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z7056,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4770 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,Z5581,Z1516,Z1516⟩,⟨Z2503,Z6540,Z2503,Z2503⟩,⟨Z3319,(R Z7230 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R Z7470 u104 104),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4991 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1905 102),(R Z5871 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2719 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R Z7719 u94 94),(R u65 Z233 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5183,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u58 (R u42 Z2148 42) 58),Z6110,(R u58 (R u42 Z2148 42) 58),(R u58 (R u42 Z2148 42) 58)⟩,⟨(R u58 (R u49 Z2921 49) 58),(R (R Z6906 u82 82) u94 94),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4247 u20 20) u84 84) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R (R Z5288 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2343,Z6264,Z2343,Z2343⟩,⟨Z3201,Z7112,Z3201,Z3201⟩⟩,⟨⟨Z683,Z4818,Z683,Z683⟩,⟨Z1619,Z5702,Z1619,Z1619⟩,⟨(R u113 Z2530 113),Z6562,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R (R Z7250 u82 82) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,Z7594,(R u65 Z66 65)⟩,⟨Z943,(R (R Z5045 u76 76) u124 124),Z943,Z943⟩,⟨(R (R u102 Z1971 102) u104 104),Z5991,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6806,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z285 86),Z3881,Z7756,(R u86 Z285 86)⟩,⟨Z1282,(R (R Z5219 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u99 Z2229 99),Z6148,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u58 Z2987 58),(R Z6975 u104 104),(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨(R Z510 u106 106),Z4530,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1421,(R (R Z5311 u20 20) u84 84),Z1421,Z1421⟩,⟨(R u102 Z2376 102),Z6343,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3249 127),Z7133,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z719,Z4865,Z719,Z719⟩,⟨(R u102 Z1757 102),Z5747,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z6635 u104 104),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3446,(R Z7283 u82 82),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3724,Z7647,(R u99 (R u65 Z130 65) 99)⟩,⟨(R u86 Z1051 86),(R (R Z5069 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2038,Z6031,Z2038,Z2038⟩,⟨(R u63 Z2811 63),(R Z6829 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4053 u20 20) u76 76) u84 84),(R Z7827 u104 104),(R u79 Z331 79)⟩,⟨(R u58 Z1303 58),(R (R Z5237 u20 20) u84 84),(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨(R u42 Z2254 42),(R Z6186 u82 82),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u58 Z3082 58),(R Z7018 u104 104),(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨Z569,(R Z4740 u76 76),Z569,Z569⟩,⟨Z1490,Z5534,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6486,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7181 u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4901 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1829,Z5783,Z1829,Z1829⟩,⟨(R u113 (R u99 Z2632 99) 113),Z6667,(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,⟨Z3496,(R Z7351 u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R (R Z7437 u94 94) u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1860,Z5856,Z1860,Z1860⟩,⟨(R Z2696 u84 84),Z6726,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,(R Z7691 u94 94),(R u1 Z195 1)⟩,⟨(R u88 Z1158 88),Z5144,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6084,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R Z2881 u24 24),Z6874,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4203 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1357,(R (R Z5264 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2318,(R Z6220 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z7062,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4774 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1524 u22 22),Z5604,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2510 49),(R Z6544 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7234 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R Z7567 u94 94),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5011 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1917,Z5935,Z1917,Z1917⟩,⟨(R u113 Z2733 113),(R Z6759 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z244,Z3849,(R Z7725 u94 94),Z244⟩,⟨Z1248,Z5187,Z1248,Z1248⟩,⟨(R u42 Z2154 42),(R Z6126 u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2952 113),(R Z6912 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u42 Z466 42),Z4406,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1395,(R (R Z5299 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2348,Z6278,Z2348,Z2348⟩,⟨(R (R Z3225 u94 94) u122 122),Z7116,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z690,Z4827,Z690,Z690⟩,⟨(R Z1631 u24 24),Z5709,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2536 113),(R Z6604 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,(R Z7254 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R Z7616 u104 104),Z88⟩,⟨Z963,(R (R Z5052 u76 76) u124 124),Z963,Z963⟩,⟨(R u102 Z1975 102),(R Z6003 u104 104),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2787 102),Z6812,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3885,Z7763,(R u102 (R u86 Z289 86) 102)⟩,⟨Z1288,(R (R Z5223 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2242,Z6155,Z2242,Z2242⟩,⟨(R u63 Z3025 63),Z6980,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4574,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5442,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u102 Z2383 102),Z6430,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3253 127),(R Z7153 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4878,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u99 Z1798 99),(R Z5752 u124 124),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R u113 Z2573 113),(R Z6642 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,Z7299,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z152,Z3746,Z7662,Z152⟩,⟨(R u86 Z1058 86),Z5088,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2048,Z6038,Z2048,Z2048⟩,⟨(R u63 Z2824 63),(R Z6834 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4090 u76 76),Z7837,(R u79 Z343 79)⟩,⟨(R u58 Z1307 58),(R (R Z5244 u20 20) u84 84),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨(R u42 Z2258 42),(R Z6195 u82 82),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u58 Z3087 58),Z7028,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨Z581,(R (R Z4749 u76 76) u124 124),Z581,Z581⟩,⟨(R Z1495 u94 94),Z5541,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2454,(R Z6503 u94 94),Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R Z7194 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4910 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1833,Z5787,Z1833,Z1833⟩,⟨(R u113 (R u99 Z2636 99) 113),Z6676,(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,⟨Z3505,Z7359,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z7442 u94 94),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R Z4971 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),Z5863,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2700,(R Z6737 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z3813,(R (R Z7705 u94 94) u104 104),(R u1 Z206 1)⟩,⟨Z1167,Z5149,Z1167,Z1167⟩,⟨(R u42 Z2137 42),Z6091,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z2885 u24 24),(R Z6884 u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4230 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1370,(R (R Z5269 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2328,(R Z6228 u82 82),Z2328,Z2328⟩,⟨(R u58 Z3184 58),Z7095,(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4780 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5640,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z6550,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R (R Z7240 u82 82) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R (R Z7581 u94 94) u104 104),(R u1 Z41 1)⟩,⟨(R Z888 u20 20),(R (R Z5019 u76 76) u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1957 102),Z5959,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2744 113),Z6776,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3861,Z7742,(R Z268 u22 22)⟩,⟨Z1259,(R Z5192 u124 124),Z1259,Z1259⟩,⟨Z2189,Z6131,Z2189,Z2189⟩,⟨(R u113 Z2958 113),(R Z6925 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u42 Z478 42),Z4454,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1401,(R (R Z5303 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u42 Z2354 42),Z6302,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z7122 u94 94),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨Z694,Z4845,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5716,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),Z6612,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,(R Z7267 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R Z7635 u94 94),(R u65 Z115 65)⟩,⟨(R Z967 u84 84),(R (R Z5059 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2002 u35 35),Z6008,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u102 Z2793 102),Z6819,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z3907 u20 20) u84 84),(R Z7800 u104 104),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1293,(R (R Z5229 u20 20) u84 84),Z1293,Z1293⟩,⟨(R u42 Z2246 42),Z6162,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3056 127),(R Z6987 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4710,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,Z5511,Z1452,Z1452⟩,⟨Z2390,Z6462,Z2390,Z2390⟩,⟨(R u127 Z3257 127),Z7158,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4882,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u99 Z1808 99),(R Z5766 u124 124),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u49 Z2596 49),Z6654,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3464,Z7333,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3759,(R Z7669 u104 104),(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5105,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2052 u38 38),Z6051,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6841 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,(R (R Z4122 u20 20) u84 84),Z353,Z353⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R Z5248 u20 20) u84 84),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2262,(R (R Z6205 u82 82) u104 104),Z2262,Z2262⟩,⟨(R u63 Z3127 63),(R Z7040 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z588,Z4757,Z588,Z588⟩,⟨Z1501,Z5550,Z1501,Z1501⟩,⟨Z2477,(R Z6511 u94 94),Z2477,Z2477⟩,⟨(R u127 Z3293 127),(R Z7215 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1837,Z5827,Z1837,Z1837⟩,⟨Z2658,Z6683,Z2658,Z2658⟩,⟨Z3521,(R Z7412 u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7461 u104 104),(R u65 Z24 65)⟩,⟨(R Z810 u76 76),(R Z4978 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1897,Z5867,Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z6743,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R (R Z7714 u94 94) u104 104),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5156,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u58 (R u42 Z2142 42) 58),(R Z6103 u82 82),(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,⟨(R u88 Z2903 88),(R Z6894 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4242 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,(R (R Z5274 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2338,(R Z6250 u94 94),Z2338,Z2338⟩,⟨(R u58 Z3194 58),(R Z7107 u94 94),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z660 79),Z4799,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5660,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6555,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R (R Z7244 u82 82) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R Z7586 u94 94),(R u1 Z45 1)⟩,⟨Z935,(R (R Z5034 u76 76) u124 124),Z935,Z935⟩,⟨(R u102 Z1967 102),Z5966,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2755,Z6785,Z2755,Z2755⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3874,(R Z7751 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1265,(R (R Z5211 u20 20) u84 84),Z1265,Z1265⟩,⟨(R u99 Z2217 99),(R Z6143 u104 104),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u58 Z2978 58),Z6961,(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R Z506 u76 76),Z4494,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1410,(R (R Z5307 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u42 Z2361 42),(R Z6323 u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3241 63),(R Z7126 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z708,Z4860,Z708,Z708⟩,⟨(R Z1735 u38 38),Z5729,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6623,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3434,(R (R Z7275 u82 82) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z7640 u94 94),(R u65 Z126 65)⟩,⟨(R Z1044 u22 22),(R (R Z5063 u20 20) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2027 u104 104),Z6016,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6824,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u15 Z314 15),Z4002,(R Z7821 u104 104),(R u15 Z314 15)⟩,⟨(R u58 Z1298 58),(R (R (R Z5233 u20 20) u84 84) u124 124),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2250,(R Z6174 u82 82),Z2250,Z2250⟩,⟨(R u127 Z3063 127),Z6995,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4733 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1465,Z5520,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6474,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),Z7164,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4897,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5779,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R u113 Z2621 113),Z6659,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R Z7343 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z180,Z3763,Z7678,Z180⟩,⟨Z1129,Z5112,Z1129,Z1129⟩,⟨Z2083,Z6063,Z2083,Z2083⟩,⟨(R u127 Z2849 127),(R Z6856 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4158,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R Z5254 u20 20) u84 84),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6210 u82 82),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3151 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,Z4764,Z618,Z618⟩,⟨Z1507,Z5576,Z1507,Z1507⟩,⟨Z2493,(R Z6521 u94 94),Z2493,Z2493⟩,⟨(R u127 Z3300 127),(R Z7222 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z758,(R (R (R Z4926 u20 20) u76 76) u84 84),Z758,Z758⟩,⟨(R u99 Z1846 99),Z5832,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2670 u20 20),Z6696,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3542,Z7426,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,Z7432,(R u1 Z6 1)⟩,⟨(R u15 Z763 15),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u99 Z1854 99),(R Z5837 u124 124),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2685,(R Z6720 u94 94),Z2685,Z2685⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3774,Z7685,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),(R Z5136 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2122,Z6079,Z2122,Z2122⟩,⟨Z2860,(R Z6865 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4199 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1350,(R (R Z5260 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2300,(R Z6216 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z7057 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4771 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1519,Z5583,Z1519,Z1519⟩,⟨(R Z2504 u104 104),(R Z6541 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3320,(R (R Z7231 u82 82) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3618,(R Z7471 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5001 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1906 102),Z5882,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2727 113),(R Z6754 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3831,(R Z7720 u94 94),(R u65 Z237 65)⟩,⟨Z1235,Z5184,Z1235,Z1235⟩,⟨(R u58 (R u42 Z2150 42) 58),Z6118,(R u58 (R u42 Z2150 42) 58),(R u58 (R u42 Z2150 42) 58)⟩,⟨(R u49 Z2927 49),(R Z6907 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4249 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,(R (R Z5289 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2344,(R Z6266 u104 104),Z2344,Z2344⟩,⟨Z3211,Z7113,Z3211,Z3211⟩⟩,⟨⟨Z685,Z4822,Z685,Z685⟩,⟨(R Z1627 u24 24),Z5704,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2531 113),Z6563,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z7251 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R Z7605 u104 104),(R u65 Z68 65)⟩,⟨Z960,(R Z5047 u76 76),Z960,Z960⟩,⟨(R (R u102 Z1972 102) u104 104),Z5999,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6807 u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3882,Z7759,(R u102 Z286 102)⟩,⟨Z1285,(R (R (R Z5220 u20 20) u84 84) u124 124),Z1285,Z1285⟩,⟨(R u99 Z2230 99),Z6150,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3018,Z6977,Z3018,Z3018⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4538,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5312 u20 20) u84 84) u124 124),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2377,(R Z6408 u94 94),Z2377,Z2377⟩,⟨(R u127 Z3250 127),Z7134,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4866 u124 124),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z5748 u124 124),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2551 49),(R Z6636 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,(R Z7290 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z7649,Z141⟩,⟨(R u86 Z1052 86),(R (R Z5070 u20 20) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2039,(R Z6034 u82 82),Z2039,Z2039⟩,⟨(R u63 Z2814 63),(R Z6831 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z7828 u104 104),(R u79 Z335 79)⟩,⟨(R u58 Z1304 58),(R (R Z5239 u20 20) u84 84),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨(R u42 Z2255 42),(R (R Z6190 u82 82) u94 94),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u58 Z3084 58),(R Z7019 u104 104),(R u58 Z3084 58),(R u58 Z3084 58)⟩⟩,⟨⟨Z573,(R Z4741 u76 76),Z573,Z573⟩,⟨Z1491,Z5538,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6494 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7190 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4902,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1830,(R Z5784 u124 124),Z1830,Z1830⟩,⟨(R u113 Z2633 113),Z6668,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,(R Z7355 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z7439 u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R Z4966 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1864,Z5857,Z1864,Z1864⟩,⟨(R (R Z2697 u84 84) u124 124),Z6727,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z199 1),Z3800,(R Z7692 u94 94),(R u1 Z199 1)⟩,⟨(R u88 Z1159 88),Z5145,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6087,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R Z2882 u24 24),Z6875,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4206 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1362,(R (R Z5265 u20 20) u84 84),Z1362,Z1362⟩,⟨Z2319,(R Z6222 u82 82),Z2319,Z2319⟩,⟨Z3175,Z7070,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4776 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1525 u22 22),(R Z5606 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2511 49),Z6546,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z7235 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7568,(R u1 Z38 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5015 u76 76),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1923 u97 97),Z5939,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2738 113),(R Z6761 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3854,(R Z7727 u94 94),Z247⟩,⟨Z1254,(R Z5188 u124 124),Z1254,Z1254⟩,⟨(R u58 (R u42 Z2155 42) 58),(R Z6127 u94 94),(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,⟨(R u113 Z2953 113),(R Z6914 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z471,Z4410,Z471,Z471⟩,⟨Z1397,(R (R Z5300 u20 20) u84 84),Z1397,Z1397⟩,⟨(R u42 Z2349 42),Z6282,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7118 u94 94),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z691,(R Z4836 u124 124),Z691,Z691⟩,⟨(R u88 Z1649 88),Z5713,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2538 113),Z6607,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,(R Z7255 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,Z7619,(R u1 Z89 1)⟩,⟨(R Z964 u84 84),(R (R Z5054 u76 76) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6004 u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u86 Z2788 86),Z6813,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u86 Z290 86),Z3886,Z7766,(R u86 Z290 86)⟩,⟨Z1289,(R (R Z5224 u20 20) u84 84),Z1289,Z1289⟩,⟨(R u42 Z2243 42),Z6156,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3031 63),(R Z6982 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4642 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5453,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2384,Z6443,Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R Z7154 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4879,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u99 Z1799 99),Z5763,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6645 u104 104),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3458,(R Z7321 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z159,Z3749,Z7663,Z159⟩,⟨(R u86 Z1059 86),Z5102,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2049,Z6042,Z2049,Z2049⟩,⟨(R u63 Z2826 63),(R Z6835 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4106 u76 76),Z7843,(R u79 Z344 79)⟩,⟨(R u58 Z1308 58),(R (R (R Z5245 u20 20) u84 84) u124 124),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2259,(R Z6196 u82 82),Z2259,Z2259⟩,⟨Z3091,Z7029,Z3091,Z3091⟩⟩,⟨⟨Z585,(R (R Z4751 u20 20) u84 84),Z585,Z585⟩,⟨(R Z1496 u94 94),Z5543,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2465,(R (R Z6505 u94 94) u104 104),Z2465,Z2465⟩,⟨(R u63 Z3273 63),(R (R Z7195 u82 82) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4917 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1834,(R Z5788 u124 124),Z1834,Z1834⟩,⟨Z2647,Z6679,Z2647,Z2647⟩,⟨Z3506,(R Z7378 u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3601,Z7445,(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R Z4975 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),(R Z5864 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2701 49),Z6738,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3814,(R Z7709 u94 94),(R u1 Z211 1)⟩,⟨Z1181,Z5152,Z1181,Z1181⟩,⟨(R u58 (R u42 Z2139 42) 58),Z6094,(R u58 (R u42 Z2139 42) 58),(R u58 (R u42 Z2139 42) 58)⟩,⟨Z2886,Z6889,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4234 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R (R Z5271 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2329,Z6234,Z2329,Z2329⟩,⟨Z3186,(R Z7096 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4781 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5648 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2521 49),Z6551,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3351,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R Z7583 u94 94),(R u1 Z42 1)⟩,⟨(R Z889 u22 22),(R Z5030 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u102 Z1958 102),Z5960,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2745 113),Z6781,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3863,(R Z7748 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1260,(R (R Z5208 u20 20) u84 84),Z1260,Z1260⟩,⟨(R Z2211 u35 35),Z6132,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z2961 u122 122),Z6927,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z480,Z4458,Z480,Z480⟩,⟨Z1404,(R (R Z5304 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u42 Z2355 42),(R Z6308 u94 94),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3234 63),(R Z7123 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z695,Z4849,Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5726,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6615,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3418,(R (R Z7272 u82 82) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,(R (R Z7636 u94 94) u104 104),(R u65 Z116 65)⟩,⟨Z1023,(R (R Z5060 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u99 Z2015 99),Z6011,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u86 Z2794 86),Z6821,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z300,Z3931,(R Z7801 u104 104),Z300⟩,⟨(R u58 Z1295 58),(R (R Z5230 u20 20) u84 84),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2247,Z6163,Z2247,Z2247⟩,⟨(R u127 Z3057 127),(R Z6988 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4714 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1455,Z5517,Z1455,Z1455⟩,⟨(R u102 Z2394 102),(R Z6466 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3259 127),Z7159,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4894,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u99 Z1809 99),Z5767,(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R u49 Z2598 49),Z6655,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R Z7336 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3760,(R Z7670 u104 104),(R Z166 u20 20)⟩,⟨(R u86 Z1112 86),Z5107,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2053 u38 38),Z6054,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 Z2841 127),Z6842,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z354,(R (R Z4123 u20 20) u84 84),Z354,Z354⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5250 u20 20) u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2273,(R (R Z6206 u82 82) u104 104),Z2273,Z2273⟩,⟨(R u63 Z3128 63),(R Z7041 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z589,Z4758,Z589,Z589⟩,⟨Z1503,Z5562,Z1503,Z1503⟩,⟨Z2478,(R Z6512 u94 94),Z2478,Z2478⟩,⟨(R u127 Z3294 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1838,Z5828,Z1838,Z1838⟩,⟨Z2664,Z6684,Z2664,Z2664⟩,⟨Z3524,(R Z7416 u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z7465,(R u65 Z25 65)⟩,⟨Z811,(R Z4980 u76 76),Z811,Z811⟩,⟨(R u102 Z1899 102),(R Z5868 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2713 49),Z6744,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R (R Z7715 u94 94) u104 104),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5168,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u58 (R u42 Z2144 42) 58),(R Z6104 u82 82),(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨(R Z2906 u104 104),Z6895,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4243 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R (R (R Z5275 u20 20) u84 84) u124 124),Z1382,Z1382⟩,⟨Z2339,Z6254,Z2339,Z2339⟩,⟨(R u58 Z3195 58),Z7108,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z669,Z4813,Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5661 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6556,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R (R Z7245 u82 82) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,Z7589,(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R Z5035 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1968 102),Z5978,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2764,(R Z6786 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u86 Z276 86),Z3875,(R Z7752 u104 104),(R u86 Z276 86)⟩,⟨Z1267,(R (R Z5212 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2218,(R Z6144 u104 104),Z2218,Z2218⟩,⟨(R u58 (R u42 Z2979 42) 58),(R Z6964 u104 104),(R u58 (R u42 Z2979 42) 58),(R u58 (R u42 Z2979 42) 58)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4498,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1413,(R (R (R Z5308 u20 20) u84 84) u124 124),Z1413,Z1413⟩,⟨Z2364,Z6330,Z2364,Z2364⟩,⟨(R u63 Z3242 63),(R Z7130 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z710,Z4862,Z710,Z710⟩,⟨(R u102 Z1750 102),Z5731,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2547 49),(R Z6630 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3436,(R (R Z7276 u82 82) u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3718,(R Z7641 u94 94),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1045 u22 22),(R (R Z5065 u20 20) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2035,Z6018,Z2035,Z2035⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6825,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u15 Z317 15),Z4006,(R Z7823 u104 104),(R u15 Z317 15)⟩,⟨Z1299,(R (R Z5234 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2251,(R Z6176 u82 82),Z2251,Z2251⟩,⟨(R Z3068 u124 124),(R Z7009 u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1467,Z5528,Z1467,Z1467⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6476,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7165,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4898,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5780,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2622 113),Z6660,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R Z7345 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3764,Z7679,(R (R Z188 u76 76) u84 84)⟩,⟨Z1141,Z5114,Z1141,Z1141⟩,⟨(R u42 Z2084 42),Z6070,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z2850 127),Z6858,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4170,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1341,(R (R Z5255 u20 20) u84 84),Z1341,Z1341⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6211 u82 82),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3152 127),(R Z7047 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4765,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1510,Z5577,Z1510,Z1510⟩,⟨Z2496,(R Z6523 u94 94),Z2496,Z2496⟩,⟨(R Z3316 u124 124),(R Z7223 u82 82),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u99 Z1847 99),(R Z5833 u124 124),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2671 u20 20),Z6703,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3543,(R Z7427 u104 104),Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32324 ok32324)
