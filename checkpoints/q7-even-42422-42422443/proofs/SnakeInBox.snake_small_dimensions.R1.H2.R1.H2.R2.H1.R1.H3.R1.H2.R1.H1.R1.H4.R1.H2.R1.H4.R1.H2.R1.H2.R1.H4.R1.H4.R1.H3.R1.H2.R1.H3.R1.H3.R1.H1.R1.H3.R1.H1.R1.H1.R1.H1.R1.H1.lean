import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s23363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 860285394758287372) (lf 57349) (lf 57349)) (node (lf 164930771042316) (lf 9002839851673342902292) (lf 164930771042316) (lf 164930771042316)) (lf 7852466197) (lf 8658067569)) (node (node (lf 81000833945388945089052676) (lf 990896933328093234) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 138001394393267) (lf 103365233573926) (lf 138001394393267) (lf 138001394393267)) (lf 8389369933) (lf 3342661)) (node (node (lf 12282159239) (lf 120953259155548) (lf 12282159239) (lf 12282159239)) (node (lf 12027736546106405347334) (lf 120958896275516) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1126030764498567338) (lf 7896125277042280857616)) (node (node (lf 778267) (lf 972892974139195400) (lf 778267) (lf 778267)) (lf 42336231399437) (lf 136905775554777) (lf 112163071557696))) (node (node (node (lf 2483101701) (lf 14966423564) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 9002920916466635718676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 135804116164807) (lf 3293443)) (node (node (lf 3154239495) (lf 1098983325056270396) (lf 3154239495) (lf 3154239495)) (node (lf 8389107771) (lf 107763548586026) (lf 8389107771) (lf 8389107771)) (lf 778319) (lf 3424599)) (node (node (lf 6107389979) (lf 846753699786227720) (lf 6107389979) (lf 6107389979)) (node (lf 57729259987013) (lf 118760409858116) (lf 57729259987013) (lf 57729259987013)) (lf 17181843694) (lf 109961632350236)) (node (node (lf 1826959) (lf 81373255860236) (lf 1826959) (lf 1826959)) (lf 5302214727) (lf 16980599019) (lf 8043744298613848326220))) (node (node (node (lf 1006706695) (lf 105013293416468) (lf 1006706695) (lf 1006706695)) (node (lf 102266796662930) (lf 91270471270436) (lf 102266796662930) (lf 102266796662930)) (lf 136354006221000) (lf 3490077)) (node (node (lf 9731956877) (lf 108858631249990) (lf 9731956877) (lf 9731956877)) (node (lf 516155) (lf 9002857885863061717048) (lf 516155) (lf 516155)) (lf 7852597349) (lf 3482023)) (node (node (lf 85835946946058649289785356) (lf 891802890870751240) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7047028745) (lf 118761349382226) (lf 7047028745) (lf 7047028745)) (lf 8389599349) (lf 119858981978166)) (node (node (lf 1368103) (lf 8117414146134136815628) (lf 1368103) (lf 1368103)) (lf 7583948817) (lf 141304224719037) (lf 138553095848026))) (node (node (node (lf 5033271307) (lf 1004413778718703654) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651925158) (lf 8117513238520078680100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 121510733373595) (lf 3408175)) (node (node (lf 7748434236364146507923) (lf 990907379560972370) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17248559289) (lf 12348883000) (lf 17248559289) (lf 17248559289)) (lf 16040911015) (lf 3441023)) (node (node (lf 121506840682637) (lf 882808885621522440) (lf 121506840682637) (lf 121506840682637)) (lf 113813212455051) (lf 16712130743) (lf 1753174)) (node (node (lf 1400875) (lf 7748371182666264117268) (lf 1400875) (lf 1400875)) (lf 1089990970954113170) (lf 2105591) (lf 118753631862792)))) (node (node (node (node (lf 155655) (lf 891817738975625228) (lf 155655) (lf 155655)) (node (lf 11142328850567594852390) (lf 846758100785922068) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 7852302357) (lf 8657969217)) (node (node (lf 86321394720901) (lf 891817741928415288) (lf 86321394720901) (lf 86321394720901)) (node (lf 138001260109995) (lf 9002893904764476096550) (lf 138001260109995) (lf 138001260109995)) (lf 139103053766861) (lf 3293511)) (node (node (lf 3825377289) (lf 1099000919389798492) (lf 3825377289) (lf 3825377289)) (node (lf 113812943986823) (lf 134153036005436) (lf 113812943986823) (lf 113812943986823)) (lf 16175194347) (lf 8043708236831480463376)) (node (node (lf 1319063) (lf 990910671452045320) (lf 1319063) (lf 1319063)) (lf 6241755149) (lf 141303956283577) (lf 119859653066816))) (node (node (node (lf 4630618117) (lf 860285395295158292) (lf 4630618117) (lf 4630618117)) (node (lf 12953444497) (lf 115458653700116) (lf 12953444497) (lf 12953444497)) (lf 9076798002144061571222) (lf 3227913)) (node (node (lf 11745239183) (lf 972885278027612228) (lf 11745239183) (lf 11745239183)) (node (lf 68723839311901) (lf 120957688315946) (lf 68723839311901) (lf 68723839311901)) (lf 843877) (lf 3391835)) (node (node (lf 14698127515) (lf 1098955282677071880) (lf 14698127515) (lf 14698127515)) (node (lf 4899528713) (lf 9003002007648207601732) (lf 4899528713) (lf 4899528713)) (lf 7718199347) (lf 119857237147676)) (node (node (lf 4362346525) (lf 8117306059743079727116) (lf 4362346525) (lf 4362346525)) (lf 131405532717199) (lf 16846315707) (lf 136353133035596))) (node (node (node (lf 11208351879) (lf 1099000914557960212) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376620322962) (lf 101166076067876) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 16644776136) (lf 3490079)) (node (node (lf 3422724115) (lf 1099000917913403462) (lf 3422724115) (lf 3422724115)) (node (lf 1564859) (lf 882806689014251576) (lf 1564859) (lf 1564859)) (lf 7852564517) (lf 3449251)) (node (node (lf 85837127663780156267462668) (lf 828753594659684360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13490503876) (lf 9003002015344788996178) (lf 13490503876) (lf 13490503876)) (lf 1135043461982863588) (lf 1523770)) (node (node (lf 12282355879) (lf 108861046964236) (lf 12282355879) (lf 12282355879)) (lf 7583899665) (lf 1153060609606975676) (lf 12818645087))) (node (node (node (lf 11476770955) (lf 11140849702) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 120957285662756) (lf 1515577) (lf 1515577)) (lf 9224371956933029675210) (lf 3326259)) (node (node (lf 85771907383428) (lf 14093639762) (lf 85771907383428) (lf 85771907383428)) (node (lf 11953940561512800755716) (lf 8117450201319434911804) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1108016365720617126) (lf 85771570872336)) (node (node (lf 121508719730837) (lf 103361072824328) (lf 121508719730837) (lf 121508719730837)) (lf 120410416439435) (lf 16577781943) (lf 2064508)) (node (node (lf 129204361715851) (lf 6936723450620822208532) (lf 129204361715851) (lf 129204361715851)) (lf 5973368853) (lf 2056439) (lf 6980100104)))) (node (node (node (node (lf 1204357) (lf 972882532268441612) (lf 1204357) (lf 1204357)) (node (lf 11745452175) (lf 7748515297854340235284) (lf 11745452175) (lf 11745452175)) (lf 103366625961301253300994070) (lf 17249018097)) (node (node (lf 702640716170477700) (lf 1004423675531460664) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9224227824150620029082) (lf 118758396592166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 138553297944780) (lf 3244363)) (node (node (lf 10330573028833030750228) (lf 134153237332072) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 118211393151111) (lf 111063828348996) (lf 118211393151111) (lf 118211393151111)) (lf 16040943823) (lf 131951059927056)) (node (node (lf 1269911) (lf 1098999263142838280) (lf 1269911) (lf 1269911)) (lf 121509793849485) (lf 1153058410315284664) (lf 112163608428616))) (node (node (node (lf 10000375941) (lf 1004413777510744084) (lf 10000375941) (lf 10000375941)) (node (lf 131954281660560) (lf 990873288862040084) (lf 131954281660560) (lf 131954281660560)) (lf 8120901719) (lf 3244301)) (node (node (lf 11745222791) (lf 107759119622212) (lf 11745222791) (lf 11745222791)) (node (lf 139101174472861) (lf 11946229810) (lf 139101174472861) (lf 139101174472861)) (lf 1892581) (lf 3539291)) (node (node (lf 14698111115) (lf 882786895388639240) (lf 14698111115) (lf 14698111115)) (node (lf 5973286981) (lf 111063962566726) (lf 5973286981) (lf 5973286981)) (lf 16443662515) (lf 1425454)) (node (node (lf 10805813393) (lf 91268860657676) (lf 10805813393) (lf 10805813393)) (lf 1071978770998050958) (lf 2072701) (lf 131955220676686))) (node (node (node (lf 13356032135) (lf 1004418176631062564) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 103365099356196) (lf 101717107957927) (lf 101717107957927)) (lf 50033349713947) (lf 3309861)) (node (node (lf 10403094675) (lf 1004423676739420234) (lf 10403094675) (lf 10403094675)) (node (lf 11806208975238779568160) (lf 108863999754296) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15369543845) (lf 3219847)) (node (node (lf 121506572230805) (lf 11408850952) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 120960775323736) (lf 1663051) (lf 1663051)) (lf 138555110105316) (lf 136352327729216)) (node (node (lf 15503646887) (lf 118756651761676) (lf 15503646887) (lf 15503646887)) (lf 12470512453668972421138) (lf 1153060609204125884) (lf 105014366601224))) (node (node (node (lf 11476885643) (lf 909832139498405930) (lf 11476885643) (lf 11476885643)) (node (lf 12953526455) (lf 134151425392676) (lf 12953526455) (lf 12953526455)) (lf 9224371956382669815962) (lf 3408193)) (node (node (lf 85771907383428) (lf 990910678095855704) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840311429) (lf 891816087292264508) (lf 125907840311429) (lf 125907840311429)) (lf 13282196226605860028488) (lf 109960827043856)) (node (node (lf 8117414157133615939732) (lf 972885277557686280) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1053955576194228362) (lf 66528306077785) (lf 9298276005921082507318)) (node (node (lf 128654538793098) (lf 9002758786880050085908) (lf 128654538793098) (lf 128654538793098)) (lf 7852417093) (lf 2023663) (lf 134153237331976)))) (node (node (node (node (lf 80273610948740) (lf 1004423672578670604) (lf 80273610948740) (lf 80273610948740)) (node (lf 16040452239) (lf 107762072190996) (lf 16040452239) (lf 16040452239)) (lf 135804250415315) (lf 3162371)) (node (node (lf 918820095354028164) (lf 1098983324787834936) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362575931) (lf 101166478721066) (lf 4362575931) (lf 4362575931)) (lf 138553297830044) (lf 3342673)) (node (node (lf 3959660571) (lf 666609712007053320) (lf 3959660571) (lf 3959660571)) (node (lf 1035945575462789254) (lf 115461874925636) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16040714415) (lf 112160655638556)) (node (node (lf 1237135) (lf 6051198665889813790732) (lf 1237135) (lf 1237135)) (lf 120960038027404) (lf 8389615707) (lf 131954818023496))) (node (node (node (lf 13221666949) (lf 1004421474092253204) (lf 13221666949) (lf 13221666949)) (node (lf 102816619585683) (lf 134150351650836) (lf 102816619585683) (lf 102816619585683)) (lf 729161) (lf 3490073)) (node (node (lf 1187857) (lf 1099000917779185732) (lf 1187857) (lf 1187857)) (node (lf 1135012671898730652) (lf 7969840217733447778360) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1990887) (lf 3178857)) (node (node (lf 33537050976269) (lf 1098959680723648520) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166948361) (lf 118760812511306) (lf 48933166948361) (lf 48933166948361)) (lf 16846315699) (lf 136351119769646)) (node (node (lf 1351717) (lf 8117396131735627300876) (lf 1351717) (lf 1351717)) (lf 7583948877) (lf 14020102025499227422780) (lf 131955757547606))) (node (node (node (lf 4899086345) (lf 11006631972) (lf 4899086345) (lf 4899086345)) (node (lf 135802102669463) (lf 9002893903664964468772) (lf 135802102669463) (lf 135802102669463)) (lf 104576584825608357357895706) (lf 3375405)) (node (node (lf 14161207443) (lf 1098989372571549770) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705568800) (lf 9002956965054864048184) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7047274567) (lf 3506557)) (node (node (lf 88521223348365) (lf 891813885987192840) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328513094859710474) (lf 14764802140) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 7986667575) (lf 117661435084876)) (node (node (lf 12416508069) (lf 134149814779916) (lf 12416508069) (lf 12416508069)) (lf 133055538446547) (lf 974959) (lf 122608700391432))) (node (node (node (lf 1155085) (lf 11409285162) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 101166210285606) (lf 136352328261814) (lf 136352328261814)) (lf 6241869853) (lf 3522881)) (node (node (lf 712727) (lf 14496292952) (lf 712727) (lf 712727)) (node (lf 125357748953220) (lf 8117540273311982485564) (lf 125357748953220) (lf 125357748953220)) (lf 16040943787) (lf 105562780467216)) (node (node (lf 270363) (lf 972886377069330440) (lf 270363) (lf 270363)) (lf 5167996997) (lf 113643749955258445950943320) (lf 9298077849736501100602)) (node (node (lf 2885984269) (lf 7748461254658811691028) (lf 2885984269) (lf 2885984269)) (lf 7852499033) (lf 1958079) (lf 860277698176778252))))) (node (node (node (node (node (lf 90117) (lf 1004400582834143244) (lf 90117) (lf 90117)) (node (lf 164930770993164) (lf 7231970434992514236436) (lf 164930770993164) (lf 164930770993164)) (lf 7852499013) (lf 8658067521)) (node (node (lf 86321394720907) (lf 1004423675128807474) (lf 86321394720907) (lf 86321394720907)) (node (lf 103916399583387) (lf 9002857875967457067046) (lf 103916399583387) (lf 103916399583387)) (lf 6241755165) (lf 3162439)) (node (node (lf 14429642887) (lf 14764728412) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504451858438) (lf 9003002003250161090620) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1957999) (lf 8043699229632225706000)) (node (node (lf 188431) (lf 990907372917112840) (lf 188431) (lf 188431)) (lf 51132458688525) (lf 136905775554745) (lf 9298077853035035983936))) (node (node (node (lf 4630585349) (lf 1098983321835044876) (lf 4630585349) (lf 4630585349)) (node (lf 1581231) (lf 7969939277134040809492) (lf 1581231) (lf 1581231)) (lf 118211661586583) (lf 3326211)) (node (node (lf 5301985295) (lf 891820484734795844) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860061) (lf 108863060230186) (lf 68723570860061) (lf 68723570860061)) (lf 1827035) (lf 3473751)) (node (node (lf 10537361555) (lf 882782497342062600) (lf 10537361555) (lf 10537361555)) (node (lf 40136939708425) (lf 9002983993249698086980) (lf 40136939708425) (lf 40136939708425)) (lf 1990771) (lf 112160655638556)) (node (node (lf 8191210140627507527822) (lf 9002677717688710758412) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 7449731147) (lf 16980599003) (lf 117661435084876))) (node (node (node (lf 2617319431) (lf 9932890132) (lf 2617319431) (lf 2617319431)) (node (lf 133053390700723) (lf 6789167521225479897124) (lf 133053390700723) (lf 133053390700723)) (lf 14564376776) (lf 3522845)) (node (node (lf 10805715085) (lf 13289119814) (lf 10805715085) (lf 10805715085)) (node (lf 516151) (lf 7748515317645549535288) (lf 516151) (lf 516151)) (lf 7047258181) (lf 3252619)) (node (node (lf 85837127537679366701088780) (lf 90166933094408) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57730333745161) (lf 9002984000946279481426) (lf 57730333745161) (lf 57730333745161)) (lf 139104933028083) (lf 1490998)) (node (node (lf 56628540137479) (lf 103363488743436) (lf 56628540137479) (lf 56628540137479)) (lf 7583932489) (lf 141304224522429) (lf 136355548954736))) (node (node (node (lf 5033517067) (lf 1004418176765280294) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651925142) (lf 115459727441956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 138003407855819) (lf 3457327)) (node (node (lf 1220629) (lf 990907373118521426) (lf 1220629) (lf 1220629)) (node (lf 9445602264933595545760) (lf 134152767569976) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16577781959) (lf 3506559)) (node (node (lf 121508719763613) (lf 891816085010481160) (lf 121508719763613) (lf 121508719763613)) (lf 129207314784459) (lf 16577880279) (lf 1785946)) (node (node (lf 3959808043) (lf 8117306064141126238228) (lf 3959808043) (lf 3959808043)) (lf 6241853523) (lf 2105583) (lf 120959097602056)))) (node (node (node (node (lf 1161938600137375748) (lf 909832137485139980) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11142328850567594852366) (lf 103364025614356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1761367) (lf 17249050873)) (node (node (lf 112709673787525) (lf 945860937456959544) (lf 112709673787525) (lf 112709673787525)) (node (lf 138001260044443) (lf 108862791794726) (lf 138001260044443) (lf 138001260044443)) (lf 121510733389981) (lf 3342663)) (node (node (lf 5972860937) (lf 1564776) (lf 5972860937) (lf 5972860937)) (node (lf 127008023060679) (lf 7969885260326791331908) (lf 127008023060679) (lf 127008023060679)) (lf 16175194343) (lf 113259361976336)) (node (node (lf 1319055) (lf 118754235842568) (lf 1319055) (lf 1319055)) (lf 51132458639373) (lf 136905641107641) (lf 131954281152576))) (node (node (node (lf 2483200005) (lf 1004410478975811604) (lf 2483200005) (lf 2483200005)) (node (lf 1581201) (lf 9002956945263654748180) (lf 1581201) (lf 1581201)) (lf 9076798002144061472918) (lf 3293449)) (node (node (lf 13892722831) (lf 1004421477313478724) (lf 13892722831) (lf 13892722831)) (node (lf 8389107741) (lf 11409358890) (lf 8389107741) (lf 8389107741)) (lf 876647) (lf 3440987)) (node (node (lf 12550627475) (lf 738671705165299720) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745223) (lf 13154189380) (lf 57730333745223) (lf 57730333745223)) (lf 16577896691) (lf 131951865233436)) (node (node (lf 270353) (lf 90169349013516) (lf 270353) (lf 270353)) (lf 131405532684431) (lf 16846250203) (lf 138552156323916))) (node (node (node (lf 13355835527) (lf 882810541331480612) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 7231970443788607258660) (lf 1499191) (lf 1499191)) (lf 1794139) (lf 3522847)) (node (node (lf 5570207763) (lf 1004418179181199434) (lf 5570207763) (lf 5570207763)) (node (lf 1564855) (lf 107764488110136) (lf 1564855) (lf 1564855)) (lf 6778560549) (lf 3506553)) (node (node (lf 85837127663781805736230924) (lf 11140382728) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118760746303684) (lf 14093713490) (lf 118760746303684) (lf 118760746303684)) (lf 138555110105330) (lf 109964048269376)) (node (node (lf 11745419399) (lf 111060070252556) (lf 11745419399) (lf 11745419399)) (lf 1513252360850833424) (lf 9445872513900345000124) (lf 1564767))) (node (node (node (lf 13624254603) (lf 14966636582) (lf 13624254603) (lf 13624254603)) (node (lf 4362543159) (lf 9003001990056021557284) (lf 4362543159) (lf 4362543159)) (lf 8191345281055680184474) (lf 3424567)) (node (node (lf 85771907383428) (lf 14966997074) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840344261) (lf 882808888037507132) (lf 125907840344261) (lf 125907840344261)) (lf 13282160193960349040712) (lf 8043564121643404345360)) (node (node (lf 121508719730829) (lf 12616957960) (lf 121508719730829) (lf 121508719730829)) (lf 129206509461643) (lf 16577650871) (lf 109963377180726)) (node (node (lf 129205167022219) (lf 7231871355800711905300) (lf 129205167022219) (lf 129205167022219)) (lf 6241804357) (lf 2056431) (lf 1564680)))) (node (node (node (node (lf 1138823) (lf 972854491702034444) (lf 1138823) (lf 1138823)) (node (lf 16040452267) (lf 7969876226739257507860) (lf 16040452267) (lf 16040452267)) (lf 103367511432038939215151126) (lf 17249018049)) (node (node (lf 7526974222789667537028) (lf 105015709335608) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9224227824150619963546) (lf 120957419880486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 121510666272924) (lf 3178833)) (node (node (lf 1269787) (lf 16376127604) (lf 1269787) (lf 1269787)) (node (lf 1035945575865450695) (lf 7969939303522319876164) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16040943791) (lf 136349106503696)) (node (node (lf 1269903) (lf 851976) (lf 1269903) (lf 1269903)) (lf 121509793800333) (lf 1121531563521802424) (lf 113263120072776))) (node (node (node (lf 11074117765) (lf 945860935041040404) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 120956211920916) (lf 1466419) (lf 1466419)) (lf 729175) (lf 3326221)) (node (node (lf 13892706439) (lf 13154902084) (lf 13892706439) (lf 13892706439)) (node (lf 105565801365660) (lf 134152364916786) (lf 105565801365660) (lf 105565801365660)) (lf 1925349) (lf 3318163)) (node (node (lf 14698373275) (lf 945837291111350280) (lf 14698373275) (lf 14698373275)) (node (lf 7047028805) (lf 972886378143219782) (lf 7047028805) (lf 7047028805)) (lf 16577880275) (lf 109962840309806)) (node (node (lf 12953329821) (lf 8117333081340843999244) (lf 12953329821) (lf 12953329821)) (lf 1071978770998018190) (lf 68727329235005) (lf 136353267253326))) (node (node (node (lf 891803995751956615) (lf 1004423674189283364) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 101717107957911) (lf 7748515306650433257508) (lf 101717107957911) (lf 101717107957911)) (lf 104576584825608357357961290) (lf 3326245)) (node (node (lf 12013707411) (lf 13557555274) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705601592) (lf 111063023042616) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 134155788124324) (lf 3391869)) (node (node (lf 103914386186381) (lf 11945787400) (lf 103914386186381) (lf 103914386186381)) (node (lf 58829174300683) (lf 9003002018643323879512) (lf 58829174300683) (lf 58829174300683)) (lf 8121147479) (lf 112163608428616)) (node (node (lf 15503515783) (lf 120955675049996) (lf 15503515783) (lf 15503515783)) (lf 133605361377491) (lf 1056887) (lf 122606686879752))) (node (node (node (lf 13624369291) (lf 972870984376451114) (lf 13624369291) (lf 13624369291)) (node (lf 136902151184567) (lf 93469628776486) (lf 136902151184567) (lf 136902151184567)) (lf 1810525) (lf 3440961)) (node (node (lf 10470203524) (lf 990910671653404760) (lf 10470203524) (lf 10470203524)) (node (lf 125358017413317) (lf 108864268189756) (lf 125358017413317) (lf 125358017413317)) (lf 1925227) (lf 112159850332176)) (node (node (lf 8117414157133615939724) (lf 107759119400968) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1053962173263995018) (lf 66528306077753) (lf 7527136375461634375738)) (node (node (lf 128655344099466) (lf 93468420816916) (lf 128655344099466) (lf 128655344099466)) (lf 5570600981) (lf 2023647) (lf 134155384815624)))) (node (node (node (node (lf 1089541) (lf 105012756545548) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 9002893894868871446548) (lf 96218744414351) (lf 96218744414351)) (lf 119311441748119) (lf 3187075)) (node (node (lf 918820095555379332) (lf 945860937725395004) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 35738222026781) (lf 8117414162626811232298) (lf 35738222026781) (lf 35738222026781)) (lf 1826911) (lf 3162451)) (node (node (lf 6107144219) (lf 738667307118723080) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575865442438) (lf 9002956971651933814852) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8855513644349823500462) (lf 1277980)) (node (node (lf 1564823) (lf 7231790286609372577804) (lf 1564823) (lf 1564823)) (lf 990904631520952460) (lf 8389615675) (lf 136352864600136))) (node (node (node (lf 13221798021) (lf 990896931314827284) (lf 13221798021) (lf 13221798021)) (node (lf 133603213631667) (lf 6936723459416915230756) (lf 133603213631667) (lf 133603213631667)) (lf 991321) (lf 3391773)) (node (node (lf 1140973577) (lf 945864786217418822) (lf 1140973577) (lf 1140973577)) (node (lf 138551150198940) (lf 8117414170323392626744) (lf 138551150198940) (lf 138551150198940)) (lf 1990891) (lf 3211625)) (node (node (lf 51129237020685) (lf 747687700647411720) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259970569) (lf 120959835799626) (lf 57729259970569) (lf 57729259970569)) (lf 16309182643) (lf 102266795671606)) (node (node (lf 160535408844804) (lf 828739304229896204) (lf 160535408844804) (lf 160535408844804)) (lf 5302231057) (lf 139105067245789) (lf 136353804124246))) (node (node (node (lf 9740205138888510980100) (lf 14966620196) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617327796375) (lf 108862657576996) (lf 100617327796375) (lf 100617327796375)) (lf 121510733439179) (lf 3391789)) (node (node (lf 12013756563) (lf 1099000918181838922) (lf 12013756563) (lf 12013756563)) (node (lf 12953559225) (lf 118759604551736) (lf 12953559225) (lf 12953559225)) (lf 7047274535) (lf 3539325)) (node (node (lf 103914654638229) (lf 990893079265738760) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175328519692063694858) (lf 1098999263142936668) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 16712130803) (lf 1671244)) (node (node (lf 1515687) (lf 6272631656766815633428) (lf 1515687) (lf 1515687)) (lf 119861130453138) (lf 974943) (lf 108864469516296))) (node (node (node (lf 1946296333) (lf 14966669354) (lf 1946296333) (lf 1946296333)) (node (lf 1531963) (lf 7231970444888118886438) (lf 1531963) (lf 1531963)) (lf 68725718605901) (lf 3547567)) (node (node (lf 5838921751) (lf 14967046232) (lf 5838921751) (lf 5838921751)) (node (lf 125358017388676) (lf 972880880585080892) (lf 125358017388676) (lf 125358017388676)) (lf 16846250187) (lf 8043681215233716191248)) (node (node (lf 270351) (lf 108858631045128) (lf 270351) (lf 270351)) (lf 6241755211) (lf 113643749955258445950812216) (lf 117660227125306)) (node (node (lf 4093992973) (lf 7969822183543728963604) (lf 4093992973) (lf 4093992973)) (lf 6241853461) (lf 9445859000902036996286) (lf 1004392886252634124))))) (node (node (node (node (node (lf 155653) (lf 860288693293219852) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 7969840197942238478356) (lf 1433647) (lf 1433647)) (lf 6241689621) (lf 8658034801)) (node (node (lf 112709673787531) (lf 12819251250) (lf 112709673787531) (lf 112709673787531)) (node (lf 138001394393259) (lf 7748515307749944885286) (lf 138001394393259) (lf 138001394393259)) (lf 8389369885) (lf 3211591)) (node (node (lf 14429905047) (lf 14967079004) (lf 14429905047) (lf 14429905047)) (node (lf 118211393167559) (lf 12617318460) (lf 118211393167559) (lf 118211393167559)) (lf 7584210991) (lf 112159850332176)) (node (node (lf 86441664369572614215221262) (lf 14093533192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 6241755205) (lf 136905775325369) (lf 113262583201856))) (node (node (node (lf 1409392645) (lf 1099000914021089292) (lf 1409392645) (lf 1409392645)) (node (lf 1433745) (lf 8117513229723985657876) (lf 1433745) (lf 1433745)) (lf 9076798002144061571270) (lf 3178761)) (node (node (lf 9731956875) (lf 1004413780731969604) (lf 9731956875) (lf 9731956875)) (node (lf 4362575901) (lf 115460130095146) (lf 4362575901) (lf 4362575901)) (lf 1827031) (lf 3490135)) (node (node (lf 10537361547) (lf 990868890009567240) (lf 10537361547) (lf 10537361547)) (node (lf 5973286983) (lf 990899677141106756) (lf 5973286983) (lf 5973286983)) (lf 7852679251) (lf 113260167282716)) (node (node (lf 270365) (lf 7231862344203410636812) (lf 270365) (lf 270365)) (lf 131405532717255) (lf 16980598971) (lf 119860458373196))) (node (node (node (lf 4764803079) (lf 14966489108) (lf 4764803079) (lf 4764803079)) (node (lf 133053122240658) (lf 8117333094534983532580) (lf 133053122240658) (lf 133053122240658)) (lf 16644776150) (lf 3408159)) (node (node (lf 87970662170764) (lf 13288333382) (lf 87970662170764) (lf 87970662170764)) (node (lf 516143) (lf 7969876246530466807864) (lf 516143) (lf 516143)) (lf 7047258149) (lf 3408249)) (node (node (lf 85837127663781805736280084) (lf 11006148616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 119310502125765) (lf 990907373722501202) (lf 119310502125765) (lf 119310502125765)) (lf 139104933028069) (lf 136351656640566)) (node (node (lf 1324114368627269638) (lf 8117450174931155845132) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 5167980561) (lf 139104664395965) (lf 138554572243056))) (node (node (node (lf 9597722763) (lf 1004423674323501094) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651826838) (lf 9002956954059747770404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 138003407855771) (lf 3506479)) (node (node (lf 172051) (lf 115455701016658) (lf 172051) (lf 172051)) (node (lf 1613893) (lf 7748515319844572790844) (lf 1613893) (lf 1613893)) (lf 16577781927) (lf 85771570872336)) (node (node (lf 103914386137229) (lf 972880879511109640) (lf 103914386137229) (lf 103914386137229)) (lf 120410282221707) (lf 16577880247) (lf 1966192)) (node (node (lf 102816082649227) (lf 90169885884436) (lf 102816082649227) (lf 102816082649227)) (lf 5973368901) (lf 2105567) (lf 122610311200776)))) (node (node (node (node (lf 1106053) (lf 1004413776973873164) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594819598) (lf 9002857866071852417044) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 48934106587207) (lf 17249050865)) (node (node (lf 112710479126669) (lf 1004418177973239864) (lf 112710479126669) (lf 112710479126669)) (node (lf 7010609527555859234970) (lf 115459861659686) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 139103053766813) (lf 3162443)) (node (node (lf 5973155849) (lf 852063) (lf 5973155849) (lf 5973155849)) (node (lf 118210990497927) (lf 891820485338775620) (lf 118210990497927) (lf 118210990497927)) (lf 16175194319) (lf 117657408552976)) (node (node (lf 1564833) (lf 14496235528) (lf 1564833) (lf 1564833)) (lf 121509793849541) (lf 141303956054201) (lf 136352327729216))) (node (node (node (lf 4630683653) (lf 1004411578487455764) (lf 4630683653) (lf 4630683653)) (node (lf 1974465) (lf 8117540251321749930004) (lf 1974465) (lf 1974465)) (lf 9076798001593970114710) (lf 3326217)) (node (node (lf 11745222795) (lf 990899676537126980) (lf 11745222795) (lf 11745222795)) (node (lf 139101174472891) (lf 134151828045866) (lf 139101174472891) (lf 139101174472891)) (lf 942183) (lf 3473755)) (node (node (lf 14698111123) (lf 828743699054886920) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964745) (lf 1098986069003403332) (lf 48933166964745) (lf 48933166964745)) (lf 16846332147) (lf 138548935098396)) (node (node (lf 532513) (lf 6789149493632830849036) (lf 532513) (lf 532513)) (lf 1071978770998051014) (lf 16846250171) (lf 117661569302606))) (node (node (node (lf 11208417415) (lf 1004410480049553444) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 7969840206738331500580) (lf 31339772796967) (lf 31339772796967)) (lf 51133398278219) (lf 3178789)) (node (node (lf 5570453523) (lf 972888576562495562) (lf 5570453523) (lf 5570453523)) (node (lf 1564847) (lf 9002893914660080746552) (lf 1564847) (lf 1564847)) (lf 16443547845) (lf 3539321)) (node (node (lf 86322065875085) (lf 882798990016725000) (lf 86322065875085) (lf 86322065875085)) (node (lf 14497161414) (lf 1098993765584797778) (lf 14497161414) (lf 14497161414)) (lf 136355885498596) (lf 112163071557696)) (node (node (lf 15503581351) (lf 115458116829196) (lf 15503581351) (lf 15503581351)) (lf 1728595) (lf 1153060609606779068) (lf 105012755791880))) (node (node (node (lf 11476787339) (lf 1099000915765919782) (lf 11476787339) (lf 11476787339)) (node (lf 8120639543) (lf 11006705700) (lf 8120639543) (lf 8120639543)) (lf 9224371956933029675162) (lf 3350935)) (node (node (lf 10470203538) (lf 1098993770618060882) (lf 10470203538) (lf 10470203538)) (node (lf 112713432342661) (lf 107764756545596) (lf 112713432342661) (lf 112713432342661)) (lf 13282196222757368004680) (lf 95667175669776)) (node (node (lf 6936696433977169445004) (lf 891820483057057800) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1053962173398221003) (lf 9150697582724241866934) (lf 112162400469046)) (node (node (lf 102266259726474) (lf 7748380189865518874644) (lf 102266259726474) (lf 102266259726474)) (lf 7852499027) (lf 2056415) (lf 778248)))) (node (node (node (node (lf 1204359) (lf 1004421473555382284) (lf 1204359) (lf 1204359)) (node (lf 11745419407) (lf 8117450179329202356244) (lf 11745419407) (lf 11745419407)) (lf 103367511432038939215052822) (lf 17248952513)) (node (node (lf 918813498284261508) (lf 12819300408) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9224227823600260169882) (lf 11140923430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 138553297944732) (lf 3211601)) (node (node (lf 1946378259) (lf 16375513183) (lf 1946378259) (lf 1946378259)) (node (lf 963883583378350214) (lf 8117513256112264724548) (lf 963883583378350214) (lf 963883583378350214)) (lf 16040911055) (lf 138548129792016)) (node (node (lf 1564827) (lf 134148204068872) (lf 1564827) (lf 1564827)) (lf 120960038027460) (lf 1153058410315055288) (lf 117661166649416))) (node (node (node (lf 13221601413) (lf 1004418175557320724) (lf 13221601413) (lf 13221601413)) (node (lf 1378164161762451474) (lf 9003001981259928535060) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 5973401673) (lf 3457297)) (node (node (lf 13892968591) (lf 13154115652) (lf 13892968591) (lf 13892968591)) (node (lf 138551351550138) (lf 7231970454783723536440) (lf 138551351550138) (lf 138551351550138)) (lf 1990885) (lf 3514795)) (node (node (lf 8043618171440365453450) (lf 990873288056143880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4899512329) (lf 120959567364166) (lf 4899512329) (lf 4899512329)) (lf 16577880243) (lf 112161863598126)) (node (node (lf 12953329809) (lf 93467883945996) (lf 12953329809) (lf 12953329809)) (lf 8781650092016033906830) (lf 14020102025499227619420) (lf 138552290541646))) (node (node (node (lf 1140924423) (lf 105014367158308) (lf 1140924423) (lf 1140924423)) (node (lf 135802102669491) (lf 882795693897973796) (lf 135802102669491) (lf 135802102669491)) (lf 104575551798932480008470554) (lf 3162407)) (node (node (lf 14161191059) (lf 13556768842) (lf 14161191059) (lf 14161191059)) (node (lf 96718788228421268288241696) (lf 7969939296925250109496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1892455) (lf 3416479)) (node (node (lf 121506572230797) (lf 846777889042399240) (lf 121506572230797) (lf 121506572230797)) (node (lf 12175328519692063703115) (lf 14496366680) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 8121147447) (lf 1638472)) (node (node (lf 1035927981531652230) (lf 9396092940) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 133605092909203) (lf 1056863) (lf 105014769303560))) (node (node (node (lf 13624500363) (lf 990896932791222314) (lf 13624500363) (lf 13624500363)) (node (lf 16711622839) (lf 97867675353126) (lf 16711622839) (lf 16711622839)) (lf 6241869901) (lf 3473729)) (node (node (lf 1237015) (lf 1004423677678944344) (lf 1237015) (lf 1237015)) (node (lf 112163609419908) (lf 111063291478076) (lf 112163609419908) (lf 112163609419908)) (lf 7181262891) (lf 1179664)) (node (node (lf 8117414155484147122316) (lf 13153894408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1053962173398212746) (lf 66528305946681) (lf 105565599039546)) (node (node (lf 1053944579064422538) (lf 97866467393556) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 7852417045) (lf 2023615) (lf 860268902083624972)))) (node (node (node (node (lf 872488965) (lf 12818939916) (lf 872488965) (lf 872488965)) (node (lf 131403384971431) (lf 108861583835156) (lf 131403384971431) (lf 131403384971431)) (lf 135804250415303) (lf 3195139)) (node (node (lf 3154255887) (lf 12819333180) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311931) (lf 103365502009386) (lf 68723839311931) (lf 68723839311931)) (lf 778331) (lf 3227987)) (node (node (lf 6107127827) (lf 747674506507681800) (lf 6107127827) (lf 6107127827)) (node (lf 1646665) (lf 8117540277710028996676) (lf 1646665) (lf 1646665)) (lf 1974385) (lf 102265050841116)) (node (node (lf 1826967) (lf 7969660049559096819724) (lf 1826967) (lf 1826967)) (lf 120960037978252) (lf 8255135803) (lf 138551887888456))) (node (node (node (lf 882795696851353733) (lf 990873288258060308) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 133602945163411) (lf 7453232293481722200100) (lf 133602945163411) (lf 133602945163411)) (lf 8120901705) (lf 3440925)) (node (node (lf 1140957193) (lf 1004418178912763974) (lf 1140957193) (lf 1140957193)) (node (lf 138551351550108) (lf 846777891995222072) (lf 138551351550108) (lf 138551351550108)) (lf 133056612319460) (lf 3309929)) (node (node (lf 51131384569877) (lf 846766893925957640) (lf 51131384569877) (lf 51131384569877)) (node (lf 7047159881) (lf 13556842570) (lf 7047159881) (lf 7047159881)) (lf 9224480056519836713138) (lf 105565330604086)) (node (node (lf 15369281669) (lf 101164465455116) (lf 15369281669) (lf 15369281669)) (lf 7583948873) (lf 139105067245757) (lf 138552827412566))) (node (node (node (lf 1138699) (lf 1099000915631702052) (lf 1138699) (lf 1138699)) (node (lf 135801968418983) (lf 9002902910864219226148) (lf 135801968418983) (lf 135801968418983)) (lf 138003542139091) (lf 3457325)) (node (node (lf 14161240211) (lf 972892974609006674) (lf 14161240211) (lf 14161240211)) (node (lf 141300197728441) (lf 120958627840056) (lf 141300197728441) (lf 141300197728441)) (lf 6912794663) (lf 3383707)) (node (node (lf 121506840682645) (lf 101162049536008) (lf 121506840682645) (lf 121506840682645)) (node (lf 120410416455883) (lf 134155183489116) (lf 120410416455883) (lf 120410416455883)) (lf 16712130791) (lf 138552156323916)) (node (node (lf 1515685) (lf 6936714443421567451156) (lf 1515685) (lf 1515685)) (lf 133055269986450) (lf 115457138689183988937637950) (lf 111063492804616))) (node (node (node (lf 5167521805) (lf 1098983323848310826) (lf 5167521805) (lf 5167521805)) (node (lf 103916399648939) (lf 7305757421183091310630) (lf 103916399648939) (lf 103916399648939)) (lf 51133398229021) (lf 3178821)) (node (node (lf 12282159251) (lf 1099000919121363032) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 118759872987196) (lf 1630279) (lf 1630279)) (lf 16846250155) (lf 109960827043856)) (node (node (lf 778273) (lf 13288128520) (lf 778273) (lf 778273)) (lf 5167996941) (lf 113643491687329514818043960) (lf 138550948364346)) (node (node (lf 4093943821) (lf 8117396136133673811988) (lf 4093943821) (lf 4093943821)) (lf 7852466245) (lf 2105473) (lf 1004393985764278284))))) (node (node (node (node (node (lf 90119) (lf 1004403881369075724) (lf 90119) (lf 90119)) (node (lf 11142112669538808283150) (lf 8117414150532183326740) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 7852498965) (lf 8658034753)) (node (node (lf 112710479093899) (lf 1098983324385181746) (lf 112710479093899) (lf 112710479093899)) (node (lf 102816351084699) (lf 107763280150566) (lf 102816351084699) (lf 102816351084699)) (lf 68725718491165) (lf 3227975)) (node (node (lf 963870385950048390) (lf 1098999268176199772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127007486189767) (lf 1098981670956892220) (lf 127007486189767) (lf 127007486189767)) (lf 7449731119) (lf 7896134284241535614992)) (node (node (lf 1319067) (lf 1098993765584617480) (lf 1319067) (lf 1319067)) (lf 5167947789) (lf 141303956283609) (lf 117660629778496))) (node (node (node (lf 2483134469) (lf 860280997248581652) (lf 2483134469) (lf 2483134469)) (node (lf 1974447) (lf 945837292588253204) (lf 1974447) (lf 1974447)) (lf 8191327264458147414166) (lf 3211529)) (node (node (lf 9731956871) (lf 1004418178778546244) (lf 9731956871) (lf 9731956871)) (node (lf 8389140541) (lf 118758665027626) (lf 8389140541) (lf 8389140541)) (lf 1827023) (lf 3539287)) (node (node (lf 12550643867) (lf 9395339272) (lf 12550643867) (lf 12550643867)) (node (lf 7047028807) (lf 120959433146436) (lf 7047028807) (lf 7047028807)) (lf 7852679219) (lf 117658213859356)) (node (node (lf 2214830097) (lf 7305649320498383061004) (lf 2214830097) (lf 2214830097)) (lf 113813078204559) (lf 16846315739) (lf 131955086458956))) (node (node (node (lf 4765048839) (lf 1098983322371915796) (lf 4765048839) (lf 4765048839)) (node (lf 133053390676114) (lf 93469494558756) (lf 133053390676114) (lf 133053390676114)) (lf 136354006221000) (lf 3440927)) (node (node (lf 1204243) (lf 14966898758) (lf 1204243) (lf 1204243)) (node (lf 1581247) (lf 8117450199120411656248) (lf 1581247) (lf 1581247)) (lf 7852564549) (lf 3424633)) (node (node (lf 85837127663781805736280076) (lf 1098968476816801800) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118760746303684) (lf 120960372670546) (lf 118760746303684) (lf 118760746303684)) (lf 1135043461982863588) (lf 109963645616186)) (node (node (lf 1324114369164140550) (lf 107761535320076) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 7583932433) (lf 1153060609606975708) (lf 138555109113976))) (node (node (node (lf 10403029131) (lf 12819152934) (lf 10403029131) (lf 10403029131)) (node (lf 9076653868811560468630) (lf 118758262374436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 138003407790235) (lf 3162419)) (node (node (lf 237589) (lf 14094426194) (lf 237589) (lf 237589)) (node (lf 5167980613) (lf 7969876248729490063420) (lf 5167980613) (lf 5167980613)) (lf 15503777959) (lf 8043483056850111528976)) (node (node (lf 121506572181645) (lf 990895278289027080) (lf 121506572181645) (lf 121506572181645)) (lf 129207314800843) (lf 16577781975) (lf 2031736)) (node (node (lf 129205167055019) (lf 9002749779680795328532) (lf 129205167055019) (lf 129205167055019)) (lf 7852466259) (lf 2105535) (lf 12818645000)))) (node (node (node (node (lf 1138821) (lf 1004418175020449804) (lf 1138821) (lf 1138821)) (node (lf 11745452199) (lf 7305793440084505690132) (lf 11745452199) (lf 11745452199)) (lf 103367511432038939215151174) (lf 17249050817)) (node (node (lf 112710479093893) (lf 990896933730746424) (lf 112710479093893) (lf 112710479093893)) (node (lf 9224227824150620029098) (lf 9002956955159259398182) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 139103053652125) (lf 3195211)) (node (node (lf 10330573015638220111880) (lf 1826920) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 127008023109831) (lf 8117477227315245695044) (lf 127008023109831) (lf 127008023109831)) (lf 16175194287) (lf 119856431841296)) (node (node (lf 1826977) (lf 14764703752) (lf 1826977) (lf 1826977)) (lf 112713566560397) (lf 1153058410315284696) (lf 138551351017536))) (node (node (node (lf 4630814725) (lf 909832138022010900) (lf 4630814725) (lf 4630814725)) (node (lf 1974417) (lf 118757188632596) (lf 1974417) (lf 1974417)) (lf 1777753) (lf 3178765)) (node (node (lf 13892706443) (lf 107764958167108) (lf 13892706443) (lf 13892706443)) (node (lf 139100906021021) (lf 107764085456946) (lf 139100906021021) (lf 139100906021021)) (lf 1594336947366314084) (lf 3490139)) (node (node (lf 12550627467) (lf 846758097832804360) (lf 12550627467) (lf 12550627467)) (node (lf 57729259986953) (lf 134153572876356) (lf 57729259986953) (lf 57729259986953)) (lf 16443662547) (lf 109962840309806)) (node (node (lf 4362346513) (lf 6936723446222775697420) (lf 4362346513) (lf 4362346513)) (lf 999912930287337614) (lf 16846119099) (lf 119860592590926))) (node (node (node (lf 13355901063) (lf 909832139095752740) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855638) (lf 8117414159328276348964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 67626206978123) (lf 3195173)) (node (node (lf 10134659219) (lf 1004421477716131914) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 891813888269008952) (lf 1581121) (lf 1581121)) (lf 16443547813) (lf 3187075)) (node (node (lf 103914386186389) (lf 93465468026888) (lf 103914386186389) (lf 103914386186389)) (node (lf 14497161412) (lf 134154512400466) (lf 14497161412) (lf 14497161412)) (lf 138554908754148) (lf 1572928)) (node (node (lf 12282290311) (lf 8117540246923703418892) (lf 12282290311) (lf 12282290311)) (lf 6107619411) (lf 1139548161054572732) (lf 122605478772744))) (node (node (node (lf 13624270987) (lf 882810541734133802) (lf 13624270987) (lf 13624270987)) (node (lf 8120705081) (lf 1098968476817358884) (lf 8120705081) (lf 8120705081)) (lf 9224371956933029609626) (lf 3375425)) (node (node (lf 10000416900) (lf 1099000918718709842) (lf 10000416900) (lf 10000416900)) (node (lf 125907571875973) (lf 9002893916859104002108) (lf 125907571875973) (lf 125907571875973)) (lf 13282196226605860044872) (lf 105562780467216)) (node (node (lf 8117288054694580748428) (lf 945863679390810120) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 981897982156300426) (lf 2039929) (lf 113261912113206)) (node (node (lf 128655344124075) (lf 91269397528596) (lf 128655344124075) (lf 128655344124075)) (lf 6241804309) (lf 2056383) (lf 1826824)))) (node (node (node (node (lf 1204363) (lf 990896930777956364) (lf 1204363) (lf 1204363)) (node (lf 16040452263) (lf 882786897804951572) (lf 16040452263) (lf 16040452263)) (lf 119311441748167) (lf 1157563659344281792)) (node (node (lf 918820095555379338) (lf 14966784056) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1548349) (lf 134151559610406) (lf 1548349) (lf 1548349)) (lf 1135028616763637916) (lf 3293521)) (node (node (lf 1946378251) (lf 16376389748) (lf 1946378251) (lf 1946378251)) (node (lf 1035941177416278150) (lf 945863680867319876) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16040911023) (lf 109961632350236)) (node (node (lf 1826971) (lf 16375513096) (lf 1826971) (lf 1826971)) (lf 112713499443340) (lf 1153058410180837560) (lf 119860189937736))) (node (node (node (lf 11074183301) (lf 972882532805312532) (lf 11074183301) (lf 11074183301)) (node (lf 1378164162030886930) (lf 9932963860) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 8120901719) (lf 3424537)) (node (node (lf 7600842263877932630150) (lf 14966882372) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1135012671898730652) (lf 7748479288848530505784) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1925351) (lf 3162467)) (node (node (lf 1286173) (lf 9932275720) (lf 1286173) (lf 1286173)) (node (lf 57730333745221) (lf 13288407110) (lf 57730333745221) (lf 57730333745221)) (lf 16846315731) (lf 113261375242286)) (node (node (lf 105563922071696) (lf 7231952416195958210572) (lf 105563922071696) (lf 105563922071696)) (lf 5302231113) (lf 114852675792889672658288700) (lf 119861129461846))) (node (node (node (lf 1140924421) (lf 12819136548) (lf 1140924421) (lf 1140924421)) (node (lf 101717107859607) (lf 107763145932836) (lf 101717107859607) (lf 101717107859607)) (lf 104576584825608357357961242) (lf 3309863)) (node (node (lf 12013723795) (lf 14966931530) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705601568) (lf 8117513249515194957880) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7449944167) (lf 3441021)) (node (node (lf 121508719730843) (lf 882806686598234120) (lf 121508719730843) (lf 121508719730843)) (node (lf 12175256455500821782538) (lf 134154915053656) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 7986798679) (lf 131954818023496)) (node (node (lf 1368229) (lf 1098955282677825548) (lf 1368229) (lf 1368229)) (lf 133605361344659) (lf 1007711) (lf 107758515421192))) (node (node (node (lf 7453250302387237781643) (lf 12819185706) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711688377) (lf 6936804525309719674918) (lf 16711688377) (lf 16711688377)) (lf 8389369947) (lf 3506497)) (node (node (lf 450583) (lf 14497079384) (lf 450583) (lf 450583)) (node (lf 1026932878649892996) (lf 115461338054716) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16040943819) (lf 138548129792016)) (node (node (lf 8117414157133615890572) (lf 1098986069003108360) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1679437) (lf 66527500640313) (lf 109963645616186)) (node (node (lf 4093992997) (lf 7231952420594004721684) (lf 4093992997) (lf 4093992997)) (lf 6241853509) (lf 1958111) (lf 1004384090159480844)))) (node (node (node (node (lf 1409359877) (lf 9396019212) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971407) (lf 111060607123476) (lf 131403384971407) (lf 131403384971407)) (lf 119311441649815) (lf 3219847)) (node (node (lf 5301739535) (lf 14966816828) (lf 5301739535) (lf 5301739535)) (node (lf 4094124061) (lf 882798992432857130) (lf 4094124061) (lf 4094124061)) (lf 778327) (lf 3408215)) (node (node (lf 6107127819) (lf 828739301008310280) (lf 6107127819) (lf 6107127819)) (node (lf 4899528773) (lf 972885278631592004) (lf 4899528773) (lf 4899528773)) (lf 7584211049) (lf 105563585773596)) (node (node (lf 1564815) (lf 666609717644263436) (lf 1564815) (lf 1564815)) (lf 1695823) (lf 16980599027) (lf 113263388508236))) (node (node (node (lf 1105927) (lf 1004423673115541524) (lf 1105927) (lf 1105927)) (node (lf 133603213598867) (lf 7748380198661611896868) (lf 133603213598867) (lf 133603213598867)) (lf 136903762043081) (lf 3473693)) (node (node (lf 10035172900632860393480) (lf 972886377539240006) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 532543) (lf 103366441533496) (lf 532543) (lf 532543)) (lf 1876069) (lf 3342697)) (node (node (lf 51131384569869) (lf 882795691481792520) (lf 51131384569869) (lf 51131384569869)) (node (lf 5973286921) (lf 8117540285406610391122) (lf 5973286921) (lf 5973286921)) (lf 2007157) (lf 117659958689846)) (node (node (lf 15302172804) (lf 7969840193544191967244) (lf 15302172804) (lf 15302172804)) (lf 5302198289) (lf 141304224719069) (lf 131956025983066))) (node (node (node (lf 2885787659) (lf 1004410480183771174) (lf 2885787659) (lf 2885787659)) (node (lf 7010591510958326464662) (lf 111061680865316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 138003542139083) (lf 3359023)) (node (node (lf 14161436819) (lf 1004421478253002834) (lf 14161436819) (lf 14161436819)) (node (lf 12953526433) (lf 9003002001051137835064) (lf 12953526433) (lf 12953526433)) (lf 16040911047) (lf 3408255)) (node (node (lf 103914654638221) (lf 12348489736) (lf 103914654638221) (lf 103914654638221)) (node (lf 129206509478091) (lf 16375513192) (lf 129206509478091) (lf 129206509478091)) (lf 16712130775) (lf 1687630)) (node (node (lf 12349391012) (lf 7231862348601457147924) (lf 12349391012) (lf 12349391012)) (lf 133055538421906) (lf 2105595) (lf 122609640030216))) (node (node (node (lf 5167620109) (lf 972875382422962226) (lf 5167620109) (lf 5167620109)) (node (lf 103916399648923) (lf 7969840207837843128358) (lf 103916399648923) (lf 103916399648923)) (lf 68725718605853) (lf 3195205)) (node (node (lf 14429642899) (lf 120959097700444) (lf 14429642899) (lf 14429642899)) (node (lf 12027736550504854519879) (lf 9002983988851651575868) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 15772246187) (lf 7600977371862391160848)) (node (node (lf 221207) (lf 13556596744) (lf 221207) (lf 221207)) (lf 51132458688581) (lf 113643749955257345633878072) (lf 109964048269376)) (node (node (lf 164930771042340) (lf 101165002326036) (lf 164930771042340) (lf 164930771042340)) (lf 5973254165) (lf 8658067577) (lf 860280996711710732))))))
set_option maxRecDepth 524288 in
private def p23363 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4cc23744598c861b6a090c12108b130d611c825e98670c1c25e4c3186ba11aa617c50f0a4130b630182d6985704a42374c2983260312613c11b08fe166422c4c2586ba11ba611c36100ed302e09985af08dd2fe618283ae9773039c0a24ba78352259e30482d684070b5c101865d0ce91b8e035809888af166422b46e1811a05ba36fc39d072e0d7424a46d581f20442369c50d07651b4628685208d9f0c1421546c981be14ec12346c3801a005407846c180622e9a11ec2cb04791ad624e8c0a8d6712744b346af8b422ee233dc2c517f10b6615f82d884170b14105420d858a0832103c2c5040d0826162820885ab0afc16a42d3857e0b4a168c2bf05a1115624e845488b3127422c4453893a114a323c67b0c8d19e633d8678830b1ad40c246418d6a1902336c6b50d5d002e336800a8ca719b432946338cda18ca316c66d0c5919a633686688c431acc31046978d661a5a331c6c10cc51976360865c8d431b2435046b78daa1b4a354c6d50d51196e36a865a8d231b0c34846318d8618c234ac6d10d2912be36784ae8c331b3c30c469b8d9e1a6a2eec6df0bb9192e37185dc8c931b842ee44af8d6e12ba0c2c6490309191e32581848c47191c0c2400b8c46002a310c6210015187630e800a8c3318640054c21873a0dca60fc03905f5115e24e8456881f127c2074413893e104a208c49f0821105624f841496db0f0c5b6492b87fe24aa492c2c9124903ce25180f297f70b1c5fd49838592260a5cfc035173d2df62468b7c84430b3411043b5894e0ed2234c4a308d10ebe25383ae875b129c1d643b3894e0eca130c2cb04c10996165826484cf0b2c133429585920a52147c2c9051d0a36164828c885b1294216442b894a10aa214c4a50851097e165825e84c70b2c1314425894a1092213c4a5084d0b8e16382e288e3128c238446d894611b2235c4a308d511be251846e8d9712943654ba385962e8a60ec0391715306e0b480ec8c6f1b2431b46458c8a061260cc4b90a911a9635a86a48cd71b2433549f18092068a4f5c9eb13e1305e1088c1580da07c2609c05109ce0c6a542c0b1015a00624f6c9210a41172e2d1848d0b9527ae4f589ed08122a124f5c3f507e227aa608c3f51629190e33d864292cf04842ce83cf08ad24962d2828e9243142c28484bc8d8f1b2436349199242249409e813f1231249649a81391249248649789210276259a607ca3516520fcc5a44c0d8bc217a42e34a8f8a763032544c4a50ace0c2c21549f193e22a3c1f98a88981b037c1ee4c0b82360f3c22a4c0989fe12f2603c03117312e7601a8b9c85230b241484c05871a0bea601c03b05f5300606a83de97ff12942224bfd894612941ec44e589ca13842fd498981aa0f724c1c5a5052126064c0898307d226224c0c3fb07de26025dcc60d17712fee30782e28d7b1af4315c6b30c552fe604e820c85270b241494bf7859216941494bf5824e05ca5f9c4ff00ea07ca58fc4cf037d2c2e26184ec8a27145c28984bc86470c8c58f832f16150c8e19d832316652fc621e879497df10dc21a879a961f274c4e5837f138d1d461c3837d161d1d163a8873d04de1d123a8c26b04da1d425f6c5e90bbe16525f5c6010b6d2fa6164852d0a620a521c1c38307022c9a5f3c4cf0a912f9601981be97c717142a54be18716249a5efcbdf080e0fbc4c34bdf93060fd44c84bdd8c1e17325edc505058a02741054bd9978a182c2fd4bd7894e129418d46678d9e199a5eac0ab01892f4e2648b2e849f0b0c1274bd18c4e19fa5e7c02305d12f3602580b5063508f600c8b7f047a098a5e5c06b06dd2f26094812506dd2f1e2528b810032048c0d146dd8cde197e36e865e831b06340cf80c48c771b5431d4bc58b42167c25e409b89ee146a04bc097001e026a5e1c06b06e12f062d1848d0b990ec625380b507612efe0358372977b00c432a801897770b242d68bb98a1217ea5dbc4a3059216bc2fd4bb58a76037c12241778a5612f42ae854c82eb05d40c38176976713140dd4bb189ba011c1814baf80b6193c313c6d10c4d165e2d285fa8b27165c2f08592975b18342e34bab896a2e825d4c0d300312e9e048814d02b2068a5d2c28303452e8e2b5810504c52e8622d83de8d1b1a34367867c973f12d45cec39305f52e6e29c85af048d1b2e2b58105085118e631c86b50d9503ce2d1846c81db03cc00880ec973301a404840e98caa03a25cbc4ff00ea0dc25c6c069041e07c232ac0d1019e068a000c4db000213b42e8cb8d0ca90ec628c83b08b9f173c2ef85d0972b013c00c4b93894e0ec25c8c6570d131acc34446838d9e1a3230dc61b0d05000600084db03892e3e3418b8d8d9e1ae235dc4d90601187e30f86ba8d0b187c3424b8b899a0bea5c4c0d301e12e1e3678654970b035407846358d8218d25c1c1b1011205ba5c0c0ff020600625bfc10101fa00625bec5a3025211b216bc2bf05ad154606982448a97154425a854a96f7034c5bcc53104892dde569838115952dd60c5819302e52dce128827896e312e411d81d496df179c2ef812705212db61de879e96d70f141db870a96d30f0c1dc879296cf012402681a296c300d45b04b65806203c2495c3e507ee2892012c0251256007401089989257009449580271231009600f80250056246a5b1c9d107162d425b0c38f05f5) (q (ReplayFast.packedGroup 6 0x19e416c473d8c0e0b6239dc73b05321cf267fc16b0565313e2598c4e999b03546664cfd896a06fa67dc011002e0252678c0130129337e00888ed802e0262404c2c9059a20223fcc2c9059632444598cdf05920b2c3fc883307e2335c42348d38dfe219e0e081de8ff322cc2048cdf05920b2c1f98cd711d91aee32686510c9e186c315861f06821aea3edc04519f91bfe67d8867115e1bfc40e81f910ed1bfe3ed87eb0dfe0e3c3fc48c380b61af427547f9921633ec4338cf111861fe446984d9065e01141d0861b060130fe61f8bb28fb733fc459886719f6242c26286ff06ee33c43ed82e90d02194c67f8cfb1766242a67fccfb00421faa67ec3a10601331e2fc85e7198d33ee43381d710ad33e626c84ea8d77011426c86ba99ef14bc1ee4cf5837630fc17446ff90ce075c37f4ced8cfe187c1368b0a915f0b2416582cd0fff07bc67681ec8dff1bfc3ff884b915e1314261884a915f22bc26588548fff1bfc3ff88668c7318e408848bb805e22ec0dd4cc98ae61d9a627c4bb0a913136006801501dd22ee327861f1991222600a81d48fb70c8419d87da8fff1ffc485480980d207d23ffc7eb19e2230c42b87ff11651aee35d805b078213aa3ffc809065e1ffc5e74809804213641978045059a0b1c340867f0c5a187c02d84eb0172147411847ff80420cbc02287f90c361aec5d986510c560eec02d47f9804219345d947e785920b343eac4ff00ea07d23e8c6a50c951bfe4338cf105960b3437f84b1097e12cc25a84d1099a075401f8013002a1fac3ea891305920b2c12488851186242c293831d05920b340fa87e70fa221da3f3c64d10ae1f760108bb28fa313643e847d590ce1bfc16682cb0962075400682f48fa3186c25786bb09ea0e7c1b888d28eb3313427547018e021e8a37fc6ff10ce20243f38cf10fb6067c2fc83b305920b2c1668c0305f61f44006800f003600d40ea8bb30f9a12dc326837103ea1a0c3ee87d507420184381c4f506b11c0621b87a88dff219c67885f9033e0b2c16683b30dfe0bec006800f03aa12dc1b846ff90ce33c40cf85f907661c0420588090bde0b240ca82cb059a300c17d800d001e004400d8039006a07540c684b7097207d412483dd0ff211c43ff86ff117602f41e787028e031d64404886719e20b242fc819f05960b341638c0305f60bcc006800f0022006c01c803503aa0ecc0c684b709720dc40fa82490ff21ffc380843f03b61d140cf85f90766222437fc0bd07421bfa380c0bd0e011d6640485f510ce33c40cd842b0eb12026404886690e313146278bb2909f13240dd480b886e1c32404ccf1059217e40cf82cb059a0ecc60182fb001a003c008801b007200d40ea84b7097207d41b882490ff20df43ffc87103f2213a3fcc81b0fea2024400880b0f9a1fe43ff80c9008a018c5d986210ca133ce5b5879307761bf2678c2cb059a33be273805103a933b625b801303a933ae26c82fe99d3116c5df4ce782d60b241638ce58b8a0ae2671c4cd17393386297854699bf0b2416580df0a76092266ec03505f5336e16482cd199533662688be499af14c41214cd585920b1c1594cd3806e2c7a668c2cb058e333e2c58278999b059c5b24ccb80d207b2181c32f09b201141814cc9864213645854cc78a42331616682c70461330e20b8988998303540774cbf8bce17d42c84cbd8a5e3002655c437195532ee3cc879307821bf265cc3d5085914d629c8534996f06442384c3397260ecc1b38c32996b01bc0328396996702340d88172972b068c06c8b94996304cc2d7846c995f02940538018995b15a41334cab81f2154c2094bbd80d22ef25f8cbf115c215d45af4bf18ae215dc5714bef97de2fc43dd499d827a04fc4ce4ca9820a10b2653c5530af51d463a88b0e81b3037406c81a287032ce44e8838116412d8e5b18b1c994b1c4c1dd87b2991b0b2409381a298fb049c1494c758362023405380c498bf04a41b1846e98472dc462f496783e2144463a46758a3202d41d9465d815e308a32cc0fb1919082e0ad8654840300e407741e398fa0ba20bdc5050532078c10086590cba197c33a820b02f6259a651c6dd041531761578c5c824316740904ca1824e260a64fc53118b13276298854c992b325409682409937010c0e34c95976a32541214c9989fa07ca64bc5e90aca15ac4c4846c992b14e42364c9381fa097a648c0d30481323e082842a991b15641274c8b826211ba644c35d190f177c2f1846f190b064c5c9414788b2051a311c6370c45320e22c85b6990300c40484c7f832611ba63ec4ed18f7187c33f4c7983622f52573caff140a10245734c778c6e19cc16c4c7589fe2e4a612c5a3184931ce30686d098e30c241d7463b8c76051a637c4b309761532321c1f103da13fc3214c6d8bd61482635c3cf08a531a616b81470c8219da633c4cf0a9931960448bc698c7048c092801898c314bc4c44c5f84b6091262ec12717ed316e1cd8c59899a153262bc5e10bd2173262ac5630bf514d629a85fa98a7141c1054c51806e06fa627c4ed189b187c3274c4b89fa07d2616c2a91859312626682f8988f180c16b85b90d6e19c2622c1291849310e0d8808d17a9310601a82f4987f194c3404c3d96fe099261dc5af08e130e62ac80fb082930de1a883988db712d4122423f8b5204ac11f82948c87) (ReplayFast.packedGroup 6 0x1112401cb870c491fde06987c7806203ba3b8c06903e11d062c58bfe8e7f18b434546db84a2090a2f6c03505f116ce25184a7071e2f2a195c845033b16cc0ce81670946124c2d9819d13de0cac66988eb07e2245a195c393116d0c8619583211155067634287f703ba06742f9880703ae09943fe85ed13de203c25284a316f6200c1268741079e1cfa2f6c5e50be6164441289ef101e0f9c5ff88148b6717b42f288451952211434286db03ba20840ce85f303ae099401b85e5031e2c7c62884b50b6600dc3e345b385c6245c48285b31042227c373c16505791b6e4228037121e17942f98b1f03ba16443738909112215cc0eb8891033a17cc13288650ee2093444180d30db631423e3c5ed032e059415e82bb045632045cc8017048a0a52373c5e50be600dc58f81dd0b22243c4f7883f0dce1f1a41fc3ed122d113646b844d11d520ae63d8b0a8d0b23bc487884510b61a142608cc88d0b1a1442288ef10b6128c253882b06da12cc628482b907e0ddc4878685108a23bc42d88c719da0ba441588b699db211442d88c70cfe187c5eb84ed03ba225c2b98cc999a6245a477c8ef0d092f5e25284a709b6136441848ef9a3a21ea463c31d1a0a0c9c46348c98462076c110487b83f221ea078c017001e03c2435c0cd046d212619d8bce907f00743f7483999fa0912418c8c7182621aa342c685108a243c2f285f31836227c0fe885b006e2c7c0ee8917112e1644664482d867633b2415c0390f9f13440df46fb89b613aa373c8ef0ae62232342c6e7119220fc41888490d0a100c41546859092243c34283f910711a163428835089a01e40d0818f094620b43e780c506821bea416c0790342063c25184a7068a20b43e780c51a3d1a1603084a509462ff41ed84b9018e00545eb87cf105a00741d080450c3b1874342882e91931b9c03c81a1031e129c4828d2513de235c6938d29068a031446488bd0fbe0e8405e870a91931b9c4828d2511ae349c69483ed119134a62528442919301e40d0818f068a232406287f30e0f0e8405e87069a4f27bc69383e307f223ba693cd2711f91bee05e86fa9a4f0fb446f4d25920a1b9c45b89ef1a4a100c4774d25920a0fac45b49f593ea0202373c6e71a4a241449188b707d623aa692cc1d00f20e62373c92300f206840c78197094620fc418816f106a113469287cf018a02f43734d25906220fc4918835089a01e403d81a1031e128c062870e9a4714c40698246906714c441949f593ea016a206c40d0742129425387ac9a43011c26e83008e1312d417d4707894a128c2538707079e1c2268fc0bd07421c2268ec4a3094e346e03a84ff06e9346629882469a2f0e346884d158b8a1252689c0130121344625184a706de0db40078d0f89660bea686c4cf17c9342e13e82b49a1317b42f285c69a0b129425184a706260c5425b8ce780260dd2672c27d0565335613382789953334c2e34ca38bda17942e64c6981a603ba614c00f06e92ace298854e8147028c6294a1f8966307a283c0a30a0e328a4fac6310c5127be25284a31225248e2978bfc922703541ed48f18ade1112476c56f17fd239e2d781330525221e30885948b2f18342cb487798f613aa405c18718511c4e4058712838b011c0e2484783f2254241dc4bb03e52046308858f0feb17c4290452985b60ad21cfc5a308d10bc627f8372819700d401d8039099a0bc4177800d001e004400d839f07ea2764006800f0022006c1cf83f514e20034007801100360e7c1fa84b3097e032c00d800f03fa07e45848aad03e609ec13e8ab30a521fd411b439f873e28da225c449089618442fd439f926e12d425984bf09622684408839e8d37124409484988c57124424c8525825211c2225c4490abe110a1cfca3913ca287c29287dd06e60dc4326865108960e7c30d869b0c5620bc50e831908160f441a080bd0012016a408c0611472279429287dd0c9a199c41d84ab09ea27cc40889f5019a08dc30c827b008607d410789ee902327943ee864f0c3e19345c388111046092c1224811947220441a084ec902327bc2b9881113fd20ee3ee864d0d06149403084af09b2287418b839f06fa0d6241bc4db00860712419c27d048d20be26c832f008a0c02414ca5f0fb7136419787da904f16942e4482389b6326a40bc4d9065e13b2408c251048920262b58ca8900b009c0108922900300c447680f08feb1cec0dd44ad895a22ca39dc6670c9912b639d88570ff21bfc01784cb101220043fa80c9102212b44024811880a0ffc20488171022208c3e6c58b17c512b612681bb0c9a2e1c3338235095a071c02187cc90130b2416388271052101420488811012221a413c827105e20cc20288409067209c417884111fe10246738910905f1bfc26d8877106e20ec4178ce7108d20be265802f0a4e0fc40dd88330c9a12bc27984f519d220ba41bc40307ee211c41b8cd111a521de16582c7080a0ffc2048cd502d6241c4788ccf11a521d60d48c68904f336c16482c7104e10142048875101221f2437c24d112920260b58ce48e77227440e88570ff21cec0fb8cdb10dd1cee44286ff05920b2c16381f71a0a0fcc20483ff1012093439d48099226225447388f710ee14bc2c5880909661532683c58b0a95341666d88268d9b19e43664d0384f215bc2764ce9872233a2680c57b0d9a))) (q (ReplayFast.packedGroup 6 0x2dfc0294d7784de1e6a6bac1a50e3d35ce0698cae9ae31e2c3c283b90f0135be259851a88ff121c23f87a49ac317e42f585f70bc635826b6c4f706e12f9e2988be69ad7019c03281a29ad300d40484ba58bf217dc6ab8c151749359e006800f016d359627c81f09ac701c40d14d6189ca07526afc14d0131357600680130131356e21c879a822310ec303826f0221356600983169aaf13e40f74111854a039c24181109aab0a9407384790221093e07b824e973300cc5cc4d538bd6178c2e442d5897212ec28d4111834a0b5433986770c6e1904088463981ee155431c4b0b851e2c2c148462189f21dc2088c6210221177635485dc8ffb14543fe45ff8bfe15042bd4d5194520f9450c4d4f8a7612f26a6c1550131174e5c0842a8aff14bc2a6457d8afe174c2be4d4b816e068a6a4c48908dd34d615785c888b310ac69a8424887b1e4421e87a8828b11640a24d47891e17326a2c129091611ba6a1c48d185518e631c857a9a8309f40f747378e6a0eec39b4d3f802e005405b4d3d820a099a07dc0fb082534ee13985908e7f0114181873f00b534e61568246838b1a240e24d37879e104a40cc1b1103134d607f83de909b005c092884c849f08cc1274d3388de11a409683dc9a63304c1a44d2f808a30b467c4d2d8caa041a311c623022134ae06d81a296ef2ddc4de4d27826604ac1ef4d25820a09922bcc6c70af1347e0108027124d32e615785cc838b13740e2417981b632e20a5c6a90ce105260a48179029518860bf8144822f045c3104d1782d60af2689cae112be0cec5654d0587260bd263dc06718f533f624485c699db10ec3e14cc982660a5265dc043179d17462e884ea997309fc1234ca98c4a016a647c00d1a2531ee0a980908d13195c3448bb098bf019c0a98098988b0a0c0f94c2d8d7a016a612c57316ad308e00b809087c303641f04bd18b1611225e7c02300b62f445e74bc387222f0a10ec21d0a35308603480949807035c1224bfd852631f409780989007200c02d4b7d836205b25b5c0c9046d2c3606d824490ef21dc1744b0b80e207c24bdc21d03dd25c627b8c20919f158c46746dd835e1b724b6c04d18451eee21d87ba8b2f0b242cb46b588f21ad2476c4cb11d921460808850900b00bc40249098ac632e247ec48b18bd06a60d48c2c91eb1224612419d89163112071c0e3033923c62518b7c91db00bc17448eb856a237e15e812705292126261884891b700d41c786e291a3116c1b948cf97020064186842a917715ac647424f8aaa093a432c865197522e6094846c915717c42f5853d124121b62d3886c914b013c18a4323864625e418f8970911b06440c4816e90db04a41e9848b08d9219643283bf07921ec2432c70b077a1c42431c4f706e9218626f831690bf17e42f884a5020610ac42ec04b0345214e5b58705077e1e7a1e2c3c50e220f0c38243c587920f143d34851839e099236ec2d10dba19ea426c0ef02dd20c60d880a7034520be418884d105e0c9c4b9484d909a20c619a8830909b20bc4b6483186820ca4586482f86660c7c4bd48258a6a091a40cc4a70156068a40ac1ad022120362738bc48f7710cc3dd480789fe01d4247848d06e51ff628884bc8fe717ac5c947e580e611841b947d380d207ca30ec5e30bd6171a206c60b0b1d0d4e0d982e28643134460141d98a4e08d200fc1d911f6248c475835310621874190801f01c61a1440c8d17081a203200fc01f10890d4e1f183530c3b0c84491861d19c61f4a3ecc4cd19b91f4e48283e311d518760ec88fa8643076447d81d910620c84252861d0e0f10cc3ca461d90620bf41a341d983b2187445b45498a62152230ec01f1062133449184a3094e1a144108b9d0b66241446b844d07421eba1a9c923101e007c34241d99062076426184a50c3a216a0ecc32b003f0d4c49181d9098a20c4252801f07fe0fcc30e88de803f0d4c49181d90056131400f8831114e0fa445581bb11da193c30f84c517ae0c9c276435383b200ac00f883117ae129425184a70e0e22e41fa88a707b62ff406380170a4612ec1ba88a506a61f62383c1d9098a20c4252840907fe23f430ec8f111750d4e26280450376193430d8619095e0d4c41741d9803e18740ec884d081221720ecc7070fa610240ec886c8fa7076442f47078e0e22e4200882511551c1e20483ff104a23f230ec61d1246214443181d9111a04243ef461d803e20c41f983e911560bf425280e58692110a00fc01f096a2ff426688eb07ea245a00fc0e31062007c30e8b9d1a2e00943f7885b008a0cbc2628bd7021603940dd864d0c9e186430f84ed0ade2ffc46780611029187630e89091209187625284a3094e248c1ed8bfd002e12ec1ba8707080e21743f9861d11b51c1e42987e511a218761d087dd105e17ce34486508bcb0fec1f788de803f20c438385e5122e0fd4200801f10ca23d40ec8824803f00ec17c883105fa2e7468b834d104a07643e987fd10c2007c0308831008a129425188eb07b60e84063861c8bcb179425285f3080e0fec43688fd03b2201a383c1a1031e248c585890519c6345c41087ef11d6235c06287069617248c484c3ef11d520c625384a51061111e1a2844691df1d640dd48c782ca320244fc02b037522460b280ec910717dc2f28520907f059c07648258bca12942f988078b22) (q (ReplayFast.packedGroup 6 0xba447c88d511d219f4201861b120633ac22d88c5082e1e82328c8b5122a0fc440f88e90806240c204865089eb0d44474890319d2116c25d8c010812210a1adc0291bea1a3417440638942127403184f506b51a66003831d06660d0417987d6800f001c1abc90d06821fb2003c357122a001c48646978a1a18b630885208be718442af858e800f134442c8007096a1a5c47c87ed0fba17cc31689028be700d41c982f5068a1fb446285f30fb91a5e1fc83e70802240c4748651999a210a319c49f068a1fb446280210e7d001e26884b50ca22164003863306ee1a5a319c6331c021e42319c81f1206380c316c64d0c3633ac462840707f20fb442188f9198623a2003c81f09a2216400388c519d61a2c3298e02800f207c2688859004e194409b83450fda23e4003838906fa240c46a810b07ce210c47480d51755001e05e84a107961a6431686331be6001c0404697903e0e241be890311aa382417a465189a2216440f8e030ca20ddc1c4890306fa235434b8e098966003c06588d111d11a5e17a864d0c3633ac462834511f20f9c20088e9170a210a328c4a11c06194434b8e078796381605e87ec9c07009c5d94e01893a122c3cb435786ae22d22f9c5f319d537fe035809486af24541ab8403120537f61c2890286af243448a8df9096a12fc1ab838700520ff41f882e90cfa186c3418ceb1bea23a446288d511f2116c6fdc41707b10d5e48a83f11bf5000e343861b0d2219f41ab800305d137ee48a8df9121a11cc2598dfb06f233a26fdc4731bfa33ac1fe84091bf537f625984bf09421274343861b0d2219f4174800306ae33a26fdc4b511d2210c47c8cc3118937d6250849d1be933a6481881f11aa33a44744df99bf21fa619a83330fd137e645883410fad37de032806b172533ae250849f19d537d6030835695130bac5444df3803a016a416c4db0cfa20b45c38c9a8f9f00ec3e74df187821d7a679ccf30f211f566ab87d5172537be2a185450ff937b616585610bf50bc603a82f09bd301446f44deb8abe16425b3cb6703a937a627383169bcf159c2154c99850a32626f2c5350485378e2a087668a6714dc29985fa971f2e3c67c4de18a5a14ac2fd4ddf899e153a6eec5a50529376e2cc84770b690b5e0d782a705ad37662ae855b0979375e18286cf03320eca655c0f90aa6181c16c86730c6e1a84363881519560fd42bd4dc7846202d428c8dc69bab168c2cf85e9087e10342a2845906162f126e9c60b0b8d374618286749b9f150c2064dcd855221d21ebc3d708e1372e1898d7b1b93138c2fd4c6191e2168c63085c6969b0fac2018b4c9b8f0ec45f982208afb06bc2be4dc5964a0fbc58b4dc38a5e0f626e0c03905e91e3e0ed8266803f007c487429b85361e3a6dfc79d0efe0aa4390496d81ae25b210ec4f9043925be265896e8f1718143c5497b89f225ea6a1c5a31a8534962b58d24921303fc48448fd8b5623f2650c2af194136f626f84bc9b5b2b2c1c389bc8dc70e443714b1194da36b44ea49cb93960df41c38b109397271c1bc89ca9b770c1445d4db98bd617c4216819108d933d6265802f19e936de1b4849294a736dc52989e69b6f0fc420489e0843b138410e4db5898a0cbc0228bae9b6729244de81f9153136c655389d103f2299a6d7c3b90f65104607c84108e3b0e346b6429f8e3a0a7a381c0630e0529ae2648daa94c30fa41fd8b48944b10041fc83e71449278e53089e307ea29aa537c4c714dd2a7e1c985c694b3172467185cc930f17ac2f18b9d0b8d25fe1bc897e92df130c5364939898a132c595493192de24c449983f1127125be4b7840907e6261a4b7c97707ea25ba529c3f314c9277e52989df07ea29624a7c511177e35fa4a6ca9f129a0ccc4a74a9f86822a7a575caeb12d20ccc4b04aeb86820cd45754dad83f22aaa423c927108e25126d5c043175f00845d781ba9b530e9404d4d9394ae2a840fb8aec9aeb07dc57e4c3f8a76364a5b4c02b12611ec64b58b0514a22bb40118c3f10910a7e14f871e8eeb06b46ba43b796d21e643d383b70f610a7e14f87749ac335843954da7937a0df45694da588761ea23c6c43b0f192a764e18a9d03f229422bec6070afa0b626d1c5f90bee368606c83da961b06c4062479b8ed62c343cd4d9f944a0fc450a4d9d899632ea680c60905b12db60d6810e96d32db45b48790953f0cd454f471d854a0a6438e4b0f89b621c2586c6070aaa09ac680477d810a022c5bf47518312066406245b99b020d3a207c553081d0a6e14d829d05521c7214dc77d05361cb20a2c1450b711b361498b0d051d0e0e587875107060e2c588432388720c8a2bec6cd0af9366e36488089b33011c0e34bb9890a2ee2544ca890979365e182842c9b170f3c511465787761ec208bc1170cad27c66c58018931717e42fb898b13e207526cac15f036d364e06f83de9b231d9c13786ee8def1bdc15486e49b1f0c440294d5b8876356a6c6c30900a521ae293886a9b1717e42fb80d71a5536262248ada8f1f1c7c3ba82a30f1d361e21b87b89b0b105c1a44d8389be0c6a6c0c305088935fe05583ae8f17181c3c54d6187721c92599c0a700a5262e0268d6092f3262c1a0832712f1262e4c58329166535f63a28ada8f1311e43c44d7b89be0c4a6bcc0a70202014a6b7c4b11add073e009800d039e) (ReplayFast.packedGroup 6 0x1c3c5b087508d8b018c24e80070bc2178c001852f093e1edc362869480c7000c29780070bc6177c2f0849f0eee0d74367846d117206443bd86fd0852018c393848311c60fa41f2883d183a22b237ec77b000e177c2f180030a5e1ddc1ae86cf08da064c1d986fd11a91dee00385df0bc6000c297877706ba1b3c236819103260ecc2f0849f0f461b1421446fd868a1a72367c007000616fc2ef85e30a5e1ddc1ae86cf0dfa161c2224777875a22c45c946fd8a5e1a6c238834711f223a460e83e910851b3e00380030a5e178c2ef85e10d2a0c144588b9306ba1b14001869d068d1b162c386c48d2b1a541d946c5860a112234cc30506911a3e00184cd0fad18e618288788c670e1c45a44f58a5a14bc45c435788e60d7424583970e4e01e427a829705461dec099868d151e0d5a27ac14717d5118e076884288bb13345b084598d32240a1d5c13306af16bc1484007800e0d5a1d4c035060e0be21abc49f0ec10aee154887e8537157c21f86ce800f001c0664063800623cc1c283891152204c2668b60800f018c003829b05760d5c1d683670ace067c24d80031bc202ac1d484bd08b2000a1d4c0030d3a0c7c290835b8f221bf41e3879886af17a421088b0857702ac0cf8199093617ec15d830f074e0c143288c7f0a420f143c842bb885a118c1d6429b80c60d741d683050536356c22488f88537018c1ae83ad061e001c0c988f5033e126c0018de10332062c2eb818102fa17542af8bb70bf616ac27a829b085211741ca429b861e0c1427a835d0a7e105c2c5868f091618cc14d82bb15d50a6e14b82e30535018e0038199000617c428a8511075610ac216852f00c610fc27a831f0ea9018e2f8800703320eac21680030a5e10ac0c9806311ea151c26683490891018e2f8800703320eac21680030a5e0ea4055850d0a22145400183c500c60c461ad879080c731fc3fe4007800614fc2ed85d702fa1754031842f07a203340038311087e0c141d783b306ba0d9c3d483570a5e0d6e22c84bc86af20246dc876d08e609b431c857b01ce1b1439186b711e216d43d54311800e033403180030622105c20e835717260d743c8869d116a126c19988e50f920fac2fd845f12010d5e0318449019a17ac03180070622105c1d2868d0d1e1494001853f0bae06040be85d506b612241ab86338f3a1c84451877686b737bc24c431180060ebc1d9835d0f221a741ad4007819a018c003843f06220ebc46683b2800f1f2c0668063000e1122188c00306ee1a7406687cb0b46018c20b841d062218cc1d28471026204b446080188c671efc5c94007860a0ebc1d980030c66001c297845b0ffa133446a463386d2168c0c8841b170211b4460831d06ee000c266863312191f2e03180030f9610fc2a547cb86ee033403180030d3a30ec46e8581119a1efe24d88730f961efa466c36900060ddc34e8873119923762248062919b240c22d80071702230647488b507e60e1c4218031103d21fe242887e91471214151887f99062ee2439c38511691efe2fd845f12051a7626682f289eb133425e4459899a0d221e8c515061e0eca1adc3a5063f13d419983271145033624e876280c7000c24e849f063e2304288850d0a320d6c29185310a5e21e418283a50f2e1efc1e18439119a237443f80cd07a21a7434880631bea21cc3b8881286b717c4288800308b20d6c2668dbc91830c7c001849d09362e4c1d988c1060a0c3c25f87d70f2d12fe266886905e50d6e45a88f907fe0f944218c0111d10c7e18f8b9306b612fa460cde10a5e230225fc3b3061e2e4c1b38003093612fc25e8bab118314ac0cd8428897f14bc25e435b800613341a3c8b511f20f941fb88e908b6240a18fc003118212fc266835b06ba116c1d2831f068e1e4446acdfd116912fe00188c10a5e1ff21adcc7f0006133425f88d5116a23e4486833307fe0fdc1ad88431206333440f4c7f8006133461dc8d506f222d2460c5f1118221e25d5c6510bf62e4c2b18367097924562f185e11bad0c9625c830f064922fe0968018864b1ff41d683b306ce06646f384bc863f0c94454831f117d0c96192833111451f5e3eb88a9066a1f823ebc33f06621f5a3f9c19103321fcc23848c18bd60e9465b84289163064c1d3847090f3109c21281990be20eca434c35f09791e861d683af0be21a560cc842c8d270eb41d785eb18fd1a3e234846b0bd63212346c133187519462d385ab097913d6460831f11610f2e05583b286ab00e417c40078be20e942164003921a2454260865106ee001c45a833307fa23e4201840907e2240c42188e906aa105c4628ceb0c36000c33e88d505d200a427a435581aa0f6c22d8ccd072d071601980908007128424e8002800f1a3447c865106ee001c250849d093e1fb41a083cb103e00d41c782f911aa0d144628ceb0d0e1a441aa806309e621e45c688690ee208140e243cb800e1a3447c87ed068219441bb8915094202f41e586930c361a0c6758df5118a23541a2838d05f2240c01c840710851a363288377122a128419e83f912060e4c1c6881f11aa37d434786951c0d19463288007122a1a34481840705f600e442146998712207a346c6510d32001c48a8c1f108618cc20088f88c670c841798b9d10b218cc702881e8ca31a6448a84c1093a127c45a8651070e00a41fe835b07e2)))) (q (q (ReplayFast.packedGroup 6 0x2bb41bc8af48bbb154c2ee86b2920706b46804901879e03ea47cc3e9162923ce1f18a1091db065c2fd48e98ac20982424c127051920b641688488577158415d48e589ba3662471c59111bb17a42e448d583660ac45fd48cd832206240b848c5968a0fcc51848c1967e2c741f88b52917f2c0445aca6903ee2aa2458c50d075922b611381f09153346436480db01e5228e29b83d88be710fc2f9487f988237040b748798b460f7a439c60b0886165242cc07306e9210e6b58d4a907b182c2ca482b94ae0de452f482781be1b2a40fc0ff0f6d204e29783de8fef17c42f1859486d702bc1b547ed927225bc52b47e98a86151425e47e1984a2d522bdc6130af51f5e57387d714060ff450647d787fe100457747d58c1e209a3e5c7cb145e0ff451c47cb87fe10245ab47c983e207b43dfc4fd05211ef6271855f06351ee622c89d48f6f157c214479d8bc2099a3c2c3bb0f091cde05580a506e10f5618580ff07a91bb639b86ec8f37149c11b43d588520f5425e479780521dee26184db10ed0dae1b58b928ef31b245d1476f8a1a360a065c2f501960bca395c48f0739002629380088e4f15ac69e4721867620ac42445ad8b5a0a52387c4e703b62e8c0ea470d8d7a13b237ec4fb08be0dca27fc07509fe07c2367c53307bd1b16266854e8d532c0c2048ae88d3f366c5d146958c1e0ac46a344af83da02bc3ea41d9896612ec2a741c38cce149c06484af0c32070c0ec468f89760f7a340c4a518a9092629a82488c67195407745db86c634ca2ebc5a517b917561828d7e8b6f12c425c854e8b6b07b40368d628af709cc2b0859489a3378c3ae44c7987e2022250c26f0ecd127e0d68c7688c70e244e34459870e2caa1e2cd2d03450d5e4d581f713690a6615382990ef10d1e26184c716bd0c962618a6e86232b1456a83f313f50bfe4e8837d16710b9e25883188577184413a859485570b2c07e8d2b049b1584131423598c605b20e3caa114ae07e44e3419d8076134417b4181870e0e144e94147828a28bc59083f3168105166a883ff07d22c62004c4db049a13b435c8b870cce071c0048234812700d404941319942049c5fa87f702e10336354869e800f0b3428b85fa8007128400380030e4a039c2314059826222fa001c0070942051400187d7069e1e4a001c1450942001c24e87af019a122c3cf80030f260b9c45a4003885e1284003849d0f5e033424687b508e6016424f87ad000614fc2ed85d70baa10fc3d985490b6a1b5c363857b04d209b45d1876e828b001c250849d0f5e0334245848d00b2127c3d680030d3a0bec0078145087e151c25d852d0a5e0dc42924145800e128424e87af019a122c0018c1d108623e408587ec819b000c00384a1093a1ebc24f87ad00b203340a284f50252051c17c803917062194490817d863e14820a3c14709ea23f425e856705da0c2c0be85d306ca0e620bec4f5087e15320a3c8fd09ea0e3c01a80871a862e0417c8547087e2a220a2c0cd00b23374250800708b21e7a066c007094205141ce8003028e03346868858828f1284003814591aa1e7a066c003000e128424e87af09ea01641bb88fd097a001c45a87e909aa127c25087ad0f2623b4185867d118a186c17f4059800613342678059063a033446a88b510b223b43408653121a1f743f641438bbe31b2066c0cd0966001c250849d0f5e2f0c40f81450f3e122c0a141458006133431941438006133425980cd000e2f0c40f84a1093a1ebc0a187b5091218cc3cf4143800e128400184cd019a1c9424e87af08b611cc2eb818102fa1754155814511d20fcc45a40cd8006133400384a1093a1ebc29f85d7030205f42ea8c7f0f3e0e541cb848b08e6122403c87250f6a0aac031c1470b6d016600184cd000e12846fc8792800f000c0c085d5000e177c06680630576245402c84cd0d1e050c30686150efe0c446438c7f08e61e440ce83970e4236fc03c88748623000c02c814300c61a3c00382bb122a18543bf8611099a033429f817d06ba1e4446a845b0d96356c3cd414380c6016400184cd019a0d1c03180590d1e001c15d89150006133406685e30bbe14fc2eb818102fa17546438c7f172611cc2df879101561e740ce839711f216d445a831100f21b641ff86410285016603180070576245406680590bc60c941ab8695097a0d9c5c980ab06b70f141ad4695800e016418f800286af001c0668059000632242df854e86231c8439583c90dd10aee0668059000e177c001853f0bae06040be85d5093e0c441ab8c89033a16fc39385470f7a184c15d878686af0c4424f80cd00b2001c2f180030f460c7c3dc83c707861c343ca80ab18650c7e308860d0a8d0c4624f8007000613342ea817d0302175c066806306221e8c1a38c7e8623177c29f8c8906ba067423985bf072e1c9c3de807906ae1ee430a8dcd0f0d018e06680070bc6177c001858700c60d741d68777082e1112031c003000e161c02c854d000e178c24f80630f461a5420b80cd075a0d9c00180590962133418f83108d2b000c00385e10bc6161c22e40638006001c2c380cd00b2178c2f080630b7e151c63f845b08bb112422283050d29018e46a8007019a321c22e800280b3018c001852f096a001c2f185e1093a127c3db8695060a1e5c362842903322e4c02c84390fc1016624e80590fae) (q (ReplayFast.packedGroup 6 0x1fa44c34cc38b0616242514bbd802e041a105c20b02b6053c5de4cb385060aca651c28303452c1e13c8ab98b0a1634251457780da02da2bacab90aee2c1c2ba8afa8aef15cc2bb8afe95e314bc6fd496395e2258c4b44af192c60ca45784c8d90ba2afa4b1c3270682258a560cdd90b212ae65608abd0ae22ae2004c57309820022629c349083e0d3a604cb9713952ffe0348ae703d92fd6033809095d3019c6a64ae595d2280c1f78ae497b3070437f81a316fe1b025ebc60b0b912f2e0c9818b02e129562f485df0b21250e4a1893f068229524a1c333066a250a2fbc16102aa068a026c069009a32022f2c32f1a5d013603485e502b201342fb4bbd820e068a5ddcdd909552ebe38a84bc972b075436081271ab90c5620f831490ef130c43b4b678086136c4614ac58e4a0252542c61117da0aec51ac4e503a928ae06180c103451b9607386e4943726ac26289d494232f142e349ef970210b2491c0d7020d245e13f8134913f132444f44279702109a29ac53504890ef63aa875f077a1d92487ca5b139207e4551490589f60dd2232c46511d923ee328846e83eb0a2c0fa48df83fa27421b2c05906ca01da097c12f0256006246bc0fd01c1232e65780c4917b237c14748b7836217ea453cc09072d225e54282209107083c27f487b89822eba433c04d0092068a42eca0b021225aa42dc2870345211621480ff01dd210e42188451456100c508484587d60fb450d48439b3e28d241accef04ea2e8a418c071034520962b08d3a90430dc41b784fb08d9203e2af843f0b291fee3a782ad0e91007e00f885c8fdf007c5fa47df803e2b123e8c01f1bc91f1600f88428d9f007c36743c5803e0f12319c01f0c6516d600f85b48493007c1244007803e001a155c01f05551ebe00f8da08e83007c4124725803e35aa299c01f0a651c5600f8de08dd3007c6e546c1803e2d9a357c01f1bd903a600f80e88d0b007c4184597803e165a225c01f089514d600f85348cab007c5ca420b803e082a2fdc01f191917de00f8bbc81b3007c06c45e5803e1b022d9c01f0d5d139600f84e48957007c5ec44a7803e2eea252c01f0ca9128e00f85fa8347007c0d140638232166c03143e1803e14cc1f0449b8762259a227c01f10ba0c5a1d1c4ff18150d662558358865732943d4401f8656216c3f78021003e243c5eb8bff1a520c742b78870803f007c47d40e38c9e187c67c401f8fde038c2b7833f121e2f5c1d1810b003d0e8e01088708657077444b87ef02120caa1bdc771034312cc5f24197897215320c7c01703e5007e00f890506562114342883f0ff5038e25287ba803f0e8c07183e307de0cac00f88fa81c70e8c49180e3031e229c2028196831f0e8c49180e3031e065e0768834831f0e8c26680e3032e248c1bd85e50fbe063c407838f006a232c17c83a1068a22f20c7c1a1031e01e409d80bd018a1ba21d1c8b701c6128c24283a308ee1cb21d1c4a3090a1ca20cbc19708f2128c25387ae832f129c39240e38e820e8c3e28473032e063c071816f12460fbc20288cb0b66229a1d1c4a30f6a1f141bd8473032e063c071816f011a1c541d1876905621d3a1d1c4a70dea1d7c251876307460e841fd83ef0bee129424d844f0ec2330c3e8862d0ecd1f1607188448e83038c4228407122d007e00f874110cd1136007801701dd038e4f7871502ca128c071844d0ec51ed623b87628e2b2084239819706f632cc38a84a30ec51c5625384770f6a1c541e088830f8920862398ca28edb09ac3b6444d9042113468e887b10b51286250874c90a708bc42946d78dae1e921bdc37b0eb522de2398d088daf11dc3d5437b8dae0dea36cc00d19e10dee1bd88d68daf128c2538bcb1a2222dc1c58820813f027c629417f8db219b436b86a102fd03ee2ac80fa955b27640fc8aac884b109407f842699d704cc2d788e7052213fc674cbb50d19330e1e08764996f1d6c23d876299130c644174c878b4633f2642cb870c3e208c1258d0299071c9c13c4c7f945a24ac50a4c7785b608c2277c0f701f213ba370c48b02521b8242ec04f10b931b6631816e8dc306c43704c5586e613ec2e64c3b81660062619c5c50a5e349c4c14425884a22ec2b18244984b168c2e44c0180ce357a34fc69f1bd234925fdc5f10bc61642344c085018913c601c8cc089df1a2447244a989e212a42774bf589be3722066c0cd12010ade07982b697d729cc0fc89b097572eac1cb48ed832a23b25e1c31b07fb11141a643f987f20ff2387c0510e1d214e4298cf294c3084c5304b5782562d5a265c5a31a910c96265832487af131444f412d825a0f5a5d2c55b1b9d0dae288836a929f253c1e54a6189f22e9239fc32f0e7d08f62b2823c9317100453044e189c2262a5dcc0b31b192eae1ce848b06e91c0e0558b928d231a4438146039bba0aca16bc60305ad2e0e3068520819b03343594b5784720a5258ec80b0112318a58ac5191ad92c0e1588bdc95eb132c19a8daa95cf0a441468ad789fa1dc256ac61113d91f4615f86070aa61f442074ac58b02161c2fd4aa1880a0fcc56b4a6f8be2178c2c743fd87fa0f9c58a4a2f87f20fdc1f18b1a890b11e424287c093f711c423585a30931245648a86d0938f202c0b649018ab224024dac6110b2124e62b0826488af15842c8417f879e104c0bf8456921b) (ReplayFast.packedGroup 6 0x11940d148a582ca025a189cd25062622942718264954f146472b41fb93a22a9c0fd8afc9ab335645334e57816a0882380c06b12090eee1dd87009cab128c3f7856c925b130c570402d804600b44964c81981630fa42dc85b137903465b280f101a2033c5158c8095332a6452446e9957e1ba45244e5380d20262680c2ed011600f263fc06b07292c9e362834e94a701a450ac2131ac9284e3fe870293bf036c14949c581ae091a4cdc61306a50f1e1e386f492571ff41d64139935604e44f242d99a020b643c587c2853b1d2414e876891f30e1c57648f3925623e41fd88f291f324ac47c8c7e8f0b284c51183eb1459118e0fe89d488bf0e741cb845f120906060c084628caf0f1c32b47138f0a1be21ddc3bb0e25118e2318b2691df14843688d6c813f06b404f48af94a6277a434c4c509b623ba1f3c3e7080227823cfc51304411d761dc875e8e9b13245af47198ede1482154c74d0e320aa43ae413f84a609fc0d1413d827e271409e899a827f04fc09c8a1488ab046c22a4735860e21a2382c191115d027e16c866f0cbe1c1439a809f0f3d055e0b181570345394602c84709c9f19442364e4d82be054c0d14e1b8596035c6494cc98be23322607c4c708892e8612382d50e812c6e00c80d781ae386a421cc0f1086101c58d48d199e60db2367c8d109762e82232c4650d9d392e5bc85311bcf036c06b8de70485392667983729c8f182c2c84e458a9e390e16a871499e713dc6794e41920a218c35744fb89ee13ec55c4df18eca37c437a4e3f8a8a12aa71ec4330ec138ee27e84f9198538d671a84fe9c6700bc7194d6b859635aa71ccd6d06e20dbc2d58cc2939f273c09c8a2c914f12dc25984bb114d38de1af831a9c6b19d45cb499980522662719c0270056266a3d3c7050f3e0f043d34e318bd2177c2c74e2f8be217ac29e87fc9c5b0fac5a14e2b8ffa0eca6c6c5eb076522be0c4816c809b22bc026417f88ee05fa43cc59f10f110c60d68430953b0cbc54e4d0584363632344c0a50d1130d601a8d048b4f03f461a412d8b4e04b2655c45b071a12cc1b98017096a0f7a272c1c109c904c61578130886310c46554c61891a31821ddc3bb194a10dc3d64cb5996a02da714c0b7034530261bb8c0893f30de456943e993f227dc1f48ac29c47388c56e49f987ca0ffc4fc4dcd9b9a0e5a713c7690e9e0aa438d4e2596fe098a58dc3ef1a9a2c6a711c3851595388629d8d270d91387e3a78e1d84d61d0a3b5c76b04d61dfa70dc0db03451e1e2e78c25092510d621a87869c332e042144c119242233a607cc0f1a96304442146cf81b21b3a70bc55f10791a0634084a29c2b18342e64e1380e60dba708c0830112006245bc2bd116e0ad2707c5a5180138362f585cc9c1706c404680c495f725941a08afa8c07180c15e44e58dfe1392704c8110a8a2b52703c1531455381629086d110c52c764058b1d0731380e01a8dce963b13fc14a4a9b89822d9a522c05908d526a64d481fb148926ce0fe81f71365293e58e8170929b2bac4a181f71299270654d89c103f2293a700c2cb16fe00640d180db04cd37f60468dfb9016367a6dfc80b031a2f546df47a58f4a11e43914df98efa1d426facc53088937b6222834e933300b44cc4d49897a159e2b38d489bcf0b240d14d758fd2172252cc60d0a4217ac52c495192a22512539c5e70bf21482520ca731481174626d85d1104525466ba895097d72fac52047f58bc21fd26f2c4b706353786017877a8c5f18bc0404a9d898a2a72697c15304fe0ae254ec0211a5d0d5e54e835703f607f45234c19896230626e6c37508c20e726e5cdcb166e0d044be4dcb864e0ca44c94d9d866a36726bac1f712d535666ba8aa695332a640fb8abe94e729cc0fb8a809a0713f40f74c4593560df452f48df95fa237c53346e983fa26f218acc4505920c5414586e90fbe2ae46f54315803e0c540d1485b957e07ec54c47738926309424c42838ee60b2c14282831b991e0e3938de911751dce16581ef0b6a13f46e542a18596041442d8ba285330a643b982a10f0531160f781ed096e3562600c60d0b912ce62af810690eb21d438d4b1983322e4a557cd0304c524260388c44919f140425e423f897a08fc65743d5919e0f54484486b80623002427c37f1671209e4138ba28e772abc5978b19109e1cec4354dd78b520a52664c5e91991328e65185b498cb020c632428589fa0a12664c5011a0516be2d78cc8901f184c4074dcf8e4a02625dec013177937360d18dcb84b2128a6e4c1530e4a1f1400680949b7f007c18d4285850a07ba6dcc36117251de63bc86ca9b4310742224ac184ee2b02412c6131049367e0d8816e9b3717a414082668d8313943604889911209126c6c8af031636326cccd3307b1363660a84b70d8135ae68184a29abf357c1a44d63931a2c8419d8b549abf0d3c21f8d829aa3182c3574425976a10926a6c4051085352e4218409181d038607080188d031a042b384bc84db09b43a14d49861613a26a3c0331841350e3f48bfa9a7b08fc14a85af07b134ee16687ef17991f865f887e0943328dc50c833b126d34b62998d2b81b20f72694c163036d347633a8d1a959b3474202840715993476563840915bd344620189fc9a131fbc18b4d038ad2159425e4cfd80b211ba679c4fb094533c65c58592930f))) (q (ReplayFast.packedGroup 6 0x3363a487630ec203343a149b393662702591c34f15ff374422246818bc21a02510c1d503bd07460e88264934728841be89a294ff07440ef4a6b869233bc0ef447f81ae090223ec47f08f925a657d833d067e25a2092c3070a2a0eb203bc12500ed293664086c8945b2c8c3aa4a078ffa2e4a501c17902dd25965268aff14fe29ac4b24955945a2d4c1fa8b3e9227244c0948a0688cb101c501432592aa0c9452b4419883610642324b2984aa0a042514b25815e0eca591c76507921bd258bc2c904812c4e02c85fc95df03c45c28e18932b00640578db885bb0b7430b470b8e160ccc19a89948f57073c700447d8f5611f43e04ae399d2090a56fc06d15b3012c05b4acd84f2303c4fb4ac9836608d255ec24b04f129de07687d6945f390c2a64a079312244c25c88fa84af219c12b8e288f4f105c60946578cae1e9a501c40314052806506840515dd27de64184449377064c0c5816c92ef11340778b7f01a6099a388c3311ac51c2e4bb83411659195e32b870b07721c424dbc3a5069102be0578c3a92e701241d9412d825a0902198c33f06620cf44b9455182ba05440d145399922154429c8c7c935b2dfc1334957882e14ca451c5a3114525561928bd290732d344aa43f990720fe24aacb1707da2cb2484cb5b164a0fc45a24839945e24242018838921328bc7168b22918324243ad47a58d961eea14ec29d0e9d0fe646083f916520f945a446a98d52281a241c7a508ea120c3944949996e1da223bc72d08ee1ca248fc0d70a69242623a876291cf30fc47386c891cb0f6416a853290db2e4447246818bd217c42fa868090b7379c122483987da2c4a1e3c75b078e1d92418c1c10dfe05840aa886705111bde0ac8ac4851305840aa87c484932f844ba418f89fa0a240c782488bfb194423845978c1a050c2e4450991fa21b425e44d1978a1722253c06d106110d65b283438022308a04fc27f04bd00b604f834303be00b404f822d0c2214843688a7317f6133c0df800d1abe10d43b5402d813e00b41a1c56111d218442c8893901fa34640d082bb8a62377c0ef41a190ee165a016c02d03be089c116809f034221dc31641a1813e0aec56d81a1057a0ad40938611099e160458f84a7001e07c45f4854e855316f43ef41a197f618b2016c1df005a027c308822f044e06845bb829989fe216a0d0c377012e33ec0198d0d012a37ac65f801300d6041c2688342805b027c28e81df034220e4669802c8343147437b822d044e027c0d082a90532049c48485eb0a122fec63e829103e2005c5bc41a18a3a1bdc11681df013e08bc484850d17f6343426781a1073a0e5c0df85fd0916003c43149098c5a027a43bc5090a16350a41cca5518011e5e0ab8498861f0c1c18784428edb1db43c0402d9a2600b237bcabd156a255419d8a768ddf040c0598d8e8bfb1bdc3774461959a27dc6888a00813f027c22484610576358a230c461013e08b419c44d182c21c92230c09f0576362221ac143105e1b4468443399aee1dfa0d0cd130672068405e89570f2e25220d0c91f136e008c0d089ac8673257405e89ba8343136c4dd8877136d027e04f822d15c60d3a04fc09f034236b204fc22d107206841a78349013e12841138d81069e08bc21a409f813e08b441c81a108c236cc28e831d0286134419c860d005a148466981690c390ce66d982b5117a2f9c19c44d1863a1474076802c88c30d241a78d81044e0d3c1168839045e068421ac39d1a520d245398ac90c1a0af42228c53061a32d40ab409f845a068404f84a1072e071611384fe813f0d241a78d8103c229cc1168839034208bc0e2822703be10d42fe809e886b0d24539834f045e148421a8a151aae34a40db800f00260abc0ad8b1f0e32105c2688a0115be0fbc56c41c5869e0e741cb8d2909fe346c2308211038910d629085091212298462984349a8f2fdc4738e12907306841a7822d1072351a571cae30e89351e2228d250e8a216a571cd2508892b262908509072e2b240398dcc95930d24539822f086a007c6298cb5034520e60ef8227045a0d241a781a109fe272c1cb8839094236042fe84ff072e272c0f08ac895a700dc6344ac9845e027e04f87129073089c0a18521142a355c0078013002e01c438c82911a4a20e20e2cdf50345068611781df0066068463d822d1b2a089c5398349038a2b2400f872503461f1404a83a707292b266fa834e838b08bc6ca803318f60d2400f816b038a314c3b78b8305790dfe3b3826f0e9d06861a781a1088a08b46928744834306846f6402d95c22b2c53c802d0ef506860ef822d044e06821a1cacb15ba0dfc56941a180660c74117851d069e29cc0a1834918a60c3420b8305038a318c0d087c51a8e0d0c0b08c7d14ee385414c4a77957a255455a8a7700461dea0d0c22f006629cc0e28143196a021c5e38161072a22e40d08374838b06dc0e244358a420d2400f876e86731344571433794c60fcc4f242bb885e08b419b83391ab6221c15d855f1c3a10d43bf43439b5a27e40198dfe866f0ce419b842f0686221c2af870686870ce46ad41c58e4a071219cc42f069d0cde19b8ac90686255a19bc33706722572299c53307b11c4e38987809cbf003418c4e5d88761d9a4fcc9f915950c4e6f483129cb7035c1224e59899a338272bc30d00a507a60f4822088cb) (q (ReplayFast.packedGroup 6 0xc3422440e595d603945e78cf512791cee1c985ce8e170a0c13c873f04a61c9403c8099006a044c3858133090617243e5470b864a02e414f8aeb0ee51726611874e850709e405c872713ee1eec4b2892517fe2b5c0c8879d0b9103964b08a4a805709040ee8283045609d430582b30b4a076c11280c1018600ac13f80d710b628ac29a8ba50e1602140458a9f13e22e0400f80e48e172e9425a84bb1aba248c4c3843f083e0a3e41787548057030c06082b30b4a182c015828f153e1f5a015c2b30b4a09ec3058ab90c4216bc3be8a9f064a02e4015831d087e368c457402b88861d54417870b1286286420b802b08121cea3bec2b30b4a2ae431085af0c16124c2e342838482077411581db044a030406182b304f204fc13c89f7051e1df42f085f1181a0a0c1c9839109a633223bec77d04cd0a3e159828f006a1f5e388834f0ea91f2e11787670f1621d43a7428f98be0a3a3d8c06912cd0a3e04c80691bb909061158c3b03ba389c12081db051e25a453b42d58172356c4b2428f83ba0a3c61d824103b6030c0608225045e0b5413a8a6f10b611fc25d8ceb0f572efc18ac7030b550b5613c87cb04a6380a120cc3b051e08bc120808501160c5413a858d0b0a076c11280c10186063c42d80d708fe0b542d480190dde0a4c0c88bb908850c56120808b010a30ec14781dd04f22dcc129825514560304061871f0f560ddc71387b1068a271c3aa424198760a3c0ee8cdf0fae09d42c68245048214d42d481db044a188418a8bfc8faf30ec14781dd04f22dcc1298a2b0182030c38f8dcf062b00d41928e2715d602e43b9428f8456077461d83151c4e076c11280c1051e1f5c4b4c0b912ca0e4c50583fb08022d72147c0b91c4e259414782750e4e1eea147ce2700f208bc13c8e3114de25a42d58df70e06259c46d828f069e05ea18ac31504e209d44b1c1db13ed1dce4a8849b950236ac528431583ba30ec18a849b06ee08ac71387b089370c9405c822b03b609e4713858d15d6121c3b98a92862b077461d80b911b62ccc042822b044a030406182791c4e163418a834519010c56713875512c6271c24d8a1506292cce01a8d5d19be0264033822b04f228ac083843f18812bee1a783b6952f0a946b84a75811a265a4b2cafb12c9275e1868b3292c329ec6d58960938f27f44a849978362271a3e5c7110f951e6e1cc84ff190d13265d9864d0cce132454b8dab132d13262b8879b161e29d20e1ca6d0e9a2cf45588b5f152a28dc32680610992070a4cfc99f0802275a530c28514c2128a643c84706822c4226fc4df1b511f2e19280b90f96321a65bc4af187132d64d889ab124e286c6d54cad809e041a549c98f14d236ac5494c87950e295c6d589748e771cec52b4c2d8e0a16d438285fa8e7f094c39f4be98e4e041439fc71f03451c365f4890f1622211c26c804500b61d7438643a3874616ba39cc90f16221cfc42340a38f66028c39c4b3397022cca39bc0a70156379439b4823888a3614224441b883634aa401c80310451d5e64389050b8d1d1e679873689db30b427643e989fe36c20bdc72f0eae1d1c0bd874a86230fa41884c819902294243dc04310f51efe60a87bf0b6932462c9883d0a9d23b63938cad06351f0e2e182dc88cf36bc3e141f589260602039c07308ce23b2038c07111da13f40fa44c7898e2e8a640c96b160a36d45794c718ee22ffc25d885a924b24947134c5580a20062597c22514d52496492829e958f2ccc70049fd86822c121aac4cd06a9258e4178963186a173c713483b958e2a844fe446788ce0dca3c4c847038e0cec58841978962065a38fc071050e20ec4e246818f121c7a260c68108590b5606b82d4868f0d1c59584c1165d121e3ad84870ed1311e595834112e90b5672d82d50a6930ee11582bc97ef08bc5fb4c3983da07bc0098de498470a9438d4bf797aa0eda22fc39708be13fc14942b799620ada5f4cb11108e0cbc487475d898a130453845ab8eb61d743b2446999622fcc0f985ab08d11d363a681ba93bf396c60a89de8df306b40d586f8976f13fc1ab4b5382020d22592cbb704aa0eaa58bccfb137502fe0c180be91f323e44e145678a16159a212c8bb08492b0e04b8161158924263a18c390ec10a9e1538c468a6b2c5c29a46f7812e00c437b476f904211aa080c5f10e4e099c080876e8247048c0b8483980ca02da003c569000d1cb61f78ac28e5313940ea447d868a0eba070cc6301c111ee23e87230e5a11ec3944487890e1c6a2bbc0ef19822d4a242c21b0aed11de24284768f8320e448447b5860e38aa240c7b50ed111d623a84810f8127065cb8d4691e710bc4794431964a11cc4e040dd951e03720f4c26f086102ce0598c70815b02b40f447d5855a1f525f3c1931a09087e27c821e930f12e44c343d5896a0f525cac2c91729293e0d88a4e9583184c5604be180d631525e9c60b1ae92c961728d4a93830b946a647e184d21f8206ec0dd1a79063e50a818e931333bc1a6493193662652489c913096a2622457c9eb115e36ac49849b386122c924d4c9b3135227025c8c1cd04412dde0ed8aa704612d6e50a84a28d331a6422249df848a277c1214b53819e10b25a6cba30889063e0c784a281b7091412180db17ed2d260e48230968b076c393421f843e305259fc21904612cb60188cfb01dd) (ReplayFast.packedGroup 6 0x2c4442380230e422fdc38684d507cd0f0e12081b1005600e417387511016031411281dd1ae60f0c3df8356878700fc015824103620b9c0ee822510161d442b780b902d20fa41578dd30b6a38c41e1887e87d300fc0158039048206c417380c51ae60294405822504560ad41f48e31052a343c0f843e9807e00ac12081b105ce202c0b481dd044a1d442b780b90b1a161443f8a610787211c1a2870d004200744d542e7805609040d880c1094a1f1a15bc05b0d7a205a01fc22b056e00fc015822f03b608940ee80ed089a3134621875110160f0c60d848b091e185c17380d317522e8401c845e85cf09e447682e6878709e41ce8399007213fc634872713ee1eec6d842b7807e0234068802a807f00fc01581dd044a076c115880b0ea209040d88c790d0a031405282b702e60f0c1f4848d06de10064e5875a87d309e4117861709220d5c6b28b2503d90f0e13c80391b822ea447689f706990ade01f824110161d44342802b02d21d4411581db044a09e40d880c5014a0adc16ac1810eb50ade0b480391752099c2f48c0d11d6287c0f8424181da00aa0bdc4fd03e100fe0158031100221ac041822b007e28aa09dc13b133a273a09dca05137e04ec57c402b82f60904015842f1cba38c45eb402b8056090411581db03ba0adc18e899701721c6c2e480e7141a28244f4892f10f6277215bc17b05aa00ac120822b132e202c134822f077a23d43b187650e9e0f0c38d424182f600ac16a8241091e37ea120c17b048210bc72e840d0abe38f2120c17b005608ac16a81db10161d441f482b30b4a09ec134822f0ff61d9438d86091aaa1d8c24484cb056e0d8c1ce861d048214ec54782eb1a910fa6015822b05aa05ec4058269045e0ef447a82b304f608bc3fd87650e361d8c1e1c6091aa90b560ee802b03b60b5411f42ff87d20bfa16ac22f0b5631e418e875b01721c6c03f8cb485070f0c3b24241981a374c66a417b83ba05ec01582410456265c71381db05060c7405c8b050eba126c4b542838456265c713822503b608bc14182d514de10041de4283844a08bc3aa83570f360ef42578495089209d46754241805608ac0bd8997044a076c0ee822f1c4e16ac11f8283048223e43ad4283817225941418a6f08032edc381428384f236ec3dd4241868a0a0a11fc22f03871d943ad83c30ea905ee015822503b608ac3a881dd116e0af405380ab048209d40bd81c3047d0f9e21f8dbe847f0c94370822f01720ef418e834f0692357c457858d12ad070e0bd82bd1bf60e34120856f056a09ec3a888b7014a062c01280b9088e0c74176847f068a38c453788cb018e08fc0f8827d09e60f9c0e1875d099229c420089e4838700940e1899e87cf2d545338b0f152108fe17682eb063a22dc15a88eb0a022ed411f84d5162236c443883e714e111fe2b7834d0b0a1634530870c888f22dc05582f7845e0ef2120c2bd1bf61d4445b80ab014e062c15a880b045e09e46cd82410dc21f0c22388cb05ee00f2223c23911ae1c9c47242f784f21d4417388ed1a1208e417688ca85cf08bc566834d0779090615a875104f2366c45b80ab014e062c120803d119608e45ab88ed18120d244178752848308bc15a875104f2366c15e8dfb116e02ac05387c3048223b4684825504fa0d143a38b11108e36c40858ced1b4a268c1dc85710f6509063a888b703160ad401280b917ee0d344fb844504fa102c39c417b845e1d4445b80e5815616aa015c1dd0056039411581db044a090417382790c16172c23f817b02aa173a0bdc3250362030417382f71942020c0448079017228ac5c0817b063a111a23fc60b0b960224046822f05f612cc6a987aa85cf0304041808916fe17dc2e74241818208940ed822b00560394041808900f207741578e07007e09d41208325036202e40bd831d18a60d2465680d9115d05ee117817b0e2220bc20f8442848305ac046824105ce0d141f0ce311ba50b9e117861d079616aa120c16b02a602340d8887e81cb00ac0d8807903ba08bc05c822b03b6089406080e5048209d417b82e7064a0f840938129199625340bd834f087e111e3d788ae87c306c406082f705ce0c94041808900f208bc05c8c7115ce25340bd83490caa22ba17bc47f10b6049c2d48c7105250b9e1738bff024e332a173c08d01120b9c0aa812912920bd418e88b505ed0b9e42481b1011a020c0448a2b17020f8400f82e7063a0a7417bc0b912a22a045288b0510f62c22173c2e705ed0f8614e828381723202120c0c1011a020c04481b104f22dfc51585f70bf6318c0948ccb1af2090414186c910850a0e0d8872704ce17842f883e11085090612087091389090639387bb088e3562072c225045600ac0b580e504ea0a0c1208bb51085090614180c1010602341178241050a18844b38b0715f50a0e0608089011a06c414182410e12216a141cd0f0ee1090615a8153011a16b445e85af177e17ac381812b845e16aa072c0c1116e020c044803f96fe09e2015c1dd017209040158283045609d430581db044a0304061870b06ee354c042808b0e761cfc48f83250256249400c803f01c91cfe56b8bd68257036439f8925053e04ac5ff473f864a2bac457470b8c161e1a141c02b0482077411581db044a030406182790506035c129825514561c94385808b00322b1c39d87d7088a))))) (q (q (q (ReplayFast.packedGroup 6 0x22dc14e889c85970b2c66382c704f206342f782c9059a2f5c67f8dd2859b063400480350bde0b240cf85e7058e133467182fb0b9a382c159418d831a331a0f1c38d0d9d002600487ea80fb130c0f1400980fa0fa40048cc500f20632004c07d07d233140ee88b3059a206c449800902122102166c0b903ba1bfc16582c709da15bc3a2889480fb12b437f88b303820b2c16387d100fa02e4276856f04f2077a03ec8b310961fe43e8807d0dfe0704166880080fb1bfc19d80230a3a10ac03e8b668fa31f4437f44ed8086008c26184db067613b23fcc90b10aa07741f48cc5017222cc37f87f90fd6207401180430676200a42ac4ad10fa215a3e8c7d110a9207637f886f110912b640e8009095921f60fe889c90f716ec2df84e490eb105c67b486d93ca07dc4f940af815e0eba424c0331ca510ae19d877a82db06cc0b643f18856262c20383ef16850cbe1a083f0856f0cbc02282b6907f2ba45158ac2905b2fcc27f83ab1a391fc617883ab17e51f8e4dd8c2c841b141410643f9808a0fe23c2cbc50b991b3e65582fb001e0044367475f91062c4238cc7a903e11bde2468c3e8837058420d85f687ab12ec1ea419583260652321c0090ded05ee0bd86428baf0ab42eb44f385ca13ca242c0490909095e16582568dc706c4632436580260d92341c00d1365034600480d08cff23cc3c2467d90da34821b1c4bd06c630422fcc4a703e10c9e1938acf06522572193c327068225622fac3ed1265163e4f1858f13ce0fbc532458f87da101c4f0457788e60e6423d409180360244012442d8c221c621d4c12906ba0e5447d839907521a4a215c98b12a9100e5f687f70a010fe6030801d017a0c04654412d976a2b8c346812c87e302f454d43bf8dea0efc3af43598326062c0b743018d06186c02283a106b20c021f2c52f08350e165c084c0851b17ac45c886284c32aac0fb8a6c839f304c13040b198a212cc0588b9902b200243e38c17094902c61f2843502ca02c4111815903ba266c1a985e1001200c42268633189a111422480b7060a15da058c1dd19a61f3c21a81d7005a08c40b381650b9e05640a68009006233041c28015003e02c444b81cf17f60a343a2829d07f10e160188cc119a61f3c628843503ae00b411883f1012a2a9c0b381650b9e12cc00c8ba91926212414e8abf0e8a29541c243f995762adc1f58ab487e30564004803100ca18ca1f2ccd3086a059c3e7803119820fe21c2c8b906ea0e521bcc67d190a19fa06acc57093612aa004c0091836002406a88b307ca0de420183f1199a226c00481670709100e42b88a119b607dc43e438585920b1c14f43798012059c06a88b307ca1bfc018838503ba226448887f10dc620b41bc88d8870b002406a88b307ca0b2c16383f103ba32fc66687451115002606a87f911660f9437f842b03ba0e143f189071102223c47f833500110e1637f842d08061fc44888385105910b62018898885729cc66280b901aa215c45986ff15ea1faa06ac58f085629cc37f81c10336067c2fa8031089211141a28053085a035441f8b84885717e447b858f14e6066c2fa80310f7610a4577842b01aa0c3441fce11198917e647b8d5b0b1f0f942f385f50b1e29cc2fc819f006203b441f83450766331c04685aa907f0bd40468cc487cb334c16588d319a20f9416382790bf2067c076862d198a382c1fbcc1d069d0f9637f81c107ca23dc66881de87cb0d5445983f707ca00c441f8cc111c114e62128a8e87b3049c1ec428d824e14e4146421f875a087c1d747a9841e077a1ecce4b052903761ec80dd097630520cac191032a328a137c22f1ae209bc233c4670f5121c602c83de90d72a040fe89b08fcf1f9c03a8b1a893b0b0424e40ad897a144c05645dd8b8a391a2e4c5f10bd2178400680110b9116765de84a6893b167424e85dc90871b641448096902f034c465815b1711200611882db03bd1f461c380bd1b391f2e2b08e4687d307741f447c389461f7c63781768f671c443b547af8bc223723d5cd5b1b111e7e3dd879d888a2b6a3cdc011002a33ec636478f8b4a32e23c3ca0302e91df617982f50962397a3b9c197099e2eba3abc4b7096631bc508475399f6041a0e5c1cb04611d1e118873f842a077a39dc23103ae1e7a39cc51304611c3620d81a28e171e3c13c470983e607b425b84f9059a12aa35eca550b8d0c4e18988088cab08c413b88d48aeb389c2ba45e3976a32c464a45cb83821bfc71f45c98d5e2ce22d6c59918d50a2e0f8860280e316d4145807109f22c2a2d4cc9916b5161627f8db289fb306c1ce44f39c662662264c55f13dd0e2e1c58b628937178c706447f9ade28ba1c5cb210716274222fc4a304aa1f421f4c1d700590f0e2478174848333bc4b981d4807f13fc2d7402b84820f0c01f82e71c160774112802b07d22edc1cb43e9814a202c01c8d730f920d5a1f3c48f0b9d00fe1e1803f005609040b482e707ce182c6218e0b073202943ab43e7805609040b483c305ce08ac15a82251886382c63a839d073202942788039175232c44828b1c878709040d8822507ce0f0c01f827505ce0fa40d880c5014a0774405858d0b0a0d5c223c18f0f910f9e015824102ca0f0c0d883e707d30d3c5fb43e7805609040b281dd078605a40c081b1044a1d4401f856f017216342c28a61038e) (q (ReplayFast.packedGroup 6 0x17140d08107116a05740ad814f0c16157c63087f50d5e082c10d844d06de0e741a683548437007c3de420b829e056c2af81e7074e007c10541e7879622620aec1450b7a22d43fa87f9020e06842e282b10a8615140f3815d1bf61d1c1a68df1059a0f1a0f3cdfb145905763e7834e820f051430585bd0a8a150c0ae8513114206843fc82250d5e22d42af8dd902a6057c0b28d0d0b8a077c3d4873f0fa21404420810716c20d3c3cd835f10c905760a2815302be34342de860b02ba1fe435786c103bd05760a282b10a8615140ae81a1011202342a282fb069e22f20d0c1450b7a0abc2a185450c16162c2c0874110ee144c32a81a10362022404180c11a1a054c42a81cd83be389436041a1828a0abc2de874102a2162c43b85c50a8a19540d88161034231446f781cd09fa13c41468398839b313405c856f183a1fb458881c706a610fc4238d8300460adc48741a18b1605142de874110ee19542e28dfa82c3003c42641518426355a0a2c5430a8a182c0a285a518ba05442c585810f8606842898a150c42195422681b10fc5054630581450f1e123c62e8ca10b4a0544686806902c228543fc84a30d5e077c2ae8e4b04362e520a8c145194231742d2815116f6113450a8d5082a305142a181270b4a15140b68b7d02a21fe40e5c51302bb24841184151828a049c5be860b18ba151441e87f71bb2079c2908654828b182c5e085430a8a22cc46a81cb02a226ec1e1815d039a385c2618dc30f9e0fa439d8bf3028a0e043ad44c3907a077c2b083570f521ffa0e6c1cb02a2265a0aec8b30c1615142a188d5039605440ba85bb0f86144c490899704610546669815103961514226870906ad054669181cb0abe315c2b0815102ba31341e2819909860d5a0e5c8b30a8a34340e58167039a03520e9c0c10c6507360ac80311a1a22840ef81cd0c66030432a41cb91a222cc0e988d50a8a22843a38231169220fc0e581cd01aa172c24785f70abe1d4a0e9c8b30a8606c40608855044a235c1128083011206c42c081d31c4a126c0aa84e091af182c41e8bed18ae15840aa86c083a7151430585810f8612ac2dd81d3149d234645981de917b37bc1db48b383ba09dc45e88d11166212c3e948b39142162c2a288b3011a33746ac8d9307fe234e4368a0a9167160c2a185450c1608c4442851311662f2a468c8bd03ba162c2c1860b178215142268cbd0f8e1c2440f8e3d1ab122f630585430a8a27b413b85830a8a22f424d817516ea11343848b0d119122f60ee85430a8a16ec3fc85131aae0d5a311c82308b9000e00186228c93000c3244645800619120c2c0030309191e00186468c97000c32548b58b8216f425148b38b76128a35ec60b0d790de626d8378913b169469a46a9818202c21a9c44d01da161c2c08bd106aa334c35487c702ca00c40698353153238944a6876a8d53334c076835702b6334c1ab8c1b0b0e0d541ce83b717ee2272232c2bd1c4e1aa42328a008d530af471386a8915f177c30688ea914318442a1854513d9213e5a8884f16410c06030837d06012276368835a9137050c5d648998cea08c244bcda31a7e0f6a44ac5eb0dfa2e4a449cba51c1117b62f6834a911f38840d147eb9a861faa445c82d06ad13a662b84e90f0922161188513119120fe10b823087e320fc1f88a2514711d365d9874c8a2f08c428b8b908beb2f7c51c85f5126920fe1f8895514720fb45114009801220fa20dc00908350f9600483e49033002440c459d8012167206ac00901a9210e004884280e3002403844a78012129a440c0091b911dce00487728f8700243e145a9801216a23f1c0090fc50b9e00482e6888f0024223445f8012117a09fc009027d21fe0048be888ff002423f471f80121c7a43ec009165121be00489de831f00240c74419801210623cbc0090f2d15460048550855300241544533801214ca144c009051117de00485f690cf002456248578012395242ac0091389214e0048e4881af002406b41578012055a371c0090dc513ee00484fa9097002471d484180123932413c00919e5207600488d09037002471c48158012381a401c0091b9d082e004820a9003002468446c180121b023fcc00919851fbe0048ab88fd700245dd47df80122a123e8c00910cd1f160048a2a889f0024227401f8012007a3dfc0090fdd1d0600487de8e4b00243e243c580120f12319c0090c6516d600485b48e2b00243a0470d80121c92383c0090e2903a600480e88d0b0024342444b8012112a06cc00901b116ce00485b28957002425546ff80122f1a252c0090949128e00484a2834700240d146cf8422359a21cc4390e0d19fe0048d2c8c7f0024386463d9a1a1ea40ec87708bdb0d342f643118cfe0c4408489808c6b0d141ca45f985c6162c2e745ef8012090c5bc85a5002a128c2898a348bcf002462680b70c650ede42983b6898700240c982110f7d12b607380ed1415127e00882391c4910ae0048e44867716146d342cd8e6a281a165ccef0d96304a164c31d1911087e33a84ff043d0b1e1c78dfe80570024015414993b22c240fe8a70821f00242fc40bf834e052431e863f0c6e18d405f810e813f064404f419f904e31520cdcc590691063624f8814801300240ee819a8013063437f81c103be3364004419b8dfe07040cd82c9033e0b1c66381df0596) (ReplayFast.packedGroup 6 0x5e46018cd7048a09f40088b1f01be03cc0568db081e71f146d840df813615142e28531048a004417c8bb516f623ca04dc0070136335c1568d5b04f235f204dc09b116a095412e8c9d099e077a04dc0df01fa02b404d80070a6205e42e2814f193a12cc54780f302fa091c00b820b07360e0c0f9843d1b6105f613e8bef1b61053e2988c6681bf14c463385c101be026c003822504562fbc117853102f2153423f84cd06460ce43d5825310321f146728db081bf026c00385c517de14c46bd87fd074a13343888395109e1e4204dc0070b8a17042de85310ad61b2c45d88b501be1b243df875707be302c1d2809b045e089428d409b8ad622d400388bb0d961b242e2853101be0f7c60583a50b7a170440080131ada153426680ad0739001e04d84490a62001c2e085c5013605f40a785bd088615ac45a85130ffa0414117858b12720c4c34f84e501be06341ef409b800e053c2988179013634343e2825b04a6077a04dc0070ea217042e2822f029e16f40e586af0b1637bc49c821709ca026c1cc85aa83971714298819b068a0e7416a418d8136302a0bec5450891001e07e80ad029e17142e085bd0a620e740be84cf037e004469c84cf037e0044419800f0a6205e40eb81dd07d23494118873b19ee34ec003867504322084467417d82fa171405b82b301fa02b41ce822d078d05f607e80ad016e05f401ec0ed007905f60be82ad01fa17140568181073a053c2e085bd0a6212842a281cb0d5d05f607e85c5015a02dc0a78181055a09f45c48db3038e0944279896f16221e2442382e906f22faa0a7ccd7055a333c298824500222c7c0a7827d1b66335c1568ccf0b8214c41228011163e1d142a285810bde077a0a7c531180605e43e280ac81fb02b42e28531099a053c12382431152004400b854d171603f41cc414f899a14c40a78921099a05f20a7c531029e08e43e782ad04fa1334056818d116a15342c18e1f1b65063629882ad099a1ce20a7c531099a17044f68531055a133439c85c50a62091426685c10b7a1abc3ab8d6a815b17042de80b70a62053c1568343048a02445a48231000e063426680ad1ad1063605b814f06860ab4298824501222d2413e8231154e025c68685c5072a01ac432834f0a6209140bc85c50b82077c1a4887d10ea03cc43140918a6202dc0a78343191e025c1568d0d02f217142e085bd052e14fc28e88a10fea22d4281850f124214342668b65072a01ac702809101e606341a48875069d06361bb8801105e14e421783390ece1cbc378874b0e2e15f430380e7031a1b743bd84ef141d053e29880b70686091a07ec5c10b7a1abc6f78e40816f14c4083814f056217042e282af1152091c1218017002a03f405b821b1082068445a825d0fea371c110421b829e0abc05b8531048e005c2e288a90b82041c10d82218eae0dd210dc14f05620abc69185310b8a1e1c0c588a9048e005c05b820b17e6090c45a825d044208c42e086d0841714c44b88863099a1ff205bc14f0a620abc1238011163e090c07e8015002e348c2e285c10b7a0ac405b86db04aa117c2d481a110820094105888516ee13341cd8656841714c428e8921099a0e0c58881c70f121dec5f541a18432082c59f40b78a62053c1578243048e03f400a80170b820ac40d08841043622d41328217167e1b4405b421b829e0abc2988247002e090c07e81a11082079467d85c5199213341ca41e5842207b20d0c14f0a6217140838c5b029e0abc29885c5048e004458f85c10562041c2988247002e00443ab8b8b03e60e0c2508db2829f14c40a784b3099a133c0f28d230d92091c1218017043606840f982d9091e33ec1ab42d9896623c400b80fd05b205d41ca8cfa85b30dcc2478c57093609945c18b48856f10bc3d241a183ca348c15b85bb1796177c0d085eb029e086c2598b8305b10ade0a781e50436348c25982b7093638540ba8bcb05b31f4c46442b7829e133c0f285310486091c07e80171a4612cc2478b170bee07cc1ab421b8a62090c0d9860f04e20b8a105c50d016d07960a784b30a62169410581e50366088c138886e83cb082c62e814f099a041c13c82d9043607942268069056e0f0c365880908920c14604875a85b3082c083814f099e133425984450f760dbc16c874e86df3174113877111bd0b6608387bb088a1be4134853f05b219cc36387670e220d3c3c58ca70f29086e10d8107029e133441187d686a710bc6dd8d5a856f169437b8e150461086e1058107029e09e4129823918ba169426686cb10121124182830d00321b3c10d87c70aa20e7470a8656843731740a784cf099a12cc01e8771011e089c32b420b98ba053c26784cd020e12cc10588d50f521dc427f83c313961284374420b889a1c620d0c78f1a4605d20a7c1071939051606086e2820f150c2a281450b8a041c0a78513056e068427b89210caa06c410581610a2a206c14688630dc213c45d541a1828a0abc0a781510b7a150c2a281a10a1630420d0c1450a8a150c0a78513020e06842e2865503620d4c1a7821a86a715142a1814f0a26051432a81070b8a37ec1cc8c1c856f15142a1814f0be20684648421b87362fda105cc79013505765c5801119ed053e0a285bd02ba056c0a78c4d0c1622d435782af0a8a082c2af83c51bb2066428082110b69082e0a282b10b7a))) (q (ReplayFast.packedGroup 6 0x113413c82b7015e034c03e846b192e26b40e4825706ba0f1a069cc570163076c4d640af82b200c40e9405382ca056401886330d523134226801f18d200040b380530f7602bc52283ab17e63562057c0010062007c22680530f7605940ac86330d52059c03e813103ca1eec6ac407d89022d42029c159006218cc21380c10446179c1828a2c803f08b40ac80310c6603bc06987f50c5a076c174400182b200c400f8001045e11142c68697185e2cb404385e68003007c22280010182000401883e88003007c0008b2d02ce12ec27d84b3088618d41af8df08003007c596858b0062059c07f8001058e0d141758913015e37c2000c0ff0b1602c42698325063a2cb41bb856f006205940b381591582076c1188cc100a608143e08a411b26136c000807c81ff110c00fc01f01fe1f1a00fc031198205343e2803102b21c3400f84c9089231a44b182230bce0d2416387a0803f05343e2864302b21c340ee816502ce107400f82e1034211241a28635060a0c2c41383750a122f0468384d2834309dc00fc031029a1f14634816502b2007c108870d0346258c0d0843f042a12b43168230895b2a9c1138864842b085441a44a5803e0c5a0fcc1f914d1127e0ee835688ff2fc43f08ada80cf0e4c033447d84ea1f2a12ac43304a90ca6286899486030ca418041038206395a039c82700e50fae25883ea86cb003c1b243d58ac60f5222fc2af08bd079603681e4831b00bc0c6447b802e127a0cac4cd0afd061e0c3819488d3005434140d3845e034a038c18700e10f6e0af888083eb0ddc0fa40dd81ba0f6a1d4c48b0751106600689d6865f007419743eb89721ed21f2c4190cfd09760cc83e482ab14d412e815487af0f5c5188a1707d6289a1ebcdc5080a2312109c75907ad07ce10981f30b42128a20dc72301da106a231c4ad0e45117e650822f016e383a223c5a9088d10f601c80e88843211c6d9810905cd106e07389fe86b70edc1e5835a855b0ab40ef441780d235a2203c927128a07f44b544018b96391a1fcc55d10f6391a0fcc9d303f22aa21f7c051062d008e0118805127e00744d243ed896212e42ae8c9087d303b40d88632878713342988920846b003c009844d04690c5e18b843f06350eb62b08c3c833f34940cf85d281a7143c2868d3e815f0eb405780d31c5d0efe71a83568423301c034814d02b22ea400c8bff042212921d9cd5911be0e4c610435f86be24aa1d3cb0508c629b21d0c531000e153a1cdc17512321c8a1c0c2db11d50de6417876a86df02645de88028647152c6f18a3885eb20ec550872c85cf26844f281f913e50806069820085bb05d423d89a88503020c5bf8840833b163416e4009864200d45c5800882ab128c1408714801300d4173800902b21f1c31980cf0182190a029cc170c6500260048cdd0966019c17381551796173c466803501960bd40b88c6300a62e340ce42f58b9e030c610819d890222fa0aac2e70012337425a8067006a032c0a9815f033a066431f8154829f053c1bc415599ba12cc5df858f0bea2304010874d0c9a186c0aa42e78012032c04b894f0255055659d8b350fb62d62033c009092600245ce84b3177e00d45c580cb02d6124452c8d53075a16aa004c0350196019c5c58b9d09660bd40aa80090182020c3e28b81088a0c8c041837107660b9c5fd4323845e35fc2d5400980ce00d4191819900110c8e163806705ea2e7c20d8c4108fa0dbc29242f5812e00d40338ae900ce00d466f80c301822e7c31f82f50fa2006403589fa85eb00d45c583210645019e03380cb19ba12d417a82c70d2630ac1b7c1430cad0bd609480c10186020c31f88b91b1a1dba033c035012e02646ae88db0182030c0338cfd148a14dc31f42f39c561dba0cec81502be219a065c34518820dbc1a280cb033a298c4e682f303f22a92179c345033a0dbc17a800f01960bcc2598b4b130a298c3ee864d170e07c4102820f106e2a321bccb4f080e28a2040c0bd071202021b7c345082e1df21a5c07508d20bc219bc6a50c950c8e01581de85f3077c11282f8862715d43b342f99826108416542e992ee09e2171cd1b0aed0b1e01a82c685b30e5c4e5872285ab353c55742ad84461ca212dc7db07421a44343402982ae2dba011c029004600bc48d41cf97460c6c27181ce84ab03e469b4247848e041c13487cb11aa387a128c7cf07d1091e13488d506fd090e2dd85bf0945088631d86448437162c015421986ce14020e5c08f010e072a10bc72903bd082e1a584cd0bd9012602488388397127c00c418f89461944429418d80422da20bec50d06ba1ddc20b88b082f302f44dc414f87da0fbc51c40fd86520fe2079ce2718fa0a7206fc3bf0ea9036e61f8c32815b3584391409b8456001c298809b01b609e412981dd01be030c06080ad01ae21542fd8b6511ce364c19b80f314160fcc57b40f390da07dc1f98aa481bf089406f84ff01360e5c20040df83ba001c1ab40db800e14c42c1860b04ea036a04dc0070a62327c30585830136036e12280db002e063a056c0c301821c7c3e2409b84ea327a003c00701360d3c04d80070a6205e42e284cd01fa15340568c03048a2ed42f187b70022005c00a8b8b0f8a0e6410588b51bb2157471b834c815b14c406f854c813714c4003809b0a8a02b406fc56104ea3242056c0070a62) (q (ReplayFast.packedGroup 6 0x2bf41f18af6803f007c1cd40ef955a29c2048c0ef012218341178097191e0e4c09a86d1028620041474135812208bc07780970726323c30686d11706357c0778091045e025c244813507262e0c3068c2f0da20d3c1178c8f1072345412880970726134c1a1844502a60b6c109882318a622ac12f89170345054e11780970726323c128822d09a62484411802d11562dc4159413582863004450813501de08bc048809707260d3a09acb8314a6094409a822d06fe2a6209ac0ef045e024404b8445028630041c98c531706294c3068c2f191e1b4441c83430912204c18e821303b6068c386813506461b3412580ef045e02445c18a53012e10d41c982510fda14746c989511482174427d40ef81221834117848f02d6089c07781530da2210c0e680091be90736048816b02a629641a741538122123c0f240ef9142165a048c09109362e0a048c89b0b7a1834048822f012e03bc0a9822f0db2089c3df84f30da20d3c1ed841f0635054e306807509e503be04887d91135024613281cd17061834368822f0c3a126c048850b0bd61d54117822d02a6323c159886101de20ba0a9c08f02be054c624844f105d07363068227045e1fd40a18b831136094411685cd14a602441408087011e057c0a981cc8503180c159819101de098c535426585021834117826502862e0c44d822d03b6173404882c384f20abe393810182020ff2132c755050218343688d5b089209945c18d7b12f1099611682810892356c113826504a208bc0db815f08be0b82132c281089218343688227045e09940c9883910be2e0a140c8a10286374a132c60d0da21124213827884bf021c0db870c84130e54380839c837b131452840a1840e082404e80a109ae230a0daca81157a1742097c25103bd040e21986d4816f13fc30140a599420abc05b85ce80070b0c001409f813e02940da8d0d00660304061822b044a075c5f2837b096a216c0de825f0566180c09786ef02060bda12fc2b701062e020dec1b50f9e075c0ee80331a1a027c05281bd048e05ac35e879e837b030c115836f06ee387c1a38514836b07740de81b5013e1f3c70f82e4837b031411581dd014e2f5404f80a50f9e0b9412381670566182c2d281bd04be0d3c1a48d5f0f86146a12fc80106f106f625884cf1bd6146c16483490ed5027e11581dd03ae02940de8d0d0f960304019828119b20acc04f87c51bf22dfc035837f13f2106a0dec751037a02940eb825e837b02943e787cb06fe0b92052c53710161d4423081dd045608bc45b87cf057a0ad40eb818b014e02940558539002206f4132874506720d6c4758dd70a9e29521adcc0909861db219cc53506b509963a88d2504ca24e42b48dbf05920d2419c435b8e8a09142c98bfb097212ec18b8bab06920d6a29cc0ab014a1f3c0df8caf0966169c5d5837113961db229bc22b0066030429b80c10066343423081dd04560af4112828106f61d1452a88ea88c307743e7846105cb344c0eb82e5159514de0df82bd116e12d41408c0288c308ac4488d0d1a2e118228acd130a2a2b2a29acc9d12722de228dc7bd0b210b96172892d1b5a145605c895f197629e2199c3350666264a12fc00704bd080e0d8808d1886202c227407f854a01fc10145139a1a2fea287c5850731141e02884e7062d13f6044828082f7302c0bd8d0319150ae615c81ee89f728dc1f98b4a857316cc15c44f784a236ca279c6d1076d0a1e14385b489df08bc4638c7f1149138e67e8c2b191d1386603800103bd1376637877289b711342f344d1844e33ba264c70f1825130e4538baa83a309d40e844c181da0bd44ff44ad9c4e049c14e446b805609e404d8b44888716742d444278d961e0c082888e882b0f7c1f843e9845e1dfc39987990f26141c4814229845e152c1da8229015222da1dac58908550e8626683a0875718b41e18810870b313c425863c86cb26f41c48adc800b00145d9435f9bd2077a192c03909e22112191c4bb0a5a14c4585430b962a137a04ac03501290be66f784aa85eb039c38d42e998b214b4298852b0a9626b45ee827885c3356466588de85bf130422242d585ea27fa166cce1088a313c1c242b7908217dc2e7429592fe25d212bcdef116909262218ada847709dc407421580020342109c2df036d084614f85a51c4d082e2d88322840b182c47141e598e60eda0e9c0ed0dca27fa057c55709ba105203ac0af069901b603680750769073e23c87628297185436840f78c26052a001c0f7000507262ad853c81fb0df407e40d98346036443841a1952e02b20b3c22b0e8905361668e2a829737642ca4131898a084a07fc1a90296309a077c035082e2fd414a40d380d216a2057c009069101f6268816b1421014e363864880630d3c1a682eb05da01442738031010a0e3c62a82250182030c06c81d5059608f45094031869a139c028834f05da0bac3a8822503aa00c40e782f918260b2c0cf8779187e0b5405281eb06c900c6405875100a202ac16684bb047a2abc00b865d047625ec4ca401f8492263a000c05304ee014c0ac80310c6601f408385b70182000466080ef103e007c05780b5179a082c43240af82b200c431980c1003e08c203ec02b006205940ac8633003e31a40a68df1016a2ffc5bb405380a600c46604053803e00c4634800102ca059c0a6815900a6) (ReplayFast.packedGroup 6 0x8ac4058983053e0b4c5828755069e02364e1810d14a1022641783490ea9020e03485a904b21f1203fc02b002900c600a808d091e1cac6fe8355005500561178031002a0a0c3aa4015814600c41bb8015011200cc0418849013e01fc04c8df70bd62ff4035822b053e24340048afc814701fc06b830501461eea041c0d700fe0c1418480ab07d600540448033014606c40418e1118c608945ec8e1b02ce1eec03f80d7060a028c3ce407f8112028c00a803106ee08ac117846704de01fc0eb80ad01721e72056c08301a901fe117803106ee08ac05184670f1635c40d68089037201fc05640d7802a00c41bb8074811300c41bb801500ea028c1158089060a11143dd837f15b5022601883770112028c115822f1ae202b40888466811300540188377011201d206ac419028902e6018822f086e361c1dc87ac811306c41128015010602240ef80c109ce01446318bd881470054018837700ea028c0d880890106089405c81df018233bc1558c548173028c0d88225002a020c044803106ee01d42b7822b045e027c190834f087e035439b830b03ae0eb406e83091c22318c1e280d702e22b9c44a8741040a0a7405c40dd86e22f2425b84a481ab00c41bb812b01aa0052051c01500620ddc115822f19be3574051809f006600640358321121a068406ac5130e05028e0188377002a028c01a800919e1028e00a803106ee337c5b28075044a077c677856109ce35741a78317014603543f487ca81ab0054018837719be2d941158499057a389c42e8e228147077c0188377045612cc25d836b0a22284c0c784010932161c23240158146003c00b88cb0362035406e80f10029037611580a3001e005c46581b101aa027c06e837f00620ddc6d38db706c90356112803101aa0b2414c8da681ab028c007803106ee03540728b8b04c90396051800f002e232c0d880d500620ddc4e58db70301028e05180d580620ddc09540a381460894405875100620ddc0558c7912ce0fac072829b02a606041328c1d099a057472780d506420b720a9c0ab07d600c41bb8493112a054c288821882a72f4c24c40e5844a02ac4b38c79101600c41bb822b0592369c1b286fd05260a7c55f40a38146005404f80dd044a02ac4b3822b06fe36ca06ec22500620ddc115826f0675005604f822510161d4401883770456077c00a824d19de0d340728d9f02a6055406e8257025503960e8803106ee08bc07285c504ca16aa072c75100620ddc11780e50f2d00560e880150742164a00ac1d1087e2a3c00a8155000e1af20aac80b1b3e00c41bb84870399054e4058d9f0456160460682bc802b027c0ef822502a6182c1fc85dd0b8a115c0ea85f1002a05520a9c03106ee12640a9849118f229542928b970841074604f875100620ddc59789cb03020d3c1a485610bba10fc39b8796814700c405188170072306c0c040a3813e07443a8803106ee08ac131824d0aca07c40518aaf04de08745098367183e07d20f8c751013e07441268ba3044a12cc0f887bb088a36c20e8c22510161d44018837703be29ac01c82fb0962075434286c2814700c41bb8c1f1b5900c6115803106fe028a018c0a30456387c3ad82df0146091c0d882850ac2214411581d1013e0bdc15a803108f60a3a16fc75b1bf2093411581d1057a001c23e42858eb608ac0e88c430ac20af412b87ca843b02ac27e8c7883a30a1410e822b01460b7c53a8c4305ee0dfc018cdf90ac20744126893915a608041a483ef00610b7e10e81b10456028c250812b0ac202ac63c88510556384210ec2df050a0874051822b06fe158423e88510a8a0b943f584ab05f203546af84f902561f3c1c9835685cb158453f81d117ca1d4216fc285043a08ac05182f706fe02ac2b0860b0b2221cc2a283d105f10b4e4fe896a843b08740768c8c859308ac1bf42858456387c051421d8456389a051c2c90f9e028a070c30d0289028e05180e1044a08ac10e835f1b66078419383e8843b31e426040e181461eac16480a305be08ac3ad80c11c1630d401a8c4901b9028e05180c10eb6382c26040dd8d7a0af2051c2df044a0b24115822f101603746d984ff050a077c0518345043e111410e80e117ce03140d884c081c315ac26384a308de170c30b40a3844a36cc27f81e101ba0b7c14b822b15b61eec2ea822f0f1a33b430482d30cde197c21d80a281bb077c164875b05da202c3a882df044a08ac018843f0a1e36cc1c68c1b050a13046a281b10d0a382c24786890b6a037468580e085bf1d6c374808d09810a8615085b485930b246898acb19ea2922164c1d7159624b428a428f8d12340400c428180722ea2132c59317f60d141e5424988720922109c333188d02e604f80b9160a25ac54084ed15d9079668f81ba825304a424c81538d3a079421f815d0b0e04a434d84911716003c00484cd0a9e16dc38385fd0e3a054c63c83c683cb04a426685470a5a30642a48c4f19c22e2c007800d064200240658c1d0c560dc433a81e50f9a2d3451041e58e0a0792094c75b0a96162c5c5800f00121334065869d183a07342438359111a079421f815d08ea04a427a82f283cb13346708c4f05bd07361b28a330212263a0a9c61111dd04364b5810d0c4e193c3ee410d80f225ac05e831d004e016c021804510d62bcc0ed8345157e043457e41359602)))) (q (q (ReplayFast.packedGroup 6 0x1cd4608417d86ee0bfc6fb809482970bb401a82ff0eb502c606789150d2e1eec0ed80cf02960d3c34b81dd0fea14345c180b108d209e40be88df0a1a11a40588b830fea033c0a5834f03b61a5c0ee827902fa089c290819b1a1636c20cdc50d115e099c27f8b1882fb37dc01a8095036e066c00c89ad07262e4c11c85291795033e0be80cf0fea1a5c28683451162078c22e417d8d2e1a62067c697019e1a6405883450da622c40db8358819f050c2868b830d2e033c23b844502fa121a067c2510fea1a5c286844508ba0c1441188b1043e06dc0fc40b1889a1b4430a85e10d2e14341bf80b10072188c0588039069d02c628684690da218542f086971752006466080cf1b2e11743dd8adb016209e20c6c975070e249a094cc1d0012032c19081290273286c012819d135504a609483210012101c0c6812906421a7409c81fd02190636094832100120e9a094c1d10642063409485c5019606c405e821303ca2d620d8c1d1025217140d8898e842702f46da8b3503cb0e2401541d18642063460e8009004a032c50d819d9392275449386bb03c9063600489ab128a04e60e8869d068a296c05e8b8b00361f6460e8a51033a04e40c68a5f00c20c0431741d18252171453481b187121d6a0cec345077d063641587d91889034e24d84e88147333c051408b80ca076c044816b0116029416d809f0b55022e0458065033a01940e882db011205ac0af85ab0a32059c05a83b107ca0d2a045c08b069e019416d80350156059c2d5408b8386019604880e105b6050c3fa80650c2218b427986d101a6142c47580751abe0c5c1d54065828602240b5815f01220b6c000808b031a002401a8095015601940d883d9056906c601a81b7014f080c0538cdd096a10520c6c1b1011205ac0488001069e152c0c68823086106360ee8a5703620c7428e81db011200040c68a8710d22caa0d8c755076e14346fb80950425022e10d8065012a022c109875481170384113821b0362019404a808a84370b6c04882b5028602240af8227108204fc08288eb00d21ec404a8ded076d08664c98b37065a2d5200ac01504bd029600a80a48423005428b4203802a138a0fac01509c107c600a84da812700540494095802a02520f4c01515b1074e00a81d283a3005463b41cd802a105a0dcc015076506de00a82c68363005441c4049802a012206fc01501bd06b600a88968343005456f419b802a35a20c7c01507b5060600a874682cf00545bb415d802a1be20aac0150c85054e00a8484828b00541dd4141802a28b2095c0151061044600a83c681e300541a140e5802a0a22070c0150db1037600a86ec81af005419540d5802a323a062c0151be1030e00a871281830054694404d802a013205cc01517e902ae00a8c208153005439240a7802a33ea04fc0151b8d026e00a8d90813300546b34097802a31ea046c0151949022600a8096810b00541184083802a06da03fc0150de900c600a86ea80571bcc00ac01500620ddc11f4015805600c403f81b1002a020c3a8880b18f203145be82350d0a02a40ee83570f920a046044083810600c41bb80988057020c0188377013201fc00a875118f200ac2c58107010a08a2041c089011a026c044808d013e00c41bb807f036200541178c79018a119c054802b0876020c22282fe811308ac00a8089005600c41bb807f0fb201d43eb80e10889026e0188377002a00ac3ec8083088a1f5a044c03106ee01fc00a880b16fa00ac041844507ed00c600a80890136086c044809b002a01fc0538c431c1602a43eb8031005600541178589099a10aa053c089047d026e03f81b10892026c5fb8c410fad026e6ad84490eaa005403f8979040600c460c802a8113022400a802b014e162c04d84cd069d029e03f822b002a00ac70580a71886020c0cb8bc281370054015807f1c1602a4621822f020e0ed2044c07f002a08bc044809b00560894083858b0b120214215409b811201fc0d88bd50133005401587d90b161f5a044c22b011201fc0d8801517aa00ac3ec808b8b7201d2044c015045e35c423381e90f4600ac041c01508d6152a03fc01500fe00ac04187d901121f5c2c58bd1088a0c1411785ab0107005401580ab00fe08ac04182b3057a026c2e282250746044c3ba8297013201e413482f514661a0416886770c82050438d4085899a1f5a041c225002a00ac055807f04560af42e0809b010a022c30187c50516034c0418b81096e12ec425856c8157026411580b900fe030406180150056076c05580890b160214045844517a2107420c8e01199d02ae00a802b0b1602aa05cc07f002a00ac3eb83930172162406a82f51415035671382110b9902e600a81db002a00ac3eb80ab80fe0e4c042808b05d1020e04180148133034403f408d85b6005203fc01500fe0b6c04c82bc80ff005403f81dd013208ac05587551c4e0234582407f80fe02643eb8d07002902b623b849503f102ae71382d281471c443aa409990161d4400a802b044a08ac0ee81db013602640518983053e09e416982670e4e1d54295819b196e0d5a051c09904560054015809b03b608944058751045e171405b82790732099c2f8831481330054015809b04560894405860b0a8a160c2a180990b8a22d405b86030b5213e41cc800f1b7a2e2c0444099802a00ac2c5809b03ba) (q (ReplayFast.packedGroup 6 0x132460982cb02fa353c71381eb05722c1204dc05b025e264c06389d500c203f459b80bd045a2b846f4850d0c5a026a064c0c700c20d441cb802c818f08b406380c901220af2064cb05045a031c0488e26818f016c570802d025e089c4c980c9160a07dc5558ccb024e02340ac80c68193016c4c98ae102ca031e0848a36811b1f440478087171a332c25b81d517b2072c0bc804880c301845828b3d038a07dc5554061805a2cf40e28061071e03da030cb3d005a0ddc5958061146e33d420283ff07e610245ac8b5516962d7c22d8af1105d018659e81c5005a03dc1c884ee80b70234016806102860e3c02d8035040602442408b5880c3016c0168c3701ee071459e405b811a00b41288393074e0234016899300b61d5419f8b5503b62a54021839313aa0e3459e806104a229b468f822d0fea089c60d87cd146e2d7c44f80f70c9a041430c80c91561016e046802d071a2cf44c9839313aa03f459b81db152a010c030825114da02f468f8377063a0bb41a280ed00b62d5409b86250c32031c075810b146d0236016837704a22cac5368993066a33d2016c02d0196022c5828251011a00d40558260811b2cac0658089005a0004046834f146e02442048d0716bd032e065875a820f32842d981ee820b35042d98d0a81db00744fa40cb811a02c44ea837d167a2e5c07b408d93261d54046833f16a902363aa8dcb13261d540658104805b00b43aa808d01da264c4ea8009020b0cd459540ed811a00b43aa89d516aa3104198408d805a1d540978993011a2d541968b3700a237a426881e5033502363ad8459005a1d540658dca805b1d6c0168105025d00b601680b1025e1d6c04880e101da002411381e505962b8472c87e1011904164ea825106fa1d7c59e402d8eb61ee4082802d01620d3c07687a7044e304c0248c5302aa17dc1eb41058eb602243dc40f784a22c42076c0750eaa086403a8755001220ba069c51d01a62a2c4348a5d12820cbc4d340d399f21ae435f861b0ca60c0c5d881bb1275033628e8beb1622243c6678bb10eba2e3a05fc0ed0177056c0f8406f80de07a2051c00d0b25024e305803702821b4406f407b82f6071a036c14f14662d1c1fa8b5c806f10fc217801f006e0b3c158807f00da1c6c0d2829700f60bd43b087fb017e03e4160811901760882036c00d0c1611cc2e385a3039e1c6a01bc037003e0acc006847d006e03b421f85a500da1fbc10d406d801a11f4041801f0c1617c45fd844303ba01b40b380c480db024417a82e6806f10fc217800d0c16227423e80370c3a1af40ed862d013e031201dc7430ec624043b0403788e61234066401f801a182c00f8275184a2f5c2e787af0b4a11cc206842f006e37540664037801a354c5c18140803f0814006c01f006e00ec2bd800d0126052a006c03704ee00dc01d821d001a168c45085430a8a182c70b859501ee34cc0f983670b55003601b803b0af6007c305806d189200340498bed0559024e13b803680db00dc13b82130076087470b8dc3062100ee01b821d0a8615142c0806d055212ac0ce818b00760c3c715406d914215142a1821e8077228406240379142031400f821d0a8a182c6f780370b160aa43a085a50076024c069806d041e312a049c80d03bd00ee01b801f1142162c2c081e30302084201bcdef003e08742a18545020e182c01b85cd0ff21abc70b803b069e1ecc124403b894637643fc83ed0d5e028c01d824103bd00ee01d8083094637643fc80b5029a024c5c585c9034632cc201836701cf120c0fc40a3989212fc00685010f52085a01bcdef1142182c2f485a517da00dc01d810502cd00ee0078017171624c4624403797da084c13a81470145007e2a281bf043a004401d8037003e157c2c0858319ee0c4200fc60b003e07742ca401f806600ec10e839d003e095c45a85bd001e228410e85431ada039c6cc843f0779039e083821d0066007c01d8257001e22d46b683830e4600dc1cf80e7090628ca00fc60b043a15142a1800f002200ec01b8033027616043c284d5020e15bc2e685a307be0f5c111801f10a60e0c3908723027a2b92111c21d007600cc1ce413b843a041c30585cd10f223cc1c5813b073a1c8a0a3cdd51146051a10ec5430a8a0874490821f8ffa031210ec21f091208741168110843f16ec305810701da128c2af87411b8638f43b182f51b161d8210ec1070b76182c3fc86af0437387c2604213820e03b20f9c55f0bb63762038c19100e1079611387de83c7151417c41d380022d920e8c18904b906c6158860f1781067e2c9831280c70a8c031419d8c1617e20c3c65106c501c60c3807081030074040419b86a61eea0c7c18f011105f62b5819e82af055c1cc417b85ce102407741798bc21b420a5c1df04462622095c09b03a504160f981ec819f13fc0bd404d858a0274323402b869200ac2688105174608b40588083009a041411382511b660684150404d845a020c0288251044e02a41438d2f153100ae058802d069e0d2462987a7005a050c113804d032607a4024806f08e200aa026c251044e00b40a180cf11061494015812b009a0b52015c9f9072e1b5c248802b02f2256a067cdb310822a62058c0cf069e14342348697019e24541a683070162089c12881df0f7609040a187f5029605f43ad82eb0652005c23d823d095e) (ReplayFast.packedGroup 6 0x297c12d8a430212276a00ec251000a018418e802d0a3a00742628023007f33e4017c6bf0ca61f72011c02f00462722017c02d003a094403080230692009409780b1044e147405e8a9d15a2042450e802f09fe243a017c03916620df43ad890f03fa0e640a9802f15e500761288023003a296a017c169018203a200ec22704a2018418e8023069226ac05e801d000e00b428e804501fa17946f9875d0c52297c094863109fe0e345238a6900be02041ab81370579008e1288061068a008a012c025007e00bc0258962804b00bc0128251000a076c030831d005a14740de81b4807f00bc0128251000a076c0308007044e09e410a824b00b600fc4b1405b863a00b428e81bd1416174402d854b1505016e51d831d113e038c036402f804a09440028061063a00b428e856f09521afc329806f0c5a00bc529825100c2085418e851d005a15bc25486bf0ca6162c13a8005000e050c68b88eb176a1f742c7402f84a2001c03d82bd0c5a00bc0098a1500b500be128822700c2008c017807b0e9e09a4012815d05a219cc3508275087e10bc0458163073213fc02dc251000e01ec030814311d608cc01183450e9e09a4012815d05a219cc335802d0b161d7413a81db063a016c32c80cc81170944011806105da318c11380b1017605bc245803a80f70944030831d0a3a00b42b784a90d7e194c012800500df1f74528402584a2001403080b1000e050c3fa8227052e0094316861104ea142c25680f3088e1884009844d062e01fc05e8138804b0944030807b088a102c003829d00de0a5c00281db063a050c113802d0a3a09e425680f304960a442e8808b068a080460780cf00ce0094069408b84a2076c0118823042a27aa03dc251000e152a037c251000e00b4683875c80db29f4204834514f500fe0a180b1056a09fc68b8065057a023c043815f00da09e401f83fd00de04fa036cb8104f202a41868349181e06dc101404b84a2001c68581db00c20c7401682790496152c3ae805a807f019468b863507f900de03080b1044e1324641812e805f0944030800702861fd4113802b001e005c22682fb171612d440885f3136a0f741a2827500da0914248862b007e0ad41df402b8c5a02c40a18a151ada0d5c47583c3040217cc547862b00d9008e03080b1069e0d240118d31088a10b4097862d002631342c58a1500f5008e030834f0fda0c74113802d087e00ac0ed8023072e13fc05f8278804700ac0ed826900c20d3c21f80230fda05743a7800501620c74113802d0a3a037406b873d0cde197c13c824b00b617440f080a0805701841a7843f000e04bc013c37f0055001601b8407006e00bc0308007056a09ec013884704fa089c0588847063a254c00281d91716003c4564005805a1d740028944804f00dc4238027006e089c27f8007056a09f40168061063a0e640b481630286351401782eb04f61474025854b0d8a15bc29184a90d72199c4a98b6b126d012e058831d0286089c016875d0ed2254c00289471bc618b456a85f3035a072201bc027005e001c1138035006e18843b880ab0c5a148425984bb11fa0e4c18f87690ece12042a08990806f254401781b7004e050c0b580070dce0184058822711d60ad401b82eb156629342fa4037831e022c4b6812e804f001c01b4005805a14740028027176621a4327894b0c3e132467c897c800b24a429380050d7e12a437d8573123a076c4af40058cd2194c0028236806f0af4713896a805f00bc03083490162001c0a1862d1abe004c027804b142a211c06a8841006d00be030831d005a14744ba8945005e024404d80b7025e252c3bd837700ca254205bc1db06fe257a04dc945063a089c27f829519e902464a28061069202c418e8007044e00b428e818d1bc2211c203894b1a161322030c0df0a1a00b43aa8341067a050c225898c806f03cc4b540078c1a1b4406f803700c2183436887f50b662e0c0488143044e02dc5d68e15000e030c159809b0746039c456800f17160e0c250841b03b62d4c13c40c3828602dc70a8bad000e2e0c04887f5044e091c0838db303b60b0a05bc31d1706024401680b7048e117c0a883571b6617140ed82790eba02fe125805a816f018430686d10fea16cc5c180910286089c05b8297053e165c1ab89c116160f0c60482d9054a1e0205bc0610c1a1b443fa85b3170602440a18227016e165c1ab8463172e355c4e583c3161502de05b80611706140c30686d1044e04bc0e0812b06fe037436e80c2816f00b42e2875d063a2e0c04881db04f2092c02d8ce5055d016e28e805a80c3018401bc037112501863fa8b830286183436885b30122089c0308399073a2eb470a82ed017e0f0c0ca809b111a0a34009870b03be098c394409b816e0acc099885880c30dfc3fa8b83063a16cc113848f0106018460b810f0982076c13c825310fe0402030c09109ee024401681db04f2092c1ab851d17c61d7402dcbeb0ba2211a016c25114da031c07b80c713aa01841a8805b005a04bc1138993019203ac0658143013603f46a280b1166e13241a28c3f059503ae016860d0da203244c9805b044e04bc06389d500c21fd40a18b83013603f42d984e5142a355c1758b37097a004c5b884c8819703244c9805b045a089c09780c713aa018401687f501fa2cdc2738cef013602c417682eb068a))) (q (q (ReplayFast.packedGroup 6 0x3600b851908d2004c00681b7002e02d415b84d30312075c019801d154e1f9c6504013802600360db80171ba20d3c00684448027005c28c802f060e01f430581b7164500261d88016800b00140068c6f032e0e4424485bf0b8a00640048023048613740098319083a356c46f40138b7e16ec0028489001a31bc00c80090026008c26e83910b8a0144377844117de237a009c37500262002011c3a519ce2182004c005071a0d3c00c800d001200a46d08242801317142df8005091200641c68391001a31bc01184cf001206fc1d28c2880470d3c006835715fe346a00cc005071a0e442e2800d06920064224834911be2fbc212888a80330034267854d0a6211244168d5b03f500162df85c500622f040448031001a31bc2df85c5178216ec0118371006a0014121870702ee13341df802708d20c141ab885717e61fc411c803d0031001600283be806b0c8400489b7004d008e1b480228063003463782f10b8a2efc01884cf06ad00c62e287e506e62efc1b685bf001a124c2a68707089a14640b68016800b0014185402f800a079a016c00502cd00ae00281408053001426f4027800a070a012c0050221008e00285aa80430014062401d800a027a00bc00501090056002876480231944236838d0bf9002638384dd003e377a003c00d07c10016116825100c200241a6834f000a02c418e80070fea089c016851d004a076c00880151872005c00e810500421eec011831b183209e43ae824b0ba22a42011c04f0e150086316842d0026285200ec1430fea237c3dd8611075601c41484017844e13fc0ed834f04a2050c3b881f5004612ec1c283931b320fc200ac02504a20184004834f000e050c1138017006a005404480f101720e4c0e982bd0039005e008802504a20184004834f000e36c424f87bb02860eac475401580220094128806100120d341a780b10286089c01a8001002a0e4c0108c7d002d0086113825100c200241a680b1004a00441a78035002a021c0f48841009e2dfc2168278803b0a4c00bc2e111a60fec45f401582860384032842d18c60a4c0a282e080230094128806100120d3c00280070fea004436584290322062400a8017003a00840328035000205c40dc810b11a500861288007003a0024030834f000a36c424f802102d2042c173402182de30744088278803b0af4044849e802f094403080b1002a00243fa8011085206640c48191069e00140038143044e13fc2388023002e0b8c24b8b51021610f45194017844e13fc00a80090fea00442148199031206441288061069a0c341a780070286005c37f80390c5605ba00bc0090fea00442148189004a05743a782350fea089c0f08269052e041416886710cb6005c0ff401580121fd40088429031203d41288061069a0c3401281db04d205743a782bf069e001418e80070286089c1bb82ed1c32017400a81e109fe01a41cc8e51092a04dc11a8297020a0b4433b866f0cbe005c4d580bd01da01040218185040e28f451f84510061005e016825100c200241a68005063a147401b856f005e12a200ac00900221fd41288061069e0bb470c82eb085200940ed8005063a001c01680151c4e0af4528810d002e0e4c09a40178042147443489ae802b06640c4808700ee30140b0401180c200241a6830d004a076c2b3834f0162050c3fa82270846005400882eb05da00742848c63002e009c1c68c110a5e2044385402782860184004834f004a076c2b380150022089c058834d084600741758509061a0bb463180170056009c014402b85da0bac0db808707aa3042014c06100120d3c00a87f5064a05d2013c02504a2001c0a18380802f13fc0d080171082055a00bc7c90522005c34781ee80230054128806100120d34211830d069e001c00884bb096a0f4c66e82fb0922252400788ad03f1004612880610162089c06e802504d205743a78009069a0d3c002831d000e00b428e803f001e004400d803505de026401583df0a8e248406b875d0a421cf401386730cde07840f680cf0cd6197c0508029049e174201fc2510286089c01682fb171612cc40880d7007e009c27f81a1115a005c1ef8cfd0f2e06e42b88148807f2e2c0db80e502aa029a013c0ef0ae236c200ac25100c200241a684230162001c1138083002a022424c848703f2068408785b5034612ec6934015810609440308009069a108c186802503b6159c1a780b1000e089c17582ed002a07a41ea80d8802b020c00b8015094e009c1e980ac804f061c1ef402584a20184004834d069e02c400387f5044e221c0ef82cb0992304c2118e59004a007415e819e804b1fd4443847f01ad008e0348094803b14ec61f88fd15110026012825100c202c4003812f00120d246988507004d002600e822704a201840588025025e0124011831d000e050c3fa8345036e00d40338009040600fc043804b008a296a025c12f0c7a332c3b889b5024e12dc25d8445011a131c0af888917fd0116016851d154607dc5798891012e057c50e8bd909aa04c201fc143003a06dc01a80670406094403083450046001c23b8b3480470074012825100c20c74003802d0a3a0bf4002834900ea0bac01184c5007d008e1bb8035036e00b426c82fd04a2008c04380450d72186c4144045805a147425484eb0ade0b343ae4023836e094401681cd01a2) (ReplayFast.packedGroup 5 0x165405185930ab62c9a003c0030ece0004010802500fe0f041e4836106ba001c35586ad0d621a8433180090016000c3b38001047600aa005ce3d0af600ea004c763004200ac217843f00761d8413980f904aa06ac1e785d9001e0bf433a87310cf601340e08d21008e047c08e83ad0d16006c0054007804200941ae876306a200ac0018767000e024c21f87690ec212042d6400780061d9c0008021004a0d743b18351059e001c2408021004a0d743b1835100061d9c0158001059e001c3b485990026114a003c01f000e1fec23981208003002433b80170cda000438d80030ece1d3c010802b004a0d441ae876301fe11e43b484550126004a00bc07f00061d9c00082f5001219bc32f86730d4218dc33b871b0e9e06bc15f802100560ec43988505013a19ec00687611c7a03e408180af16da0614135805700aa326c08a81168013000438d874f00061d9c0d48ba70ed20a5c00f4001804200040044013879a0f3c31c8760801f1d8471e8410800301fc010802506ba1d8c3a781af005600043b484810b320a9a006c29b03322fe2001c07f0c0a15bc012802b0042000c1ae81250166003c17682eb00b20ea458984cb09e200343b4400f804a00841ae8397072a01e4239848b09121c6c3b481a71bc6018c3a4868d199a003617a820a80070084015800d1ba21cc428282c50ec60094302856f001e1d3c72e800300261da42cc801704da1d0c2aa80530bfd005e015800f0e9e00340108305002d000e2b7800d001e1d3c72e802100563744398809d060a1d8c38d81a702360bd4001801784e2131a001c26d00061d0a007c021005600346e882cf002d00363b1802100560f041e4856f0ec2003416787bb079e003c00b867507620bf41a8840f0d6a1a9c38d867900020b5c3b4400f879e154c35586ad0d42198c2098901081e060c17e86750cfa0834398400d8e9e1d843b1802b004a18142b783cf001a14fc6f187690c1e004c3ea871b0e9211e424e85030a3e14cc5a5400d8ade1eec3a787610aa61d8c01580250c0a003c009800d0ed1004e1588695091e0f9c2cf800118b20e52007c56f0f761d842a987630c0a1c6c23c800f0ed2004c359849d0d56147c2bc40138ec21d8c1e7856f0f761d3c3a485d70faa036c2228b40801f154c302800d82fe376a002c0f10dbd000600682b10c1e06c400083e70f5e354c40e885308d2003c035844d1591000600681b1056223540d980051606126c2cf8013003206dc04780010412048c4984019803e316439540138562315c24d81b10c1e06cc5f0807302e50036009800d0041004e40380a517e5003600b8aa703ae00b400682471b65)) (q (ReplayFast.packedGroup 3 0xc3b380250056008400383b1001a1cc41628505001210bc04987690c020004002812d00161d0c3b0812501f624241e682fd075e0d240c982eb0021002e03f80030ece00ac0108007001a0ec439882c50a0a002421780930ed2180400080050ec21d0c2ac86a30d42198c3248bdb0b3607842d78748800b1d843a185590ec600ec2cc8336800301fc001876700560084003800d0ec2002407c81ab01261da4300800107621cc404e82c5004a09cc412853f0016070410686650cc2061435b81131bb61d8c007824d151e2acc2388c31099a2e6c2458004801f07443f9400b857623a2004c0030ece000401582770c26) (ReplayFast.packedGroup 0 0x2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23363 : (runProg 6 (evenMask 217) (s23363,get4 s23363 0) p23363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h54 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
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
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4405 u26 26) u48 48) u90 90) u112 112)
  have u81 := (R (R (R (R Z4406 u26 26) u48 48) u90 90) u112 112)
  have u33 := (R (R (R (R Z4407 u26 26) u48 48) u90 90) u112 112)
  have u97 := (R (R (R (R Z4408 u26 26) u48 48) u90 90) u112 112)
  have u12 := (R (R (R (R (R Z4975 u26 26) u48 48) u76 76) u90 90) u112 112)
  have u22 := (R (R (R (R (R Z5336 u26 26) u48 48) u86 86) u90 90) u112 112)
  have u42 := (R (R (R (R (R Z5568 u26 26) u48 48) u90 90) u106 106) u112 112)
  have good : Claims4 f s23363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6050,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),Z7117,(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,(R u42 Z2152 42),(R u63 Z3266 63)⟩,⟨⟨Z269,Z6434,Z269,Z269⟩,⟨Z1480,(R (R Z7351 u54 54) u118 118),Z1480,Z1480⟩,(R u42 Z2365 42),Z3641⟩,⟨⟨(R u79 Z555 79),(R Z6691 u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1788 u33 33),(R (R Z7728 u54 54) u118 118),(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R Z2750 u118 118),Z4870⟩,⟨⟨(R u15 Z734 15),(R Z6869 u68 68),(R u15 Z734 15),(R u15 Z734 15)⟩,Z1931,Z3100,(R (R Z5721 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6096 u54 54) u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,Z7151,Z1181,Z1181⟩,Z2229,Z3325⟩,⟨⟨(R u15 Z317 15),Z6530,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u22 Z1509 22),(R (R Z7451 u54 54) u118 118),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u63 (R u15 Z2421 15) 63),Z3719⟩,⟨⟨(R u15 Z634 15),(R Z6720 u68 68),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1821,(R (R Z7761 u54 54) u118 118),Z1821,Z1821⟩,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z5153 u48 48) u112 112)⟩,⟨⟨(R u79 Z755 79),(R (R Z6899 u54 54) u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u40 Z1978 40),(R u127 Z3152 127),Z5802⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6158 u116 116),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z7186 u54 54) u118 118),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R (R Z2289 u106 106) u112 112),Z3456⟩,⟨⟨(R u88 Z382 88),(R Z6591 u116 116),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7642,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2543 49),Z3830⟩,⟨⟨Z692,(R Z6755 u68 68),Z692,Z692⟩,⟨(R u40 Z1837 40),(R (R Z7835 u54 54) u118 118),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u42 Z2977 42),(R (R Z5516 u26 26) u90 90)⟩,⟨⟨Z917,Z6988,Z917,Z917⟩,(R u40 Z2040 40),Z3216,(R (R Z5865 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6264,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1389,Z7279,Z1389,Z1389⟩,Z2330,Z3538⟩,⟨⟨Z455,Z6658,Z455,Z455⟩,⟨(R u88 Z1650 88),(R (R (R Z7685 u54 54) u116 116) u118 118),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u113 Z2633 113),Z3883⟩,⟨⟨Z712,(R Z6829 u68 68),Z712,Z712⟩,Z1901,(R u127 Z3051 127),(R (R (R (R Z5573 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z1023,Z7047,Z1023,Z1023⟩,(R Z2135 u97 97),(R u127 Z3249 127),(R Z6011 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6066,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1151 u24 24),(R Z7125 u116 116),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u42 Z2156 42),(R u63 Z3273 63)⟩,⟨⟨Z284,Z6458,Z284,Z284⟩,⟨Z1491,Z7361,Z1491,Z1491⟩,Z2382,Z3649⟩,⟨⟨(R u12 Z579 12),Z6700,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1798,(R (R Z7732 u54 54) u118 118),Z1798,Z1798⟩,(R u127 Z2834 127),Z4878⟩,⟨⟨(R u79 Z743 79),(R Z6874 u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u40 Z1939 40),Z3110,(R (R Z5743 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6118,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1216 88),(R (R Z7161 u54 54) u118 118),(R u88 Z1216 88),(R u88 Z1216 88)⟩,Z2238,Z3353⟩,⟨⟨(R u79 Z334 79),Z6551,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1516,(R (R Z7484 u54 54) u118 118),Z1516,Z1516⟩,(R u49 Z2509 49),Z3735⟩,⟨⟨(R u79 Z648 79),(R Z6730 u68 68),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 Z1825 40),Z7765,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u49 Z2932 49),(R (R Z5183 u48 48) u112 112)⟩,⟨⟨(R u15 Z761 15),Z6913,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2019,(R u127 Z3163 127),(R (R Z5812 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6168,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1287 u81 81),(R (R Z7236 u54 54) u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3465⟩,⟨⟨(R u1 Z414 1),Z6600,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7649 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2550 49),Z3861⟩,⟨⟨Z696,(R Z6767 u68 68),Z696,Z696⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z7839,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,(R Z3013 u90 90),(R (R (R (R Z5528 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u84 Z948 84),(R (R Z7007 u54 54) u118 118),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u40 Z2049 40),(R Z3225 u118 118),(R Z5943 u116 116)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6287 u54 54) u118 118),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1394,(R (R Z7288 u54 54) u118 118),Z1394,Z1394⟩,Z2342,Z3561⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z6667 u54 54) u118 118),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1735 u33 33),Z7693,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R Z2645 u116 116),(R (R Z4764 u48 48) u112 112)⟩,⟨⟨Z716,(R (R Z6836 u68 68) u116 116),Z716,Z716⟩,Z1912,(R u127 Z3062 127),(R (R (R (R Z5583 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z1065,Z7057,Z1065,Z1065⟩,(R u42 Z2140 42),(R u127 Z3253 127),(R (R Z6019 u68 68) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6082,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1158 88),Z7131,(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2211,(R u127 Z3295 127)⟩,⟨⟨(R Z294 u86 86),Z6480,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1496,(R (R Z7390 u54 54) u118 118),Z1496,Z1496⟩,(R (R Z2395 u106 106) u112 112),Z3665⟩,⟨⟨(R u12 Z588 12),(R Z6706 u116 116),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1809,(R (R Z7746 u54 54) u118 118),Z1809,Z1809⟩,(R u127 Z2846 127),(R (R Z4898 u48 48) u112 112)⟩,⟨⟨(R u79 Z747 79),(R Z6880 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,Z1959,(R Z3119 u116 116),(R (R Z5757 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6140,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z7167 u116 116),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R u42 Z2245 42),Z3375⟩,⟨⟨(R u79 Z343 79),(R Z6559 u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1542,(R (R (R Z7630 u54 54) u116 116) u118 118),Z1542,Z1542⟩,(R u113 Z2525 113),Z3741⟩,⟨⟨(R u79 Z659 79),(R Z6738 u68 68),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 Z1829 40),(R (R Z7774 u54 54) u118 118),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u113 Z2947 113),(R (R (R (R Z5427 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z786 79),(R (R Z6930 u54 54) u118 118),(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2027 u104 104),Z3177,(R (R Z5832 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,(R (R Z7246 u54 54) u118 118),Z1369,Z1369⟩,Z2313,Z3495⟩,⟨⟨(R u65 Z437 65),Z6616,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1627 u24 24),(R (R Z7658 u54 54) u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2577 113),Z3868⟩,⟨⟨Z704,(R (R (R Z6791 u54 54) u68 68) u118 118),Z704,Z704⟩,⟨Z1871,(R (R Z7844 u54 54) u118 118),Z1871,Z1871⟩,(R (R Z3017 u90 90) u106 106),(R (R Z5540 u26 26) u90 90)⟩,⟨⟨(R u84 Z952 84),(R (R Z7029 u54 54) u118 118),(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2109 u33 33),(R Z3229 u118 118),(R Z5962 u68 68)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6318,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1425 84),(R (R Z7292 u54 54) u118 118),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2347,Z3615⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z6674,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1757,(R Z7702 u116 116),Z1757,Z1757⟩,(R Z2673 u20 20),(R (R Z4816 u26 26) u90 90)⟩,⟨⟨Z720,(R Z6843 u68 68),Z720,Z720⟩,(R Z1920 u97 97),Z3085,Z5652⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z7067,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R u42 Z2144 42),(R u127 Z3257 127),(R Z6026 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6088,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 Z1165 88),(R (R Z7135 u54 54) u118 118),(R u88 Z1165 88),(R u88 Z1165 88)⟩,Z2218,Z3317⟩,⟨⟨(R Z298 u86 86),Z6490,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u22 Z1502 22),(R (R Z7432 u54 54) u118 118),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R (R Z2400 u106 106) u112 112),Z3696⟩,⟨⟨(R u15 Z621 15),(R Z6713 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1815 u97 97),(R (R Z7757 u54 54) u118 118),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u127 Z2852 127),(R (R Z5106 u26 26) u90 90)⟩,⟨⟨(R u79 Z751 79),Z6884,(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R Z1974 u104 104) u118 118),(R u63 Z3127 63),(R (R Z5783 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6152,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1273,(R (R Z7172 u54 54) u118 118),Z1273,Z1273⟩,(R u42 (R u12 Z2257 12) 42),Z3437⟩,⟨⟨Z353,Z6568,Z353,Z353⟩,⟨(R Z1550 u86 86),Z7638,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u113 Z2531 113),Z3793⟩,⟨⟨Z688,(R Z6747 u68 68),Z688,Z688⟩,⟨Z1833,(R (R Z7810 u54 54) u118 118),Z1833,Z1833⟩,(R u113 Z2956 113),(R (R Z5504 u48 48) u112 112)⟩,⟨⟨Z864,Z6978,Z864,Z864⟩,(R u40 Z2033 40),(R Z3201 u54 54),(R (R Z5857 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z6227 u54 54) u118 118),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1377,Z7256,Z1377,Z1377⟩,Z2319,Z3527⟩,⟨⟨(R u65 Z447 65),Z6626,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1631 u24 24),Z7677,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u49 Z2597 49),Z3878⟩,⟨⟨Z708,(R Z6820 u68 68),Z708,Z708⟩,⟨(R Z1894 u33 33),(R (R (R Z7849 u54 54) u116 116) u118 118),(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R u63 Z3037 63),(R (R Z5553 u26 26) u90 90)⟩,⟨⟨(R u84 Z998 84),(R (R Z7036 u54 54) u118 118),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R Z2130 u97 97) u106 106),(R u63 Z3241 63),(R Z5992 u68 68)⟩⟩,⟨⟨⟨Z247,(R (R Z6343 u54 54) u118 118),Z247,Z247⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z7341 u54 54) u118 118),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u42 Z2355 42),Z3619⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z6683 u54 54) u118 118),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1762 u97 97) u106 106),Z7723,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u113 Z2739 113),(R (R Z4855 u48 48) u112 112)⟩,⟨⟨(R u15 Z726 15),(R Z6851 u68 68),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u40 Z1925 40),Z3092,Z5679⟩,⟨⟨(R u22 Z1082 22),Z7112,(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u42 Z2148 42),(R u127 Z3261 127),Z6034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6052,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),Z7118,(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,(R u42 Z2153 42),(R u63 Z3268 63)⟩,⟨⟨Z275,Z6436,Z275,Z275⟩,⟨Z1481,Z7352,Z1481,Z1481⟩,(R u42 Z2366 42),Z3642⟩,⟨⟨(R u79 Z556 79),(R (R Z6695 u54 54) u118 118),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1789 u33 33),Z7729,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2806,Z4871⟩,⟨⟨(R u15 Z735 15),(R Z6870 u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,Z1933,Z3101,Z5724⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6098,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z7158,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,Z2230,Z3327⟩,⟨⟨(R u15 Z320 15),Z6535,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1510,(R (R Z7459 u54 54) u118 118),Z1510,Z1510⟩,(R u127 (R u79 Z2443 79) 127),Z3721⟩,⟨⟨(R u79 Z645 79),(R Z6721 u68 68),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1822,Z7762,Z1822,Z1822⟩,Z2912,(R (R Z5161 u48 48) u112 112)⟩,⟨⟨(R u79 Z757 79),Z6900,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u40 Z1980 40),(R u127 Z3153 127),(R (R Z5803 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6163 u54 54) u118 118),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z7190,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3458⟩,⟨⟨(R u88 Z393 88),(R (R Z6594 u54 54) u118 118),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7646,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2544 49),Z3854⟩,⟨⟨Z693,(R (R Z6761 u68 68) u116 116),Z693,Z693⟩,⟨Z1838,Z7836,Z1838,Z1838⟩,Z2992,(R (R (R (R Z5517 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z937,(R (R Z6990 u54 54) u118 118),Z937,Z937⟩,(R u40 Z2042 40),Z3219,(R (R Z5869 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6272,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1390,(R (R Z7281 u54 54) u118 118),Z1390,Z1390⟩,Z2338,Z3540⟩,⟨⟨Z459,Z6659,Z459,Z459⟩,⟨Z1655,(R (R Z7687 u54 54) u118 118),Z1655,Z1655⟩,(R u113 Z2634 113),Z3885⟩,⟨⟨Z713,(R Z6830 u68 68),Z713,Z713⟩,Z1905,(R u127 Z3056 127),(R (R (R (R Z5577 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u22 Z1025 22),Z7049,(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u42 Z2137 42),(R u127 Z3250 127),(R Z6014 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6070,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1153 u24 24),(R (R Z7126 u54 54) u118 118),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2189,(R u127 Z3291 127)⟩,⟨⟨Z286,Z6470,Z286,Z286⟩,⟨Z1493,(R (R Z7368 u54 54) u118 118),Z1493,Z1493⟩,Z2383,Z3651⟩,⟨⟨(R u12 Z580 12),(R (R (R Z6702 u54 54) u116 116) u118 118),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1799,Z7736,Z1799,Z1799⟩,(R u127 Z2837 127),(R (R Z4879 u48 48) u112 112)⟩,⟨⟨(R u79 Z744 79),(R (R Z6875 u68 68) u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,Z1942,Z3113,(R (R Z5747 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6132,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z7162,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,Z2240,Z3357⟩,⟨⟨(R u79 Z335 79),Z6552,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u22 Z1520 22),(R (R (R Z7486 u54 54) u116 116) u118 118),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u49 Z2514 49),Z3737⟩,⟨⟨(R u79 Z656 79),(R Z6731 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1826,(R (R (R Z7766 u54 54) u116 116) u118 118),Z1826,Z1826⟩,(R u113 Z2940 113),(R (R Z5187 u48 48) u112 112)⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z6915 u54 54) u118 118),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,Z2022,(R u127 Z3164 127),(R (R Z5813 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6194,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,Z7238,Z1341,Z1341⟩,Z2295,Z3467⟩,⟨⟨(R u1 Z415 1),Z6608,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7650 u54 54) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2551 49),Z3863⟩,⟨⟨Z697,(R (R (R Z6777 u54 54) u68 68) u118 118),Z697,Z697⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R (R Z7840 u54 54) u116 116) u118 118),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,(R (R Z3014 u90 90) u106 106),(R (R Z5532 u26 26) u90 90)⟩,⟨⟨(R u84 Z949 84),(R (R Z7014 u54 54) u118 118),(R u84 Z949 84),(R u84 Z949 84)⟩,(R (R u40 Z2052 40) u48 48),Z3226,(R (R Z5947 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6288 u54 54) u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u12 Z1400 12),Z7289,(R u12 Z1400 12),(R u12 Z1400 12)⟩,Z2343,Z3575⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z6668 u54 54) u118 118),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1750,(R Z7694 u116 116),Z1750,Z1750⟩,(R Z2670 u20 20),Z4808⟩,⟨⟨Z717,(R (R (R Z6837 u54 54) u68 68) u118 118),Z717,Z717⟩,Z1913,(R u127 Z3063 127),(R (R Z5613 u48 48) u112 112)⟩,⟨⟨Z1069,Z7058,Z1069,Z1069⟩,(R u42 Z2141 42),(R u127 Z3254 127),(R (R (R Z6022 u54 54) u68 68) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6083,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1159 88),Z7132,(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2212,(R u127 Z3297 127)⟩,⟨⟨Z295,(R Z6482 u116 116),Z295,Z295⟩,⟨Z1497,(R (R Z7393 u54 54) u118 118),Z1497,Z1497⟩,(R (R Z2396 u106 106) u112 112),Z3689⟩,⟨⟨Z618,(R (R Z6710 u54 54) u118 118),Z618,Z618⟩,⟨(R Z1812 u97 97),Z7754,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u127 Z2847 127),(R (R Z4899 u48 48) u112 112)⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z6881 u54 54) u68 68) u116 116) u118 118),(R u79 Z748 79),(R u79 Z748 79)⟩,Z1968,(R Z3121 u116 116),(R (R Z5764 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6146,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,(R (R Z7168 u54 54) u118 118),Z1235,Z1235⟩,(R u42 (R u12 Z2246 12) 42),Z3380⟩,⟨⟨(R u79 Z344 79),(R (R Z6562 u54 54) u118 118),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z7632 u54 54) u118 118),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u113 Z2526 113),Z3756⟩,⟨⟨(R u79 Z660 79),(R Z6742 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1830 40),(R Z7788 u116 116),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u113 Z2952 113),(R (R Z5469 u48 48) u112 112)⟩,⟨⟨(R u79 Z787 79),Z6942,(R u79 Z787 79),(R u79 Z787 79)⟩,(R Z2028 u104 104),Z3196,(R (R Z5833 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z6220,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1370,Z7251,Z1370,Z1370⟩,Z2316,Z3496⟩,⟨⟨(R u65 Z440 65),(R (R Z6622 u54 54) u118 118),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1628 u24 24),(R (R Z7665 u54 54) u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R (R Z2593 u116 116) u118 118),Z3874⟩,⟨⟨Z705,(R (R (R Z6816 u54 54) u68 68) u118 118),Z705,Z705⟩,⟨Z1887,Z7845,Z1887,Z1887⟩,(R u63 Z3024 63),(R (R Z5542 u26 26) u90 90)⟩,⟨⟨(R u84 Z953 84),(R (R Z7032 u54 54) u118 118),(R u84 Z953 84),(R u84 Z953 84)⟩,Z2121,(R u63 Z3233 63),(R Z5968 u68 68)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6331,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1427,(R (R Z7305 u54 54) u118 118),Z1427,Z1427⟩,Z2348,Z3616⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z6675,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z7703 u54 54) u118 118),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,Z2700,(R (R Z4817 u26 26) u90 90)⟩,⟨⟨Z721,(R (R Z6845 u68 68) u116 116),Z721,Z721⟩,(R Z1922 u97 97),Z3086,Z5654⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R (R Z7080 u54 54) u118 118),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R u42 Z2145 42),(R u127 Z3258 127),(R Z6028 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6090 u116 116),Z35,Z35⟩,⟨Z1167,Z7136,Z1167,Z1167⟩,Z2219,Z3318⟩,⟨⟨(R Z299 u86 86),Z6510,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1503,Z7440,Z1503,Z1503⟩,Z2401,Z3697⟩,⟨⟨(R u15 Z622 15),(R Z6714 u68 68),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1817 u97 97),Z7758,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2855,(R (R (R (R Z5111 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z752 79),Z6891,(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z1975 u118 118),(R u63 Z3128 63),(R (R Z5784 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6154,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1274,Z7177,Z1274,Z1274⟩,(R u42 (R u12 Z2258 12) 42),Z3452⟩,⟨⟨(R u40 Z360 40),Z6578,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R Z1551 u86 86) u90 90),Z7639,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u113 Z2534 113),Z3794⟩,⟨⟨Z689,(R Z6748 u68 68),Z689,Z689⟩,⟨Z1834,(R (R Z7813 u54 54) u118 118),Z1834,Z1834⟩,(R u113 Z2958 113),(R (R Z5509 u26 26) u90 90)⟩,⟨⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R Z6979 u116 116),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,(R u40 Z2034 40),Z3209,(R (R Z5858 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6228 u54 54) u118 118),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1381,(R (R Z7263 u54 54) u118 118),Z1381,Z1381⟩,Z2326,Z3528⟩,⟨⟨(R u65 Z449 65),Z6628,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u88 Z1643 88),(R (R Z7680 u54 54) u118 118),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u49 Z2598 49),Z3879⟩,⟨⟨Z709,(R Z6825 u68 68),Z709,Z709⟩,⟨(R Z1897 u33 33),(R Z7850 u116 116),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u127 Z3045 127),(R (R (R (R Z5555 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z7038,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,(R (R Z2131 u97 97) u106 106),(R u63 Z3242 63),(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R (R Z6344 u54 54) u118 118),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1447,Z7343,Z1447,Z1447⟩,Z2356,Z3620⟩,⟨⟨(R u15 Z531 15),(R (R Z6684 u54 54) u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z7724 u116 116),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u113 Z2743 113),Z4863⟩,⟨⟨(R u15 Z728 15),(R (R Z6853 u68 68) u116 116),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u40 Z1926 40),Z3094,(R (R Z5694 u48 48) u112 112)⟩,⟨⟨(R u22 Z1084 22),Z7113,(R u22 Z1084 22),(R u22 Z1084 22)⟩,(R u42 Z2149 42),(R u127 Z3263 127),Z6036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6054,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,Z7123,Z1129,Z1129⟩,(R u42 Z2154 42),(R u63 Z3269 63)⟩,⟨⟨Z277,(R (R Z6442 u54 54) u118 118),Z277,Z277⟩,⟨Z1482,Z7356,Z1482,Z1482⟩,(R u42 Z2367 42),Z3644⟩,⟨⟨(R u79 Z557 79),(R (R Z6696 u54 54) u118 118),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1796,(R (R (R Z7730 u54 54) u116 116) u118 118),Z1796,Z1796⟩,(R u63 Z2815 63),(R (R Z4872 u48 48) u112 112)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z6872 u54 54) u68 68) u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u40 Z1935 40),Z3107,(R (R Z5728 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6100,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z7159,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,Z2236,Z3351⟩,⟨⟨(R u79 Z328 79),Z6540,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1514 22),(R (R Z7477 u54 54) u118 118),(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R u127 (R u79 Z2446 79) 127),Z3722⟩,⟨⟨(R u79 Z646 79),(R Z6727 u68 68),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 Z1823 40),(R Z7763 u116 116),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u49 Z2920 49),(R (R Z5168 u48 48) u112 112)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z6907,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,Z2015,(R u127 Z3154 127),(R (R Z5807 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6164 u54 54) u118 118),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z7198,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3462⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z6595 u54 54) u118 118),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7647,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2545 49),Z3859⟩,⟨⟨Z694,(R (R (R Z6762 u54 54) u68 68) u118 118),Z694,Z694⟩,⟨Z1846,(R Z7837 u116 116),Z1846,Z1846⟩,Z3002,(R (R Z5519 u26 26) u90 90)⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z6997,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,(R u40 Z2043 40),Z3222,(R (R Z5870 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6280,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1392,Z7282,Z1392,Z1392⟩,Z2340,Z3542⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R Z6663 u116 116),(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨Z1712,Z7691,Z1712,Z1712⟩,(R u113 Z2635 113),(R (R Z4754 u26 26) u90 90)⟩,⟨⟨Z714,(R Z6834 u68 68),Z714,Z714⟩,Z1906,(R u127 Z3057 127),(R (R (R (R Z5581 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z1063,(R (R Z7051 u54 54) u118 118),Z1063,Z1063⟩,(R u42 Z2138 42),(R u127 Z3251 127),(R Z6016 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6072,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1154 u24 24),Z7127,(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2191,(R u127 Z3292 127)⟩,⟨⟨Z288,Z6472,Z288,Z288⟩,⟨Z1494,(R (R Z7386 u54 54) u118 118),Z1494,Z1494⟩,Z2384,Z3661⟩,⟨⟨(R u12 Z585 12),(R (R (R Z6703 u54 54) u116 116) u118 118),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1800,(R Z7738 u116 116),Z1800,Z1800⟩,(R u127 Z2840 127),(R (R Z4890 u48 48) u112 112)⟩,⟨⟨(R u79 Z745 79),(R (R (R Z6876 u54 54) u68 68) u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,Z1955,Z3116,(R (R Z5748 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6136,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z7163,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,Z2241,Z3359⟩,⟨⟨(R u79 Z340 79),Z6555,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1530,(R (R Z7488 u54 54) u118 118),Z1530,Z1530⟩,(R u49 Z2515 49),Z3738⟩,⟨⟨(R u79 Z657 79),(R Z6736 u68 68),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1827,(R Z7767 u116 116),Z1827,Z1827⟩,(R u113 Z2943 113),(R (R Z5189 u48 48) u112 112)⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z6920,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,(R Z2024 u104 104),(R u127 Z3165 127),(R (R Z5824 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6196,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,Z7243,Z1343,Z1343⟩,Z2300,Z3488⟩,⟨⟨(R u1 Z426 1),Z6611,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7651,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2575 113),Z3864⟩,⟨⟨Z702,(R Z6783 u68 68),Z702,Z702⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z7841 u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,(R (R Z3015 u90 90) u106 106),(R (R Z5533 u26 26) u90 90)⟩,⟨⟨(R u84 Z950 84),(R (R Z7025 u54 54) u118 118),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2083,(R Z3227 u118 118),(R Z5954 u68 68)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6292,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u12 Z1404 12),(R (R (R Z7290 u54 54) u116 116) u118 118),(R u12 Z1404 12),(R u12 Z1404 12)⟩,Z2344,Z3613⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z6670,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1751,(R (R Z7695 u54 54) u118 118),Z1751,Z1751⟩,(R Z2671 u20 20),(R (R Z4809 u48 48) u112 112)⟩,⟨⟨Z718,(R Z6839 u68 68),Z718,Z718⟩,(R Z1918 u97 97),Z3068,(R (R Z5621 u48 48) u112 112)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z7062,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u42 Z2142 42),(R u127 Z3255 127),(R (R (R Z6023 u54 54) u68 68) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6084,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1161 88),Z7133,(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2214,(R u127 Z3299 127)⟩,⟨⟨(R Z296 u86 86),(R (R Z6486 u54 54) u118 118),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1499,(R (R (R Z7395 u54 54) u116 116) u118 118),Z1499,Z1499⟩,(R (R Z2397 u106 106) u112 112),Z3690⟩,⟨⟨(R u15 Z619 15),(R (R Z6711 u54 54) u118 118),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1813 u97 97),Z7755,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u127 Z2849 127),(R (R Z4900 u48 48) u112 112)⟩,⟨⟨(R u79 Z749 79),(R (R Z6882 u68 68) u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R Z1971 u104 104) u118 118),(R Z3122 u116 116),(R (R Z5775 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6148,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1259 u17 17) u26 26),Z7169,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u12 Z2251 12),Z3395⟩,⟨⟨(R u79 Z346 79),(R (R Z6563 u54 54) u118 118),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z7633,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u113 Z2527 113),Z3763⟩,⟨⟨Z669,(R Z6744 u68 68),Z669,Z669⟩,⟨(R u40 Z1831 40),(R (R Z7792 u54 54) u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u113 Z2953 113),(R (R Z5477 u48 48) u112 112)⟩,⟨⟨(R u79 Z792 79),(R (R Z6944 u54 54) u118 118),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2029,(R Z3198 u54 54),(R (R Z5834 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z6222 u116 116),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1371,(R Z7254 u116 116),Z1371,Z1371⟩,Z2317,Z3498⟩,⟨⟨(R u65 Z441 65),(R (R Z6623 u54 54) u118 118),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1629,Z7673,Z1629,Z1629⟩,Z2594,Z3875⟩,⟨⟨Z706,(R Z6818 u68 68),Z706,Z706⟩,⟨(R Z1892 u33 33),(R (R (R Z7846 u54 54) u116 116) u118 118),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u63 Z3025 63),(R (R (R (R Z5547 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R Z969 u81 81),(R (R (R Z7034 u54 54) u116 116) u118 118),(R Z969 u81 81),(R Z969 u81 81)⟩,Z2125,(R u63 Z3235 63),(R Z5970 u68 68)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6334,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1429 84),(R (R Z7330 u54 54) u118 118),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u42 Z2353 42),Z3617⟩,⟨⟨Z512,Z6676,Z512,Z512⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z7710 u54 54) u118 118),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R u49 Z2719 49),(R (R (R (R Z4822 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z722,(R (R (R Z6846 u54 54) u68 68) u118 118),Z722,Z722⟩,(R Z1923 u97 97),Z3087,(R (R Z5659 u48 48) u112 112)⟩,⟨⟨(R Z1075 u81 81),(R (R Z7105 u54 54) u118 118),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u42 Z2146 42),(R u127 Z3259 127),Z6030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6094 u54 54) u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1168,(R (R Z7143 u54 54) u118 118),Z1168,Z1168⟩,Z2223,Z3319⟩,⟨⟨(R u15 Z308 15),(R (R Z6526 u54 54) u118 118),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1504,(R (R Z7442 u54 54) u118 118),Z1504,Z1504⟩,(R u63 (R u15 Z2417 15) 63),Z3701⟩,⟨⟨(R u15 Z631 15),(R Z6715 u68 68),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1818,Z7759,Z1818,Z1818⟩,Z2859,(R (R Z5134 u48 48) u112 112)⟩,⟨⟨(R u79 Z753 79),Z6896,(R u79 Z753 79),(R u79 Z753 79)⟩,(R (R Z1976 u104 104) u118 118),(R u63 Z3140 63),(R (R Z5785 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z6155,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1277,Z7180,Z1277,Z1277⟩,(R u12 Z2262 12),Z3454⟩,⟨⟨(R u40 Z366 40),Z6580,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z7640 u116 116),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3799⟩,⟨⟨Z690,(R Z6753 u68 68),Z690,Z690⟩,⟨(R u40 Z1835 40),(R (R (R Z7815 u54 54) u116 116) u118 118),(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2961,(R (R Z5510 u26 26) u90 90)⟩,⟨⟨(R u84 Z906 84),(R (R Z6980 u54 54) u118 118),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u40 Z2036 40),Z3210,(R (R Z5859 u48 48) u112 112)⟩⟩,⟨⟨⟨Z194,Z6232,Z194,Z194⟩,⟨Z1382,Z7264,Z1382,Z1382⟩,Z2327,Z3531⟩,⟨⟨(R u65 Z450 65),Z6655,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1645,(R (R Z7683 u54 54) u118 118),Z1645,Z1645⟩,(R u49 Z2610 49),Z3881⟩,⟨⟨Z710,(R (R Z6826 u68 68) u116 116),Z710,Z710⟩,⟨Z1899,(R (R Z7851 u54 54) u118 118),Z1899,Z1899⟩,(R u127 Z3049 127),(R (R Z5558 u26 26) u90 90)⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),Z7042,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,(R (R Z2133 u97 97) u106 106),(R u63 Z3247 63),(R Z5998 u68 68)⟩⟩,⟨⟨⟨(R u22 Z263 22),Z6346,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1478,Z7344,Z1478,Z1478⟩,Z2357,Z3632⟩,⟨⟨(R u79 Z550 79),Z6688,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,(R (R Z7725 u54 54) u118 118),Z1765,Z1765⟩,(R u113 Z2744 113),(R (R Z4864 u48 48) u112 112)⟩,⟨⟨(R u15 Z730 15),(R (R (R Z6854 u54 54) u68 68) u118 118),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u40 Z1928 40),Z3095,(R (R Z5704 u48 48) u112 112)⟩,⟨⟨(R u22 Z1093 22),Z7114,(R u22 Z1093 22),(R u22 Z1093 22)⟩,(R u42 Z2150 42),Z3264,Z6040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6056,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1150 u24 24),Z7124,(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R u42 Z2155 42),(R u63 Z3271 63)⟩,⟨⟨Z282,Z6446,Z282,Z282⟩,⟨Z1490,(R (R Z7360 u54 54) u118 118),Z1490,Z1490⟩,Z2368,Z3645⟩,⟨⟨(R Z562 u76 76),Z6698,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1797,(R Z7731 u116 116),Z1797,Z1797⟩,(R u63 Z2826 63),Z4877⟩,⟨⟨(R u79 Z742 79),(R Z6873 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u40 Z1937 40),Z3109,(R (R Z5739 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6110,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z7160 u116 116),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,Z2237,Z3352⟩,⟨⟨(R u79 Z331 79),Z6548,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u22 Z1515 22),(R (R Z7481 u54 54) u118 118),(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u127 (R u79 Z2447 79) 127),Z3724⟩,⟨⟨(R u79 Z647 79),(R (R (R Z6729 u54 54) u68 68) u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 Z1824 40),(R (R Z7764 u54 54) u118 118),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u49 Z2921 49),(R (R Z5179 u48 48) u112 112)⟩,⟨⟨(R u15 Z760 15),Z6908,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2016,(R u127 Z3162 127),(R (R Z5811 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6166,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z7200 u54 54) u118 118),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R (R Z2293 u76 76) u112 112),Z3463⟩,⟨⟨Z406,(R (R Z6596 u54 54) u118 118),Z406,Z406⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7648,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2549 49),Z3860⟩,⟨⟨Z695,(R Z6763 u68 68),Z695,Z695⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z7838 u54 54) u118 118),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R Z3012 u106 106),(R (R Z5522 u26 26) u90 90)⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R Z6999 u54 54) u118 118),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,(R u40 Z2046 40),(R Z3224 u118 118),(R (R Z5871 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6286 u54 54) u118 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1393,(R (R Z7285 u54 54) u118 118),Z1393,Z1393⟩,Z2341,Z3553⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R (R Z6666 u54 54) u118 118),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u42 Z1723 42),Z7692,(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u113 Z2636 113),Z4763⟩,⟨⟨Z715,(R Z6835 u68 68),Z715,Z715⟩,Z1911,(R u127 Z3061 127),(R (R (R (R Z5582 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z1064,Z7052,Z1064,Z1064⟩,(R u42 Z2139 42),(R u127 Z3252 127),(R (R Z6018 u68 68) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6080,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1156 88),Z7128,(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2210,(R u127 Z3294 127)⟩,⟨⟨Z291,Z6478,Z291,Z291⟩,⟨Z1495,Z7387,Z1495,Z1495⟩,Z2394,Z3663⟩,⟨⟨(R u12 Z587 12),(R (R (R Z6704 u54 54) u116 116) u118 118),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1808,Z7744,Z1808,Z1808⟩,(R u127 Z2841 127),(R (R Z4894 u48 48) u112 112)⟩,⟨⟨(R u79 Z746 79),(R (R (R Z6879 u54 54) u68 68) u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,Z1957,(R Z3118 u116 116),(R (R Z5749 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6138,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z7165 u54 54) u118 118),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,Z2242,Z3372⟩,⟨⟨(R u79 Z341 79),(R Z6558 u116 116),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1536,(R (R Z7595 u54 54) u118 118),Z1536,Z1536⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3739⟩,⟨⟨(R u79 Z658 79),(R Z6737 u68 68),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1828,(R (R Z7768 u54 54) u118 118),Z1828,Z1828⟩,(R u113 Z2946 113),(R (R Z5421 u26 26) u90 90)⟩,⟨⟨(R u15 Z766 15),Z6921,(R u15 Z766 15),(R u15 Z766 15)⟩,(R Z2025 u104 104),(R u127 Z3166 127),(R (R Z5828 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6202,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1364,Z7244,Z1364,Z1364⟩,Z2303,Z3489⟩,⟨⟨(R u65 Z434 65),Z6612,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1606,(R Z7657 u116 116),Z1606,Z1606⟩,(R u113 Z2576 113),Z3866⟩,⟨⟨Z703,(R (R Z6790 u68 68) u116 116),Z703,Z703⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z7842 u54 54) u118 118),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,(R (R Z3016 u90 90) u106 106),(R (R (R (R Z5538 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R u84 Z951 84),Z7027,(R u84 Z951 84),(R u84 Z951 84)⟩,(R u42 Z2084 42),(R Z3228 u118 118),(R Z5960 u68 68)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6310,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1413 12),(R Z7291 u116 116),(R u12 Z1413 12),(R u12 Z1413 12)⟩,Z2345,Z3614⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z6672,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1754,Z7696,Z1754,Z1754⟩,(R Z2672 u20 20),(R (R Z4815 u26 26) u90 90)⟩,⟨⟨Z719,(R Z6842 u68 68),Z719,Z719⟩,(R Z1919 u97 97),Z3071,(R (R Z5628 u48 48) u112 112)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R (R Z7066 u54 54) u118 118),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R u42 Z2143 42),(R u127 Z3256 127),(R (R (R Z6024 u54 54) u68 68) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6086,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1162 88),(R Z7134 u116 116),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2217,(R Z3316 u112 112)⟩,⟨⟨(R Z297 u86 86),(R (R Z6488 u54 54) u118 118),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1500,(R (R Z7397 u54 54) u118 118),Z1500,Z1500⟩,(R Z2398 u112 112),Z3694⟩,⟨⟨(R u15 Z620 15),(R (R Z6712 u54 54) u118 118),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1814 u97 97),(R Z7756 u116 116),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u127 Z2850 127),(R (R Z5105 u26 26) u90 90)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z6883 u54 54) u68 68) u118 118),(R u79 Z750 79),(R u79 Z750 79)⟩,(R (R Z1973 u104 104) u118 118),(R Z3123 u116 116),(R (R Z5779 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6150,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R (R Z7170 u54 54) u116 116) u118 118),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u12 Z2252 12),Z3434⟩,⟨⟨Z349,(R (R Z6564 u54 54) u118 118),Z349,Z349⟩,⟨(R Z1549 u90 90),Z7637,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u113 Z2530 113),Z3765⟩,⟨⟨Z671,(R (R (R Z6746 u54 54) u68 68) u118 118),Z671,Z671⟩,⟨Z1832,(R (R (R Z7794 u54 54) u116 116) u118 118),Z1832,Z1832⟩,(R u113 Z2955 113),(R (R Z5484 u48 48) u112 112)⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z6972,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u40 Z2031 40),Z3200,(R (R Z5853 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z6226 u54 54) u118 118),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1375,(R (R Z7255 u54 54) u118 118),Z1375,Z1375⟩,Z2318,Z3505⟩,⟨⟨(R u65 Z446 65),(R (R Z6624 u54 54) u118 118),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1630 u24 24),Z7674,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2595 49),Z3876⟩,⟨⟨Z707,(R Z6819 u68 68),Z707,Z707⟩,⟨(R Z1893 u33 33),(R (R Z7848 u54 54) u118 118),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u63 Z3035 63),(R (R Z5548 u26 26) u90 90)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z7035 u116 116),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,Z2128,(R u63 Z3239 63),(R Z5991 u68 68)⟩⟩,⟨⟨⟨Z244,(R (R Z6342 u54 54) u118 118),Z244,Z244⟩,⟨(R u84 Z1438 84),Z7332,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u42 Z2354 42),Z3618⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z6682 u54 54) u118 118),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1761 u97 97),(R (R Z7721 u54 54) u118 118),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2738 113),(R (R Z4825 u26 26) u90 90)⟩,⟨⟨Z723,(R Z6847 u68 68),Z723,Z723⟩,Z1924,Z3091,(R (R Z5668 u48 48) u112 112)⟩,⟨⟨(R u22 Z1081 22),Z7108,(R u22 Z1081 22),(R u22 Z1081 22)⟩,(R u42 Z2147 42),(R u127 Z3260 127),Z6032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6095 u54 54) u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1171,(R (R Z7150 u54 54) u118 118),Z1171,Z1171⟩,Z2224,Z3320⟩,⟨⟨(R u15 Z309 15),(R (R Z6528 u54 54) u118 118),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1508 22),(R Z7450 u116 116),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u63 (R u15 Z2420 15) 63),Z3718⟩,⟨⟨(R u15 Z633 15),(R Z6719 u68 68),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u40 Z1819 40),(R Z7760 u116 116),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u40 Z2865 40),(R (R Z5144 u48 48) u112 112)⟩,⟨⟨(R u79 Z754 79),(R Z6898 u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,Z1977,(R u127 Z3151 127),(R (R Z5792 u48 48) u112 112)⟩⟩,⟨⟨⟨Z88,Z6156,Z88,Z88⟩,⟨Z1280,Z7182,Z1280,Z1280⟩,Z2276,Z3455⟩,⟨⟨(R Z374 u24 24),Z6583,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7641 u54 54) u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2541,Z3800⟩,⟨⟨Z691,(R Z6754 u68 68),Z691,Z691⟩,⟨(R u40 Z1836 40),Z7833,(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2965,(R (R Z5515 u26 26) u90 90)⟩,⟨⟨(R (R (R Z915 u81 81) u86 86) u90 90),Z6987,(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,(R u40 Z2037 40),Z3215,(R (R Z5863 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6256,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1388,(R (R Z7270 u54 54) u118 118),Z1388,Z1388⟩,Z2329,Z3536⟩,⟨⟨(R u65 Z452 65),Z6656,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u88 Z1649 88),Z7684,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u113 Z2632 113),Z3882⟩,⟨⟨Z711,(R (R (R Z6827 u54 54) u68 68) u118 118),Z711,Z711⟩,⟨Z1900,(R (R (R Z7852 u54 54) u116 116) u118 118),Z1900,Z1900⟩,(R u127 Z3050 127),(R (R (R (R Z5562 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z7043,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,(R (R Z2134 u97 97) u106 106),(R u127 Z3248 127),(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R u22 Z267 22),Z6431,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1479,Z7348,Z1479,Z1479⟩,Z2358,Z3633⟩,⟨⟨(R u79 Z551 79),(R Z6690 u116 116),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1786 u33 33),Z7726,(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u113 Z2745 113),Z4868⟩,⟨⟨(R u15 Z731 15),(R (R (R Z6861 u54 54) u68 68) u118 118),(R u15 Z731 15),(R u15 Z731 15)⟩,Z1929,Z3097,(R (R Z5713 u48 48) u112 112)⟩,⟨⟨(R (R (R u22 Z1098 22) u24 24) u54 54),(R (R Z7116 u54 54) u118 118),(R (R (R u22 Z1098 22) u24 24) u54 54),(R (R (R u22 Z1098 22) u24 24) u54 54)⟩,(R u42 Z2151 42),(R u63 Z3265 63),Z6042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23363 ok23363)
