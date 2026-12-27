import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 1237135) (lf 7896071240443822080028) (lf 1237135) (lf 1237135)) (node (lf 120959836651660) (lf 12617244732) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194287) (lf 11408965674) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 3309929) (lf 5033517067) (lf 5033517067)) (node (lf 1433745) (lf 13422461000) (lf 1433745) (lf 1433745)) (node (lf 119311441748167) (lf 93461307228168) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 7305793462074738245692) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 85771570872336) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 131953475846228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 9395535884) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 134153975529546) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 119858847760408) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 119855089664084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 115458653700116) (lf 7852564549) (lf 7852564549)) (lf 3522833))) (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (node (lf 12953329821) (lf 105564793733166) (lf 12953329821) (lf 12953329821)) (node (lf 1728595) (lf 1062972120894373958) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 103366038880306) (lf 17248952557) (lf 17248952557))) (node (node (lf 1206980094371930122) (lf 3277173) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102816485367955) (lf 16643981396) (lf 102816485367955) (lf 102816485367955)) (node (lf 48934106603545) (lf 458760) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528305946681) (lf 134153036005436) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182981046451145187346) (lf 9664692240) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9224227823600260169882) (lf 1008906378532257846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 118756651761676) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 8117540285406610391122) (lf 2023615) (lf 2023615))) (node (node (lf 51129237020685) (lf 109959484866584) (lf 51129237020685) (lf 51129237020685)) (node (lf 7896134315035445444742) (lf 108864469516296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 93462246801444) (lf 66528037642343) (lf 66528037642343)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 1892527) (lf 14631207002) (lf 1892527) (lf 1892527)) (node (lf 1089990970752647314) (lf 852031) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 972880879511109688) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239499) (lf 3506557) (lf 3154239499) (lf 3154239499)) (node (lf 1098981675319574676) (lf 1008905284255219758) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526426767385) (lf 1062957271447273480) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056315) (lf 13154189380) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 963849493416689680) (lf 5838675991) (lf 5838675991)) (node (lf 103916332548252) (lf 105561438453824) (lf 103916332548252) (lf 103916332548252)) (node (lf 123709890961569) (lf 81370840072212) (lf 123709890961569) (lf 123709890961569)) (lf 17249018081)) (node (node (lf 121506840682637) (lf 136347764326424) (lf 121506840682637) (lf 121506840682637)) (node (lf 12101460469257547055112) (lf 9932627988) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040960235) (lf 1062952873400696868) (lf 16040960235) (lf 16040960235)) (lf 3408175))) (node (node (node (lf 40133315338247) (lf 3342685) (lf 40133315338247) (lf 40133315338247)) (node (lf 128655344099466) (lf 12482936890) (lf 128655344099466) (lf 128655344099466)) (node (lf 48933972254741) (lf 1099008066416705644) (lf 48933972254741) (lf 48933972254741)) (node (lf 136355885498596) (lf 14496235576) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 18143082815497) (lf 13422362691) (lf 18143082815497) (lf 18143082815497)) (node (lf 1107989974220161174) (lf 900825490670551104) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 50033349713947) (lf 851976) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926889558109) (lf 115462009143366) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 48932092846101) (lf 688152) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806492703664705568800) (lf 1008916276016054344) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 1098959680723943444) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 221199) (lf 7084333436405832597532) (lf 221199) (lf 221199)) (node (lf 13893197963) (lf 12819185706) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441600868458) (lf 15838576676) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3326265)))) (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 900805693018800156) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 13154115652) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 107763548586026) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 1581201) (lf 131954818023496) (lf 1581201) (lf 1581201)) (node (lf 119311441649815) (lf 294920) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 8117450201319434911804) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 12080775184) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 117659824783446) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 9395699724) (lf 53332555767837) (lf 53332555767837)) (node (lf 909407) (lf 129756465823826) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 12080611352) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 8265123247394833252438) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 129752305074196) (lf 15906676933) (lf 15906676933)) (lf 3293461))) (node (node (node (lf 1597587) (lf 3408207) (lf 1597587) (lf 1597587)) (node (lf 15101075617) (lf 119858445107246) (lf 15101075617) (lf 15101075617)) (node (lf 63227757748243) (lf 1004421477716131914) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255348851) (lf 111062620389426) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731940491) (lf 3375481) (lf 9731940491) (lf 9731940491)) (node (lf 133603213598867) (lf 136353804124246) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882121) (lf 882808885621522440) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950812216) (lf 972880880585080892) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516339626131) (lf 819734302656217104) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570860061) (lf 1008906380411404342) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 134149814779916) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 1062964968028962898) (lf 2105473) (lf 2105473))) (node (node (lf 85837127537679366701088780) (lf 119852807913496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1646665) (lf 1826824) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 103358120001572) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522847))) (node (node (node (lf 107762072780933) (lf 3539287) (lf 107762072780933) (lf 107762072780933)) (node (lf 126456052433030) (lf 1474684) (lf 126456052433030) (lf 126456052433030)) (node (lf 64327403610195) (lf 15838576703) (lf 64327403610195) (lf 64327403610195)) (node (lf 9224480056519836713138) (lf 1098981670956531768) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 9150449847353957941294) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 972886377069330440) (lf 123709622509769) (lf 123709622509769)) (node (lf 8255135803) (lf 8117513256112264724548) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 819740897712504856) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 8265069196502723313736) (lf 516155) (lf 516155)) (node (lf 9445746397716005191840) (lf 7453250299084138692628) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 17248821441)) (node (node (lf 121508719730837) (lf 102265050841116) (lf 121508719730837) (lf 121508719730837)) (node (lf 13490503876) (lf 122607492284452) (lf 13490503876) (lf 13490503876)) (node (lf 16040943819) (lf 972885277557686308) (lf 16040943819) (lf 16040943819)) (lf 3522863))) (node (node (node (lf 9740205138888510980100) (lf 3440993) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1360147564766552106) (lf 136351925076026) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 64327672045589) (lf 9395339272) (lf 64327672045589) (lf 64327672045589)) (node (lf 134706416615604) (lf 16375513144) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1224996691971768328) (lf 15033172003) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524816023577) (lf 1080969475765698624) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139091) (lf 990910671452045320) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 129755660517446) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84628054252200188107210772) (lf 16107044888) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 565315) (lf 1117005965339295822) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 8117414150532183326740) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 778263) (lf 864790094971142172) (lf 778263) (lf 778263)) (node (lf 8634058124478159274122) (lf 12819251250) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 115455700910116) (lf 16175177957) (lf 16175177957)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3260743) (lf 286731) (lf 286731)) (node (lf 6509830173) (lf 927827290783072284) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339913230) (lf 1062972120760156228) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 9002920928561263624234) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 3375473) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 117661569302606) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 129749620129800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 108864268189756) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 109960827043856) (lf 1220629) (lf 1220629)) (node (lf 138001394393243) (lf 123157382922336) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839366271999406669852) (lf 1098955282677432332) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105591) (lf 129756868477016) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 105558753935384) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 9150593986731289870426) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 9002956945263654748180) (lf 7449944167) (lf 7449944167)) (lf 3473689))) (node (node (node (lf 1409359877) (lf 3539279) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 11677958190) (lf 417827) (lf 417827)) (node (lf 102158438020455122562727954) (lf 14966997074) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332403) (lf 11946229810) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537279629) (lf 3539321) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376486105234) (lf 14630748250) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 66526963769429) (lf 972880879511109640) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775554777) (lf 1098981670956892220) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 98966516703378) (lf 9150449830861283524624) (lf 98966516703378) (lf 98966516703378)) (node (lf 1423205656265465884) (lf 8043681241621995257920) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1827023) (lf 9002983962463372509196) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 1062968266563846232) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386186389) (lf 1008923970718318616) (lf 103914386186389) (lf 103914386186389)) (node (lf 57730333745223) (lf 891817738975625228) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 118753161838628) (lf 1925227) (lf 1925227)) (lf 3260709))) (node (node (node (lf 4764803079) (lf 3293529) (lf 4764803079) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 12214501430) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995624981) (lf 16376127604) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 972885277557686328) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222795) (lf 3539327) (lf 11745222795) (lf 11745222795)) (node (lf 11437260579666835947542) (lf 1008901982364893230) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 123159866687688) (lf 1098987168514752520) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846250171) (lf 8117540277710028996676) (lf 16846250171) (lf 16846250171))) (node (node (lf 13745439023113) (lf 1116978477548142616) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564859) (lf 1117002666804412488) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 846758097833099284) (lf 876645) (lf 876645)) (lf 3195139)) (node (node (lf 8117414157133615939732) (lf 10469670940) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663051) (lf 516132) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1098986069003108388) (lf 15772246187) (lf 15772246187)) (lf 3277107))) (node (node (node (lf 1138699) (lf 3539297) (lf 1138699) (lf 1138699)) (node (lf 11745452175) (lf 12885590080) (lf 11745452175) (lf 11745452175)) (node (lf 102762974726248130400518164) (lf 846758097832804360) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147495) (lf 1062964968028782648) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 1080959575597277230) (lf 1204243) (lf 1204243)) (node (lf 1405189058732695576) (lf 109963243061320) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 8191345281055680184474) (lf 129749620686856) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 9002983994349209714758) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959660571) (lf 1080959575597105176) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 1008919574550937678) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 7969876226739257507860) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 1319063) (lf 1008905283047260188) (lf 1319063) (lf 1319063)) (node (lf 15906611403) (lf 516152) (lf 15906611403) (lf 15906611403)) (node (lf 7584211047) (lf 1062968266563715108) (lf 7584211047) (lf 7584211047)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 1138821) (lf 1138821)) (node (lf 4362346513) (lf 8265123215508996046876) (lf 4362346513) (lf 4362346513)) (node (lf 999912930287337614) (lf 13288333382) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723052) (lf 11409358890) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 15944059559941) (lf 3539313) (lf 15944059559941) (lf 15944059559941)) (node (lf 11289920815357025861650) (lf 14362001492) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777753) (lf 972870983906312200) (lf 1777753) (lf 1777753)) (node (lf 70926621122665) (lf 118759872987196) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 15944596496389) (lf 119856431841296) (lf 15944596496389) (lf 15944596496389)) (node (lf 7010609527555859234970) (lf 864791189650931766) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890977949) (lf 882782499758440460) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 134155183489116) (lf 2056431) (lf 2056431))) (node (node (lf 18143888187405) (lf 109956800512024) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023060679) (lf 1117024657305698416) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958119) (lf 990873288862040084) (lf 1958119) (lf 1958119)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3293523) (lf 2483134469) (lf 2483134469)) (node (lf 1315106069256880132) (lf 13423247432) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605092909203) (lf 14764703807) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 882808885621522488) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 3391869) (lf 1140973579) (lf 1140973579)) (node (lf 134702322573461) (lf 136355548954736) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426865689) (lf 13153894408) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315284696) (lf 111063828348996) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1237015) (lf 8043708236831480463376) (lf 1237015) (lf 1237015)) (node (lf 106115557138589) (lf 927847084676726848) (lf 106115557138589) (lf 106115557138589)) (node (lf 106390194929471084095537184) (lf 9932406804) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969249) (lf 1099008059235991656) (lf 8657969249) (lf 8657969249))) (node (node (lf 88521223348365) (lf 1080987063388209176) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166948361) (lf 14966423564) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742763) (lf 134148203675684) (lf 7315742763) (lf 7315742763)) (lf 3195179))) (node (node (node (lf 1237127) (lf 3178845) (lf 1237127) (lf 1237127)) (node (lf 129205167022219) (lf 136351656640566) (lf 129205167022219) (lf 129205167022219)) (node (lf 51133264076869) (lf 1062972121699680338) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724936101522781798484) (lf 1098986069003108408) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892968591) (lf 11677319203) (lf 13892968591) (lf 13892968591)) (node (lf 12282388631) (lf 1008906384169500726) (lf 12282388631) (lf 12282388631)) (node (lf 1794139) (lf 990902974870536200) (lf 1794139) (lf 1794139)) (node (lf 68727732084829) (lf 9003002007648207601732) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 18143619751945) (lf 12482723864) (lf 18143619751945) (lf 18143619751945)) (node (lf 11806208975238779568160) (lf 963880279742267464) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942187) (lf 972858889278521364) (lf 942187) (lf 942187)) (lf 3285391)) (node (node (lf 270359) (lf 131951865233436) (lf 270359) (lf 270359)) (node (lf 12175328519691862294538) (lf 122609640030244) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930661) (lf 14093533220) (lf 68727060930661) (lf 68727060930661)) (lf 3424567))) (node (node (node (lf 2885804043) (lf 3178857) (lf 2885804043) (lf 2885804043)) (node (lf 16040452267) (lf 131954281152576) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 945837291111350280) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 1062970465587003448) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 864770297587499024) (lf 5570207763) (lf 5570207763)) (node (lf 67624059232299) (lf 113261778272334) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810525) (lf 81373255860236) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 118760812511306) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959644171) (lf 109963242962968) (lf 3959644171) (lf 3959644171)) (node (lf 1613893) (lf 117656066375764) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 9002893894868871446548) (lf 7047258149) (lf 7047258149)) (lf 3408145)) (node (node (lf 1269911) (lf 9150404801462079504412) (lf 1269911) (lf 1269911)) (node (lf 14832672909) (lf 129757338239032) (lf 14832672909) (lf 14832672909)) (node (lf 7449731119) (lf 134148204068900) (lf 7449731119) (lf 7449731119)) (lf 3506497))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 1564823) (lf 8265006121918684200988) (lf 1564823) (lf 1564823)) (node (lf 129755929673868) (lf 1004413780731969604) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943823) (lf 972870983906426922) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 1974447) (lf 117661166649416) (lf 1974447) (lf 1974447)) (node (lf 135804250415315) (lf 3758391304) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130743) (lf 107764756545596) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 7084252365015470014480) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 12080611412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 93467883945996) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 118761349382226) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 123157382692888) (lf 14698127515) (lf 14698127515)) (node (lf 15369576645) (lf 1117015860944044116) (lf 15369576645) (lf 15369576645)) (node (lf 7852564517) (lf 118757188632596) (lf 7852564517) (lf 7852564517)) (lf 3178773))) (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (node (lf 15100813469) (lf 109962840309806) (lf 15100813469) (lf 15100813469)) (node (lf 50033618231379) (lf 13557555274) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541484) (lf 107764085456946) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1206980094170578948) (lf 3309941) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213615283) (lf 1015892) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332287348809) (lf 115454224302088) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926621024313) (lf 8117513251714218213436) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10182981044251920580612) (lf 900818891184865296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548349) (lf 1116992771199762486) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 120955675049996) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 9002984000946279481426) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569877) (lf 113255335444504) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486430125394151096454) (lf 516104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 11408850980) (lf 66528037642341) (lf 66528037642341)) (lf 3408159))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 1499271) (lf 15033860192) (lf 1499271) (lf 1499271)) (node (lf 8929206034056095482002) (lf 1564776) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 990895278289027128) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 3539325) (lf 5301723147) (lf 5301723147)) (node (lf 134152566751380) (lf 7084369475098456277038) (lf 134152566751380) (lf 134152566751380)) (node (lf 103972048137830297584173128) (lf 1098986069003108360) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8389615731) (lf 129755526299716) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 1008885489690476560) (lf 5838921751) (lf 5838921751)) (node (lf 105565801316508) (lf 9150593972437638709312) (lf 105565801316508) (lf 105565801316508)) (node (lf 141302345441441) (lf 1098959680723779604) (lf 141302345441441) (lf 141302345441441)) (lf 17249018049)) (node (node (lf 121508719763613) (lf 95667980976156) (lf 121508719763613) (lf 121508719763613)) (node (lf 119310502125765) (lf 12819005460) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846266603) (lf 891820483057057828) (lf 16846266603) (lf 16846266603)) (lf 3440943))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053944579064422538) (lf 119859250413626) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327403610133) (lf 666609712007053320) (lf 64327403610133) (lf 64327403610133)) (node (lf 1117027414004498612) (lf 14764703800) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1224988445433233416) (lf 13423370312) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953558553) (lf 105565196550208) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357961242) (lf 15838576648) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558077) (lf 118760544075846) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 31338296188937) (lf 14362001432) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953559201) (lf 1117002667073142856) (lf 12953559201) (lf 12953559201)) (node (lf 1925349) (lf 7231970434992514236436) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 516123) (lf 783712105391308828) (lf 516123) (lf 516123)) (node (lf 15772377291) (lf 11409285162) (lf 15772377291) (lf 15772377291)) (node (lf 1639378441399517284) (lf 16375513124) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359035)))) (node (node (node (node (lf 286727) (lf 3162439) (lf 286727) (lf 286727)) (node (lf 2214830105) (lf 8043681221830785957916) (lf 2214830105) (lf 2214830105)) (node (lf 61028197556295) (lf 14966882372) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 8707746001783609655338) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 3260781) (lf 11476787339) (lf 11476787339)) (node (lf 1974465) (lf 136352864600136) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 115454224138248) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 882808888037507132) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 100065222246416) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393267) (lf 1008926175378800730) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057693) (lf 972854491232010252) (lf 68725987057693) (lf 68725987057693)) (node (lf 909375) (lf 134154512400466) (lf 909375) (lf 909375))) (node (node (lf 14698111115) (lf 900819985864507416) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 9150593984532266614870) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 134150351650836) (lf 16443547845) (lf 16443547845)) (lf 3326229))) (node (node (node (lf 873778601320824964) (lf 3440975) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1008911880453062800) (lf 123156980039726) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 102158438020456222141603906) (lf 1062972121162809418) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 115460666966066) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 3424633) (lf 10537246859) (lf 10537246859)) (node (lf 837769598330101906) (lf 14362312790) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 48934106505241) (lf 891816085010481160) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643491687329514818043960) (lf 9002983988851651575868) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 99516339626117) (lf 864770298930003984) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723839311901) (lf 8855419042361449857082) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843423) (lf 8117540246923703418892) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 1098993765584797778) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280084) (lf 123151745450008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933166964805) (lf 129757338238984) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196222757368004680) (lf 107756703383588) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3178841) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 15839256684) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 909834881834975288) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 3441023) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796951) (lf 8265042160611307880494) (lf 31339772796951) (lf 31339772796951)) (node (lf 136904298930391) (lf 990900775847247880) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315739) (lf 945863680867319876) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 864776894657298456) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 963880277192114248) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 93468420816916) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1157561459784024256)) (node (node (lf 121508719730829) (lf 105563585773596) (lf 121508719730829) (lf 121508719730829)) (node (lf 118760746303684) (lf 122608163455012) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943787) (lf 990899676335603748) (lf 16040943787) (lf 16040943787)) (lf 3162419))) (node (node (node (lf 9740205143286557491204) (lf 3473761) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142328850567594852366) (lf 12483264570) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 972854491231649800) (lf 64327135043605) (lf 64327135043605)) (node (lf 136355885383860) (lf 972892974139195448) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 9731956877) (lf 15033172035) (lf 9731956877) (lf 9731956877)) (node (lf 1405158271937331224) (lf 1116998272784728128) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 138003407855819) (lf 118754235842568) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 134153707094086) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84628054252200188107210760) (lf 16643981336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 581699) (lf 963883578277150798) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 9002857866071852417044) (lf 1990891) (lf 1990891)) (lf 3326217)) (node (node (lf 778255) (lf 927840489754443804) (lf 778255) (lf 778255)) (node (lf 14832722117) (lf 11946156082) (lf 14832722117) (lf 14832722117)) (node (lf 131957302051044) (lf 1098993765584617508) (lf 131957302051044) (lf 131957302051044)) (lf 3277117)))) (node (node (node (node (lf 548883) (lf 3293511) (lf 548883) (lf 548883)) (node (lf 2214797329) (lf 8265069172313467502620) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717255) (lf 1099000917779185732) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186217) (lf 115460130095146) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 131955220676686) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061571222) (lf 93462246801416) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393833) (lf 891816087292264508) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944596496403) (lf 113259361976336) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816351084699) (lf 131953475944560) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441861148) (lf 103363488743436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105583) (lf 134154915053656) (lf 2105583) (lf 2105583))) (node (node (lf 15944730714125) (lf 1008911876090232856) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 1117012562677792858) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986815079) (lf 8117540251321749930004) (lf 7986815079) (lf 7986815079)) (lf 3490073))) (node (node (node (lf 2483101701) (lf 3162451) (lf 2483101701) (lf 2483101701)) (node (lf 160531180961796) (lf 12215287862) (lf 160531180961796) (lf 160531180961796)) (node (lf 102158438020456222074355730) (lf 14496235583) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 129754318340146) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 3187075) (lf 10537246853) (lf 10537246853)) (node (lf 1089973376620322962) (lf 131956428636256) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332287332377) (lf 103361072824328) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956283609) (lf 108864805060676) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 98966046916740) (lf 864770301614358544) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115557187765) (lf 8265042170506912530496) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843297) (lf 1098955282677825548) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 1098997064119681112) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230805) (lf 1117010363385823256) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166964745) (lf 9395757068) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 120952453529636) (lf 7449976939) (lf 7449976939)) (lf 3309861))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 10994736881380117200906) (lf 117659958689846) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135158341) (lf 16375513183) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681444) (lf 990899676335603768) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706443) (lf 286744) (lf 13892706443) (lf 13892706443)) (node (lf 11437512784544570728498) (lf 864791196093382710) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 136354476007638) (lf 13556596744) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846119099) (lf 972885278631592004) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759301653) (lf 11677319192) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564855) (lf 109959484964936) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 882786895388934164) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 8117414157133615939724) (lf 117658213859356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12175328519692063694914) (lf 1564708) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224444023324234301610) (lf 13288128548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309875))) (node (node (node (lf 1812045835) (lf 3162467) (lf 1812045835) (lf 1812045835)) (node (lf 1433743) (lf 117660629778496) (lf 1433743) (lf 1433743)) (node (lf 1761367) (lf 882786895388639240) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1098993765584617528) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 119858847760419) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1008916279774150728) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 134148204068872) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 1062958370959196230) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 95665833492504) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 981902372551442516) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 8117450179329202356244) (lf 7315726437) (lf 7315726437)) (lf 3293453)) (node (node (lf 1319055) (lf 1080962877085319196) (lf 1319055) (lf 1319055)) (node (lf 14832722061) (lf 1564728) (lf 14832722061) (lf 14832722061)) (node (lf 7584211023) (lf 1098997064119549988) (lf 7584211023) (lf 7584211023)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 6509830161) (lf 12081020974) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998050958) (lf 14966898758) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723048) (lf 129753781469226) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887580933094851559428) (lf 3424627) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619602099) (lf 14630469716) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332287348821) (lf 11945787400) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926621122617) (lf 120958896275516) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 46731190542357) (lf 123154966773776) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 9150485880549023481910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 108861046964236) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 15838576744) (lf 2056383) (lf 2056383))) (node (node (lf 33537319477269) (lf 963880277192015896) (lf 33537319477269) (lf 33537319477269)) (node (lf 118210990497927) (lf 1826879) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 9003001981259928535060) (lf 16577781959) (lf 16577781959)) (lf 3473693))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 1315106069256880132) (lf 13825900622) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1089990970954113218) (lf 14765514844) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 909830483788398648) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 3416479) (lf 1140973575) (lf 1140973575)) (node (lf 134702859460757) (lf 16107143280) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526963769417) (lf 945863679390810120) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905708437720) (lf 115461874925636) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1677910035) (lf 981863889644453904) (lf 1677910035) (lf 1677910035)) (node (lf 105565801365684) (lf 981890277923520576) (lf 105565801365684) (lf 105565801365684)) (node (lf 12987084341976450695200) (lf 945837291111481364) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8657969217)) (node (node (lf 103914654638229) (lf 1117015860944044056) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729259970569) (lf 1004418175020449804) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 12616957988) (lf 7449960491) (lf 7449960491)) (lf 3244331))) (node (node (node (lf 13355901063) (lf 3244381) (lf 13355901063) (lf 13355901063)) (node (lf 102266259726474) (lf 12214829110) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327672078421) (lf 1099000918718709842) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724936103172250566740) (lf 13288128568) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7600842263877932630150) (lf 11677491246) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577388723) (lf 1116992775226589238) (lf 16577388723) (lf 16577388723)) (node (lf 51133398278219) (lf 14093533192) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084797) (lf 1062957271447568452) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31338296188949) (lf 12885426200) (lf 31338296188949) (lf 31338296188949)) (node (lf 11806492703664705601592) (lf 8265123239698251857992) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942147) (lf 990873288056438804) (lf 942147) (lf 942147)) (lf 3293443)) (node (node (lf 270351) (lf 136349911810076) (lf 270351) (lf 270351)) (node (lf 99740291233317385788735498) (lf 122610311200804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408036) (lf 14496235556) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506487))) (node (node (node (lf 5033287691) (lf 3211625) (lf 5033287691) (lf 5033287691)) (node (lf 131403384971407) (lf 136352327729216) (lf 131403384971407) (lf 131403384971407)) (node (lf 103366625961301253300994070) (lf 990873288056143880) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 1098999263142838328) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 79170474541072) (lf 5570256915) (lf 5570256915)) (node (lf 32439015923739) (lf 117659824472148) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817045) (lf 7969660049559096819724) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 120959835799626) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 113261777895448) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910847266882) (lf 1008926169741606996) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7852630117) (lf 108861583835156) (lf 7852630117) (lf 7852630117)) (lf 3440913)) (node (node (lf 1269903) (lf 7379562406379015110684) (lf 1269903) (lf 1269903)) (node (lf 15906414733) (lf 891816086688284732) (lf 15906414733) (lf 15906414733)) (node (lf 16175194347) (lf 1099008059235991588) (lf 16175194347) (lf 16175194347)) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 155653) (lf 155653)) (node (lf 1564815) (lf 9150449837458353291292) (lf 1564815) (lf 1564815)) (node (lf 129757137682572) (lf 13153894463) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943791) (lf 103365502009386) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 3178861) (lf 10403029131) (lf 10403029131)) (node (lf 12953444497) (lf 119860189937736) (lf 12953444497) (lf 12953444497)) (node (lf 119311441748119) (lf 107756703219720) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 7748515319844572790844) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 8264843985735028801552) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124557991190806554) (lf 981902378591273046) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605853) (lf 97865930522636) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 120960372670546) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 131953475846168) (lf 12550627475) (lf 12550627475)) (node (lf 13490495621) (lf 123153624596564) (lf 13490495621) (lf 13490495621)) (node (lf 6778560549) (lf 120956211920916) (lf 6778560549) (lf 6778560549)) (lf 3195157))) (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 11677630510) (lf 12953329809) (lf 12953329809)) (node (lf 63227757764691) (lf 13556768842) (lf 63227757764691) (lf 63227757764691)) (node (lf 1990771) (lf 8707746006181656166450) (lf 1990771) (lf 1990771))) (node (node (lf 1206980094371930116) (lf 3342709) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 102816619585683) (lf 123159664394326) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769431) (lf 129749620293640) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 945859282820808764) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981046450943836164) (lf 98965710864400) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738222026781) (lf 8265105215404137693238) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 9396092940) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 8707854110164899299410) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569869) (lf 113258019799064) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466154191170060422) (lf 1564680) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 1062942977795899428) (lf 66528037642313) (lf 66528037642313)) (lf 3473695))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (node (lf 1892535) (lf 16107602032) (lf 1892535) (lf 1892535)) (node (lf 51133264076883) (lf 852063) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 103361072824376) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239495) (lf 3359103) (lf 3154239495) (lf 3154239495)) (node (lf 1098981675319574676) (lf 8855274920576303972398) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103971162662587912732344344) (lf 909835981346619400) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389615707) (lf 134153572876356) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 10469212184) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 1008911877969543232) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 765693304271880212) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 17248952545)) (node (node (lf 103914386137229) (lf 12080873500) (lf 103914386137229) (lf 103914386137229)) (node (lf 118760746303684) (lf 9932890132) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726091) (lf 13153894436) (lf 15906726091) (lf 15906726091)) (lf 3457327))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 76968229961736) (lf 64327672045637) (lf 64327672045637)) (node (lf 136355885498548) (lf 852024) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 1224996691971784716) (lf 688163) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524816023607) (lf 981890283963367488) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 16375513096) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492541) (lf 120959567364166) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 48932092846089) (lf 14630469656) (lf 48932092846089) (lf 48932092846089)) (node (lf 17248559293) (lf 981897974504915022) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 103364025614356) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 188431) (lf 819754098697355292) (lf 188431) (lf 188431)) (node (lf 14698504331) (lf 14966669354) (lf 14698504331) (lf 14698504331)) (node (lf 1639378441600868452) (lf 972892974139195428) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3391803)))) (node (node (node (node (lf 548871) (lf 3211591) (lf 548871) (lf 548871)) (node (lf 2214830097) (lf 8265042150715703230492) (lf 2214830097) (lf 2214830097)) (node (lf 43435743043599) (lf 1004418178778546244) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 108863060230186) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 1974417) (lf 13422788680) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 118753161674760) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 8707746011679214305340) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 102264245534736) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 119858848039002) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 76972793724940) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 120960775323736) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 900825483422728216) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 1008923972597448790) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134156258156740) (lf 7969939277134040809492) (lf 134156258156740) (lf 134156258156740)) (lf 3375385))) (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 131953073193006) (lf 303139) (lf 303139)) (node (lf 102157552558725185994768402) (lf 14094426194) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 118759201898546) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620331187) (lf 123159932829786) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 66526426882073) (lf 12616957960) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445145505848) (lf 9003002003250161090620) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 810733704834072708) (lf 8043645186436697161744) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1423205656265465914) (lf 1008908579434659898) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1827035) (lf 972854492306014220) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 8707854113463434182744) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280076) (lf 136347495596056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 122604942032908) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044872) (lf 111055640920100) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3195173))) (node (node (node (lf 1006706695) (lf 3211609) (lf 1006706695) (lf 1006706695)) (node (lf 10994520702000933650442) (lf 105565330604086) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132995625029) (lf 15838576735) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867123) (lf 13153894456) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745239183) (lf 3473791) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508531) (lf 927837189072076846) (lf 65424767508531) (lf 65424767508531)) (node (lf 136903762043081) (lf 108858631045128) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846315707) (lf 8707809066472044118084) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 900805692213133336) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 981894675970031688) (lf 516143) (lf 516143)) (node (lf 1153045214564909216) (lf 7969759133148945661972) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3162371)) (node (node (lf 6936696433977169445004) (lf 109961632350236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14497161414) (lf 122608700391460) (lf 14497161414) (lf 14497161414)) (node (lf 16846250187) (lf 107759119400996) (lf 16846250187) (lf 16846250187)) (lf 3195187))) (node (node (node (lf 9740205143287027277830) (lf 3490145) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1360147564766552078) (lf 109964048269376) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 102762089264516544363790356) (lf 81366276538376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 990907372917112888) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 16107044931) (lf 10805715085) (lf 10805715085)) (node (lf 1405189058732695606) (lf 105565196877888) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 138003407855771) (lf 1062968266563715080) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 972886378143219782) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84628054252200188107194376) (lf 1015832) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 614467) (lf 8265123242996786741326) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 107762072190996) (lf 1990851) (lf 1990851)) (lf 3178765)) (node (node (lf 86441664369572614215221262) (lf 98966516170780) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906463941) (lf 1062972119552196658) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 990910671452045348) (lf 1957999) (lf 1957999)) (lf 3326269)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 963856087936303132) (lf 4362346521) (lf 4362346521)) (node (lf 113813078204559) (lf 909835982755938374) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 118758665027626) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 11289668611578869858322) (lf 136353267253326) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9076798002144061472918) (lf 882798990016725000) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393785) (lf 111063291478076) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46730922074131) (lf 9664364560) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001260109995) (lf 7084387493895012302902) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492372788973043740) (lf 7969840193544191967244) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105567) (lf 14764802140) (lf 2105567) (lf 2105567))) (node (node (lf 33537051025429) (lf 1080969471201902616) (lf 33537051025429) (lf 33537051025429)) (node (lf 127007486189767) (lf 1080987064193646688) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274567) (lf 972858890352525332) (lf 7047274567) (lf 7047274567)) (lf 3522841))) (node (node (node (lf 4630585349) (lf 3227987) (lf 4630585349) (lf 4630585349)) (node (lf 160535408844834) (lf 12483723322) (lf 160535408844834) (lf 160535408844834)) (node (lf 133605361377491) (lf 14496292952) (lf 133605361377491) (lf 133605361377491)) (node (lf 111830139851395719213236274) (lf 134152364916786) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 702640716170477700) (lf 3219847) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915996995733) (lf 136354475212896) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426865737) (lf 1062952873400696840) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315284696) (lf 7969885260326791331908) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 810733704834072708) (lf 8265042144118633463824) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115557187741) (lf 9150485886046581620800) (lf 106115557187741) (lf 106115557187741)) (node (lf 12987084341976450695256) (lf 81367618846740) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034785) (lf 9003074076237361938520) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914386186381) (lf 117656066375704) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259986953) (lf 12818939916) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255283307) (lf 6979780644) (lf 8255283307) (lf 8255283307)) (lf 3326245))) (node (node (node (lf 1171591) (lf 3490139) (lf 1171591) (lf 1171591)) (node (lf 102816082649227) (lf 123157516910646) (lf 102816082649227) (lf 102816082649227)) (node (lf 46734814781461) (lf 16376389748) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681428) (lf 107759119401016) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11745222791) (lf 548888) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 900819993112412214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006221000) (lf 945866977925742600) (lf 136354006221000) (lf 136354006221000)) (node (lf 1130536563082215610) (lf 8707836088069808390212) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 48929945346069) (lf 1474584) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564847) (lf 8265105225299742343240) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 9932570644) (lf 876647) (lf 876647)) (lf 3227907)) (node (node (lf 8117414155484147122316) (lf 119857237147676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175256455500754599946) (lf 778276) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 108858631045156) (lf 1941613) (lf 1941613)) (lf 3326259))) (node (node (node (lf 2885787659) (lf 3195235) (lf 2885787659) (lf 2885787659)) (node (lf 1958063) (lf 119859653066816) (lf 1958063) (lf 1958063)) (node (lf 48934106587207) (lf 909808493555515400) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 118754235842616) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 702640708586242064) (lf 1812111379) (lf 1812111379)) (node (lf 33539064487979) (lf 113261777944654) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 1099008059235991560) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 1098987168515031110) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644179) (lf 100067638165528) (lf 3959644179) (lf 3959644179)) (node (lf 1663171) (lf 1008923970718318676) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 882786897804951572) (lf 7852597349) (lf 7852597349)) (lf 3326221)) (node (node (lf 1564833) (lf 98966516498460) (lf 1564833) (lf 1564833)) (node (lf 15906463885) (lf 778296) (lf 15906463885) (lf 15906463885)) (node (lf 7584210991) (lf 1098999263142838308) (lf 7584210991) (lf 7584210991)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 6510092321) (lf 100067235512366) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998018190) (lf 990900776048754758) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200706664) (lf 134151828045866) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887580933094851559428) (lf 3178869) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 100617462112403) (lf 15033172052) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106603593) (lf 103358120001544) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306077785) (lf 12617318460) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46730922074117) (lf 131951059927056) (lf 46730922074117) (lf 46730922074117)) (node (lf 9224227824150620029082) (lf 900819989354315830) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304989) (lf 111060070252556) (lf 15101304989) (lf 15101304989)) (node (lf 2023663) (lf 16375513192) (lf 2023663) (lf 2023663))) (node (node (lf 51129505521677) (lf 1008916274136809496) (lf 51129505521677) (lf 51129505521677)) (node (lf 118211393151111) (lf 1564767) (lf 118211393151111) (lf 118211393151111)) (node (lf 2023655) (lf 1062930883168501780) (lf 2023655) (lf 2023655)) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 1499311) (lf 1474644) (lf 1499311) (lf 1499311)) (node (lf 981902380672499858) (lf 14764728412) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 12616958008) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 3441021) (lf 3154255887) (lf 3154255887)) (node (lf 103366241173652) (lf 16644014200) (lf 103366241173652) (lf 103366241173652)) (node (lf 53332287234073) (lf 972885277557686280) (lf 53332287234073) (lf 53332287234073)) (node (lf 140754200477912) (lf 118760409858116) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1677910023) (lf 1008885487811330064) (lf 1677910023) (lf 1677910023)) (node (lf 864795044787683484) (lf 1008911876090396736) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 12987084341976450662432) (lf 972858889278357524) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 8657838145)) (node (node (lf 121506840682645) (lf 123153624596504) (lf 121506840682645) (lf 121506840682645)) (node (lf 57730333745161) (lf 1004421473555382284) (lf 57730333745161) (lf 57730333745161)) (node (lf 8255266891) (lf 972880879511109668) (lf 8255266891) (lf 8255266891)) (lf 3309867))) (node (node (node (lf 1630343) (lf 3277149) (lf 1630343) (lf 1630343)) (node (lf 128655344124075) (lf 105565599039546) (lf 128655344124075) (lf 128655344124075)) (node (lf 51133264076821) (lf 1062972122102333528) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641320629) (lf 13556596792) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187857) (lf 12885426211) (lf 1187857) (lf 1187857)) (node (lf 135801968418967) (lf 1008908583192756282) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626206978123) (lf 14496235528) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019261) (lf 1098986069003403332) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31337759285257) (lf 13422362648) (lf 31337759285257) (lf 31337759285257)) (node (lf 96718788228421268288241696) (lf 981894678251782216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942115) (lf 81370840236052) (lf 942115) (lf 942115)) (lf 3318163)) (node (node (lf 778273) (lf 10469998620) (lf 778273) (lf 778273)) (node (lf 14698537163) (lf 129757338239012) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314408036) (lf 14764703780) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211577))) (node (node (node (lf 2885902347) (lf 3228009) (lf 2885902347) (lf 2885902347)) (node (lf 16040452239) (lf 12885917760) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215151126) (lf 1062930883167813640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 129749620686904) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 1008885487810838544) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 119858847760468) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057755) (lf 76969572335628) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 13556842570) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 12080283672) (lf 10537361555) (lf 10537361555)) (node (lf 11953940559313576148996) (lf 1080983764853276756) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 8117459186528457113620) (lf 7315693637) (lf 7315693637)) (lf 3457297)) (node (node (lf 1564827) (lf 7600923335263932383260) (lf 1564827) (lf 1564827)) (node (lf 15906611341) (lf 12616982588) (lf 15906611341) (lf 15906611341)) (node (lf 16175194343) (lf 846770192461004842) (lf 16175194343) (lf 16175194343)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 90119) (lf 90119)) (node (lf 8191210140627507527822) (lf 7600959364060951412764) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129757137633420) (lf 13154902084) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040911055) (lf 8117414162626811232298) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 3195245) (lf 11476770955) (lf 11476770955)) (node (lf 16174817455) (lf 123158724870216) (lf 16174817455) (lf 16174817455)) (node (lf 135804250415303) (lf 108856349065224) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 7969876248729490063420) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 95667175669776) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 1080981570393604182) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 8707664920497642422284) (lf 68725987057749) (lf 68725987057749)) (node (lf 974959) (lf 14093713490) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 136351522422808) (lf 14698111123) (lf 14698111123)) (node (lf 1026930679425286276) (lf 136347764326484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 9932963860) (lf 16443613413) (lf 16443613413)) (lf 3277077))) (node (node (node (lf 1597579) (lf 3359055) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 117659421818926) (lf 15100813457) (lf 15100813457)) (node (lf 63228026200147) (lf 14966931530) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986913395) (lf 108863597101106) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321394720907) (lf 3252619) (lf 86321394720907) (lf 86321394720907)) (node (lf 133602945163411) (lf 131955757547606) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332287348761) (lf 134148203675656) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950943320) (lf 8117540273311982485564) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182981046451145187332) (lf 7084369458605781860368) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723839311931) (lf 8855446061760190873654) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 129751768203276) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 9003002015344788996178) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85835946946058649289785356) (lf 117653516222488) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466157489704943750) (lf 778248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 11945787428) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490079))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (node (lf 1892487) (lf 16644472952) (lf 1892487) (lf 1892487)) (node (lf 48933972369477) (lf 1826920) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 1062952873400696888) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 3383707) (lf 5301985295) (lf 5301985295)) (node (lf 134153036538004) (lf 837765196524503086) (lf 134153036538004) (lf 134153036538004)) (node (lf 103972048137830297584074776) (lf 13288128520) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389615675) (lf 7969939303522319876164) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 98966515712024) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 1080969472007602240) (lf 532543) (lf 532543)) (node (lf 1013431976714764448) (lf 7231889370199221420052) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 17248952513)) (node (node (lf 121506572181645) (lf 100066027552796) (lf 121506572181645) (lf 121506572181645)) (node (lf 118760746303684) (lf 14966489108) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726059) (lf 945863679390810148) (lf 15906726059) (lf 15906726059)) (lf 3506479))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1360121175480811534) (lf 131953878499386) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 51132995510293) (lf 882782497342062600) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498612) (lf 15838576696) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1224996691971784712) (lf 688195) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279136281) (lf 1008911881727639616) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439179) (lf 1098993765584617480) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 13288407110) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054144109948558278664) (lf 15033171992) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1153027620231151776) (lf 1008919572671791182) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925351) (lf 7969840197942238478356) (lf 1925351) (lf 1925351)) (lf 3227913)) (node (node (lf 516119) (lf 837768497206870044) (lf 516119) (lf 516119)) (node (lf 129206509461643) (lf 891810589130145842) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175177963) (lf 990907372917112868) (lf 16175177963) (lf 16175177963)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3227975) (lf 155659) (lf 155659)) (node (lf 4362346525) (lf 900805695703154716) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339945998) (lf 1004421477313478724) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 111062083518506) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 131954281660560) (lf 13825114190) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571270) (lf 6979616776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9150697582724241866934) (lf 9002893916859104002108) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 105562780467216) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 1080987067951743072) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492374438441861204) (lf 1062926485121597452) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105595) (lf 14496366680) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 927847081589604376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 1080981566635507798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 8117513229723985657876) (lf 1892455) (lf 1892455)) (lf 3424537))) (node (node (node (lf 872488965) (lf 3490127) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 136351119769646) (lf 352291) (lf 352291)) (node (lf 102158438002440724053245970) (lf 14093639762) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896947) (lf 120958225186866) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940485) (lf 3506553) (lf 9731940485) (lf 9731940485)) (node (lf 1089971177462849682) (lf 131956025983066) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 53332287332425) (lf 945859281344233480) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955257345633878072) (lf 1062952873401057340) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85771907383428) (lf 8265006115321614434320) (lf 85771907383428) (lf 85771907383428)) (node (lf 1423205656064114716) (lf 7896107289032050409536) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1827031) (lf 8707836057283482812428) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 9003002018643323879512) (lf 8658067553) (lf 8658067553))) (node (node (lf 86322065875085) (lf 8322187288) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 1004410478438940684) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860028488) (lf 458788) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3277145) (lf 1543577607) (lf 1543577607)) (node (lf 10994736881380318601250) (lf 109963377180726) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327672045651) (lf 15839518828) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 945863679390810168) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 3506559) (lf 13892722831) (lf 13892722831)) (node (lf 65424767508503) (lf 963865986091106350) (lf 65424767508503) (lf 65424767508503)) (node (lf 136904298930377) (lf 1062958370958917640) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846250203) (lf 9002956971651933814852) (lf 16846250203) (lf 16846250203))) (node (node (lf 963870385950048390) (lf 1008892084880637976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581247) (lf 1008916274136907848) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 97866467393556) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 8117288054694580748428) (lf 113260167282716) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14497161412) (lf 122609103093796) (lf 14497161412) (lf 14497161412)) (node (lf 16846250155) (lf 1062957271447273508) (lf 16846250155) (lf 16846250155)) (lf 3227955))) (node (node (node (lf 9740205143287027277828) (lf 3514795) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1433771) (lf 113262583201856) (lf 1433771) (lf 1433771)) (node (lf 102762974726248130400632852) (lf 765693303332175880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147507) (lf 115455700910136) (lf 8121147507) (lf 8121147507))) (node (node (lf 87970662170764) (lf 1080959575597105187) (lf 87970662170764) (lf 87970662170764)) (node (lf 1405189058262908952) (lf 927851486481334344) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 9224371956933029675210) (lf 1098997064119549960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 8707836089169320017990) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378251) (lf 864786790262095896) (lf 1946378251) (lf 1946378251)) (node (lf 680003) (lf 8855419053356566134862) (lf 680003) (lf 680003)) (node (lf 1089999768121016514) (lf 7748515297854340235284) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3195149)) (node (node (lf 1319067) (lf 963869286773473308) (lf 1319067) (lf 1319067)) (node (lf 13624713357) (lf 122608700391480) (lf 13624713357) (lf 13624713357)) (node (lf 7584211051) (lf 118754235842596) (lf 7584211051) (lf 7584211051)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 6509830169) (lf 8265105201110486532124) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998051014) (lf 13289119814) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657386792662171752) (lf 120957688315946) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15944059559947) (lf 3506545) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920813158002606098) (lf 13825441870) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798001593970114710) (lf 11408850952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295481) (lf 115461338054716) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46731190509587) (lf 117657408552976) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001260044443) (lf 7379562420672666271798) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101305051) (lf 107761535320076) (lf 15101305051) (lf 15101305051)) (node (lf 2056439) (lf 129757136912476) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025421) (lf 1116998268757737496) (lf 33537051025421) (lf 33537051025421)) (node (lf 113812943986823) (lf 1117015861212676192) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 8707836061681529323540) (lf 16040911047) (lf 16040911047)) (lf 3375389))) (node (node (node (lf 1409392645) (lf 3277139) (lf 1409392645) (lf 1409392645)) (node (lf 1315106069256880132) (lf 12886376512) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410953375891) (lf 14967046232) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 1062947375842918450) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 134702859460787) (lf 15033401440) (lf 134702859460787) (lf 134702859460787)) (node (lf 48933972287513) (lf 891820483057057800) (lf 48933972287513) (lf 48933972287513)) (node (lf 140754200477940) (lf 8707755023276515573828) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 98966516703364) (lf 927820693713305616) (lf 98966516703364) (lf 98966516703364)) (node (lf 103916399665309) (lf 900825486912454720) (lf 103916399665309) (lf 103916399665309)) (node (lf 12986944728738600517664) (lf 882786895388770324) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658034753) (lf 1062970465587101788) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730843) (lf 1008926169741606936) (lf 121508719730843) (lf 121508719730843)) (node (lf 57730333745221) (lf 9396019212) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742795) (lf 129749620293668) (lf 7315742795) (lf 7315742795)) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3539291) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 131953610063926) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158293) (lf 1004421478253002834) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 1062957271447273528) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892706439) (lf 123151745310744) (lf 13892706439) (lf 13892706439)) (node (lf 11437512784544570728470) (lf 100067638411318) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 136354476007624) (lf 972888576092618760) (lf 136354476007624) (lf 136354476007624)) (node (lf 68727732084845) (lf 9002983993249698086980) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759301641) (lf 12214255640) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581121) (lf 9150548940839411433544) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 945837291111645204) (lf 942183) (lf 942183)) (lf 3260675)) (node (node (lf 8117414157133615890572) (lf 123155772080156) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175328513094792527882) (lf 1826852) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930667) (lf 13556596772) (lf 68727060930667) (lf 68727060930667)) (lf 3359031))) (node (node (node (lf 5033271307) (lf 3342691) (lf 5033271307) (lf 5033271307)) (node (lf 11745452175) (lf 123158187999296) (lf 11745452175) (lf 11745452175)) (node (lf 65426781003847) (lf 9932275720) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896983) (lf 1062968266563715128) (lf 7986896983) (lf 7986896983))) (node (node (lf 3422724115) (lf 9663873040) (lf 3422724115) (lf 3422724115)) (node (lf 33539064422427) (lf 963883582035247182) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956382669815962) (lf 666609713080860684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852565098911132447113276) (lf 115462277578826) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107127827) (lf 105565196386328) (lf 6107127827) (lf 6107127827)) (node (lf 1728707) (lf 1117010363385823316) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 8707745989688981749780) (lf 7047258181) (lf 7047258181)) (lf 3375377)) (node (node (lf 1826977) (lf 7084369465202851627036) (lf 1826977) (lf 1826977)) (node (lf 15906611397) (lf 1826872) (lf 15906611397) (lf 15906611397)) (node (lf 7449927727) (lf 129749620686884) (lf 7449927727) (lf 7449927727)) (lf 3473729)))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 1138823) (lf 1138823)) (node (lf 10805813393) (lf 102266258800686) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 108864469794886) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 11945836594) (lf 16175194349) (lf 16175194349))) (node (node (lf 1206973497100812292) (lf 3195253) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133602945179827) (lf 16107044948) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526426882133) (lf 107756703383560) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077753) (lf 129754989428796) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182728842672787832836) (lf 136349106503696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150619963546) (lf 963870381587464246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123160135155868) (lf 115458116829196) (lf 123160135155868) (lf 123160135155868)) (node (lf 2023647) (lf 134156257230956) (lf 2023647) (lf 2023647))) (node (node (lf 33537050976269) (lf 1117002666804314136) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489772093634) (lf 105012755791880) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892551) (lf 1098959680724336660) (lf 1892551) (lf 1892551)) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 1433735) (lf 14362771542) (lf 1433735) (lf 1433735)) (node (lf 1089988771729391762) (lf 14967079004) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 945859281344233528) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 3473789) (lf 5301739535) (lf 5301739535)) (node (lf 134153036538034) (lf 864790096179101742) (lf 134153036538034) (lf 134153036538034)) (node (lf 66526963769369) (lf 107759119400968) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754200461528) (lf 120959433146436) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 3691192343) (lf 1116971880478834704) (lf 3691192343) (lf 3691192343)) (node (lf 105565801365660) (lf 1116998268757901376) (lf 105565801365660) (lf 105565801365660)) (node (lf 141302345474265) (lf 990873288056274964) (lf 141302345474265) (lf 141302345474265)) (lf 17249018097)) (node (node (lf 103914654638221) (lf 131949717749784) (lf 103914654638221) (lf 103914654638221)) (node (lf 12101532535098123534404) (lf 1062926485121654796) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7181262891) (lf 990895278289027108) (lf 7181262891) (lf 7181262891)) (lf 3359023))) (node (node (node (lf 13745036271623) (lf 3293533) (lf 13745036271623) (lf 13745036271623)) (node (lf 128654538793098) (lf 109963645616186) (lf 128654538793098) (lf 128654538793098)) (node (lf 64327403610181) (lf 1099000919121363032) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641205941) (lf 14093533240) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9346855575561) (lf 12885450816) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388695) (lf 102266661994554) (lf 16577388695) (lf 16577388695)) (node (lf 51133398212635) (lf 14764703752) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889558125) (lf 111063962566726) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48929945329673) (lf 13825064984) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705601568) (lf 9150593976835685220424) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106994141370981130044981282) (lf 1062930883168108564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)) (node (node (lf 221207) (lf 810743600907665436) (lf 221207) (lf 221207)) (node (lf 15772278987) (lf 891806191083634730) (lf 15772278987) (lf 15772278987)) (node (lf 1639371844329750628) (lf 852004) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3277113))) (node (node (node (lf 5033385995) (lf 3260777) (lf 5033385995) (lf 5033385995)) (node (lf 1581231) (lf 113263120072776) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215052822) (lf 1098959680723648520) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 1099008059235991608) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 79173158895632) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949019) (lf 123157382692948) (lf 67623924949019) (lf 67623924949019)) (node (lf 53332555816989) (lf 882782497342259212) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 129755928952906) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 117659824472088) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115941660810297348) (lf 1117012562409111636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 111060607123476) (lf 7315693605) (lf 7315693605)) (lf 3490065)) (node (node (lf 1826971) (lf 864776895999770652) (lf 1826971) (lf 1826971)) (node (lf 129757137682628) (lf 12819333180) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194319) (lf 882798990016839722) (lf 16175194319) (lf 16175194319)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p32219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4052826c21b1fc53ed639e8fb49fff16fc7ff4fd18c8e3f427c1c3691f05412e2bf823a9f630d247d8441f8a62107a277c52d09dd0fa61ba83e8883314c420c44178a62105a20ec531083910ee1bb843a86430d44190431b86a20c6a18cc35106313d1e0458f4688870ddc221443d86ee10f21d2c3730749125e2978496892b14bc24a44938a5e124a170c35305c10e9e1b983a687470dcc1d1439f86e60e7a1d0c373074111061bb8440891f14bc24744918a5e12421b3c34f06cd1526295854889ef14b427b44f38a5a13ca278c52d09e113d629684f48a8f14ac2a345458a5615122a5c52b0a9503561b980d4a0230ddc8084f7d8a5e3df27c4c3531f1141260e48130a08f05a4822c8690f1f22b43c750439b5611ac6dc47a38f4607b2820cff706fd211e43788468fb322b43ec48a38cae0dfc40388a2a07f09c481ec08b04bd40ee3c488a2a073167435b427d8e4e09f410340d580ba167c1d340d181aa0344015437f86d20dfa81bc5230e7a14e221fc377087d40d6284901aa06705c40d5503188ae3b22817c21110e206ac3cfc7fd0f3d406e10e901aa05b05ec364842309c5402e8058dc71a6e11446e5453d8a4614f2815c4b90962127c4d850298bfa17ec2b7502790d222ae45688aaa04b148c10885090a71408e137825ca043366c76c84551e4d407e1b4803f02463fdc1bf443f8c8e10fa80cd01913b5407629786890732125221fc10f087d406e291873d0a723edc1af501994f60c9453450178086179218ec351063940560828440a02714bc29584d2a02314b4297843aa01f16742cc8726852f08c414b500d86ee041421f500ba01634ec2268d3ea017119c22a8de6a0130ddc21f4f5d8b2a01442d5806b110322043b4c8630ed11efe7ae87bea00f02f4136431f86a20c7a776c18103a53b4e2e8809104c13ad62bb85aa849b08bc03a824c9a8b1824302856e992708bc03a82528a9b1d142a64b5f96be3b4c1da8eb496bf0eec1d78eec96ab13045aa4aeb895a129c2558b5e95b70eec2bb837e95a71edc3b64987992635140af8e0292eb25d44c38ad305d22b6a4c3c2e305ce2baa4bac98712ea0b944bb50058e2e1c3c35e50038e5a1bca411c36d0b7e208c7ff500180763ff27ffc22f0102094a7fec57d0701201e43188069ff703e401e84571efe3fe63c381228f13218c3c446638b0e198a7fbc8090f171fbc3c54ff58ace15a436a4ff38ac6159436a4ff1896214e27f7c34f0e9208a41b34fed8e92152a7f5c5f51fd30d3405e8865118e1efc1364fe78bea0d3405e826a9fcb1cc41ae4fe38a461ce429d4fe18af61ba42f14fdf8afe16e41178075047609447eec7b70f553f5e3a48fd69fb705940af8d529fb3020412847cb91661f2a7ebc52b045215327eac0cf01dd3f4e7e98ec30b023c7a7e9c57b0afa3b127e8c10f08850b561a582d49f9f1d944004fb5868e3ed27e6c03506f93f2e1b9805701b20e9a7e4c49b094e26ba153c02b02920a9c1704fc78a5e3d2c015817d040d3f163f88fc3918e1efa102c1f5040a03ba7e0c5230a7606a4433879991761e627dfcf5d104d3ef62e4860c9f770784072441b8a62036420d4fb98a4608747da853b1f6f1fe4436c86f10d93ed610e83609f67010c7b3802a9f631b240bd83009f5f0d4436885fb0e4d3eb629683510da61c9a7d5c647021e0aba0ebc6370ade19fc33341d583aa07bc0eb4fa988d603dc09242398af208e27d3c2371f4b01a47d1c7ad0ecb22d43b24fa18206010c0e2812c8d7f08b43d582388d771afc38886ba9f3f22243d74f9d8dce178a7cdc55f110a22cc4394f998dce11a432c423b845a00e411d4f978b6e177a7cac19102493e4e2dc85de9f2302d40d781b9040d3e3e4018889914e22227c6c191025d1d76403875d1f171ecc11b47598eb2228432c4f898d1a0534170481b903622cc3ff4f878342028a7c2c81b11661eaa7c1c581007e11ac1c04f8188ae03e40924f7f8b0608ea7bec68d029a124a7bdc21103da14e43d088c710c91e1e3d8888f0f0d3de640d88b30ed93dde0d080a49eeb1ab4457c79310de22ba09bc34b027e19d416b86ad0fae231c4544131826e006c09845e5810e02d22f0c52b0a9915462f285510bc13dce7b3812c9ee33bfc2068ee89edf16dc2f147538aea1d943b487530eba227c44086570aae16aa7b6c0871ed709bc12f4f69825a00947b380ed01693d9e08080ff040d106e305841a9ecb14c4305841e9e870ae47a14f638d3e39727b0c5310835204e43188129ebf1c3430d88c51ebb231c448480b9166206a3a7c74f10153d6e40588b310f120761fd8de08f6f22cc3db47e1901a20723b0c7610fc120de3ac88369eb316541c74f578b5621ee3a9887a8ca316ac2ab86508fa31d643e8480d8ea620321c3c371070d208e1eb88230f793d5640d88b311093d4e019802f1a013d46081813490471d7441147cf8f9e1eee45387ba9e9f03a47a6c86b0efb22543be4f4b828e052c0154149829205140154f49817a039a335c52d07ba106a1afc34706bd199633585650cc93d1e13b825a9e8b12cc258849b13653d0e081863d055d3d060f881f903a53cfe0f981fb03a53cf6232844d1ce533261d683bb076e332211bc22d046d33de02a8059040d318e79d8c63005e00cc67b4c639e7631b401c8c629e7700c401b803d18c9) (ReplayFast.packedGroup 6 0x21aa894c1e10601449e08182aaa24b053424a51238a72413c379509d8e5e4272890c3e5031613d2876c5f30eee1dfc413889721d9447e1ee911ea17b42f4415511f8e1e1c4c27a81fb1ec1447645b9002a2371e7c0d65119808602d288bc17309c544560fd84f48abf21ec2af5113813e44463ba88088f7b1d6c3de510f8b56443643d8800a217088c86451099d56359c2358e86a20f413c29c51058f1e1fd41b051038ba23d82880c799035943fe7e18268a1fb158c2b58666a1f707bc1b341a9823606a287cc85310cd43de111851d219143d61af81ad21e71e743fc4fc7817e03923e8d0ad06fd1d5e0568fc6827704f409d82970fa21d5a181c171060543c60be817f00550c0e1948302a1df04fc0b550ed88220ec430d50eb8306074a874c63b2019439e3be87a4a1cb224430c416d8a7a41140b650e38bc643863ba888ca1bf1a1439350dd8bf2103a320c6410e4d436e2fc826aa1b3088477650d78b56435643d87aca1a71fe4868c86d0a79433e01d80a2a19b1b4418f46bf8e9a1afa84cc32b213119e61948678a197142c397853aa14f0cac85343038d8e0c0a864c7450a95431e2e3825ca18b162c1c350c38e6243061af86f5217f22843f950bd908611fa85dc06501cd42e643d876ea11b060c846506f843a41ba832d0650c3142de10d8065097a42d629e904502d5414639c9051209942ce43d8886a1630f4420750af8f1e1dea856c7b5101142ae7a6853ca153031c20850a7841e142c83750a58da613da851c67b028611fa33cc6c702e20d24285872f0422148c43288670fc61e644508303060206ac0d686f50de63e6403a85b90c5a03dc2ef88850f6e1f2c3d48251052e19e42fb8872a0db17cc83650a1817e10441da861aa13f0d7c83a80e485531b340c282a906411e7e3cf88c282f705ec36483028f3706b43cd80e489cb05ec272509da0a214ea7ddcfbb0359426e0a0816aa1331cc41af5097844614742a55095830613d2849c5f3081d42462cf83a4a11f07ec077508d87ba13d2845c57f209642267cf85e2a10f089c2a5508587c2024a841c3dd083542061ee907f831a1b4c27a507d8726106283dc11b035518760b3879510ad185e30e86ff0c2d41e610790778e760d7a83ac77f0ff141ce39e835ea0e321b43e3506f8e7a0d7c7db853aa0db02fc207506b8efa039a834c8930c35419e2f9838b082122663fd8898a0cb416c29e50638f261fe2830c1730d8a417e21184e2a0bb14ec82dc86d112d1e063c080e6a0b317e4136479b8efa1e6a82bc8371009415636284e2a0a714e4828c6f5209f2284433502da09a401e7a680e69ffb02c40e74ffb8ebe21927f8c08b01223d827a7cf4f20993fb60f688769fcb039430c87818f022262451c58111453f662ff86229f9b0e4c24a4fc1817e039a7dcc72f0a1614e27d4c7e910e13e9e087864705613e7600b802102693e66379857b0de93da60218f6884fb0d5413e4f9180863e42153c353054d3dee2918f7a8ca315d43284f5d876a3d727bfc2111f813dde0198fa69eb31cd47f84adb806e3dda09bc2e7026d23462bd8f98919f15ec7ce48cd868e3ee2465c5252059232601a8ada9047020441148c7869a401a45dc52b1fd922e61a38fe4916b08b47fd48b386d23ff2456c3691f99229e2df8fd8912b0dac7ac486f807a3dfa431c583046d08e6116823890ab00fc7d4429584620a52119c22d04650d861a3836084d70d34135424f845e093a129c22f04a50946117825087b70db41ed47fd84323d2229dc5230a750e361b5838c87230dac1c842d786960b5a136c34d04d9099e1a6826687af0db41eb42d386960b4a168c34b05a109a61a68268846b08b411a429984620a621aec34706b90d6e1a3835a86b30d1c1ac437d86d20df21bdc36906f50e061b48380885f0dbc217438f86d60e3a215c36f085510ce1b78432885b0dbc21644e58a4a1392207c529081d1e863fe87a08ff71ff43fd47e98ffa1fa23e4c7fd0f911e563fe87948f031ff43c041ed90de07b23cec86f0f3920be437882e903321bc42a477f90de1dfa3f7c86f10311e4e4378792802b1fbc00a47ed8fde1fb23dac7ef0f691dd63f787748ed71fbc3b547d58fde1f523adc8630eb5217e431885e90a3218c428477390c61dca41cc8631071224e44a8892905b225441647c5912a1f1231ac8ad0c69210e4568842902f22b440b48a1917622e2429c8bb10a520f645d883c8fcb22ec3f24873918e21ca3afc8c70ebd20fe463883e904f231c41347e3918e1f8a3ebc8c70fad223e44788a090bb223c42e484f911e213a3f5c88f0fd51f7e44787de90b7229c42d481f914e207a3b8c8a70ee1213645a884c8fbb22d43ee47a991661ea23a6c8b30e9920ce45988328e1b233438648c591a21c3244dc8c90e1921de467870c90eb232c3864873918a1c3231ac89b0c69157e43a855e8f5321cc2af47a790ee157a0f6c7a703d91e963d281ec8f431ea40f6475f8f4207b200ac75f00291d6e3ad80148eaf1d5c00a47558eaa00523a8c75100291d363a68014860b0d24182430186920c02181c3490605138e29284e288fb149c23e447b8a4e11ea23fc52708fd1046294841087ab0db41ea43d986da0f621e9c36d07a510c61b784308a73148c29c45358a4614d229bc5230a6d40de10e90368a9b14ac2a6501586ee)) (q (ReplayFast.packedGroup 6 0xf6244ac3bb06f9080e5d2820318962f4c6218579046a1eac3a78bb50f5a21ec3d988070ed21edc8ec8c170b2a249c11683b500a2307c2d485ab071e01a460387330be60fb48c388a71845080e4b7889523b2305c5f085b9040525be8ec896f182d2c567cf85de92df308c2db8202924f483c5f0420384062fa4621859506d62f4c2bc822d046a1eac3d987a90ed218949028bc3007a2fcc5d2815d05ff0ed48fc420397a6310c2bc822d23b2080c38d81fd0e4248a45d082ff008a0fbc1fc84f523ce0dac2ca82370f561ebc4448927184630ec2db8f6f0f521b9c312863318a230b42c5843b070e19842668494924f2e8417f83fb189518be2ef8345a3a2223217fcb9f24522f4c621857906a20d141a9834f040a08dc3d587b30f5a1d3c3b4887b23ce0dac2ca8b9d174a2fcc1da805100d618bc2d585a907220ba417386910ce61a8c4b78927162a0bfc4984b9f98962e841fb922917a6310c2bc835106aa0d3c102920f17c20a3c30782370f661eb43b9887b173e46bc8e08bfe973f2f4c621857923b22ec45cf922097ff46bc61d81a517fd48ae35285aa9743301c9148bd3188615e411b8bd3188615e48ec87b3100e2e841be50ada15a08e25dacbd30082301c5e9803907f62ed2914cbd300662e92913c3cd070d48960b08122983f2f4c0198c1f06f9488e0198236a44316542d44b9f973e0ed45d847e18fc20f5a90fc773235d307e8ec83bb075e307a90ec63b2011486e37691d2a433008400b82bb0265485e171890aa42b18ec2b74b35962e0b9c59a52138ad6098a908c2e705d22932907c35106a60d548eac25d23aa096a906c76923f1482e4168844a4130b1c90282bea39b4734441520781fa1d32902c35106a6480e08182b2a40305048a988af915e05a28c3d1870f7e231a8ffc5870cc147f64478656a3f7139c21d519b8082466c11b51f980a201aa8fbc69f148d47d601e815d22e947ce00b8021026547c63488664a3df43542d3519b8f5a21ec8cd51ed80a205740354ba1875a0eec5d051eb80ea027a8f4d1d10f4d479e8ec8c16912b0d441aa85d10122098a317c59500a208c42dc82370f561ecc3d6874f0f521da443d8895072218cc318862f00d616a42d585f322be1ccc8f2c84710ed478e0198238a31f463c468455f8abe16aa8f0c5b90f51477e2df83d6a1a343443ed50d78af2435c11c51dd8a52031c0f651db8eb61eca8ecc35306aa475e2cf805d0491469601e815d234947562b3801f0491474e2bf82371f3e3dba3aec75d070147463da8236a39f177c44691cd8f6a08d2879d0f30355472e03b91c98f661dcc051438d8b2a0e328e3c0810b7e0f628e2c0770145470e34e84630cad47060c8833ea37f0ca452e47938fb61e4c0b44ac38f62223c329496f86a60d541a78ac305ce25ba8dec63b0cc146ee0878647056546e644485dca36f08cc8dad1a9013d2b26448861a926317d413487c91189249e1a28355069e055c0b1892705ce2b248da8930924f0d141a98355069e2b0c49391b5817a3f9c3e287a49ebb05747ae4a5994f60b8c52c51b386a20d54863503b824640ec32b4adf864a2b7a8d8d0e1014546be03a80a2a35b0bd48d5c5b9192546a63b887ae93eb18ec33449e793d2279c19389f4a34f021c12d51a582461e1c11c51a3876a16548d0c0510721467e01e8123233b1e1c11b519b875a165475a5199890240328cbc63301fa10ba8cac10502652b5656a897905c62b828c9c2372323195c8c7c88f0f61463605181910679462e3168656a31318ec80a51878bea18628afc4ad22bd46161a486c710e5460e3eb87f0a13f1cec10c909ea30310e424b46418c8a19028bfc6c70de945f601e8232a2f717d430d517983e63d8286ec0c721b944ae10d80bf225614f28bbc0b1043e074a8bac06b22e73e8c11b517187120f228b7c18d0da613ca891c72f224505b610b806502d9032e06480cb005541d683a8360a2db05c43638300a2d708a445d51698e5e13f429d5167844615228b2c2270bc13f1e10d8fc6a2c7086c29e51618cf6050c16b515f828219cc23e42c58522192c162515d8b0a0dfa8a7c14900560a741704fb38be6186279cc0871f652dd6173914e96ab0b9c09f867505ad2bae5758e7d0d423ce2575c69d0d4a39fa4d8c4ad09722dd24cecaeb1376267425489b095d72bac5aa8b8aa2972ad454384c112cd26ce8a589ad095e267a251c4a3136533ee0d181a519f5456e8ac8ab109fe27728acc4fd0a162752251c4bd0945455e0a68496a2ab1b1484e49b393662d5c25f899a93671294253899e894712ec25189b2a2a719cc3545151827e0504529514f827e42d2084c10d0212081a8a6c4bd09662d428a5c4bb0962266285ac735042e12fc85a4b2b8d8e1b1459550038d8a1404801514986a2060410351478a32152a8a2c181063d450e10f80b1019603ba1f1c18307c613d2877c06521dd450628384b32035440e12f8603220544fe30580d9083905fe0bf908581a6421289ec1bb1ecd44ee0238132a273021c89b510fa21e0df289bc5c704bd41ce10e907289cb1b2427250e590e643927ddc20d0efe1e747dd51359e9a0392873d0e701c9055610d852301ce1ddc3be875f10d6055429e4ffb8a46129c0a08ffb0a7944ce032816aa263173c130512f8d8a1bd2896c16b0f261f6a895c40f105a) (ReplayFast.packedGroup 6 0xae46098bc898ab1ffc1be4c298aee16c42db8c59179e304e92c919a981b136c926892697df006c1c34bcd845a21bc7ee88a6977b2fbc8088bcd0af2306c295852f177a118422a8c0f18ad2ef65de8c0a97df2ef4088852f0a5a30a46098457181a0ddc7e88c130e2a1c7c16186b723ee2fba614cbcd0af2306c295852f08d6118462f8c0fa4be466a5e6cbbd179a30a4609846318c2303a614c46b08c2318462f4bcd979a40445ec4bcd977a11545e64bbd983631541fc8ba90222318c1f58bd700a20ed41b58579177a45cc8fc4bbd8af208b481b815f022a08dc3d587ad0e9a21ec2d58691202630a403b8bbc98ab31549458c3e98ab404461f846918a9204e91f88130f6547b601891eca51711446184c1b8a6214bc06a8c1aa51315e48d2800923e94a1e0e29118a44b03e42259224a4f7115c32b5227838a04c28f0c0430b16489a8acc0f7052d44463b28784a21b00f40915037a06e165460d50378a5e14c406a4c618e2a14ac297871f0d6e134a5d7cbc703ee311c9318baf17b22eb41fa83fb07fa2f3c5e68bdb0aee11341bd87ff106647446308bc89e9f021c12f4c61a06e2f1a5d7cc470af22ebc62ec041046e1ecc403837c975f07dc6308c5d175d31861fd8c0a98bb07dc1fd8bb898b314b4298808907d130ae022838698430ec41d68c0e982f086c7a74c11845e15cc8f04c0381fa18cc60b4bed804a00640974be5834a028a0fbc1f717ad25be8868eb4868b18ac32b41f792de313c0fb8039188e15e41a2819117c90d160fb8039188e15e41a28be59f1646ba1a2c1f700ea00e46238579068a2fb411b43458b7215e41a285e317ca30fa1a2c0390af20d125f2c52b0a5a14148ac8aac83ef07dc93d8be49757161c936496f83ee0fb401c8c470af225bc404911092df00e44b78c46912b03f414c41f783ee2f1c6018bab184e01dc5f6889517ad2fb6295852d17da1eca44acc47112a2eac2b9823697f30eec4564bed8ee649f40514bab80722f5a44ac89500722f7244acc47112a20243da8c20912b2eac6158bed188e31645ee8bf900ee0db411685790e9a03c40998047112a304262cc7ab184308e45ee4bed80ee0db45f64bf98a5e14c402880d518412fb69318c59188e14bc2988bf905722f745f6822d00724a0c07e87ab0e9a0354610805117552fe65fc8c470e2a1c7c63086b70d3e31849318c59202631742248aa0a4b714ac296925a980707dc6018bd6a4fb064428f51e58b8e0982888d1e51815300e1fb8c470a5614b42bc80390a3e0644888880923ca300c03b80a323524a0a8f2c37d07762ea2888c03912dd40de31e82b918a1316e10e873d06c23edc81b49b7a2220df20fbcbc724c630c40fb8c3f136e113c62a49b783ee30fc61384db136e1c5438f852d0d6e2dfa4dbcc3f03ee309c93192590a5614bc29689b718be316c2229286936f311c34e8c57089e26da855d1e522bd3d5e05f821b2156039a0cec19d01c249f404e44df9eae227a26ec4df09ba3fb2943c4db16f612945b9528582060ac20fbc1f7178d2c2e2e385ea936f136c295852d16f614bc5b98c37094e26da0fbcc27187e40440fb84db186107de04a81f703fe14b494292871616074c4ea52878a5a2a6a942c52d153614ac2969284961b09bc1244b0b8a5614b415d8b0b0a5a141c58652858a122ab2941c5790475474626d91d0a5030bd47ff527f8c7a040c15c82b0a4fb1d9c03449b1897e26c2029c0530e991d663ac8804a46b48d4404527b8a5a14c404885d107d149e631e82b0a4ef11e423b840d08163fb293ac01f016926de295852d136e126c4d45273860e0cea3aec0410eb949c60818132a4df0b8414f82450add49b631e8668a1b7031c86d484d898a213440047678ee21d9a935c73b0be60864834d06906c149a682d861a8eab1dc43aa52678e760d6a834d0690fed49968b9806ea4c714bc2969260a02318ec8085261820a10f292fc69109a549761bb8fd0a4b7072428f52598d22404a92bc72f0df1495633981410e6e0ba41b087f50f1e210c455816b08fe0ed435652538da6063418f50c18e621b148604ba58afa2e92848c05d21213d6629185070c9e3d6481386a8a4a31cfc35e524fa21a16a28e1c1092011423e0f7908ea10f1d0484348398aea470a217c7891072048c256842e924f01dc493524d8ab210c27c5c7731f151f4e41c87d2a4971c74311524984de44da04fc077013d491e1b780fb00e61d32922c4d724861cfc393524389ae1a04268524180ee16dc1eb523f8b2a0ed4028838ea47b1a7c6d74eef876a3bba91dc595076a16aa91cc42f0cae11cc34884d4a46f16e411b8fdd192548d63c58122a2af1a348ab4c67807200cc633523381fa0a649168236a4631cdc1ae8c230d5148be2c1862d046e0a5c916c7cb0f5548a684c875f0fe143d610790f4a33b467409251d181fa4742902c58523cf010411b51d18c6610c28e0d1dd10ed31462c386689897057c0354c43801e0a6261dc3bb00d530b61938a3698471fec4584c1f911e222a60bc2990faa1e9a603c7370d5222c43fd836097ff1cdc1b04bf3865629aa5f4c04317c304140974bd38ac62f0e2b58660976b136c2184bb182ba0eec80f4ba587023e3c2ef4b1985ce0ba458c4ba188fe0e2420e4b9fa3a222925cec69f0cad25be3da8238919f16e4467492789b6))) (q (q (ReplayFast.packedGroup 6 0x14d639c85348c2b169430a50d181aa0f2216bc7d905ad33265aa84bf21a12d7e5af8cc89b870eec1da8dc2a58332246e283bb1bbd185625d8614a57f165486b52bd80820e0295dc2c305420cfa95ccf67029d185639c86150a79294e33a8a52a56f12cc25f8aa0a4cb00cc9324531819e14c2519c2e3146514c604280890a6240dc20c52b58dda1ba473d52b38dae21ca958c18d030a1102957c44109253e9601991e3076a01447d252ad89961af23f7c7ef112d4aae6718f1b076a3ba2954c4bd22c54a9e6788edb075e3bca8dcd1b90f5d4a960f88494a547393465083af1cb54a867048e0d075e325a09bc4c1026d4a7e1d98ee68563042c158512f80723e2c8f5511b82e6446c8975295a52a13d27c2cf8507b14a7618382c2a537077c0d5529989ee147a948c307067d329673e8ca50776395a5a1c0852521265e4cb8b4309662cfa94bc18d06413f3e7e7806e9eeb19d47ba902aa2db45b4124528b8e6e08549454cc999d6332465e5295831a060c1a0503780b612241d242b186120ac24d9d03713654a4e39a8217097e14f293ac01724e94a460da80b4a13712b484d528f80ba0e8a946ca8b05d229b2945cb5523060d72931caa105d229c292fc2e512ad496e389871d0cbe1ada458c0311909076645488b10fae1fec16b81d906b94966823853ca4ab0e2c23f524f82060aba926c3b507763ada79ac69f1e6948ce01280b4814b1dcc04f40a18cea1ab2001c0a500060282900c03500d247de7e788aca3cf060418e461590d6224c30a51dd84f218328e7c21f0399470e31680f705314676927837ca33704948c3c00f0145460607b8474a2e722a4354516d803e097a8aac08f04bd4536480890d065224825dec0331779300e1b78c02a28f15fc8e751258c6648ca5d8c5771761404680891c29ff712b4900456d842e3fea153c56d054d30fe3428c3e973b15d45ce435984320d625f2c07517c943be254925498371cac60d50cb89fa45520b6c4bd02d942862fa9186a057084c8774bc797922f1a4ddd02b13751d762c2875ca13300f411b508d8b0e17aa479c45111e5418601d8380a0a30d348ee5037897e4532809c50320c131662c28c5898cf010463350018d0a46027eec32922d93f46111914687c7146c1f14fc5841e42627acc21121953d1628d908c98bf0da480048c986d2232245dc2251175229e11788a690df08b44374c5980820df262bc33b068606041904bf98aee2fe262ac075189f16e41284c3f8ada3d2c015839b092930c61f080d3083130a62bb91e6984f1a348924c218a16414260dc4b11eb10b5633a82d49827060c2794c0f8446151a5fbc6cb17ed302e0fc81f1039d2fde0c184350a3613ca5eec51b08812f6e02b820686b30d645eccfc5118d2f5e5eb8bd917920ed47604bd9978e32e25ebcbd7178e32da5ebcbc91d652f3e64b8c6919c63f7c6444bcb81ee030a5e4c3bb075e3b9a5e3cce1075a331a5ded17300cd2eee32082b08a6314c40678206977308540b44b8b841e086410a88f4906b216c41a497793d22b8c08d897693773d144dd8f4509422e2a5dac5f3017e1fe43fb877f105e224c85080e6975f180c2b74bad8a2e0f7488f854b03de07cc27a87191ec1233639e88cc975302fc2f98410973708a43a48548969f18f4330452d810e0982290c21f01623f5223cc22106cd11d631682968017002c61b9011186211e42908c1b00160ec423a83890a5e2f1c5de83cd169514860888bc888f311e4808852118360fe41f78c3f0a5a30c426d8c268a5b30c4297852d08ea11145b948f381f22ed223ccc1b0712002c23c8bc724c60f2c38f87150d7a308461b852f17ee1a945ab8475186111e65de800b183630841c4852b0a5e0f2c23c85211696129c5a74521801630da23cc00b18360e241e58bbd18422662213c0f9233d030e01e919c8017002c0618c0a83ef071480b40c398362ea41da80c3177a2f5c9448bf68187306c5d483b5175e313c0fb8c1b175201441da9011206e14846188bf717ae2e6c5dc803307f20fbc61f8c270b6e136c11c87ab0f661d3c405876907220f648fc806908f201fc0b190e7018648fa005cbbb084e002c5e48c1b075a15dc5de803f01f20dfc404878b0f6a08dc5e588f317592f260fb8bb89777002c60d83ad1792109c0058c1b075a15dc5de803f01f20dfc404878b0f6a08dc5dd812497930de45e38baf24b6101a5ddc52b0a5a064428f8bad03422f6a582c587161523ce0cf8124884f002c8088bbb03ee00dc60d83ad0aee2ef41bf88090f6a00dc479400b98360eb42bb90110016109c5de803f06fe20243da88f3846e2f62213c5770a5614bc5e39263181e2f62005cc1b001623cc213800b007e306c1d68577177a0dfc400887b206e16ac2d486910c1e198c60d83ad0aee00fc5de837f10121ed411b8bdc8cc7161c331856b0bd5109e0058c1b075a15dc4798bbd007e03e41bf87ff101220cc3c587b5024a08dc5ee83f507fa109a479c3ad0aee14ac2978baf181e2f72213cbcf17b6109c8e882b71791109e5ed81a31795002e60d800b17ae0eb42bb903700820dfc400887b24b216aa005cc1b177a11345e3800b0a5614b40208bdb038e147a005c3ad0aee0dac81b852d185231543a784270f52002c116823107222f2421182b911e5109e2bb852f0a5a10942138633160a) (ReplayFast.packedGroup 6 0x4b0a5bbc7350a710dee2ed8f8f06f526ee10b9044936300e48d449a79376269c5bb8b82934f26c44d352f192c24bc4540537392c22a742538a989e57126c259896287570eac75983b11d810eae1db83ab1dcd367e1c98c2690b73b4c20048038a1e216c4014d439e5611546cf4d3b9a764dcc6a14d3b88a611ac69d538b83420494007809ca71300fc0208d38a70f3c1c77083b519b54e161138fd4964b04fc0a08b24a0bb1ce482e86189133226462e51dd8b32477224ec49d095612dc54c532d9fbe32625a5d32d16954e0e44c9076a70311941c050ef842a43ba44cc89926ad477e04091dea6ff112c22e8f26a6fb118c22d84491b1d1f46902858500821f429bdc4471bd54de62c08df8a6ef354c6b084531aad407e07c8455203d4dd61639073057d330e2be85771bed32ee2bc857f0b0a3b6a451c62b114531fe63f846b08aa39ca63fce5908ae393a63cccbb18e631e42298c7e997732ec235845519cd32ee661845719754dce22a8deaa6e318b432c536f8c5619629b6cdc71a6e115c6e8525f864a497a9b5ce4d19420eec73252d9a5b2325a98fccad1d3a0eec741427984f24c7a6d8cd3d02ba36c27dec4131f794d1e6b8815d1ca13f3e45680351f9d4c5e3158652a36f191c9a351a980ea46da856d1a904653abe01e8c729d1b15fc11b4dc18af247d265accb51d5e37047468a03806a42b45fc4999a62e29b2254c4a91331253e4a78a02a6d329644ad53678e7249a298bc9cd064a297a92fc17121e9254652c925f12d525264a48950932f08541748c5c9323265c98b899094074cc45015365821210f24a4c2e912914d8e96185a524d12d5e2d2861a9337089c07749999332266c5a884a116ad4a36946895ca297363c2298d72a0b715e489749b39366452a62ec73b06c12c9e2c28c5c932326444c942d38cea0b4a29ac53520b6185a4dccb2705c626e2869d0d31f6941ce081812e932312c44c850658e7241920d4c20b03513ede10e873d0a7a3edc839536187fa03ba9afc15f1aa12dde5bb84a71359269e4d389aaa6bb02a40578148a6b70534937535983e2080407753578e7618624fcc95d02362a024a7d331042a083c4a7479f8d8e05c43cf44e38d8a05cc28284e28f3f1e7c37a495193f20b8c4a84fa99eb23ea418153558c9e12c42839122a6a722848bf507b8a1a41ea9a8d01d0add4d3e1cd84969847308c8a94903842a082c481534d9cca1a74734534b9cc23c4c34f8f0e8adb05c42b6534991421bba9a3c10f08814d167628eeb075e339298cc29b26320c72952d2a50bc14d0e11185e0a5db33749768e60912b18b444a494992960b944a451078a16441a9a0c4d71cc10d7639b835c85a304fc168533f89020f2299ec597074d4cee1c984d2a673033c20c482385ea208a99bc033245d4cd62bf91f4a667337477183b51e1d4cc610e8211042e252a997c243229d4cb699683b7077a32a2996ce8b077232ca5a5cea91d0e0eec658499b897212b45a549999332266c24f899ea65713fc2848b4ca653337475e83bb1e1d4bb60ae8d82933b165c1cf44a389462672153c243054d0dde1bb92ec9407264c1058a02a6370ba44bc47258afe4992391c7250e321c8c389931aa64f02140418206a64b011405a5323802e006406d532180ae0e8a98fc5cb04bd4c760478206a637403c12449a7894a269a98cc1f905c133ae34f8ceaa62f12fc25c8b3ca61b0b9c986531585d212e40b4531389fe05cc7bd53118b960972987c8470ff14c36395820b0972046c32792b6a617084c03283c0a5cb12cc257895c902f20bc3fc43c18716050425b90a910561e3c40b884302ce0f0422a847a917315a42b5860c82d3046c10a832b0a1a22e43fa87f90f1e1e740b452b7827e19d445751558636455418e43018fce0c02812c50d25c91abe357896b256e2ad2357c6af204a2a72984c4cb184d300e1188c02a60f133c8b25305842e306a94dc5c10bd505a694d8168a60712e48af846f107a210245bd1850d8e0ca445b86f2a603149c80986c510a6226a5d7c607175d4bfe151831ca5fb27641958abaa5f71cac32786a88a6f142408d8537208b41140b3449d92c212744b14a5b85c6296a97cc043025d4bde389871d0cba1ada97aca6d05c6293a1bbc37706e6123a52cd21114b14bce1bb86470add411e0268068a04b1abc95b896095530a7c17040a185ca028225ac4b3042e046c8239024895312d4254849d154112d654c84b5155137566ea83af1b994bc625e8a9ca5df4b4c4aa52ed9e961252357c4b90962259a355c6af0dfa1aaa975c64f0de5211624a8845091d42f60fc84968287031c0a190bca5d3193c4be52e78d8a05cc972c6f30f3f1e7c0d55107a20e45fa85ec38b0cf642f2971ca3705d22552970c0f901854b7e0c1851b09e91d563aa80a2915f22bc35452dd8e6a14f22a6c4c90a994b6e14d8f88a5b338641dd8e08a4af441c92b52d7828611f296ac9f302362c02969c9c5023628f2968cab505ce2952817d02f0a754b3e19982b305854b36692869f1a514b2e6348d250776345a964c7130e3a1ada85ed0bd0821419e211847c909313246134845828e11023cac13f071619ec23f8845109220b43ca906703b605aa16ac13f05a91d463b28750a58f13d427781872011332639a8cc8a58b19cc23f4cc9842e3322961c7390a79)) (q (ReplayFast.packedGroup 6 0x116c6b954878b361a041d354858d02124aa41cb4f0579520601f837c88730dcc1cc8147092610e42b7533d9be636f415d8d3c81eb065407a8124885f112c2174c4385ea310c12943e787ce3d8296ec5ff2679482e10d92dc881f19cc25681410be602fc207920b08f94106820812092df0eec4b78bf8a8ff139c8db547d8da20c82a3dc16523f110a6028836f0e9e1d3421491a2a8f3167c7c48248a8ef02442e8825ea8eb18fc22054738b1619a2906d20d0f6551c6756846b1d1151be0b883290359446e282911aa8db158c2b58668a8d707441fc81cca8d3119483051ada35a1edc3d5904aa1631fe441785f3017e42c405f87f90fee1dfc44980e51f6602542ea8404a1bf14bc86f54678c820aca81dc62b01f240eaa32cf6702650c2618482b281d30c74366866881c7038c0ed80e8a7671ccc3fa87f71156224c9d986ac907b14e4238883d10cd518e39881730a0a43d2a30c4cf1fad4bfe36692fea8bf13e48b5545d8e8611e298ec25b01164c72a2dc6830d794dde25e853ca4d31ce493491629abf357c22a8e5698ff31fc9bb5459a36e455aa2bcf8909a94f7e07e93dea45b03f491693dea6f315e411a52b9a572081a203c4012756101a9b4d1b723120afa4a8c95126d139ae2bb93789ca3394473584551ab1515634182e0a8a743c40e65451806e067c0514b158afe2c5482540a5814a1ecaa27c2e312d125461ab8950a89b085410c88fc828717e40a1544b8b72178aa24d0e1235d511e11780750e99444e88988ac973f160c5cf936ea4af1cbc92b544581f2115c218c62b0861510e2bc91e321aa48eaa20c50b0422448aa1fc06502cd445e2819116a87b1a04247543b90a621020c5c58b0a8e15140f78741237a13cc3878544830f062c0c35435a86a188aa1cc8c30de150de365941109e950d639f8660a867120426954318b161982a17d1b71ef942fe113854686bb1bcc85f835c9ff345f401e80f71ff1509e1c99426a85b18e431d8c12a8530634852843f285150ae0c694298da60c72461c8c30ff60d7aa11c5870c450dd61ba858b284550461ba858728213f3638987111f99061e0c3802aa84f124424782010e3a1072a12c21f1fa93dd61738f74a8470f7c2b75421882e106438e8201092d445620b84190e324452852c18d21491b2e36586cf0add507e2ff8f60a83b160c22786eb26dd506e067841ca833011c1c354178a5214945b254158e821512a09c5c30b8a13baa08c5c50add503e01d93eb10360df2a06c61f0e4d502e2948525010216fc1ed54098a521494293852317120e4c5b6452da02a41fc29654078bfe501639f8622a8071a0435a5401804204ba990c41526414ffe43093fd8f6a412a9fdc5250a46146c28e8b5aa7f3072415a8130a7ef13247eb53eb8a5214949f553f18a4a148c9f853f583222f8241ac5250a4e18ac215450f8a4a149c315844f0a1e20d4215450f8a4a148c373844f0a1d4fce0109008a0af149429384530c56415c45953f18dce143a82bd05708554f9e293852302be112c26293e71066212a9f7c08301123d829f6c5290a4a16dc1e9438d8a52149c1c653eb80ee0f529f4c1a10a214f9e292852701f210b29f2c3d5101621629a8c37107064d429f1c74f23454f863a285449fb31d147ec53df8c660a5a9eec6a5077a16ba9edc5b707b14f663da91e29fe317fc7f89136a7af1ba42bd85dc988f031c62353d586a61a0c3934f7589823dd29e9c05d27a9375634086b699ef33dc1244dc3a7a6370c6ea53d58b3e0e8a9e9cc8f190a0eb46435131861e44c28c9c58323254f463278a468c7f190c31f8726a79f1a143938643092d4f362278dc69bcf114c6f353cb8c7218dc3934c2384321cdc6118360a7931b1428086eea78f04a409580d0a0b3031c82c50d38e7a087486953c58cfe19f42b7510586c207943fa878f226540ae10c82e3220a40aa9e1d2430d6d4f062e3852ca77f1d0c9dc5075843241d29dec673095a1ab27e6c3931f9a080420e4f79813e3de49205075a0ea039a9ddc1410ce61cdc1b087f50f1e210c4558bb922be115c35452c5828212b496253b9867211e2899c2132265418e8318c5ca2c71ce48b153b7872644fa9dac73322c621a443588ab11261a9c9d9c7070c353ed61748fb480df1a0424a406d80de000403653b1866e45129d7c741099e15129d6c12b016607529d5c5c507d126761cf899d2753166c39353a7880a10049d2c589070d4e8e10c9382a74315841c350dda2424052752c21906bd3a1610c873b176a0d7a3dfc5f50c321efc1364b578e662d5a623c5f921ba311c1364caf9d0a3a941dd8caea73f00f411b8787023d3b2e2288eca9787161c5e185eaa73b18ec21d539b8c9e29f29ccc51d181d4e5e2f99382a72b02fc84f48e391c600aa9c9c63d05654e462b085670bd54e3e1cf83a500ae3d82616ca35185a29229c6c5c30bd54d8e3999362a3b7436c86e8c47905e1f1a005c00b188d109e3a085e0824f161422a84268243049c00281209e67476c1194ef19e660ed477853678e721cbc5a353079c9a0edc73251dd8b964772661c58519852fa60e38be89207084c4814aa98d0e2aa216ac2e705a942a62fc90a8a4ef1d049835001828e40021f1c6cf07c5137629284dca35314a493b419d805e0672217c0f9085d24c61a68930827704fc09d5045a6ce) (q (ReplayFast.packedGroup 6 0x1c9a103c00b040d1c7e39592ea8e2b002c5ed83a289bf15d426f86568d731d0426594028a5f46d4941452ba09600e48da400b8a56002c630452b8e3e1c5400586b90a5614bc61b552d8f5a21ec910552b8c660a62a94c03321ad549e012826095cb2b9457384fd15d93e8615a8fa0824703dc0914c0d901620cc60651fd9f061ffc3e580f70c5a46042c08f83246a201417391fca08300fc82055259482290c27e8a48a6e3160c9b85523846a1ec43d7888f111219642ac8fe0a46b3e0c01f9234986f269c61b5521809e1d42a8fc019004a04caa6bcaa309fa2a6a558c50709f62ac285bc72f216d23064608819117a210ca6b52d78cf64b5aa76d0fb26320b8438794eca81b1884a06551d8bce17a42b7551b8cbe19742b7551982060ae40994f5b9eb6468a459c15d20751d662c084650dce1d64459537385660abc15b92529eab512c7aa91c69ffb1d2484b4f2b8a36060c7fe4aa5a6e63cac4b384a11549545e28d80ab07ca10025edc05b17b554560c686d322de10fc18e502da1e2073a7fec21f1ff9205e40b8996940321c43fd8fb481af035c01549fd84364d524f0c21b205900060008009024507664f089f713fa050c50040a18e6e0284172867503b150de36284fd10e62194a6e4f33845a3cca3c0c0a901dd1d9e07380e500a200bc03b806b0ece028a2d7c21300ca1e045ab45ad808e46522a7c5af0a9e16b2625c03118954ea62cb93a88df31be4a66401d803a50da365c01d0d95061e00e8186a8a70074a294757803a1d5a878c01d21e14f1600e93c4a78f00749e3535d803a4d72937c01d24dd4d6e00e935aa65f00749974baf803a2eba065c01d0195453e00e914e9e73007479c4d45803a3512814c01d2051075e00e81d6829300740a44f4b803a3d2a015c01d005515be00e856eaa27190c2748442a32700f4316919286b317e41ac48bb8a2e22eaa88c681099a49420ffc1fd03fd543e26983cca20f08448834537896614daa86c21906c11bee39886fa9d93116c764496f86ae25baa85c0cf1cdd4dde10b9376a8f30174a3c546985764122184c10b0611218e01c8862a89b1604a344e6b8b0a39aa9b3c5792131087610e944c8e7b1cf49b35131810e44c21f3c60307cd034600e80d0a71700dc9c543c18bf20f023cfc3290f3d40be108902ea20f1cbc8834537841614da973c50525cd1e562558794827708c409d494986ae252283dc20b20f50a9e34382a6a02318ec808537f88c64dfa945c2e32515028639b80a085af0b5c3fa5509819e3d82a83c2230a3a1d042a555058bae1ea2a76c1f106cd43ae11090eaa877145c8b5539784321ceca764bb58e7608645da8fc498bb086462e48cb84324e5a37dc3271d491be6a1d88ca8def1be437d86f6a1f71c5c388833321f60c7292ac38b104e20fc208870724a9540e19a9252aa03044416254ff89024242a7ec31d063253ee2e78f4ea9f31ac435987269cdb2d84506850516b52d7e23384551cd90eae1d58b5ea9ef142c4664ec988be112476454f588b611642228ecea9e7344c74d81a11ac941a6581832b13d932ce39d9068875f0ebc65483b51d150ebe1d783ad196553c62118e4ea9df423c0e654ed976a31725dcc21520c62ee2a75c58106fd53a62118d809b1f108c6c754e78e7640aaa66c67b299953963ee87aca9c71d0c39f828ea9c31d0426786bca4530d1c0b99228a9bf0cdc10f80b11dd9069e3af8797034d53763978538a9b70cd423c54d9844a0d9a011c0350045535e211847d03be4152982c6752609535633a82e50d513a8e74484531d45534e0e28400a60b0b9c98254d189de07bc387854aa38314a48e047518ea201aa7bac7330b4a3dd2a67c21518b9533621192d69eb73d6c91d54b1830252c292cc21724b1401e10d9006a0670ca4819417782ee4152a65c319063607bc3878366a38317e48e05349a692219aa31c32b28c51f3e31987cea9931cc483a54c7871642a2879d0f31d4953161078173035547de36287310de547a603b85bf04a507fe0ff87268f9f03f417a82990f9e3ffa03dc0f9273d014e03d805295bf0d2c1a382ea8d7f08b401c80770d7d279e116857f0b6e47a24b7c9e715bd238e7eb851e8c5f00cc1b9c57f0c5d0dc62ca896e80531a0c92840278afa22b2011d1f700d50076a62837106e62f5c0148023004e007447154c586e60dc41e454c3817a530610d80e4a97f1cfc35b5135843644d429d50f98a160844397849b202643e429c524389a2490c24b54bd843641725cdc4cf173552ee2f99064a6c70a6c15f44bb89764d8aa5cc32922fd52de0fc81f103a152d67908ed108a63cbaa59c5ff082d3d9606c8f64a9630c7c38793b8a95f0a6ca2a54ad8506097aa55c17d02520742a54c64308754ade32784b9256d4a7694e82c693cf0cac4f34adf95be279aa53c955097a28e2a52c72709d651d2a51d4a3098212ec4c154a395e612fc4bc4e6f87e23d826aecd5d1caa115473754a18cbe1aeaa4fcebd1e2611ac6c1549d9b161154785549b8a16084484e549988120f5a90ac37307324854a4254978b82170c393549589ce147aa49c65f0b194d0e3a09342a92318ec220548f8e3a1c4c35e43e781a60f9a65dccbb1986373c2b98dcc9e6b3cd4798548d8e86516a884d109291a358c22f8d6aa91b11842318e8ea917051c24954899af2) (ReplayFast.packedGroup 6 0x1cdc1ad55f592d6046c4ed55f387060f22297c0390a5d54de8789536abe346e411b55ef94da3edc54355ed8bf617f4a8d92c89ed3080c7b455eb836a5582af4ca8d14da2734a318a8493cf0db44f355e78a022ab2af2c70f0e32188a654cca91c7205746b155e3876a32221ccc399073655e20c3c18709e11c6e0fe871a8f0711443c155e183f2024c0a455dfa1e24ae2aeec5872655576e9ae94aea0a71cbc82955af8162568e84795a2a3df47bc11c4fd5855e315a102d08f040a3f54ad74d4d86123532aeccc61025d3cae795833ea6bb4d749ac55399fe244dc00f83a6a65746d43304e6d812643c40c4833e941f39b4a9c932b141d492e388924aabaf0cfc1a1829b064154dea9b833eabab15842b48660916700c445955659ba6376c1d98c8886f715f423286e706f52cd63168de296372bcc80d8ae0933f002cab2820693172c6c4cf898b05ca263258dcb3505c60ba458d490584262412637c16102ca31baae9c5c51ec157460e484008f2704fc3c98b54ab9f011c9d255cd8b861b52ae5c4bf15fd48d62359234ab93122c3934c3f87be174a21ccc3f08724002356c7330d59571e39a872b1729571619086cd2b09570eabe8d9aab830614ab655bf82ba049aadec15d1b11562e346932ea32f0d443938f679ece562a3e9c7d3232d3aae755931cab77393434f8ec4ab73171404955b79aaa397c6848e5d0f06398aadac5871d5140e681c86b70d0609223abc0a70ead56b62e795aca52f1b4c94b55b3a7aa1b52ad8c7431a6956be00583a6ab5b0c3c12e55ab8c7e4022698c3e11ec134b6696869f1a613cae79586d4ab531d0ca3355a78e8640e2ad2c02501b5568e10f81ceab3f483c0f9959eab434b1c21d559fa07a159c67b559d8af24e7aacdc71706160b82accd51b0d6d565e1838f88ab2b33b476a83bb1e61564e68087d11a2d56462338d6eab1f35bc2359020925324ac47d82e3125156362e1958b8d9a15ba865d0df0d1215ba496c933125a432c49753c3a786135aac4c21711f1561e2ba869f1eb55616368856e85530aa419086d30875560e78f869f1e353cd65758f3498fb36746bb83bb18f9343608490089a17342c34e8d0cab03070c2a0822aa92b52542014e7b9cf6119c2348e589cf7394c2358e7aaaff11946ad493f927e12fc49e557d88c2118c22e8ed8aaf71a7c77583b519c91a2e6508e65076a396a343c68b0d0e15baabcc6cb2aef061c27a45cd8b9a1c9aabac4b925f526ee4dd9376a54f546c16151c9991a37bc1dd8dc89d63171c2b74e93a01e06ec0d88e929d570c341034d4da392081a638cc7102ca3532754d3d50bd539167228eab1d621a847544eab8d3e1a94755519d80764672926c69f1d1d333e953924d19820eb46675573995a55cc74e4cab8e7e546c9e286b6875f0ebc6558e80aae70ed474852cda59a3422ab8cf6128674f4c5eb4e459c92391434e8e409cef0f24a1983ce996332c473b4d479a8e05746ff54fd810e53f412d535f810a02d26cbc035233932c60b2815d1b2d31c66388161196135360ae8d66993b32749af8e40993332640ae8d4caadf080c32082db27aa15baab6c203040e052467b556b8e2e1c3c35b55698aae16a279cc0872232021c7c881b900b23ce2749c14f040d32ae74983bb1955435611c90d50a9d559e2ca919c995f42442408caeaacb12241d0519d8aee4672014c73f200a00a47b48248a4a3494435d85872789558e081802aaac303b4075820693eb162c4fa414392ae254c4ae895f0286258aaafc2a504b200aaaaec34325220b0aaadd19b0f65528ea518a46aab33d2c24b5557830e13caaaac0930055554e36584eea33700dc3c4877323354726083814e93f7472411941d983b227eaaa7c6ed0dd63c7a38dc71b09e910b6405883327b6003c2164f8b80723e2caa755519e961242aa7c039013d029601c80a5209555362db8b149f0b16dc7c2554b8c820abaaa4c327139113b627681fe862f0c5c13055479e0638b470a8e990f9e3be2aa2ce631c7a1bb473355439bc237743768dbaaa831b2c27a478381f2068401b8c0d0f060492a9fc62b11e549767d3907f24b954f60c383e5012554ee6ee81a11a0154e628584fd141554de0c48185830a00aaa9ac4bd21a554ce06580ee940328049495531a4a646daa97d255159153e622b8ce4a9db0a6c19994eca9d70f0ca7f52bd8b0a4af2a52c26f28ed525e02c8055040d452e1dd87d09b2301441da815d006201aa42ac46b10aa3fdca754d79835e081a6b7d14b1af236442328d6e9af311342278d78a297452c6cd54758bfe3d8420d903ca8cf1a0c35b54418d8e0ca4a2054658442060419a81cc9b63161c628946d0c6e18e4a0685ea9a6b1a0426686bc990736c4641816502be34d2641cc8302c231b26d8cdb119192f6e2bf82348017002c5ed53a980164ea2a06c00b2819500e00594f8a7ab002ca4b53cf801652929e5c00b28e94ae600592b8a6cb002ca32531d80164c72993c00b28cd4bae0059364a507002c9e74bbb80162eea922c00b264d18fe005863ea36b002c9e5499d8016267267bc00b19ed452600593d49ee7002c7b9513d80164912320c00b0c81403e005913c9f5f002c8a44f3980163ce2084c00b021109f6005827c9f23002c7c84f698016403a7b3c00b1f5d31860058f66986f002c7b447278016))))) (q (q (q (ReplayFast.packedGroup 6 0x81ca38c0931e954f362c18ac3046d4ece77e83bb19a54c3e7608f0708a63c72860c36906de3aea85ec97d15c6280457f4f27893e12e44bf46458c8a451276ed3b3299d3b66286850114153b1e73585830af23b726f5cdbb0fa23a0a6f3d0bd09e1372e6e58deb1bcd2d4e26784cb074128265a98a090a0a2d32756c63f201937d698792c48c873b1c3214de7a79a37426e5cdf51bce372a751cea31d593b5e6df8b271d113b1ea7a8ed708ca3b1a76bd4f52b8e3b5a764c71121812b7656e8ae68637494c8db831a8c8752d47648ed9088e3c9a18dc31b0632190c9584d69a8e235a2b33c217297558c60c184f0ac3f26d4b18961ea1831c5c38e90caa0d3075477692849bd711942268dea95fb2b8c4f68b0315fa083c83490c08f9f38247118eb90f9e3aea390c7170e3a1c848654ec7889e3b1aa98d531237559962328de2acc7084c81d5661a0423e22931d2630bbd597e1938fb6862f023c18b55278b9e0c54a939326a6db28848548a6e9a6739342298e5e8cb74db400f80210cb52fde35086a51a652e4e1f18bf70add13ee28384fb172555fe0058207011600aa99ac05126694a5e19f82b5252d50e62a893cf9f3e2f6a919c01b24654c6e2db908a9777040c5dd52b5a8ee4292956c68125592cfe73d89ca91671a7c2ba88b293ff27fc59d850516812c8e59182e3167d39fe24193ce95b33edc56c4a5b92da296c53e4e7b928a0b8c4e34e799cf623da58eca7d21a62ada375d2b51cfe1bac73c49a1966e26841718b1ca5eb1cc4a1c521792ce29dc1718a549cf7485c4874d61a5ea25726a9c21b29b92b862dc8372940b2b8498d8a4693ef39ec6a9957f1ac125264a489f712960b9c50255e1921e434c48d4ba58b722e92931cf8f06f939c610095e091fb498c4b048f5841a23f2454c21b042223d2353c8a90d4d357e6af8e70acbb39345938daeacb7394c5938db2a9170acc8dd948aa40718fc21d4983857e480c16344b1948e12c425c8982acb338e45938da899d733ac677418f8042063a16bc2d7299d595e4ae8a8309422a02b2acca12ca7057c6aa54e585e2539411b56518b2a54a2b27c7d11c71593615d8664ac97162c8de564986ca56b439346798cf23ee2276c4ed040d591e7338e011fbe3422777cf311dde33b2b22d00d05854ea639393a90d1d063e00f818f292d500600b9400ac8741fc8db564183922fb27a3d2f917da040407f956122310b7e1b283632b5a47549888f470e4e0b7c7554fbf9d9e0aca32dc18f0015195632d85530ca934467d98fbf1751342e6858d10986f03ac61b563fab863142b1ec08704f158ee5d79508ac7317d48325637819a40f2b17c10b063d2c46112874306cd0c765d78416830b0c6c18e825503092b7656e8327162152268348ae29ae352246b855c38ad6570a9b6d62f074934ee69d936c936b3afc5938ddc8937126c25989b4971b2e3425089bc963f04fc58f563593ae05c45325633899a01ba59acb351b4d58c659392dd9bb2114c6f14fc99e0a385c77d87cf1c5d372696e86229b8f37446e484491b8d2e165518a71065627425bccb851f922de2b17cff527510e561ca83df0add58b620d80d4ac2b070c0db8206a8b71d041fc854aa8b306fc0da8206a04351642694ecf820e58521e2c48d090a0f126b7d0211ade11a476753498e821992843c74128b513b627693489173145c84345cd917246d22e4c5c90b9958ae57f8c5b15c558a6273843cac4f3b145938de2ac4b0ba4523435386a61a0c9ea56238e0a430aafcd5f914d955568789554ac433a6c691819f1b0934ae695819f1b25587e75d844f1d8947f623591fca4270c4c90982b2a29f1a0c8a7561d866e08aa324c71d0e3219245d755c7889a3c8aae1c5650bd5567e5d7841ca8f719cc980479f8416046c286879ea41f145c29f8ff51ed13ce69078f38a6170ecca3d48b388ae22ca460c501118117e62fc930a80a70dac0295229841e48a281dc72b20754eee10a93ba84ef09dcacf4855807e2152a6ac57f28954dce39b94d48f0318f49b940c981921e029adc68d26b54ade39995c69f7308447dc515d80824572879c20d21e5485690a806ea22700d488946bf86da1afa8e0c34d238148a62929228a0770b9c95b455d88ae40ea074c18101d110a62ae8428a777127c9dd557dac0a29ea0e0d1a728ee3ebc0e083fea9131164ae14d719ae255f4a444d719da23b5c2348d709aaf355c6a9844b1c9d570e22f95c29aaf111c2308d56ac3739346aa846b1cd158663ae8ebc86130b0c18482c6ab2305241704ecf88a2564476756179b5e1f44726435d8e560d7256cc98305c62b62590c2e3164158560858206ac27027c8708f96ac2336142358f18aaa718fcaa9558f9e96124a818c08f04c54086810958f206235ba9a4c109279514ee39793490a75583e66f8ebf07763c52b06d2e3148d582e66f815d1b09432e8658726ac072924b018a36abff57fc4ad51078652441ab04ca8721a629b2b03c6e919c902b605380ad005557d61b08a76ab6756cc4ad41ff830607fa978d5f515414b9697892e512ce12dc543560593b60cac55e4bf3864a2fcab01c32b138958068698ab4abff25b41938958abfb04a4095802aab6725b4195894483ff07f40ff81812b6557ee10f80b101dd45de8bb80b1211d57e6546832b139957de92a878c86b7) (ReplayFast.packedGroup 6 0xfec4f995c302f927ce79e84b101a20fb41fd8f3f03aa04a41c289f3051d0d568eb83cc81a33cf41f683fb0b1212c4068835502623ebea7989c486ab4a6c79f8f610baa303c1aa4f919dda34c279ec0d1079d2da625f894482fb4ee411090d90e2205f44c149a393462d9c5008b689ad735ac2b2900c92931a1cb0b44b181a20fdc1e743558962599a12ad58d228905f69d6932f048602ac4ef40d182fa09542648fef051e03441aa89491e8e0b1a4a4d5c304aa13240be8fef051e034479e8f9d07520b1c4fd900d12913cf612a84c91fde0a3c1f883f72c590346ae182230a3a425c9d694ab0e1e40240688f3d161642f41c1840101564f040158faf00b60f2279ed3b1047a260a776c3972ced37ae38991789aa3142c54e48a3a6d2125a12ac25502fa228c4fdc38526e9228eae1817d11460b1c13f8499075217544fd9199079131fe0fc820128e125be3438e709147228c12a817d24664be416348a384aa05f49ba838509a625bc1d483c90902587c4514949ac3e25225cbd5310b8e4bca4b7c28f07ee0ea411e896e91470afcb2e8951114637acb43829b164e56ec80c4949ab2637acb2e95c9034a2522569c075235e2b4c128425584aa134c0be95c3058e09fc0958b97015644e4a58958b13052e5e12a817d2b864e442698b970b120fdc1e18b9321b259844c148a39b8a377c6f1869f11452e5e269825504fe12641d485d5079212044fdd65d2d0e589c34f896b156a247c55c8a2f042658e24bbc03913f509560be825509a625dc9d680ab1e960a3c1638355278e3e424bbc17d04aa07540948f3f275a0a3c11e89f307520fb44b7c9512cb90956ae183fd07e2134c0be82c7057e482414781bd025208f49e382b3296a09545cb45439d062c9c6dd417d82fa3fbc4b783ed070a0fec1fb858902fa13247ce828f047e09bc1328355048225d4ae185eb0d1e4f542a189df026225dc6a849dfa1e2074a4b7c17d09920ea4ae1896f02624034111851d212e1c444ef80430266040c07f82e112ea596c79e8a3c93bf3d048348eed05c225d4616965892df570c4ef83a92b86175463f92e3291225bc6b7951508754b8e52392e32cb131fe52384f90a2e2bf421d92e318fd277e111851d2b9635bc51e417d893217540be89df07860fb42d684d32842599a9a7ca49138a142c52150bd9da60244a3b916f275600ac1cb913e93e709bc11f955493bf0ea45248a3d27a2589a0bec17d07da0f0c2c485d52b860c744ef49f1855e58bc15649df8932599a0bed0bd13e6134c24c85d504fe05f41fa89f12ccd05f60be84990baa53cc4ef417d83aa02cca5b822108f2570c0e8871102fa060c8788441269d53cea799620ab9707440be8183088527ce85e83f109a627c424c85d52ccd27c683e839303e6105c389836693bf27c44f9968b13bd42f6ae5828f047a25d452389f72179572e27c8499051e08f44ba961b2c55493607f84968557040c1554f3dab963cf472c46459f12134a155d24f0c8a0aaa738ce7105c13a2e9268e8aa6f7117c9bd568fad1e1e4cb48c95b21a6259ab47ca4d21a62952a93d5270e4d5a360b0816518ed5a2e2fa90651153085c4545689953a29446648aa09f3b08f4147496f92de28da13dc27b207912c62588f9d12f9599e4aa8a451486599c51d48a39a02376496e803b1145585e738926e9a67585c6998e68ad0f3b046ef930f0fa15a1607c80f71c555a0e6dc8b271cb11c863888720ac9f291c9a5d34b269b4d3435086a51e3953d6b278da89c7716241e74ca7ab1a0c7a651d5bb1d81327e6538c9f08a6328a6fec68724dd35466d48d511bfa39245e68e3a9e43475c1e44d9b899e4d0a4bbca4702625224ae594f51e42143419589771b35554e1da8ee48e3715a438d9552ac873d8420c860707493e9eb218fa69de33bc4234844f1b015a0678c869d1e2959fe069967d975e3d82b3dc2b1039d1c8e20b841900aa1c8aa79d45329e559e67788f0508ae3612797cefb1bba385c78c8bcd1b093c864f78947277627a2778cd8b1e16114478c4d939b263cbc22b8f209ad749840c18d6a99df3bc4677555199b6376477094431e0d20f6283883c9d8f4f4c20d8e8e9d130414aa84e6b9e1a3c4c2278f0296cb11a45b24dd19d8e39ac6e885751b9913b6242848309d936fe744875d1b7d59de069841c9e4f3c9c52356759a4637744d88e1686a30d441555619ac32376ab39cbed17c2563a698c02b01a634c2abfc08f2afd59c66dd81a51a012b0e5618234acdf07cc2f0566d9ada577e6c383bb18ed572e52393d129e95696045805701b5514e0d181a519f12e5e0958f4b2b8d2e46382905c96ff0884a2944fb89f62e5c2808b9089fb13f45bf4f9dab96291a7b9c12b2bbd1aa639986188c7f1cd435441359f3a3dccad2813489d318fc274503183a63bb48185109a2122bc2b16d62d07913a3e8488f7d23ad35ae80692610ad255026b1c481087d2df624080d496cb11946b14b3b9ad6119c74741cd83f607cc0e6493b96ca24ec59d88cb16f94ca6994966d076e0ef465c566d9d820ee467052b79d3a32b46dd94431d21035e95b872f0e722e62069c0d301ad59ae02a841cacd33c7476283bb19c9572675f87d11bb937ce10d94ba9bcb37942298df2ab8f06f40d98206a9eb2bb458493bb131113a680a84e92b923ab2a5ac1b30256)) (q (ReplayFast.packedGroup 6 0xe2c4e6447b928a15344eb835d139a1ad430486071386273c1c5c5cb291e274c24c8141298e0e2c4e8882b0bf2210c480847b084622e44ea46b58e261c7435e86b5128a15344eb835d139a126426589d302824b24a8d89dd25a604c440b88b9175a24044e78065042602fcafb8166902f27444e989d52b324e746c746b58a9a275c35a84cb259227444e989452a364b4c098851713aa4e74a7446b5928a0d744e687130e3a1ad4a8d92d30262274425b8d828bf753344e8454d8a66209c4a2435d8e262514413906513a20d74480916509923f1c4e941e38ce61b14211915f1082210c429887503c641521aec35d13b241944a2882716d2273c2f680bf0a9a274c26492a51fae0e244e58817082115364a2882720ca0d74b3c89d886bb27444a288272416145c4ea8945104e482c27c9065097218044e1834d16d2273c29485ed13ba1cac32786c506ba272c114854d13a619cc21190aa86bb27741468901042618042fd871906ae0ba4603835d0cea0c8c1939603138e272414d9154a41741944a288270e2645ac2a289cb099245e44e9506593b61c744a294e1104d2da6aa4920a904f275c5b4882713b52da64eb906516d22402905c4092cd6275cb40920b120241944a2568193b62514413c82713a159ae4a285ff13b2274cb35967913b53f1e8bc8fc6acf317b44e89179223959ae2ff860b2cd555261c992a4a23b19cc2938733139645ac27c89d1138a3fbc191833313ba272432786c7230a4472905c945139e182c4e185ed1fd24a4a5b4cb69241621947e189451402272c2f6827f1aa7231c4e14827896614cc2f6882713b20a34300890113862774a668fe91aa544ae7e188c6904f12cc34888271202419683290b989662742832c5330e321c7414489cb0fde434c1918e7b138a4c64aa489dc9f8f0a244e54827842e1ce42f6916320ca21944358fc3104e1df4449861b0ae6231c4e1860b139e3d5c8958ba91f8e018c03b923b2172028ab3bc9c30c16273a952c7130e3a1324952566ba4ee5184147566785162762b30c27f1385433e2dc8252936f00ec4db90ce9587160c561544f851a513c52b55598d025562968c583046a1ec44478657231618ac71550ada5a2259a04dc039215a026a836c3d120d9459e28c9166ac5f0ad47a85175806645d2b15c1c9181d016e244805aac43475cb358248a93f527cb0c557f80ca5a4277ad515091255fa668c1f900dd0ece1d983b1077a33421d9cef5076633ca440c069110248ea8f3c0b11e8d3a9e12f825b0b9e479a728ca9f0b4a2a820e9c21f03a604a40958e509acf1ba45cf4d2b929a0cac4c64d15993638c41dd8e2299f7345467d8d2a9a2b359c68a81a11d4d587e2fa9382ac2f19b423f5601ad023c32ae5d3911616329aa77c21f29dd57261d184c9074d56ee9c8858916165712adac71f1f7b1c0c97d45978b2e3ef2accc5010a1a2752778cce51e3a0ed4775414f9de259e202dc05b029d564e1da8d1a8fdf275c7db89ca877f16945ab87ef077d562eb008a7aa5172a2c5278a6d251625729bdc3bd07663bca97ed2fd14f14cfe9c895409a1b134c99f84d69327264c3fa4485890a34328dfd1bf14f9394606595c69bcb111422d8f0a9b8f4dec6f28dc69aaf355c728537ba6f6371aac4c3b9076e323aab8c57f1bed1ab681386aca7430e841cf8017274137e62dc8df8aaab10fc161554ba7a22922a66d4cd0a12141c4ee552f889e3c1a967d2cf058d548e71f8e4908a638e2a8ac05d0055533655b850d13ad52de7748ce31bc23e9478d54b5a5ee496c5d754b18b1650626adce5316be356aa44c84329992d865b08fb7166d520e15b95c4a75b2a747db8a70a69f2acc2d28ab4a567580c521934f203628da587cae920362c3a7c7c721092d37e62bd85e31f1e3e0a5adc1f921992d2686989ca96670a241a14acb96662d245658a0d16b637e45b04dcd990a0ef46e65229850251da8adc7170e1e56d26fdc569049137e606392289bef37ec6fb857b1bf137ee2bc85750ae637ea367d16f1da6098436784ee82fb456c0be51718c224aca4c9c84322e24b1210ec21d275924be10e8993042624ba47ac20b11e9264e10e93ad132551c6397853ca86f293462d8a54901b275c55b832914c91e164068784a7770e4c18e4a5d8412073c4a746f994e6293453a86f914b94eb610d958890ab36147178ebf10aa3c621a8c3512a954be6b448960825b06c40964913817a031c48952f39462270c50f9107145524f604180da925724ac869893c9ae72454480890b1242247c98688f697172c9c6b9494b9716252a727c4511c9d4b8e63f806e9ed33da41244e718d0639c2377c72b0ddd4936099919524994ab6a4182c6818703e422880c2a42b1da4004806aa39b15e48e685aaa427075479f81292aa9482602393749ecb3b9466f8ddd28863c524f9c6e913e51c8e7b28722811f023c90942a9887e0aa28bcc2e9277505fe055817ea1b30cd486c40d78a66035a2e5c741255909de0fd827684f7172c13d4e6d803e39b20e0d139038135c66b8949ea17b17cca9744398aca10e2834c3a92ae11e6e106879a9e7b1494a1b49bb897a26ea556c6832b3127ce2bd95228be3133490a401d8b0e0072154c10d055106161518184896317bc2f887a882fb2adc556850513ad034679e838501a24dd479e84b101a2) (q (ReplayFast.packedGroup 6 0x4d9c0ae8846938f067c06349c588ba068c09049c380724f342ac908a9347160c91148479f4601b2207d23b244248fc8d1840f23f111f642381ed248e11f24a2c57923c60ed4a9649018af20ed40289174919b547c92447bb876a48823c3c78702411dc603a87bb0ee222248d580a30652512a424c5730b5242cc7c948418b7216dc708482b8d8e0ca4a4d41d78e4e500c87e81d6904f41c47f3481792c2291c1748ae28ffb034c83e47ef9f923a6a3dcc9b326811e562bf95f08f2359ec0ea4779847e0a3a35bc273051d1ad624282068d1b00e48e5823a8cff29fc536891111962a2233ed1af21c2512a302c73f0c09181e3ae8ed089eb125424887110e2e13d49e5460385860d02300cd47192917ee507965a8bf304ac02445af9196268a12bd6031c8907d60ea8cfb018d079eaa4860282db05cc82f40c7928a031c0fa823d03cd031e06389d702da272c73d85fb119905b60b689cd0bf2276c06389d70e8634d44e984a704fe079e06389d7042e095c4ec81e712024b0c4328fc30b5d17e606389d704ae27640f38901252621c43fd8997139621947e1827f0b5f270c2fa88c683cf0a242d781e713b516be14489cb13ba031c4eb89d1096645048699603064e19fcaed89c883eb031c85c89d682db271406389d713ba1cbc12b89d926ee21c43fd816d139607d4a67416d851205b20fac0c713ae2774397937710e21fec25e89cb0fde07d473d8323064e276c34189c906bb4c6436882450e1e2ab20b6c0c713ae2774397937710d61df410b890100ca180413f81550c0e272a0aac72f216e05540b6425784ae276c1ae89d3018e0a3448089d713ba1cbc10b9511139a4ddc032886b0efa0a342d7890086bb031c4eb84a706ba0a2c5a4435d938a031c4eb84a713ba1cbc10b853d10e21fec1ae45af850618021aec25713b61cfc146890113ba0a2c4e586b51cf5095e14581e793960ba406389d7097e434a0efc86b03ca41aa0aac1e503be079c0aa41f59396031c7da89d6818f07d44808289018d07d6063966706ba273403281f513a612ac0638fef0646095c4e180bd042616bc325814101ce1ddc3bc92551142273c4ee8bad13a2400c4ea435d818e0d5c2d78257138607d44e9835d28c217e433e89da8bf31d241a794232655031e2d7864b04ae270c0fa89d30282272c1e089db018e240434685f90d6e273403291330f221df43fe46b793961a340fa89d30b5e192c1e089db018e240435b950d0e62277235bc1f513a616bc32589cb0782276c26785f90d6e05043fa884308fe1bf61c483cc8d6f1a3412b89c303ea274c2d7864b0782276c06389010dfa1c1c5ec950c8d1b07d44e985af0c960f044ed80c712021d0412b89c31cf61a0c4e294e1139a277434686b586ba452437d89c90da20914556468d80ca1fe43bf87fc87830854256867305d2301a063c5af051a27640fa89d324ee27344ee89d10c96095c4e1835d0d1a1ad44e781410e7612ac06390bd0bea08541e0925502ba0eec3f8883b11220d7c23886ed26ad1ad693b909128351a3693b89cd03ea274c14689d90e76095c4e1821506c21fe441794c70d1916be0fa89d30b5e276c4e88257138645e44e5828b0cfb27642fa911c8b5f16bc4809277139a0a344ec874103ea274c1ae867d2ad645244e3867f0f2a1a364e78227270a516c9b5467f85122cfa33ec5af12021d0414489cb0cfa519c73d467d8b5e240493b89cd0512272c10a825713860a344ec85f50e8207d44e989d109420504a6787f5108632cc1da96170d6d16be2d78609899e1aea302c6b70c4619f433f951c8b5f274412b89c303ea274c4e68065017a084c3a084a10282039c3bd878f1086059c35b866d29f211f216bc0bd0bea16ba12bc1f513a609fc4e5825722f2274212bc60513b6133c30483a904fe07d44e994e10d76421c336867f138e095c4e892d3026212846ac425793b6272c13281412a3627442d884a11cea1a3417982571c06093c3dc887b05ae153a346c9dd1396272419f83271c811826302827f13960ba473d89db0d065382302c27f13961814303c23d1cf518160fa89d3139a12ac140890104fe272c0a091330f1e1fd462e828313b117e60fa89d3094227422a6d3d3261107d62a689db06ba132c3408741084e07d480287268a9b17e44ec87450a9a273426491651202084c1ae8603139e3f5c4e5873705d20d843fc882f0bf22764302838921520a0c4e146058a9a273426483cc8c0713241c98fcd2cde10722fcc603138e19d42fc89cb05d2533c3fa88ab13ba55d44e846038bf2272c17494cf0ff220bc2a689cd09921a344248d9f029a3df41c489cf1752240485f8517236e0b822fcc54d27ee27322a6c54d0bf224041c589cb2cce17d4b3045f989820a344ec85a50bea270c2fc8285139517e61748edc8a9b17e4480828d13b216942a646019e92270a2fcc38b139617e405e96608bf30e2c4e5821300ca16bc07389d90eee0a1c7e18d528717084c03284c10e6e0ba4882907486bb17b41ae89cd0716276414685ff0c0224044e789c3128a01941098fc122561dda1c5c9450bf224041c589db0bda0d744e68b57112e1dfc03282130b5e3f0405e96768bf30e2c4ed835d139a16942f689450a9b0a244e5821505d232ca23dc0bf1f8249543bb438b928a11ec30289c30c06273c2a689d706ba) (ReplayFast.packedGroup 6 0x51622e4c2030b91173610185cca197080c86552a584064caa6a6c2031a99267e101899ea53f080caf54e9384063a4a014c20300514a5e10194969b63080c6d8471584061c52005c20300154a0e101940ca4fb080ca01527b84064f5293cc2032571498e1019364a4ab080c98e524584064c9a915c20325d546d61019282a27b080c9225011840646d24cec203133933de1018cf68a63080c298500f84064042630c2032279190610186408e4f080c80741098406042235ac20318c109de1018726840f080c10341c1877a4a7a077c2030d69023e10181af2bfa06e40054059810e48ac1378f4f04b651b4077835d00b23d3c2b38c37248e023c15e4059840648ac137808704b609e4a7d94031e9e159ca36856301de0d748eb92490492016413b81c0a4930f3461540ef9e9e159c043825b29f609e41868337248e4524a5794e303e2080407752478406092467b80ed24e948e6976968d2ca9097e12f82412a3548ae0438bd31ed548a615c8f50a29f119c8a7522392d616944b44e519ca22a0285dc213217546fe0638bf397e646fa90ad68d25d9482e7318f191eca1a7c78a5207840647cc06d93649ecf1c5c7b3504f82623592152c01b054a5642378d04f0de147661ca967ca1e343c4a3551cba3ae3df406a51b3a9060cfa13dd13f28ee09ea8d8c265114d2b2691f8ac8a29f11946c5435d8d060d72077c0ef1eda021c2b380af2ad944ce4c4832b128d44ae9a4854aa0c718ac22b80f924713a1e109906322652c8e7438b271b792c6652582e714d126b64d68b1912c126b659189aca23b4d9c3d8888f0d3e11a43738654a2271a7c6c5510f8f62223c4ec4e11a83215948cc494b812e1d32481c5831c2123e647c8903129518fe33a863ea21315dc887510581ee047a87fc63b233143862c392512052500a86fc481243942f634f923a8833034c20c50b9877a312a5bbc4a516ed3ad61bf880110f6201444786570aae3ad27f3c3eb1e29027617a8081219d00563c58775023e005402f809c963f050458f4f239fce4dfc23484511e4542de8b584d691030ed40288880a16b1ba42bd85b9289622143db87cb0c5a310a859c36b0b2a3042855d0751a7200c4644434f952e311c5184149a6220d3a053c0a7035e0524ab050878bea09b2838c595076216aa81fc2b724f13e162bf91f51cc9384601e886f233e48543d9442f8f62223c3d9803d0c5610bc4ec44398ad610e2576c36f1c21275e2bf8f8483fb07ec0fe492f8406275a0b6c50302d923d62838aec843b24bc299821c8423084447a408f8216023a81ec5c7207d08961468224a063010c05a8d798372080c6bc4e6d803239b273fce7f2b5540b694b83428afb15f4931434f869e59223abc21f0ead3d1e00f953c9e7b1cbc79e4eed802e3bb23c9c2e70f2530de1018f4696c70f74a844b33a7a6309a58dc683265d2c3e1018cf7292e453a576c21709665372573c1df21692b06399872d16c523e6105820d041e23e255fcddf2bc6374a306d3c11da618348f242258b8e2afc11282272c6e4d8485f42858d76593a112c5c7160a08941428b0b0ac249241379023003e4d8c12442858b8e0a241128b050502097c8638019004a0cdc097955c844b171cb1b82252bf62cca112cabf160a171c5858e3b0b124ca481f95fb044a57e456084f90d76528c58d4225850a089489c80ee9583171c81f95fb26522b049148400958346cc61b9108957f0a0455f485ba782216a55fd47722722c2c2c484010b8e097c81e90c7227240b424c8b05049613e45f6899b210e0824112929d2c062c3c5608abf15da2b9c2fa82690e5a41c429c4ac1a03641dc56087f10bea43fa816c281043e171c89c902d2062421e2e3903f26c140b689c821f0b8e44dc8d990c7207a006400f833726c24d94816460d80324e9a2e0c5c10c19166e24984910b360e8a83ed4a1070d354606394cd1aa22a8a83ac033007a31da835c3bd19a54196abf95e0a0bf54241474ff79fee377c2bb8dc49fef15e42c28ec09b931d146e44fe7a6fe364a7e6d005291e174a7e4c4d927b53ed61dd85771f693f1e26d8f549f0b01dc8258f850b6e1a34282908a9f6b480400391129f370daca234f4980a200cc8ba82371eee510c4a282130f561ccc7fd93e29dbb05948ba4ed18d463f92764cc692b263492755c4550eb93a2ea7980c69cf734240d08d549ceb55bc7c44e478646514c0ea80c69c83161c02e859f074a121c1d191d90d664f542b786390c7a437c30594789c2308c49034e039e0e363e1dd8cda83af1c4438b871d03ad1bae3758e491c861b9c7234d59a29e515a558cab12bce2ada2a9c3bd0aae154c9154d538e5a1cec196412588ce00fc0928ff70701351e26c91b699f73e5c03b91b085570604155831884f7105c13d8418996735ec22b8eea8553009489b82a883fb07e40fe8eaa825b04040964c959d1638e25ecce3d1d3a1a7c75049cf856a273a5b4cf732bb12d5e01c91ea969316e47cd8f92967f082c107895a949b0d2c1a38a4c93bb0b1c52349dba6ea580a4ecc62b24f518760a0820b0a0605b408d861c93af071c7a349d5a0961ecc3b987ab101600e42db807707b2028c26c927c8ee315fc01c87710f5e08da4e9d091227e58824e8cec9091d273e081953303763d424e6c00900be4e7a4e5c58b18552726a3c9090908f)))) (q (q (ReplayFast.packedGroup 6 0xeb40fc808520610eb600a81370c7640340f48523040e12345f48c1d08b22a72056c10500862f840d781b9015a032c0a58206871b31145ea83b70a4e148c617844722ba201442784c30d4a2fd20f4c1e9181231145ea83ad0e121d3c3ff8c5883d307a40f5c1370b1630ac00a41e9802a0ea4622838d07f60fbc4078c4d03d6309200ac0150a3207a46224519802a13a65938bd483d30eec5d34015976e04dc00a83a9181252c42c58bc5188a0e1c5d3851917aa006c1da8c351832437c61784e903d230f2274c4510342149429184e90a22309443083ed0f6a412c6264519974e0ef462244e7a53649f45e144c7a4fa47fa260c5190306088c0e7445f93a250f45e9401588be2edc6048bc5002a07a461e81a1026e162c29485250a4e148c2608385098e284c50c8a1707ba0e6488a44c7987a04dc2c585290a4e4ebc8de8c2f08a228440f38a14898314a42928523140e28345d68a0a83d30fac1fb8c2503d2313200ac015026e162c29485250a4e148c9fd83eb0a3614741c28b6d171250243fe9001277500562608191176e2f1401b813703aa0adc19b8bd517d608b407b84c710420fb44128c2506da01dc00a8ba6898f2edc626840520963b4c3d9921f17c513060c88bb7178a131c61a8701187a139c42c886110161ed441084c11899139e09b85250a46144422884e68e0304dc9fd83eb0a360f0c4fa851d0a521494293852316da50845c444c7978a04dc5d393e709cd117e5db813708be3024a5883c3174e311461a802f17aa149c291823917ea1ecc352816510a2131a22fcc19026e149c6048c45071a2044407885d103e20849f58c4d184a15cc1f58c3d08be300415d86650d223d6c5d344e793ea30ba22fc5250a460694376851287030edc2bb837e83d7207c9f64137826e314c5db845f03d60e0461784e7181211ac95e44e7826e2edc1fc845e8703114c1c041eb88be04dc5db81eb07030fe460441eb88be314c0f58c4d0af604dc5db8bd500820e043ff880b27da0fcc612445f98a607ac6268c3d09ce117c60493f110ba201449c445f987a07ac6268c530dce04dc22f8bb689cf07ac6268c530dce04dc5db84651812117e5ea8ba700660fbc8e98c2483bb071461b413783d6314c6268137187a2f540ee8bc508d20684aad886e83bb139c61a86e7100630240ee8c2f08be3064287c3c31c21139e22d93ff27e1117e2948c4510262e9a09bcc5303d631340ee8c2f08be30d45ea84e7181204dc5e2810527aa3094b1484811832512c59344e787d64f54612413783ba30bc22f8c350af6025429285270a460de47c1846b28061ffc40284e728fe1d3c3e5888f16e6505c5bd8beb0902079c8c0918b18322d3409b89a888bf2f542878c0908be00ec2bd838127fa2022287c3eb03d230920eec1dd181207a4612850f07d630f2260d04b17a907a629493cb17a9077601d9056826f0b9c26081dd03d21c04293813716aa468c89648158d3e270a409c81323c513a603b85290a4a4f949f441eb98a607ac274881518122edc1d48581281e3ad4612481589d20ea440d83c3188a2e9c60c838d102a1ed441ad1e317a920861f693eb1849206e27481eb18a614942918bb7186a0fb41fb8385184a30f49f5845b104220dc42e883527d2144461793f5178913a69f18c0920c2314c2c0941b1036119461e940b178a4184a0d8c530b02206c229940f281a30bc27494232b864662a25c3ad188913a6310861f09d2508e62283ad1831506e0f58bb6a81b41849f181eb18a62edc6048c350b02117c40d5061a0c23092a05d3e320c207aca018c52a7d3149429193e8a8072edc6128c090b0211ac40d53e3a0c207ac6298589176e30949f183f718794f8e292852327d6208442e9419178a11a49f4506183d6314c5db8eb507da302275acc451d6a0fc461e4eb58076513440487b504722f52401c5250a465134232880290374fac40d906096df160475a442f8b0610ba0f5cc5303d62dba95ecbe917892dbe1fa83fd07f62f8c6128c09187a502c232880b0ffe24e695e8bd48e130eb41c641eba272089404a85d50e1214a429281dd03d61c04a0183f508364f8c49c8fe516dd500e1419138a7c74f041fe907ea7ab14a49e5d24127fa2092857d08f01251d5e067875728490cd603290bb215e059a0e8c181066a07429d4c69f23dd002e00583a0a6ff07247f7416b80ca084c434886b0f1e1df40b5937d83ca42ea9b2c02b086e555a9b0c5cf24f94d0652882e312c12c86767802a93572c844d5520d847a26b28b2c4c922c942262bf9089046d3c8e13a828e9b273b4c2024d8d9b1a3c8c9be8d8a95c709041474ad795c62494580897d29ce2b5a6c6cf231b26362c2278d8c9ca3478c019920c814329447288aa1014229c2101c92516022b8c9ca8af4834f055c0ae81a6814f080c05350e1840643827dfc2031f7d075e10181d696d3080c5b4532b8406576227ac20309e9274610189d085bf080c16f51e78406479a0e9c20303a53bd61018ef4890b080c24253278406577298ec2032a4d13b610184ec9d5b080c7564f7384063dca274c20309d14c4610195c6826b080c09a4e7f840639fa5ddc2031775480e10192028cb7080c32d530984064ea2976c2032b55063e101818e9d9f080c76752eb84065852754c2031d511d5e1018756a2b7080c8ad52b98406) (ReplayFast.packedGroup 6 0x2d7e173922c96bb1a7c5b74b5996fa12048eb91fb08352d56026804f0a4d2d360f882011e824caa27ec4fd17052cf61e4962d23ad2cee16d8f688d874c1c730464d8cde1b0c326872b088e45ca59bcd5b16be393a598d2a32cb92cbe0d881bb040d2c5e2659342916300fc01e88b0960f4b54827494b8e6e1cc45cc4117806e045c4a54b01a31e21ba574d5fd039d2b2eaf285ff1fb23182278d4d109e128665808ae9130a45e45834a1799be554c78a4a159b0a398c7828cdf1e2a22cc78c4a119422362242bc4e910ad284e9e88e689423362c69c8d651ace3602507c3b51b0d283601e921a8a7b035c29e4257858e095c5234093879a38ec1e7809307ee4f82049ca0d07da3f5c147841b1422283c1fb85450a8e303c1fd87110e1e07bc0f98b0b27220cfcaa08093070a035419091b72b1d284650683ed1fae0a3c20d8bc30b960352507ca0d07da106c06886b901a928361e783f7217d282e55894d7153928266f28f0508923c621bbd5c506ed281e0548ae28af715ec32a86570dce18ac78249f58066338a4ebce9f13a31b9c74d47d38fa64f7a4e1c70f182526aea248f92935315fc34649a18f92130a3f0c7e1247d264e5e1861f0c424c9a0e8c22103a124f60988d8a84b300ec01a804118c906268df960303124bfc2b78259219924e61228e7492630864109895a91f341644af46f1a8e21cbc37848c59e2e1ba478c48bda732269a45bc14120cd226e10a82e913262ffa23dc1410426019423d4523a202148a41cc69d007a21bc86b87b10aae223c41c4345889e0d1213ec5690c7209f412448778c7a0ae4a39487595663edc53c42a5816602ac1524873a2923da2422d43d0c762112430c05512790a96152802a877321841dc83b719e1218676d83bd19812176ac48dcc90b315fc43786e7237103be48f890b01de246a428c15f1ff1213e3738794909b453c3ae484b80663aba41bce9f1b76344c4ea8e94906b0cec7b38c56904720cca9f4505807a1412410cce50dce338a282c86f0f661e243d58833173e51142828f80903f25745458a4f19922a1a40dc043048605347c4913d2ac5204e6358cd7191a33b44eb8ce8902336cc3ae8e52901f48b45ed48058b024e02401cfc30fc644a484346678c7a0adc33347fd9cf6398a3d2c03321111e8e7848de11cce362476195bf19c51e8624c8d9f1365069e7a69162802b00540d341e3802a078a23ec01508f91d7e00a91708e1b00547f64709802a4392380c0151ebd1bde00a88b68a9300548c24529802a24c2293c01521cd149600a88748a4700543d14519802a1e920f6c01503d913b600a875e89d300543d044c5802a1c32261c0151189123600a889a88b3005443b4447802a21ca221d2e51a6a2a92216d5632b210eb606884d6871b0d0cb01838d16ca2cea1c6c3432c0635a218dc4990d7626ca0f4d2bb068504e64d58b3c81df23dc490867505ce085c60d8914805b00b42f39250805b07a42c385d50e7e0a3435883fd24f60fec1fa838d205254748708283051644e41d6859f048e3c84a598bd701de00b487b84d0805b00b40f485870e7e1ac493d83f5071a54741fd828d048e0ff42ea902921c20a0c1459139075a167c79094b317ae03bc919921d030e02d4afc8083027244f410486c10932192c61b831b1412402c5938ed913422d64a788b5c805b0a3439f85d503d2161c1fe86b124f60fec1fa838d205254748708283051644e41d6859f048e3c84a598bd701de006c02180b3264657e409c802d20fe1e041bb82bd0cd100b60f48587051a0e34814828b0e7e1ac493d83fb2a3a167c5eb828307ea43841d68f21016657e4021802d003617541fe9139048e52cc07786c10b1e12643258691088623e418d8a092016435c5938ecb1ae90c6eb2d89a115021bdc86188bd162e2cbca448b3082731264325813903f207c4864900f09e22b2c507933124ae406c59b40ef8d62126432584cb043a03bc05993232bf208ac276842d1f1d03be265821d09320c6cafc822b016a4d7c041913d01de10b609c8de71596283c92b89a12cb50c6e055802b01b63d2caac843725720c6c7fa43ad848a54721c6c1e90d620e0631c928286ef4ae419f41e98c3e181202bca8d124201944b6401583d230646228ba700ae30d400a8c09077613a209bc15d01f211448cf4015802a04dc02281eb87864312056c3bb0aee057423381a32081015e02b8c4503d6015c0568461007e149c29183b7109a0e020f5c16117e902b66048057002a149c29183f9187a11740f583a9174e057c262884b07f60fbc4058c4d27da309202bcbc500ae02b400a81b9008614942938be118120fe41fd83ef174e30f46128c4d185e11142168c450f5620d2056c057002a02b40e3c0ab17d902b605680150086126409b81c717c230241fc94b107de151ca049401030d071e0568015008606bc0e3808f232a302400a813729620fbc89584f1281102b60f48c1880af12640f48015026e0e3431d8bc50086403402b80ad06ee44f41d6848d17f607145f04377802a04dc31d900d020a010c01591f3015a2fa45f08549011e1c441bb43ad802a04dc31d900d008607a42948089010e546489e848d17ce2f7c4118c14815b088c5f04057802a010c02b80ad03722f8202bc015020a010c0f480830056015c60c40ad802a04dc31d900d015a)) (q (ReplayFast.packedGroup 6 0xd7e0668aa712d205b455984a710e9060e0c18aba82db0d7c5448abb08462ae4a839461275e031c97e8a790a2e05b45574423957625a40668aa70cde29e43a4916b212e13e428b8a9f018e2abc08d84230c9e4c0a337c0cd154e25a48bc8a9e86bf0d7c4b480cd154e541c55c90ef1ffa29e21afcabb12d2033455380c70cde29e497e90ef157205b45578bad11721aaa0b6c73112d2082c1af87f910321fd442180cd154e05b454f466f8dfe2abc3378a9e8dff25a40668aa711762eb4355c91d08f62a4a337c969019a2a9c362861d00ca3eba162d1d92b3d033606689688307141c54f40cd819a2acc0c18ab9252621947e1866f123a085c55d82c5153e4c1460d8a570e0e08f47f642c5819a2acc0c18ab9140229e4162929310ca3f0c35582e7148a295c9dc8f89047a1c3c516905915260e4c6cf8f4520411aae337891d019a2acc0c180d71572085c544806525522dd44358a570efa08f407380bd145919be337828914f119be0668ab30306280455c4183819a060c559866f051229e4355944f157605345228f5f14ce0c9c8a08a9e8d572acca9a8a888cdf03340c1891d15662a2425e8217058a2aec397947110d629143be93bf217629e405e902b14ae08f45164183953e1a040668ab3096634d43878743157629e443a90d306460c9c1718f66819b0b14066874927722912066ca79042a2aec54f80cd064e2914533818315720ba425c864f180e19d47cf4183962e0b12066c2c515761cc410a835f0fea1fcc45588a1019a060c3378ab90e82459c55791f70c961ae2337c2e90e3e12e47de4183819a2aec398821506be1fcc45087f5115612642658ab905d256d2066c2c515761cc410a835f0fe23f0c3fa88ab044623b42808aaf03062eb458b8a9315720ba425c864f25f61aac9b987030cde19c452b92f5029a15cc1038b4921b628b4066891d273213241c58a88858b031c55d86ff14f24bf47e287f90f3a0b1452b82e3160e2acc54f931502d22ae424c850d018e046ca628aaf0a2e5052583c50b18b50b1655d80c70dfe29e47e287f311421fc43f187f90f3a4bf454f82c525b60d0c58346ff948a2c4455d80c71fde0c8c1998a6702e21bfc52b8f830fce1e7483d8a9e8dff031c5888fef0666299c0b88abb0d8e0c8c1058feb15721ae454f82890c96046c83d891d204a1e5c37f827f1f863fb64638a2c9fd72aec063930d153d2c465598b11153d3ebe144891c9f073e0c7c44b11818e2aec285820b11ea12cc08d886910ce1e3c3cc903314ce2914063811b1576082ca76833314ae04fc81d816715722c443a1891d00ca34d45444f9fa5b6295a162c0c71576143453c873125fa083c533833f0d8e40cc7ee86f302220b145224f8385220a6c7ee8a669ecf295c522931914cd316e62d8a9f096625a27afc2e905c62ae4a578a569e9b4efc5224f479bc22c9c7614f3582fa26d2797c3c919eb16241f6929b082d33c667a869f19e205746ce4cf59b16057467a4eed8d1e3aa2735d091227d27869e286bc8a6f14dc0f289e082db05b438184a093af275c75049f38766559495589f32ae528265048e6a9d1300947444d939bfa4d6c0f890c909a5181696486048c1b18346c94b7790164f6a252c4a522a6409c5bb4ed98c7a3efa765c45b08923c1275acf1f1e02378c4d48d289d474944b1f4dbf9d4636fa575caeb1e6a39826c6c6432b9e36323acc37b0ab21d6245bc69f1bc51416a8381308957113c28244a1894222da23dc4ab08f53abe2ff8d309d1715fc7c94e878e1e3d9a723c57521790b7e13782de8d0b00647a344398d0a10e24a5c73b1295212e020884a83fb07bc0fe448584021212677c0211dd92da65b49262969308bc5a4475f89f2391a0f1c50103c51b36309875e8c3b128430e41d383a6473a1d9c3b319dd061636681848e37159438d485d90ba4722242c1f1090939ee1a1833f06160b0a73ac57929c90e0631b83809ca7570c8ad84c69ca30ccc7f74e4fac464e0a2aec065299207947434099813215726ccc4cf012535f66be94431b31392613f82489c8713240494e3f84ca3cba708c1d51f5d283e5078d7a9bcf07547454de5804a006406590ae9b9b021c9924db38b0636a62bf8f1e84bb171c8aa825c9ad302f467f4d679fd6413267fd16319fe21926adc77719ff3f0c8434cc98bea51ea660c35f20ee252a628d01118a132163a0946698cb15a41d242e18e2e566c17082b5177508a63a482292092152a630c033224904d6991813489c720642714c5398265004aab4c4d807231a212cc25918ce32140178cfe988b147c2004c3d8b1618f48144c358b2a4422617c3332c39309635886b31d51230e10c88c2983b0e8c26683a68c9b19343d44c1989b2471a49ed2ef12793056059804898132a3454394f714d9300652a879315691cde39b873314f1230e39888c323ed2feeaa58a3c97eb344c6dd8e9d20b638125f5ce491c8638fc2828da897d3105c20c81030c912f9e80b8087035e06e4ab1802b29fa09c435a4be3a55a19925efd3990d5d277635d8e4513b92f565ec8a46978b1b9c8454bb7a21e21ba5d3ce3d0d4a3a725cfc6a5257d2e6615b926c8ca31ec43d6888f10f619442a785ab0dc21b645b94b899f3e4de25c1c5830d4246444d14b7b8d3e4afa5b9c5910b261c225b6c60b27dd2d9611c92bf1ca2) (q (ReplayFast.packedGroup 6 0x10ae0238be103221a321eac511005e160c11b87b1111e1eac419880b00ee0fdc2c48d8728320ea41e18c411e2a3c1c77384db181a249c1a2862b00a20f5421580fb0b7a1a6c0ce91a886070f0c181451199ca2a241fb851118ee11a466f45119512322453c83f707da144428a8c7719be1e0c66d451599b231d42558cd48a230fec5448c631912160c11b87b314f20fdc1f684990a22336463a81a12335144666f8c7700ee318c2c182370f66217c3b987890f56202c0d0938b1796326c8db84d907aa145428886e11ead2a266448ca114f21624a0c83c307520fdc1f68ce50072160c11b87ab0f62202c4478a89199a332c662869f00ee435c2aa855707b22e742808652951300e45bd8ce094f30fec63443d389b20f4a533cddf1bc637646d788b31a71295e78e8f0708ae361a3c5c78b1b0d29162bc95290aae195a516c15d116927e616382c3066646ea4f4ccb31dc127967308d550896118c73949e18b8e494458549c3a8da3a8a4ddd0e9087e0afa4ccc265179d15ae4f4894705c627921bbc56b0c7218f48aa4085a37a198431b84928107021c042808306ed25a66378c98927b4d0c2138fd703de46ca48ed1c5235e3522482cc8d19da4cb463548f59a12067c71e48ed9332150a471c56b07be4eea45dc04521e122e659b8d548c3717cc30d48b1916234da43ad5bd19c5217665c815d1ad920ae08d8d548c371ccc30d48219912374c8f68d388be324541cf85f1019a1d0c13f8a250bea110c7f491628be32a741cfc39f0e86425a1cfc915073e1d0c2f88a80873f2584063820b147a3fbc19980cd075201941cf8aa30e5a2984547834902e217cc05f847b1f8243b454c877709962ccc2a484ed1cc20b3c528439f92c2031c51e8fef06660ea41058a61069205c47eb84cb153239ac0a08a25017a0e7c85d45f18be2133c12d45f1899e238c5cd41df84364ddc0ef89ba87c7146c1f185f11e9640148904817a4b63512401c91f11ee45e448b47f393f2031a3c5cddf1e3a3c1c2558f148e3f0e4c797430389020c0a381c22d0462369a37fcd3919f2361c82d8d4a8d57024c26780d08cdf086439d8fe48b9f08444548904883f208466f408b8116024420f45c194d22af44158ab48b2f2fec49e44618e8627820a1c11b028511563da9205007e1e2c08f8009024211843b584550b2e01ac646459786f2217222ac7b5240a00fc3c5811f01e200240908455220a1dac1bc85970b82370c86f8c8b077637a22e0c03f00d6323c6458577243a437c2398c870b2a0e443a787ff2901165e22a846b007e044471a85971a8630ec6734597807e0de421f8481268a01ac67245218d2e164c86b44c19896057c5aa9264890f04442604439842a37d45ff4423a096478c78d440781ce0e7e3be8518871b158c2b585c506390d7e9a08a70862f4de4902917d1ae90b862e7831684b7145c2a24227a43a555210fc1710d8e1c32102c7431ba9074e12d959723ad04ce6388c9c821309d48eb40c985120a3406483fb079202a405793910212017414080eb01da5702084c28d08462f0c06483fb079210e4058833f237e02a4057937501d603b48f39515071a3594084835e819310e414684231786570c9c8935905120a0409980c9079e0f2420082050b8a165c2698d0d0e96121c13b8f2103a645dc8df8d511b7d074e1708f2a819304cc21c828d08462f0c1128589271a0e1414480dd01921bfc6168bf481930a24847935903a60cfc10f914301922ba2099c2810512423c21c828d2722089406e81330b120e141cf95bb271a572c37f94df053633dc113866e82670a041448439051a108c5e193910baa0f3c1e4820509a634341c9916f080e3c8400c802501924b6c099821f2a4a35bc57e4439851a108c5e193910752175427c83f107ee0ff41e783c9040a0a2424c828109a61d2c1c984870b823aa4790827728f20a4421c851b1fe64b6cb068bfb2d0510e6360828d188a253c36991bf087229dc66090c30fe22e545688803165910e680d9053167252ec5a342059c86089c10244239b320ea4112828908464b24ab583a1050210e42c48f2121a21484a85950916c605f41fa908f2bae0c7c8df8ed68873108c35d84992ad60a246cc822508720f241fb83850d561bfc8bb92b28dff0d0c62b92712b5d1aae21c83c907f6423c14683f7073e0e141408d992722089406e866f043e0324587466f82fa59d20e9c1d326e910e614695c30bd61714b1d842307420352211c28d2b864e44112858722b65044b1f929b24fa0a041e783cd07f60e146f28b1b23ad10861c2843926a10e8626686ba873f0a342c483fb07da0fdc847933e86bf205c5f5435d941226b2181c39f074215a49f9416d820644ea066c969019a2a9c0b68ab3094e0c0c3398abb153e23d48bc864f260a21a453c8a57148a210ca76915f0942299c2108aaf2882031c9dc851b13850c0e55d8ab906ba031c0c180cd154e25a40b68ab3094e1cbc7dc850b10ca219c3f1879911420d7c0b883290d8e3f74a209107060641ec7cc862d0cae307c7c9435f819a2a9c4b484a71f7221a4421872f0e86299c522833329da536452b891d06964b5c210827f019a2a9c4b484a7028228b405e9313155e4ad4929435d9e9a060e53c816d156625a41af83230306316c1718abb148a295c193835d14cd060e0b681831565) (ReplayFast.packedGroup 6 0x19c68b8dc500ea3b049bc87b30ee60bcc17a8e2324fe51446b640679d82004c76185871b8a32e4033938d0b8618e4307856f128a167c7594067802637147618e4d1d824de43d587b70646092c033885d07ea30dc75c914525021a62033c0131b8a3b0c726809500fa0c8c760937919720ff475f87b30f12092c4808eb300ce35b487f83f5186e1f3c8a2927e80fb371465c80331c9a3b049bc87ad10f61ecc3b487ab1fee08b475e83cf26521a940b2855327ba238476e806d29ca12c4026866e80cf37140198ff7026e068c4e28ebb023e3af407890de802b46dc75d40139972030400985b91b8a15fc60280330526345c72682370f561ecc3db876904a6001c038807900fa041c74181c5250e031c06e801500cd041e6e28013006615fc72682370f561edc7ff81070b72093c2fa825300f201c43d887eb0f961d3c06082931a2e010c6028d53055a388c0818c4704da54547e18ac91d650ab61298079001e093c6218295059a18c44d0826c8527371401980130afe48da083cdc50b7218ba062c28d0199030600985b91b8a15fc6b6803d1972393442e82370f561ecc3d787b70f121da444491ab04a6093c003800f0182019c08f820d01ca1ddc7e190870bbd004e6e2857f05e60a4c00980c5020e3aec8dd82c91b8a3b146b6886f0f621f7c7268ca30333217417741079b8a3b146b6886f0f62223c49340c580263b146e28e4d05260bcc2dc857f045a301408180c5224e46ec15982b52182189474182f90dd22f6c56187ab0f5e22240cc93d6818b0a4c0628d170086004c17985b9020e4a1415380ab1ea1041e7628dc517b61ebc44482b51fc23a0a009ce4d1b8a0a4c179927f1ada3b040628d170afe4d9c3d78889020e004c19494d480270a4c179927f1b8a15fc1568ec11b8a0a4c179927f1ada16e401e82fb0f2a1844309857f018a345c08382f926ce1ec43ef87ab0c960a446028ebb23760b2442e939f05de004c34b85a10a4a18d460842fb9b8a15fc0628d170526041c17b82f905e649fc6b68ec126ce1ec43ef87ab10161edc2dc86ed0dca0c9c75f82ad1d7646eca3f91b705923ae426c82eb05da020445383db02b6054c34b91c0855b35b46e2885d00f5041e179927f1ada3b046e293670f621f7c31e8e83207e0adc083810f14920cec1568341253e3aec3638357059206444848ffd25c20bb44fe8a42852703146e2857f1c460a4c6b6803d046e1ecc3c4833d0c963b04726855b220a3fe42bf82370f5e22243d887df05f60bd42dc837329aa1cb4308850d21ea1ef437b455b90ba393219ecdc51c460a4c6b6803d0afe08dc3d8888f018a345c17a8e8305e63b1431688d11d7e072c3014293818a345c17a81dd1d0506662588694818b0bcc2dc8dc5007201d40628ec51c9a412c3d587b30f621edc3b987df04a2099434d819905760a4c1ab91f1119d0a4e15d8075007246320cccdc520961ecc3b98039235e0a4c34d80c51d8a371403a8ec11c9a412c3d987731ada06642dc87ab0f6e0944132876910161f2c01c809505e6064419e82b71c4603dc46a8e2304ca37142ea880f052e3aec2ad8625292a3ccc02585f71f12172c53cd5d5049117de9ce91fb0bed235616491d71d66364465c48cf9b8a0bb4313875b8592475a149cdc505e600e40628ec51d82412c3d987730d3601d43ad83570b721eac3db825104ca1ec43ef8341056e388c46782c90526475c8598eb2919f393442e82ea8f7b1a5c16682ec8eb706448d7469b9b8a1dc474141999b8a00e47c38ebe818b066471180c51ada371401c85b90afe301472682371fbe1eac3d887af1016223c44488cf1d7e4fe474182f90dd24f5c2fa8695262e1d6c75d46958d2a1a6c34f8700833337148d68e83018a35b401c857f046e1ebc44488cf1d7e072406387b30ee60bec0cc81ab041a2d5a0ccc0390afe08dc3d788890f661dcc7ef85b90f2e3f0c2ef85f5027b231c8f540c580ea371401c85b90afe21bc7ef87ab0f5e1f2c4058889119e3afc3de81930332031409e811302361d6c711847523260b9c726413d9b8a15fc2dc803900ea3f7c3de819303320314132886f0f5e22244678ebf0f56202c09e8e230eb751fc8db85f798323ae209ecdc510de1ed43d987ab11aa37143e580f708ea0b24316822d0eb61e9c025858f049103166e2886f0f62223c3d588330f6a1ecc1168c0521823aec31588b501f2115ca2289d90f4e1d6c9b786c50e5619c42fb813d018a1c32493cca313b11ef66e2886f0f661dcc01c91ae8f0701d43de8c548dc33b143158e2301fa0a5a34cd27f1c45189e7598ec117ae4afa00ac163002916f67db8a7c8a2b2a3452f9107150d139e8ad858709cd06760ce83d5033a00bc03b8583046e1eb443d8e4707ee162428a9419274a053c6bd80170036120463290088a2b1a7c2c182370f5a21ec72387ab10160ea41e195291dca15542ab83d90a024f320cec02f0b0608dc3d6887b0f561d3c03b83f70b1212646aa941907520f0c72d8e65234648ec3398699005e08dc3d987ad10f61da43d5874f045a175472d8e6317e201447d2923f23460bfc910819d01be3ecc0a0847d88fa225a1eac0770a2200bc2c182370f5a21ec3d8888f0f56202c2c485d507aa2e7434f85590aae189c3148a450b4e19541eb83a90e5a17cca0c8bc10e110f562c183d51b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cd46d38ddd1912116c0b2918b09be1d4c03688a5113e16443b0887b05c20bc2156c575056a0fdc2ea82fb055a16aca94887f1936337c447862d08b62e7217dc57517e2328473191e308b61942156c2ad0c1e153c1fd82fb11050ab61fd82ad114a0bee3da91e3189a08e2156c5950aae0fdc2c485d5008e2e7422d82ad1dca0414ae1938d00ba437401542f999ca3c746f18e6900660594a9491e30af253942c887b30f5a1da443d806d05c34e8c2a742ad88923b2c1fb8f08850f15d48c8937884c31b5c380425d8ae6378212cc60d2c820982129cac303ef169454641b788924b42065c9bb0b5901f66719607195901ee3a382790c45004e00a807b0806004ca528e0880f7004c70480590026382403d85d100fa032c0e581b7125e35b20dbc1111b8a32e40198ff7002638247268ca32aba21741ab94e48197004c704807b0ba200541ff407d9d0600547618eb90b6e371400a8ec31d8232e48f187af1112004c7048fe100b23b1203dc0131eda3822016c35b0fea22ac9b9401fac7a3d3ca028bd2802b3b0472680150d4a3af4651802d002638242e3908d0c3e188480884c6802b01f401680151b8a004c704807b148e007c313826f04ba0a6c8eb407d85f2371200fcdc5002638241128ff7003e426411b8d6d03ee096200fc0131c1201ec00a8a4706663b047fb87ad10f601f4307801f0b1e169a03ec0131c120894137828e80f7004c70485c7204500b600a8ec11b8a39340168ca3002638247628a4700fa431c13f8ff700f615942e386d510b6146c80c833f1d0501f618a830f057d007e2e3860f295a0a0c2a7801f1fe20ea41d18bd680f701ec12c938d0c1e0a0c9d490c70b1e3a1a03dc2e10b8e021c9e09131295a572a016c7190e1e4c9c00acec11b8a004c7048ff70d2201ec00a956b22b618e42c3860f005a3ac412c858f23dd01ee30f92c90b0e4a6a00acec11b8a39340098e09207a171c112801529c644e489b947704ee096400f8f61278a521c2c38eb317ae2dec7624015802609bc70440139c9a3714760807b0d22032c6b693670f621f7c03e80131d8237140658d6d26ce1ec444787ab0f9601ec3488ff704a63b145db8ebb002a3a0c7d58e232386462c179846906820cec75f82212b4e06dc0ccc27f19ed004e0098e4d1d8237140658d6d26ce1ec43ef807b0d2201f616481988027371403d86911fee094c76280cb1ada2edc75d82c30c8e043c0098dd52011004e00a8e8304a6032c1618dc500f61a447fb8ec51ada2edc75d91bb066e27e439f8741129e004c7268ec11b8a032c6b693670f5a21ec3d9876900f61a447fb82531d8a2edc75d87ab007a1aec24c8015045a32e442e8d9129ca3acc7db89b900fa235c2589382819701ec0098ec304a655ac00a8e8304960a1c16482fb020a0ab439f83652b86032c7ea42fb9d7601ec12982fb1b8a3b0434880151d063b147fb82390f62223c1a28ebf0c4e07243d587cb050e0b249fc8e23112a475c179813c85f7005474181dd04b10a1e03d80131d86094c7628dc5002a3a0c1258287056a388c0658ebb01fa48bc17cc0331971032e35d8105055a1cfc1b295c3202a12148168b2f0256032c35b42ada5923754756428780f6094cab592c90d22393400a8e8304960ab47118c57050e0d941028ead1d750ab603d80131d86094c35d92c90d22371400a8e8302060be415692271ac6096431342f9855e0d4439f95c2855b094c03d956b2592005474195a922920d0c82487411826549475f425380263b0c00a8e8304a60a4e15d8db0850f0a4462b93df06ae1f343ee82ec84a7004c76180151d06161c1298b991c45094e7268ec11b8a35b49b387b10fbe01ec34881991ada0a440098ec31c9a3b046e293670f5a21ec3d987690f561edc03d86911fee094c84685c511aa46c475c42538c1e187c310854f0b4e40441d48bd70b1e5044083d3d30836272203dc0131d8639346e28ec1002a3a0c083807b148e0aec6b6885d26ce1ecc3d887690fbe2f0c177828311a901ee0098ec31c9a371400a8e83020e161c3338e231d823fdc8de8ebb0c6603f4b268d6d26ce1eac3d987cb0ed24f7c14c82e705e601ec0c8833f17860a1c46a41079c9a37147608ca31d8a291c7fb80151d0632e48f187ab0f621eb43e5888f10f6391c759805d0b3e041c75d89d9068a35b475f82b50392388c370889505920bcc124813d84fe0cfa083c0131d8639347628ca31b8a3b0465c91e30f5a21ec7238eb3148e041c1d483cf0a9e1204307843f2b865912083d4ff01834ca4545407d9d823fdc2ab85530b563af41d494fe80cf032406840159b8a004c7618ec126f21ec444787ab10161edc033807d1a2e3b141fa83fd1d723afc94091c7283a388c26c801480fb37140338ec50b06004c01c88630f561ecc3d887ad0f6e1dcc447887b00fa324c12685550ab216ec7608ca30ca6169c396861911223f0c09e407d85e601f46e280671d8a218c3d987730f56202c03a80390646004c76180cd01462f948f5819117e63afc7f783f1101a3ae4a5e85f323bd01f66e280671d8a218c3d6887b0f62223c3d587b70072160c0098ec30c1e18847608ca30c4e169c2a785550aae0ea464990910ca63754193828b14f5019e0098ec31b8a019c68b807d1d824de43d587b723d23ae412c87b30ee60fc45f28ebe80fb) (ReplayFast.packedGroup 6 0x158c2b882531bc60fbc6eb8ddd1ede222c447827d1b460bec6ec844f26dd0bee1f7852c84fb42d47e38f551b4e376426c936902d9094e5ed94390f5e22242f185590b6e3c041298efc835752c402394190ae24e946568ea11d3a36ec74f91e30f5e22240d5827d1a260fbc7b78e9484fb3a7474f88151c7906ae6dd94b1008e32b474e91e30f5e22243d987730f56202c01993a51d3e3a845fe94190aca15c408886e71d360fe41f588371a263a5428b89a9013e01dc9ed8f97202a083474b84e10c5606ac4f387970b261b3212ccd271dfe3784346819126e906c6561862b1a3e2b0c01c85590c564224784419d9e3e34a4780931b1bc504f678e8f15283a3c1a080d54f118903fea58934b0d760a1415f8103008e0e1c2b1856101fe4da408094b1057e040c023805d0746545469883dd0e324b7c5f64101850a0afc4dd8c272a6209bc8b640ff870e15849d280ff02025544545933308920eca080c9f316a103fe02e8ec707460f84a8a4057802604b409e94b100ae3c4c7308047274a0e1c7888f0f26961aec6ed8561148e0ad4716862d01fe348482588150f5a1b9c43d8f0d07d6337477c8e4727963b8c204928e81ff376c78883f91e1a1b9c561405783ba015a050cce10d3e328202bd4190ac6158402393a5296204f413e8057039206c40dd93a7252e02840b6913b24c603fc1399321033a0922050c1b103764a5c02381c9274e52c419183372bfa0ce412c908507ca4f4c9058a0b2a0e442c7ce89510d164a2a02bd4190ac6158402393a529620c8cb17812f280204c45f681011ab23dac124826504e60a0c13f80c7179e4cacac0833f00ae0c84ab580a112a21434731427da832158402393a529620a044e789c904fa50040988bed1ab2092213ed359211e011c4e781bb2a6633dc094819da8aa0bea096c01305c209f41f680c90b1204b41e18047033a16b4098913b2a3e2fa40dd872704e6481a0cec3ed07f604b454483f707860ea402382b50676067417f8da30b8e0cf20cec3ed07f60fdc0888583033a39946928f151dfa0f54215952e833b160c01982370f5a21ec1a8819d1dbe391c72e4351a59a48ec68d433b9dd6378c78e8e351a523c0402885950066478c03b87ab15da1d3c78591a117c211cc6b542ff8e0636bc59a8dd31bbe375c34f836b0b2a15d42df855e84fb004c170812d07860ea4023827d056a077417f8ce51cd23bac6f18f1d1b523c7c71a8d29061e00cc8f18fa50b2a473417387ab0f661eb4407874f0ed221ec785840f17c206444d442ff84fa0ad4381812d07860ea417f8df71b5e2cd46e98ddf1912378434f8e4706d616542af8879182216c419e8da285ff04b413e81dd056a0f0c1d4813d008e044419d82fe867b3dac811833717d90bfe6d982350f561ecc3d6874f0f961da443d833d239a4b3434f80391cce328470f8e5b05fe3e9431682130f26279c9ef840e867b1c0c78d8ce11dce38c47a9836b0c5a1ea44f385b91dfa529470c433b9b660ad42c78557067608d490587ab03921f2c09780f106a21654732833d1c610d4609780f11c4e396c19ec29705920d4219dc5551b6608d43d6887b067a003c078812f03220cec4bb8d2518d2391c68d433d8b1e155415a833b067a0b241a881b103760ce494b8cf712a209cc2668e9286a350041248273050209fc9958951099e08aa19ec33d19c6378499b8e32867b55c437385e3110a22343e587b508ea2f6c6d3433b9cce39a46848bc51b5d0c561398248861f33947758de312023c7213ec12d078609f417dc04702da16b409e8111026244eca8f91f3209206ec07f872705f6134c8b5910b0a961c44ac889751cce39a47318e5f089e1b9c06689af16822c7c5dc42fba2ae125c388871704e63da213ec12d0786133c02390490b5a55ac0ebcc532a4a482a096c0470b160aec5cc81d72c9a1acc098913b025a547c90c81bb01fe564413e866885c3004c156813d18663c3c1d4804719ba0f342cf82fb0baa16241fb80931e1a376c1f685792af20b84789934b0d76268c27d865085c30aec17042fb802604f478882fb0b160aec5cc8e2d027a16b478183cd19ba3c3c6ed803304721eac3e593df0592475c132826f244e38547ef8d2085f7004c09e8f0f1e2215cc1e68cdd1cc230cc1d4832302223c4c9a586bb1bb600cc4d190d70a42291c3d587b10f5a164415a87b70f9620cc447887b1c5a153c17d8557148a194c36686e7107611b217dc3890c564f3437386d70dbe1494246889527be210c3f2885301fa0b24851843323ae13948d8817a855b01741e6413d827a1a44b26934d027b04f415683a929620bea156c13d075252c424c8047063612a4156962b020a3a24b398ec70e220fac2a242ad893204bcb15831a827b0ab424c830f2c9a04f425483cd008e12644d3962b025e04045f094011fae12a406a8dc90706011cb178649062a09bca3b905e862b167cae2833e827b1264023831528320f341c9833b2c5e04bc5f08bed01fe04048e5842104de51f409e433b89322f7a18ac38315150c3e24c82fb29620f3480282bb0b5a011c098946928da44ec629951f038a1014393841507d10bee24c86ba855b126415682f9850a0b864e18664855b0ad415d83f70baa0c8c17c82ad1bbe39947188f1519c218b422d8b82855b0ad415d83f70baa0c8c2ba82ad1b5e)) (q (ReplayFast.packedGroup 6 0xe648f292e280fb011c74f8f110202162c03e9545013a1984082918921d20f8c5f0413d851217c2082cf111e2e3c24222896102ca338a04ec101057238cc78b8f11008e18ec32e86391e12111404e8c0f285a22f44b084fd08e60b9c3e9409d813a3f5c5c2407d80fa040204ecc5302f901f62c58f170b5a19943348f09275e111457f95250a1650b44f6406981fe015c009806900fa0fdc0d581a507ee37842bc8f111d3e0fe46938039013a3c7c43b8e330d1a0ca489281051e1102762bc823b0f5a21ec01c8c4907521b8c36d869d21ae2dcc2a7407d8026015c07f8069034a04442b9807d07f204f4325887707d606c40db8d1d1a02341401991e30f561edc3e5809d1a06041468f863327be279c16481f6836f04440d2857300fa0fe409e864b07d60fdc0d888770e060ea40db8dd71c52108c8d687ab0f5a383c3e5887b020a3bdc1b7863327be0b240fb95050b5107de2c782ad161906de03e802f022206942b983f9027a192c1f583f7036221dc37e83a9036e369c118826301c207da131c0770b6e177c67d888506521f2c40580fd27b6376426c91888463376c017809f0ede1d9403681651b5d07de6d38077005e08c48e2876d101607dc9ed84d909c246246ec42319b4e1b9436e804703220ca411888250faa03f45f08dd881fb03f4a9542318c222f4403b85b70ae64f6c92084d9175246244168dd9098a164c60141f781be2f4403b802f10164f6c92084d9175246244188dd909d2013c57641b780ee16dc017857309f2108c3468b150a561eac194832b032e202c9ed9241175220a44299055224a38b470f81650d4a53920d8cd131b763a54825868d0b6e01dc3d58b150a56202c39680e125ce4f6a09ec3f7034a01f41fc8573027a0fac0d8413d827a011c0c88be120e606dc37483291bc63c2c6308e34836f39146dd8ea1036e3a5a0d8ceb50dd2344c74a89a91b7501f61fb81b100f9041602381050c762f745f041b187d621dc1fc81a50ae632b464d8c6919a6322401c868d13aa0ca428b91252312336a0d2c3f71e36069474e86e91e3906961f5887707f23a7477e8d251c62377c2bf80390d1a27541948517224a4624783413d9d321ba47894069802603fc02383c3034a0fe41f580691dfa34946708ee700a2377c2bf813c80d3004c0fb804707d621dc1fc805701fe06c40d283c30ae601a46638edf1a36389c0178dd30d1a06441948be1224a3b82034c01301fe06940fb858b07d60fe41d4859500d231a46698c89239a00e4118406980260fe47a9801300ae03fc0d281f707d621dc0d886e9075204440348e2904a6375a12cc5b91c1d094e2b991e31f4a240495f8f490f561ecc3d682e70e9e1da443d880f081d01a62ca801301fe06940fb83f90b160ea40348d01257e08c64f3819d8d2218943304069802603fc0d28573008e06745e88daf03ee004c43b805701fe06942b985b7046206c424c84f90752044403442318b2a0dac34b923b1eb621e423984770cee43a471582310f5107de009805701fe06940d886e907860fdc023807d1e3a3bac2b983f907d634a4780819d1bc501a62db80770fc21034205802f0dca1b743748447091a20ec429847100d223940bbc5b70b2a0dac2b981770f5101a601780510ec61db48fc8069238a084c0ab81970e1905de028836b10161d34214817727b506c60d283c3195a3a747488573008e0fe41f58d131d2a06746dd41a587ee06940d5c3eb1dfd06961fb8f1b034a15e46f041a587860fdc7748ce3008e0fe46938de1033b014409ec6bf0d1a03c47c640ff80ae004c02394b128324e942b885630aca06ac07f810107f20fac09e8f1f1a4e378477f82350d1a1eac0c883290f6e1f2c7ff8e1b034a0674719942b112a0bea0cec04704b205b209ec1010dd2378c6948f011d6a00e44ea81910652145c80a8f0b224a41cc71a40ff8026015c0d580ff2962011ca0c85650ae24e9409e83f907d606740d881f71a02377c6eb85b700ee3f84442888b1016223c1ec84d9202a376491e931683ef004c02b80ff2962011c09e93a507f206c41f5819d283215c45ed87af1112178c2ac85b715863d8c77e41b1a962011c9d283f907d60674a0c85650ae2378478d82350f561d3c67181b10a1e40347748473234506c67339583036106961378bed04c504f60d594b1008e50642b893a504a6101413e813d1e3e3c5c6f08863034a1ec44bb87eb00ea0cbc0fb8e1a827b03fc12994b1035650642b8813d1bc637746ef967105fe0bcc19787eb0fda222c45285e30ab248f432942ff81fe52c402381ab274a094c09e8ddd2ce250642b8827d080a3b4c6d1867d005e322209ed4b1008e4e94a0c857104fa1014825908b0f6216e43f5813d1e3238740d2832f03ef0bcc769413da0961ec43f5888f0f66217c3d5874f2872422c2da85b30ab21554a0c856529622b0c17f81f702790bfe24c80470a1e403480a847309b213ac890936500960bfc78a8ee50b4a0e4217fc1a5065e0cc428983490d2a434a13ecd291a02349c5ed87af1112178c2ac92cd1585094e0d594b1008e50642b28571274a0fbc1298f1f103a3c5c77f827d1c3608d43d587b11016223c8e3941d09b20bee80a8f0884fb011c9d28f17103a52c478f83ef035650642b285630ae208d43d8888f283a14b4784425387de52c40d594190aca) (ReplayFast.packedGroup 6 0x384494a83230baa03345248a411212290c06386c51841082662b8de683b30fec1fb85891616570c9c683ed020a0b0c0ec8e1118ae4a54a92818b1e325684ad88bfa83b303248b58c570d55062e0a78a3c820b1624074818b07da456c5e1929b161649f41fd83851ce207640c580e9020a58fc15e832301920e141fd83f722b6162494d8bc324fa3664585820907da192c2ea8d3525c61ca43a1838907360e64a9b95bb14ba48e41c6898f125a34444ca438da5ea1c149c18b2a820b03a40c5915b07da16248468bc325362c2c1c688e324fa0fec1c28e7102090826074818b22b603242c485d5041258fc5e1929b057a49f41919239137e23fc46589a4841303a40c5915b07da03242c485d517864a6c585927d07f60e141048d3525c61ca43a1838916722d1c68889328413062c07483fb07da0e145e18589161639c48ad929b24fa076608283cc831703a4064864b0baa187c3109011031612641e183ed046236c420b951d1b3249f415e86c106460914120828b03b216f4104435985c64582104cb4515a22ca44a18b71137a0b8c1ac41d9843a10820c5c5e724a208c2074c3e5064603a41fb83fb0c96162430f862107da103c24c90c500364c9c93e86c11c82105c21190f7051643240c584cb067e08240f8959b050607640638a5b0ff907662ea92f503b21ff42148a170a1a27fa214ca81131a1434b054423881e03a430f862107ca4c9c8088e4124fa1b04191864b0516547424c828d0baa091410e842116c2296c3454421a5ea1bc453b440f81d2188430f90110bce49448ff43e581d20af430f862118a103a61fb858907da0f94582915b2c7e570c9c8929b178649f4348893d020e03a499f8cd1258d062e278818b237a132c90e43e5857a58fa1f1c2bf29620af21edcd851e32377478283d58b062eda1d9c37901fd0b4e8c182d2874705c40f643818cea11621adc3bb00250d4624192ec867b59a4235966c8677410c6aa433180261134232914f1e1646649a2432f80263ed468043279b123c242558f1686430de45eb9627164e377c6d78dd30d3e30d217fc8f51aa90bee327900284fb2e4429d418f831e0922133c5f30bea2b32131cb7909362e320ffce8f091e3df4248868903f233da0efc73b0e6e29ea086c021028e166a005c99d00160434a8941b7899237220c3d37f22d5060e03281de813b011c03e83f7013a162409c83ed01a20f349a586bb050a0ab42cf8b872af24da4504413981921aac8b5910b13b503461e183fb0b120fb404e80c907ee011c09c80d10bce187c3108b4d09a61c8492691b505f6547209cc3ed07ee0e84ab580cb09de060a04ec3f70b12011c1f6809d078608c46d886911b321ac43598d350cba26ec754951d048e061c074ca0b1ec901f603e80e907ee04e404e40e980fa03a409c86ba81d301f45ec8ea107ee3a6c09c8b8708b63a6203ec07d01d23a646568e3d02ca2e9c4e040e99c7a01f474f8cad07520f0c74e8e911b7600cc5bd8ea10b1607fa03ece9d195a36ec01986911d3e0ea486b8555211101a607f83a900ae004c034807d078603a46568e9d1d2204e474f81b70b1607fc34892b683ff16545a791bd1c423a5c71e8dbb00663a34a948b5f120104e674e83c31d22165465683a9027207de65683fb1a2600bc71e83c31d223a741d48dbb16f608c475041399d3a1a44a948dba81d3004c07f807d078601a402b81f7099a133c07483ed02721814ab595c3258e060e505920a8273011c1fd8b4d07da03242c484cf099a1a441e18499075221dc35886b321d25154754927b1b6257b4941951b0cba163c14581391cca3284a948dae827304e45c291bf20fe060a09cc21d2c6207fcae68319049609bc0c18a25125202f413387c710da51c409c418395623d92074c06900fa07dc07f84cf099a1a4400983c309320ea402b811102025514325858b21d2060c0b6813101d251748bb8a3d15ba0874397883c8307040415c954303063c6c67196511dd107de03e806901fe015c00983c30752011c0fb858901920fec1f6823101a2179c310861f04c6547413e82fb857e364c2ce8247263a0aae909937484fb0a2c6169603048a233415542638c3e18842b48641057e0a2c61682832b1a4552118c5890cc20e045e141f782025514aa1858b169e46f40c18f1b19c63ba47198f0900662d920c1c6ed1e2a337c7b28ee51c5e3c1440782e7120101f603480ff00ae004c0d2807d03061bb4786954503ee1a9478a41f7aa8a1bb4aa18cdf0afe08d43d887df0f661da43d587b70dda0ea40b280331dba47e417882ef000e012c77283270592167c867824904de385a0c1c1a500fa06dcaa181f71d3232b4023954502ca4014a4783cd055a501411881831f3a4d748bb922928a9060e2cf8cad006615fc34883a90492099413794e51c0a060c39291751fbe013484f423184fe1d0ca468f6883ef3a6c74c8cad034a01f40db858b07522d3c8de95d51c423a5c22295452a8605942bf8033046e1eac3d987cb0ed24f7c03582c90096092413f89ac836f04044e88ea0834b027435d83ed0b12011c0d2934b079a0ab42cf9579236e06c65048aa0834b027415f85ad141228f204ec3ed0b12011c43b83fb013a18e431b92832b85027604991ff200a027427789e114161fba082c2ad0b3e035420d8248813b4624874942b2242))) (q (q (ReplayFast.packedGroup 6 0x338a215c0d105164f4ca03928c84bb03443078d891f26352a129d187273d091e2bc825c841f378484c8d88833737847cb94771bad065615c8130824304841bc92cb164e3402090c16f1a42027467c844502de34840ca8d2902421a7469241218242349c04e8cf9032a34a4680886f0f661e240b78d2108c6443407b8d05001e1ec444787ab101610bc68f8d170caa1b9c69183eb1a3a3f248db4121813a33e40b78d21032a34a4680886f0f661e24231910d001e04843d8888f0f56202c2c18d171e76175468486a129ca195432b820f0e620cac2ac83ed22360f6468e41959a02027467c8d25032a10ac0cd8d271a2e027467c8f3b02de348411c84370f561ecc225845d10161da48628d1f1a4631a400d83eb077a312ca488d1d000e3f220cdc09d19f205bc6908d1707ee348c22e842b086d06566808d250af2345c2c5809d19f23cec0b78d2107520654068810501923424352816129ca435c21583570b1e10dc2258f9d17322e5c68f41958752349c6808d25032a15e468b858b013a33e479d816f1a422e6468280f7086e08e4225845d0f561eb468f87cb10f646f434885ab0a9e34242ab861302c2539414c925f273d06566938d011a4a15e404e8cf91e7605bc6908bb31a2608d43d9876918d211240af8725139a066c0ca84c0813b05bc6908d1700ae03fc034809d0752349c680857f046a1ebc44485e30aaa349422391cc82df091c68b816f1a4a03fc1e18d1b0b2a31a40348057013a349c1d481110c96162c43b8d05089a19843128d010066279c129444d9a4a0f0c68d859518d20ea434895291a0105be67c8d2518d234042bc816f1a363b2402891f51a1105be0b78d0888670fac083416f99f2091c68b81eb0036437c68f80f9078610cc6938d251a0215e46349367026e05bc3d58d23000e202c1f58d1d27a616dca4c443399f2091c6928d010af2345c634858b020a34245cc815d08564e7c1fb94f2848f34046928d29089a345c123844f19f2165421980fe889f34a4692844d259a4732226c3a901fe33e443787ab1066345c2c187b1111e418c68f94eb1d91091e79d82471a5220e46908d1707863cec11c87b1111e1eac419857920c653ac68f416f9a12345c21b8f3b04721ebc44487b10fbe1eac2bc822d02ba47d4ace8bbd07523b24862801b21be347c1b784510e9a348c05c816f07d60fdc68e8d270b6e1e6c7cb90890b4a0cac178442b9e76002407c842b1a3e31a42248d21090234947648dc11a1111266348d2504723e8c85c44478d4a342221bc43718d111160b08d08886f34948d28d0888670f0c68d442b81e203e490e8d1e885309bc8ea442181a242321d8c4c30f92231a1c6c58701a22c149c891b281d303a46ef42479a12346c6928d0116f634a2074cb5d1bc50346068824717ae0fdc12381c12666108c1d48bd707f63b245e380ff0d16285c0748ef1071a0574288438d8846108455f40e9871a03a20e0c1c1198e0ec4670438d87f60e32211c3a9178e03fc5078c7688430684234878710dd0e362c48b991bcd03462108499071a0344145862106f203fc1fd83f70bce16246f383232bde425c86480c7068607c43fe8dfd1ac110861c680d106f203fc1f2440f879a0f9691c895c871b004c123860f164e32246ef803507190e664108dae871b2c9cab38dd28527481411993790072346212bcad915c9091e06890910bd20e62118c6c30bf507de4c58b308273135c18d8e6081a304e42cf80d0828b00ac0a2812f1cf5051619b95170da9034606883c88273034409c86210c3e179c2f4856f2022190415f8cab05160a0c1e783c9071a3c8402e8399074e1a1c9379197028a0cfc2fc8eae8273179c2f486210c3e0344145828307520f2479083990b3e1a1ca9c956f232e20d4616854281a304e42f392511b32095c1fd83f701a2379a09cc23104ae0a4c123838507ee04e40fb42938126091a12bc2930c0a0a4c12b824705160fdc885834307da0cfc83f8e430e8a0de402b83fb0bce17a46c9861f2406053c4d695b6861f0de402b814e848f091c145830e848f0fdc1f6907f04ae0a2c123833f237e07da123c3f707da41fc14190c704ae0f0c30f86210e3654741c283fb06f217a4b18950f127210dc12382b300560414342812d1e7d0c3e1f282310506188430f825707860e141fd83f707da179c2f4950f2196103cad68c7f1f1e46d436a9015066e0c3a207c1d51e823e3c8da901487cb0fdc0be83e5081e580c74d440f87ca08c44fd43e582fa095c1fb85e70bd20d0c6c989511cc5095e1f683850bd20fec2f38256871b17a42cf805d07ea0ff41c684d307330a0c8eb861f0c4224e21c6d5c9219207cca0f42938b122e64149810484af188430f82ad079a167c141856f049219047c4953912dd0956a3c80d48413573c082c1d90412041416185890c420c3c1e686bb0b3e0a2c14194792a7220d44ee825704aa30b2187c3c30c0a14445fd82859b1639a40ae830e8413076408282c304121d1414590970c0a580c1a18bd48413076408282090c0a135a104c10505860a120ecc105058616249c68b0b07ee0fec0ec8e110512315a0ecc1d907f60fdc2c48b0b271a0fb408282c3041245ac7088323252a0e340e885d5149254945208909148628d4364821b294e414a1c6c3f707da16249c6810505860fec585820922d6) (ReplayFast.packedGroup 6 0x1eb443d87af11121ecc3b98013007206ac3078b1504ba3e4c03d8555192e16a41f58e17034211c456d401f803e000c0098023240a1ebc44481ab0c1e2c9c74592d8803f0a3406895e5008a0fbc00f83f900c2162c011860f051601043a293e12216432431189cb07864c940f885fd187a020c0c4843680c355dc84a927480830de41fc83ef004606ac06882470c1e010403490ab046e1ebc444806080f73e5c7458e0e80c3282c7cb8efa8083008c0d5860f2871007e00f800300460104030807b00262134b0887d080f7018485580d1004606ac30783ef00f616e43ca862f083d01ee6a58e1d1c2e383c2db885880c3008c0d580d1048e183c030801300d20fbc03d85b704b101ee5c485dc80c32c9c0114041925e42ac00f8023035603441238e8d0f66201c1fc837d0025007e001801f07de0fe41d4837901fe42ac01181ab0c1e01040308ce5108218ba030c06115c2385a030c84f0ab22c02020d0ab004606ac3078d8b1afe36142db884e803f008c00980410356183c57092d88007008c068924b051a000c043963d28ee501403083a9003e01ec0098bd726524244b34906900820eec8eb94ff03a602840f9881b18f2336c1ea8a1080f70ea48d383791b9a03fc03d929d0d1655ec523401f8006034400f4061800603448d3924b1e9e16c414680611b9a01ec13d88611e72008c0d5860f21560dca03dc05d054a475a030c023007f2c9c0094003804606ac06882470c1e048411d87af0f5a222443d80030b5215542ef4003a8ee000a014c1c12665000e011842f075203fc30780d1048e06ac090823b0f5e22247cb87b30ee6004c01c95e51afe334c01f89451dbe00a474a819f000500fe8358ef8805307f4068828d0c1e101458a85b128ea045a011c0d12bca0a340118283191201ec01f801300520ea455f83bd1bb6066c202806103fa2b2c08bd3a10606569424484f7133e4bac2a0851e80c306ac0cd8dd70b6e008c090807706da322401480d1007e01ec02b8d39064600bc14182470c1e368c7cb961319f608bc442806101c2064c08b87b71016511c5128fff07b20f5c07980f720a21f9c7d8419b804600fc0098c8900f6015c69c8121005e0a0c0d580d1048e183c1f594772a7626ac6d14029850606ac06882470c1e00a42d4884910fa368c444819a805300fc644807b00ae34e46d7815d00260a0c2ca8dd3085601741e18029089101ee6dd8023024201ec69c819f01a2322401781ab048e183c4d58cfb1b4652946eb407b81a206ac123860f007e004c07f806907521544443887b2442153c6e983c31bb61a946d7403f80460484644802f0356183c1dd857d0aaa4672011c0231a720344146803f250e015c0448379125e0ffa01fc1b7004634e401f8c8903560344123860f00f6083c2a885df00d215546cb420f8c1e221c43d91f10a9d01ee01f8dbb036e008c69c81ab01a2091c30782b91b4e01ec6d185b91f26221444387b70f9621ecab48c4280f70a34043901705063a9a01fcdbb1b5e06ac068924b1bc652fc3748446804736bc01f8023002500fe1fc803e80470de4644860f036e044485580d1048e057414694812ace008c4048dd3001210ac91a83cf1bc6407c22a84631bb100fe6ee807b0026119c01f8dd901f236bc5d88c88807f06dc6ee807b0026119c01f80d1048e0dfc400887b10121dac088820f0bfe36bc06882470c1e32249ee839916fa376a107c1b700f6034431194050e8a1d1c6d78e77251901ee6ee820f01a2162c03d863b205250d203dcddd03560fbc6eb85b7041e162c02281b701a2091c3078dd908a2094c2ed954300f621e4910854f1ba61a440f586671bb64f841419479134d01ee26d80d1101620cc8e383d923a2368c0388da700f60adc9394253910a221c419887b2ad223ca107c1b703560344123860f1bc61b9c129801307de375c2db820f0bb63764411888484a7378c01f8758841f1b9c2db837b0bb6004c443887b2442153c6e9869d29d6376a0dbc1ab01a2091caf2860f07522afc64492c107760ef41f780ff1bb6375c69c83f9139616dc6ee8de30dce176c44288332a7e37642408c2b0aca56820d5c0d11bc203440d5845919c506ae0688ce301a2399c0db8579075203fc10787b30ee6362422d801302ba4aac12981ab0241094e06881b7075203fc6c4844f08b506ae01e825303423c5c1f58eff1f1601840d580f901ee11320d5c25303423c5c35f81aa8007000c238c06504a5116622d81b70026034430789451dd20f0c07f84591b11116e0688f110af2183c6718e6727ba4f6444143b780d201f20dbc0d10c1e116c0db8f11076e1a94238854e836f03440db83bb19c506de22d84750082034430781b72b06435223ac0d11dd20de46f08bd7048e183c910847191061ed490241b781a2378421795e500ba116c21581b708e2362402190ff125e3c5c6298a0a88e303446718de1085e0de4123828d022247d442387a3139a118e86f81912465116e0688e6688b303441238de108b23ba402891f51ccd116624c80d107860a2c9e9842b1fb25822227c3a925560eeca7f80131e120fe44e58f1709563c7a226cf091ac638ca224c96b0d4a376a223c69f15791116090904b0f5e22242a844379d223a744a28cac885f0de4141860f024210bc58a8b270b6e16e49d9947725b110be0688f1b1406)) (q (ReplayFast.packedGroup 6 0x9c93a4313804e5602186c027250d0c0e013935e854b009ca714295804e2d0a147c02722310a3601385e4816b009c05a40db804e036a144c027051d08ae013822a8507009c47d4281804e249213dc027124509a6013891484bb009c4904259804e2422129c027123508ee01388f6845f009c4874225804e247a107c027121507ce013890c83a3009c48341c1804e24420d6c0271269067e013893682ef009c48c412f804e245a085c027128103b61a98aac81d70d241d140dd893a595a04dcc5f0ffe00ec2bb8369045e2e946fc85a10135033e14781d1234d03261bc83b6818b1a9483840b789ae50ba058cae7252502be05b81e5174102a63278673093e48c2053c5071449029600180cc81434824163409b8c2207f2020c74b2611009e06e80410026009c09080a5044a026c2c280a0814b009c1408041080651dc65d81210026037404d80a1a25e4b64593409b804e010406e8c89065e377a03bceab19b5009e07680eb05020a2403b80410026009c06e8ff7013602840ae8035014a0f2494686910152029c02186b50056012c90040a781ba361c4408d7a814b03b4075828123ae029402186b5014e04ba052c02700ee0104140809b01420574009809f964e34e204dc0ed01d60ea45eb89c9015202bc04f407d9a2a59b48fe966880ef01040098ff700ee0a2414080411fee03741d48bd72582167c02e83a527a6272403e8757024256cc897931f25224b6203ec0ed01d6004c05480af00ee0ea45eb859f13925454085956c80ef03747e780a080eb2cfc0634041804e01d41408041242a01dc06e807d18ee361c69c8fa51af60f0c4e493d3019e026c02280ed0152027e76795148137037409086ff294a026a03ec07710ea03740ae8ce1191201f4090905b03e6032203ec15d01420ea41fc89cb2c164474672407781ba08941fd83f7024256bcb05820f0dfd0106140895300ee0a2403a804100fa175406285f512b61cec9ab87bf112e02dc0ed886d1336587c4b3875f1fc501f6090809b12b601f4a7795a3064613e428e906f12cd01f609080c5018e271c03e907912ce1fc49c28fc311f1010603b812100820a2403a80dd07a2311c4ad895f284a4e1406389670dfe01f64e381a120dd01de140895307de03b40228095051203142fa80770ff21fc43ce8fc320b209b40ed81e112be542499c80b10e261c6402e80c700fa06b427c854b2aee259c27f896480fb0644ad94077851203144ad80b1018e56cc83c404185120a0403a8027018a092c11294a500fa17d413487c71f86206441787f1112201dc02280eb01da021c7a791a70ace55b40fc8041061a0af44aa4077a156423c09080c9013601dc191819f239e031a04dc0dd1a7236240528d7e80ef03142fa80771bc23c6c35493571ce901de090809b1bbe375c123840509f201dc06e88d31ef2070404f90a902ee1db204dc0c501ba15fc5de895b000e41e404d40c981ba322467180a519a501f6140895280eb01d48f3812080eb0de407f83a90142032406e80751e3637841238f77000e14ba03ac28100fa037403a8e1928ee3bf403b823a80eb01f406e8075047714ac6ef407d86f203fc03483a9014200bc01380dd0ae60704144828100f9070604f85b721c501f61bc80ff00d2015c03e809526b225b453e8a5b069e0ba452494252c0a52bc8df4083884a2e02013cca1004e0ea41408e6526d61a2c1de89c90b3e01749e98e61019e020c07680450a622c82041cdaf0382009c3458e6507524f4c067828101ba048482d8f8b1c02020c72e41c18af23992013ce6504760a243488ca1051a033406e8daf1f4a00cc11c85791eee396c86b87ab0f664994003804b009a013c2aa85910b261edc3b988070502475c34180271c02094413687c30f8e3f0c421882f0fe21044a678a6f14da0e4c93b8a7314ee129c23f40279942037411294a51cce3974013809f002604840228f6d234e021c0e0423b8512328414680cd01ba0a046d78fa50af23ddc72d9265009a08eca6787f11f86421c5178a23140210e45158a2709924594a3c934b24720ae49a4423b94f6288453685f504da1f0c3e3884310da20bc962929326da29cc0f38a7683fb175c32640a183fa0de405080c907f603fc0908c7707ee337cad1820f8342031a050cca103fa338c1408ce1041e08ec67280a104a631dc644911d07f2337a129c37900d232248e68557158508ee0fe8281041e01146708ce307f2337c1f78cd323ce16dc64480c50c2618442b98ca103fa31dc85590990f561ec43d687df10f608ec1298cdd0d4a41c4177875b198d094e1b6822d03fa162c0f58cc70b2a4afc0ce87a8847732842b98c7721321eac40587cb141a32b429085b706da08b42c58ba32472054c0ad81eb1732331c64d8595257e03dc3d482e700a618c414a84dd0e1a05e49ed420f8242338c64480dd014a26c40f98cd283fb074c00941f3a8ee325a0e9cb2719110706aaf9590836f01742cf8c1c83571b4419f419b80862f9a0c4c00f00e23e5405a41179ae226b2041c091220501ee4fb921d11710106189925480475274229846b1b01007e08089d680070a0c06880031e36377c5ed857f0f5e222400f8efd28ee38643078e8a803f03440018f1b0c1e3e5a001c283004606ac307801f085e000c03484448007008c00f8121085e034412380030476) (q (ReplayFast.packedGroup 6 0x2f5c0fb4041808203449c895c30e96434420185891dd9010606c860b01a2570c162856319de44fc00e84030082019c36a8311066e39ec00a9278815f03441e18cf4806b0344ae1938d03ae17aa00ec0af006a007410180ed036a0f7486841b581a2570c963956b00cd03b605780d12722570c8ad9411258d007601a80af01a2080c12b826301aa0f74840908308020a2400e8341015e00d41019083223e03b4790401d81a24e44ae181b5067200740c34263815e00d410183c881d3004cb2e938901d1095e1e7820381a2570c1f68589271a4b1a01ac0af01a2570c01a85c303af171496341d38a2a031a01ac0d10bd642342c4909100262f5c0e98b27006a374c6ef8459186906363038dec815f02bc0eb818d2106002a057c0d1015e1a445e184d3269502be28d80d10baa033455280c70b82084405791bf101a09fcb1c92f2815f146c0638211154a034406684f90baa080c0ed82570e7214e4057886703e64d4c12e4257956e29944b3872d0f3d080e063821101a2033483b901b0ff22adcb1a8a9d12ce1e7483d41db827a29c20d6c2c3030d03b6068939101da134a0c6c0d12b86146c1f8818d035a4294a148333054240341c682c283af0344ae1851b07e206b415490a4815f146c1b984f90baa52f439c904d0e0e1c1438585ed0bea21a484e884304c6075c563826713c625cc56780af0ad9075e27c85d5297a1c1484e85f321062a5a0d6c6d3031a402424684f2830f0be40b680d1035a061a020c27f047a01020d6c2f902da002c0688f2f07860e5c1d492c92ad606ec841841b07e206b20ddc2a510e506b6a9289b4830f002c99d8f2e82db0be4068816d001603440c392c9272206b406c8e6f0376162417241bb81a20be4ae18013066228e20d6d2c901a20a24ad4820513a5062e06880cd1582175451185f50c321efc850889703b606b4436853c830f28e40688a47019a16945fd8f1c82db161c6128664826b10fc69d407d95ee45e457a401586c606ec115400b80162eac00a8589002604d49c4807d164e378c69c84591bbe11ac5b7402380264e240118d3301d31f44074407d8b1201f209ac0150b12004c00585651756493c24295a9148e1164593807d875250ca00ac0d1002a002cae1816d06ca0d8c15885eb0b8a4a6c0c38bbb249e01f416e820704fe04d20c3c0d1002a002c5d595c302da0d94754929b0bd60be40c383f70026062c01181d7055e0d4c23f8a4683af0054005816d06c60094010827b1d9d062e0878350830f034400a800b02da0d9475485eb0b8a0be40c3848324b9061e0058bab031505b6005801517560344ae185eb0b8a4e3419182f909320a241a192df00fa05b41fd83f70f22088c11e8fab029e285412b95b682db002c00a8bab05f203442f585c5068601f49c692df06461264009816d0a3a46dc01193ac82db100404a8fa7029e080a03ec16d038a574200ac01500160be406895c3030e1624009807d00ce133421f81d7050356a420141d7a49e008c51e407d830e162403e418781a2570c00a800b0bd64e3458589f1030e01f41fb941907f638420c3c0d100ce0d4c11e82a480fb4f4c5eb8a38802b2eac005c0150412075c005807d0a3a04c203ec0150412004c6d8807d1471002e0eb916b001636c400a8013030e39a46d78e6308ca4dac3e84187a8662812005c1d7002a0be424c80d10e82002c8b5854b03e251540c3842515e1061e0eb87410016152c1118131020a07c4a2a916b1b620054263961a80170be400a83f703ae15046d886b90e82002c8f9813116a6061c7e89261190a2f5c56a8d3280170fdc51c800b12fa0a0457a847b15f5002e009802300162f5a263d43315a909ee13f80da80fb01f49b541d7802a4f4c1048bd705f2126406885d5019a09ec5798df315dd005617c8015099236c4068843721a20de4263401585f2005426680d51b624344ab5810507ee16b402381d6802b36c41d480d100ce291c22c8b27002a131e02b8104850703442ea8e6113ca03344c885af0505131606a83cc89830d9403342dd81a22c2c9c881f905ba329c1b28ea8894f0344ae1449b8e863aa2246c3f1253112268039162890b03442014331a582583c198875c88ff1d7422c44779a162fdc69643e7a71e4f4c7b083e7073a57f40e6447584d22a746f98a8e88e30344273442f9efe078489a42e581a217ac94d95d2805b0b94016416b843a4b0c217816b12c1119e36384c485ab4a4c43488ab0fb212fc39a82e7027e0b5431f950124b1118e31c95848863008c009434583220f42002c14f1b1636146c38d811a7215d41a2889d114a20cc3da823918520014631801308620fbc26d8d7e88b711546c34459889e377a22ad1131aa9113e45b8dae88930d3405e84e88507112414140cfa712212c4584027804e033a077c02701dd066e013819a8313009c0c4444d804e2b8a030c02700c11126013893e873f009c1cf4447804e173a222c027100510de01386aa885f009c4954135804e04d2215c027185d10960138ad6883f009c7914203804e080a1d6c0270759104601390308807009c7ce43d5804e41921e8c02726490eee01386b6876f009c3bc43a5804e19fa10ec0270439084601382108747009c6b94399804e244a1bfc02722990df6013893a86f7009c9194373804e22a21b4c0271cf10d3e01395e0865f) (ReplayFast.packedGroup 6 0x11c401280c701a2033424c808502d60f5464f408586d2296c8538a7112b6046c0c1406f9ac23022030c025018e08440128d5101a203342ea806115022a1c5458a8d0c9e09f2030c04108e200946a8849901a217540308a9d269e2ad455b864f1e39018606680d725864174b1c853510ce1c142d288a1145e2af437a827f2af90106068800500820804030939100de17ac2e281f103f202141fb82092b9e550417291b70e2a117c0a780b6810b03440028041272205340a5824904fe01bc03080410402009406885d526520b94afc83a480df0184002804101a24e440a6814b030e1624a5087b9265239244c5406180c20fec1e74061800a010403080851e95018606895c3000a01040a6814b028e07e4012818700322fb403085630b12161ca508067078a4b3c1918145284e123408b828280c308040fc80d1161656e42f5404180820094030806f17c202161c283ce80df01040308005290a03445e18067079e0de41704061810a010400280611efa01bc1cd901d1c9102160028061290a01040688bc300ce0c8c7be806f07262544141406180de034402095c3004a061c002848b1c763aa4042874b074202b4030838c815b034402080051c76061c201901d172e0af2042c0d1010a56c4260408581a2570c2c3849b0cc101be02080d1000a00940c38e3b0bd617141e383f7070a125438e80d12c662f0c61384912b86019c5f0830913f207a427a4041800a021403784950e221c749938040810b001405680d50b0e021206ac0ad004a4f4c06a8589265203a48eb810904e609fc841928d1cde08c2074c23d1366062a06ac59f27a601740128187000a03442ea929b01aa092496d87a112721ca406680c725e6074c10885c10bea428430a825281ab03442f5929b000a09cc13f8e6f0e963aa42458d8d016f0094a0980d4815b1aec0028681030e197435e874300ba4f4c2cf84850492027ea08841a80c34ac419f4025830e00140689391004a0cdc0c092db2b9616242c3806100ce0eb409c9329131608840cc4061804a03440c383370302572c2c393bf2ad60a2413793b0804b061c068802505120ce423c870f0e224efc11095c3000a47fc04f83f507fa02cc055806129563d2c22083ad0925027e06895c3030e009414493bf23fe0ce423c8711044200141d6809f29563d0487592ae813f061c068802505120ce4ae193bf0a3647fc0688067030e00144c180b7057d0096012851b07fa0fdc1f88187000a027c11e80d12722570c4c1858708e2198494d85eb0d0221141e783e6813f034411e80252b86061c0e181c9013e09c45828fbf0585027e01283f707e207241fe8005013e305463f409f804a09cc975402584fe00140c381a7015a03440749391172617ac2e280ed004a570c11e809f057a4ab4340948a813f0ea40c8810d088246dc0788105136a004c7fb8125013d0436002823d276e0f3c1918187000a03441fd838503b231fc15b948506ba0a0a012c0d12b864f1c80a8f7d047e0f3c01295fd07f639b40d240ed81a200140c380e90bd617149c88b93276e133423883ad06460ce43a5823d1d52120c086830f29a603b2086c0d10baa26b41be8e631cba136c72f40e98b0e00141d085890752061c0688067067208f40c640ad834e09cc13a80d12b86061c002810d015a15c42c381ad083a0e740bf95fd047a0b0c8dd8d6f0636004c0748331293d06b6002847327a6004c5eb8b271912377c6e9844f1eb502b600280d10bd617148348401002602cc055965d136a3d2c2088b27257232246ef8d39015a150a086c0d12b860de41fd83ed041203fc20d8c0b03aa4f4c19c82b7090a46ec159810d029e1e2c24b80f10a2256dc3408a67251a469421141a781a22c2c2c4885a831b004cb2e89b5164e59944d64187800a002c068871f02d900160688005031a4a6c9c6818705f2034493e8662830f00140c3418d800a161c0c3412d86660d941b1865a80834d2c01486bb1515008e2098f90803b069ca60400581a2570c002801d01a210ec01184d3277e04f428f804101db11c4163830f1add0106011847109a655ac00293bf25925004002827f0375008e02086bb0046007421d80ed07ee4d2c0d840ed8d76001400e80ed0a3e190c06a40ed81a20ce403340d58d7605f4b008aa08083008c00285870cc25234012c27f06a9008e00e843b000a008c2c386610e864efc28f847108c24014a4685c504fe3da400b832f274d008e26880232b9e0fdc0a7923912c1008e01284a3000a00740118339058e58646e39329164e03fa011c51f02fa008a012c005003a03449df813d0a3e3632002c0d1000a0a22011c64303190016068800500821a44201826f2122008c0098bd7164e374c6ef83711911008e06895c3003a573c1fd858907ee08241c3801b271a379c5cc82b324164ec40be400581a209bc1db80050046131423890d106f20fec1f683f7070a04b41554023800a03441db82732b8600741d482c5083616241f083f12bfa3cd2002c0d104e6570c00e843b0752001416285890b0e008a002c0d100820edc20182732b86007421d869101aa131423881ad058e353411581c3085606fc1598025275611c41d490d10a220c3c00295b714ce05744818284808303443a580ed0082570c9c885871d5208f434740ed81a21d2c84895c32722100c3478ea90b12))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2c11288cb26522a541f6841a8063264c013c00527320be435d842703de0e32008d087118e411a007c3fb001e00c41bc90ab00d20fbc0088c8919a615fc130401187f6009c02281eb001e00c41bc90ab00d20fbc1fc80330022375a018c9f51bc1003e1f783f907f60204018800f007a338c66f8c7719a62834656403d801e00c4040802713960ea402281eb07de0fe41fd803d1b123c6c7748e6702ba240201ec07f007a014caa28d85266a3b9203fcd651d224cd471e40538dda00f2007c0310102009c4e583a9008a07ac1f783fb001e3bfc6bf8cd31cba4cd476f400f804e162c0228031045a272c1d481eb07f60db40078ce319c2331c2bf85b71d1a165495f87b5033a1e9a007c0270b162e64018808113960ea402281eb07f20fec04a8053001e00240788083048e08e47bb87ab0f661eb43a7880b0ed221ec035821300fe4afc91f91a32442103420584730e6648747f296851b024f6c26d8d8480ff35ec07b8e2680a70fec0298ee91dca3b9c6bd8e5b0afe3a34944815d23ea4e7c3d58503000e2dda029c36d045a0fec04a80510106091c11c8fa512024afc3d582130e9e1d3402991a300e201fc072814107a21dec293819110862f0461c80c322bd020e78d8f851b0d00c6040802713960ea402281eb0b160fbc69c8dd71912374c1b6805101062e643818da701ee36bc0ae803103121d42041c0271bbe20741f78dd70b6e01140f58dd319120fe46ee8d3913960ea46dd81a31b5e05746c880310ec6003c07b80f910160f646d38d471bb1020601389cb075201140f5837907de0fe41fd8069007a20746eb8c890023377c6e98247002222147b740118b2a0fec12385b706da37741bc805700d21d3c40591a308e6032c6ec84db27b6471c00880711b461ea43678082807b025401e8eff1e36338c7748e67048e165402890d71eee08dc48086a304261eac3d6874f10f648fc2d48f7108163f9201ed0890b6216dc2dc8f6d1c1d009e1bc83ef07f6047c7808f1f0b6e009c0348de30f4a3392013c11f1b16378c01e811f1b160fec78f83f91e320fbc7808045012a378c6d98a0d21321eac4058081051a09bc01340819bc63c7c2db8f191c3a422404091c70a02097a0ddcd891e123c6c67188b31ccd047e1bc811f00d230dc0dc81af252e06ec524418980e20d1208fc3f9023e207469c8ddd0dce11a4551411f87de0fe402283fb093208b46d9811f031209e461c8efb1b0a3c5411a836d0b6e00f43d5914721121844a758a171dca3d942ca8b7b03f909e637381cf1afe09869e78f6e839f1b9c01e8b010ab242220c4cdb3012a36246248eff1e2e3c6c234803d10de02943d587b30f62202c3c4888f039e040439686d90312097c2ac85ef050e1a4c384425f84d202941ec83d709b24e54505916b14e1073e0528c490caa19649b887330d2615643148e330e1246dc2f983d2823f0fe41fd832707f20fec6d983ef014a047c37381cf0b6e41d484441cf9afe12ac77b411f845a0f6c7828c391df6361411a873306de18ac2db803d0f5612c43d490890b4219c4130408782aa021c0558283067e0d0cae2830b054635140e740318062047c88891f8841352d4104408584f2097c2b38084842b03ac3e341d984ca0552085c21505d22ffc8bc810b03b242c45b542a98b162fba0a5cdcf1c4a449476640038006052a152c0030899076e00181da8503000c14040278006009a145c003073d042600181088513000c4a5428580062862141c003140d09f6001841e84f7000c91142718006100a133c0030775098e00183b684af000c1d2423f80061732118c0030e79082600191dc8407000c3a54201800625c20fcc003130907de0018ac483d3000c58941e3800623c20efc00311dd07660018b8e83af151c6f5854483a71b343f841cf8ba615ba06dc03d0d4a435a05dc0bb01cd023604680da839332841de8e6083874044a1841bf870a0e0c1f58948837730dc05595fc836b0ae4a2a86448363129c0028223039e08f418441ad88e201ba0d3c3fb0241034606880e9029506961f5941483334afc72d4037834200dc8d740ad8e5619cc25080ad11824f2441f86110d4d033608d80cc831700bc02f8754830f12dca1f416b87f204820aac003051104ee93492c30e0e1ab204bc50b209a219c450879910ca1f8c438872f069252e47ee817128de1b1c7d480970de618b409d844909da02ec3c1414b84de0a220a3c1571ef504f6145813c828b1cd4252413992d2261a092c60f03bd045e1748438821b0344729406781a2019a057c0af00dd042621b8004820b034458540ed81a24e42074cfd70009035e6cc800481ab390c00240cd84260cd205bc15d233d02b639581e2812701940aa4085a6c2546a037c093000901861a5838080832c9c22c4025802659a498784531b1d001600284730082018401280c71aa211c406884cd00ce01bc06683a9093217540098b270e3e11d496e800508e601040308025018e354423880d1099a019c037801307522c9c6ee83fd024200ec240832080df0de41fd83f70786337c78a8f1900ae1ff4ac38ee480c30104012800501a201bc1f6858907ee5064585806125364e34340927d04ee354471f82a480df010424c8025000a031c03084712786081439482a5047a01bc5eb8481010a2a744b38ab714ee485c0b440858082) (ReplayFast.packedGroup 6 0x50e05980ab005505062e9858d0add04c6161800a81831d0c96480c080ab015418a412d8016047e61b8221025206bc02180ab252e00aa08cc10100b1042613f8dfa80b3041402c818129b61c3c18f827f1e9e159c1108cf680b330dc02c40f783763c7a02cc00b02121d0c1b381f1022e09fc19794ed027a01647b491d7200a494c007811706ee3fbc1bd817d0a3e110406380f72486046c1d48b8b1a7d042608b81090e1e0d9c0f7827f0cca045ca7695d5248d045e163800a821309fc19781171e9e042487e8711167643ea08bc32f063e07bc1b3871100164c6453c4109865e3d3c2b390fd26320922082d4ed001503de04a80f702030ccc00540f792a603dc7f7896681ef08ec05e80a50bea086ca6187770efa3f0c435896d04d645a47ac824b12ca540c06340f187ba0e4ca108417086a57cc5d740cb84e22542057c1c5057d002e0058a3701963ff4065800b146e020404cc6650b2d002e1ab800b013204140058130813326240fc80f1019602bc52384cf0e82002c12c8219128e44cc7e287f90f3a20649d7825b09f225f44c08e4f1f761b1446194c5222e176404c40af93121a440658665001609644a3913312fa4ba428688c31e32145c4c0407d8ce6127c97d400b81e20ea412c83570196002c20481e71b36291c03e80f725d225f44bf80af2c1a308a07bc0cb01e2002c6cd962500fa0a24523866503ce10240c883a904b20d5c14280f714262bea07bc21906c21fd445588430f1e12b40a0909b277a0f0408b915f1772014403185a1071e1e147c0407d819603c40058d9b148e079c4c48b0922f22c0a005c0cb04b20864005807d03d22be439d8ea50a3a42c203ec101019625ec07b8a4701e24e64264807c820303dc52387310016064407883a904b208641a380bf014a232c9ca8ea50ff21fc43fb877f105e224c7e090931752186c01780510ece47142ca876d0e9e0e4433986cd078103de0658d9b01e1002e51d80cb04b2086400581e913121ceca83851d148e42c44cb400b8016032ca83851d0cca0402078c0f1148e032ca838a39014a096408480f71d0a28ea07bc1190212292451c80f1148e0964052835701960cac4f5939708f615ac2a680f68233042451c80a504b225ec8998e8482132924052873b04b2032c5d6810912fa251c89989810a1a3f140b988c321e61fe422b84e28213032c1ab80f1148e1414082d60306864b4c6b240f784b22bdc5da89ee81e328e412c838b12a903b60768113205d03b682688670f32086c04b81192065032e51e80ed1436032c52180f1014a096482688710ff603b450d8c5d12aa08f451940f181e2290a076ca4301da03c62838a4881db09640528d671485035636381710692035416782cd03da0c0206ac6c70692130c06187e905963f72068cdf1164e3b52065c27f146d030e106821e815f3c9c4bc81e712f50206a308fd7051645ac05783f707d602041fc85cb04fe126428b851d0186031c631869106ae4244955868b157e15fc11b87b10fbe032c16482ec819742443918143084502be8b5851d0a2e0a2ca30827f0b9602bc061ca8d018e2a0c51181c1150a25740a0834d017a084c0b9885720250306ad49244815f45ac28e80c70a2e0a2c2e580af22d6147428b94610b963fbc0968bd6815f29044aa8259147e292436280650c39027e1a5867b260102063a4827f1fde02041144083887e089c15482c281034efc15d9401207101fe8db94910585014e417906c808335546c584550d42365201ec3a9007d00ee10e968f2b1500d60138035035a042201ac035000a4e6401e80270082161c08283f1007613e401a82f9000a3fbc2ea9329151a014c0f7807f24720ae418c88ec80ff029403a898d1a56393a029c4270bc246f43888ec7091e4ab415c84a92a8d010601a934b0d7600ec01a80c0807b00ec01a82f9000a009c7f794150a8e15140f7870f007a014c18f84850081014e01a80d080830afc8dd8a0926964ca45a8403d806a00142a2870f0a8e07bc607803b004e3fbc2c38105063e46fc9948542807700d4002802706f20fec1f680ff24720fdc60781d729e64f4c014894c806b009c01a83fb0b120fdca0c8de6806b00140138fef006a2f5cb2e8543251a541cafc403582da03b401a8027000a3fbc0aa84a7013e4f4a01ac027006a00147f782bf058e358c07f83791a664244265928c806b00140138fef006a0fb40aa841b27a500d60b693d301da129c00280271fde0554009841b082a104c3359411057e46dc9608031804a1d72013c0050baa0c8c01380e922d613e41fe83f70242004c1f88ffd0a2e00ec238803502da0ccc01e812d09020814018802508fe2a8201ecbd7014a2a3452f872d22fe22fc44986190bda17cc20b8a7e806b0014013916b01d2129c28b80d508760ea423883f700260ff4090803b00632c9c02092dd1bc62dbc6ef402782aa009c1d480d7035a00c420d823d015e0fc40c64031804e035c06a803106f20fec2c483f707da015c25380350876053c47e95b68063009c06a90d0804f009c238802702aa0c8c2ea8031002600f45938053227e095a029c00521221ae49468dae807b00145eb936b2122120435c8025241900c60b68155064617541bc83fb07ee0fb40d380ff0836095c0d893d3142e031c0d08422804f055419185d5004e00c49a580a514f6)) (q (ReplayFast.packedGroup 6 0x53415b800a82cf059c6508cbd02c231ca0c5ca5f1fba2a320c4c2db265d05d6aa68ba92481059e7ed9346829b00fc009833d0eb9051e4bb8120828b1d0c221413b86ca08fc330411d9daa1a9476d40ed842603b208ac01317ae2c9a05cc0ef215a062c05240a7a5ca029404993ad149a485c52d836904623edc2838489182e256c0f080b9014e028a07dc333018103b61a680bd080d039e34b854881131e740f681512065021e0968043061a0c0c044808681c748e403940bb84fe0072039c01d00e6029411d896712da359c283896080e70074031c74901023f5ca1d9097099225841a680a512da25944b580c712c61ccc664401d803a05540c68062803b0554031810100e600740828154803b01cc05d811102aa28ac518801d28ba031c07195b1144a079c51390f91451038e3978a2312a6060c0e840bb945628c40aa8a25003a517406380a503a21cbc4a98a1d069604fc259811b017612d46b28197014d02ee284811b085d02b6171835923063172039c15500c7254c518806300e628ac0a0801c80e7031c50f8063014a28ac19488db11b203b40e84063814a02045178a250c9e018c03993f7144501ce0e885a51eea019450e8f8900163fbc15b8cf280c7289425c8a27015a50ec514405f816202ec073805f00c6055c274807301461d543ba80fb101211b42378581115902ee0f280df02cd02c60ae8115023a039c07180bb02e9029e8b188670f3214240d4853701be051a00ec1d1145e0554005818912a614cc00280a71cce12fc0538339029a53b450f86c70692090c46c88db043602940588063027616842d1929310ca1f8c0c885d7033e1bb430881fd003a1ba40a287ab144e08d47c48291053a0c140a18ad319f9029e052929310ca12fc19c872f033e029c374814d276a53b430886970a92287a053d29310d6224c43388a10e5e185c30c869f0e0a029c377419f8672086c0a694ed143e1b1c9aa8a248313031c0aa800b031228bc0cf895311b6236450f832901d9067e0ef81e3040207dc25f867883130ccca7681b0829b067c4a94141a77e002a06cc21b042e08ea069c33900150236052895b011a08ea048c1652ca50236742895e811706f404883670e261c3c0058fef28ba134c002827f036604ac094849902224a5cafe808b25b609140a681b51552495498880d3011a050406c818904b9022e07791d719ee15a4aea89832762092c04592f9031206ec4b38ab52cc629520ddc0a503f206c64a98a2f033f0b5450e4189814a28c455b839919fd024604881b3037a002c0958499022205549e38023252e09c45b484cd007505fe0b495fe82f31be453841698df60b8c5254127814a29b46b08bb912b904967f781888123002c0d981bd252e57f4038812b02520644497803501fe0484092817f01a6024420c8ef52c850496661837927a62f5c4db410b92b20ca44b640d986f201a2059ce0b164e3692055c0a5144a311c0cf8d6916cd024e052834f2d22582458e855d012629da054d34103b5026600992c12cda049c701407582f2045a011c0a5099e132424c809900462a8454c8961154609a45478673042617cc13f8a7111fa0d1c62e926b1132074c61140238132008c26784c9093201d403ec27f019501d6052827f024a01d428e80a900fa256c1178a7d14e624c432780ad1ff6121c53a407d81520294092844518ba24c43fa90b111562a5c03e8a9081530294092822514f62a5449890b106c101d613f80c700ea25ac55e816914f501d613f827100ea029409280a90ce6294a054c0c7015656cc4ad896d0152258a055c0a5023645444578bb927350266267913f04fe02641e1807b87525972033c0a504ba06ec11d402384fe019c26795d500f6003c26483a907923f2c0118c3706f60cbc90e95c908360fcc04c88b9170a596204cc23d12a1008e00783c9099e2f4c21086650992088c84b851d016602ac807870f07fe52ac609802307d1019e13f807b001e133c26480670132088c84b851d016602ac3948711036203644a8932f2c1903664fb86eb01b225b453e810b157906c647e86eb15450266267807b04fe003c04a84c9186e0294063809914e22a8c1348b8528c64e5454d8bad151d026604c81b1058106ee0978225015a05da03dc27f0376080c00784c906f630dc03d81c50a2e07ba0e2c07b0376133c61b81cf026101ee0dd8c37065e0dec101800f099e1324aea83c9074e106c11e83f312a201ea0ddc203001e133c2648223038a072c0dd8267047a403c4a888b8837713240e58203001e07146b7843f03220ea40dd4203801e133c2648aa1153229c444d8960839f0cfc0078fa105e60c1c1a1829b019e0554132895113ee355440882031b5637fc72c8bcd039e392c1fa8e5684071d746d08db9100a1ffc3db8fff049e36b42dc83f51b6d062e05e8488830f046c0c34179a72605b2056c64f015903ce06f84ed02a203cca90417581721d5200ec1e102ea05e400e818b0911061e109937d030d03b60b8872d0a1603b20fcc82722c500ee4a8803a81b3036430586b51f2107c610192a483df10f421841e9841a082c11d41e7a4a651dca1441d7a5ee205a0ddc013229e21520d8c43f086106b601a8ce2834f0ee4aca41a386b63c6a0cec2bf0015046608c9464831b39440054189a8ba135a0c0c15506660b7a0b6c2bd0015) (q (ReplayFast.packedGroup 6 0xd5c7f780e908f21abc6d987111cc208d405587b10592090c21687df05da01c402a401f8022008408b8025008e022c013815504c609c4137921307da01e400f8a5a804f009408b804701162d340818fef024a11e487590d90182134c1e187111145008600880a10049004601382b7056a0c8c1488db3046a1ec43ef80110d7600846508d551cc2057c4b5803b04fe01cc7eb89b280770294138895b12ae0b4c93340218d76029419180cb06ae0d8c199833904fe031c00e81e90bea008416489f9007601cc173822514d22af405e872d01a900ee00e81ff09523f5c055402185d60bb4020815d02c233aa008c025014a0adc6d982350f661da415a83230522003c631804919423554041836506660ce413f80c7003a008401d91d70d1600443e187c10fb21f940c5807302360b44528403b803a009404b8025014a00742fa834d018e3554650800f18c636cc11a87b30ed24bc4399803b075201cc9fb801102362a643e28a61154619cc233403b9aaa009497887f309aa1a2ca75803a812f031c0f48d55001e318c24c822d0352046c08980a514c2239c1348aa3012e2a72041c04902aa0094137807984ca003cb2340498932029415b804900f20d8c1b28333067209fc063801d03d217d40418073004202ac9fb83a322a202f446387c701d62c62055c0ab0149008615b802101f502ae8568d6901dd020e9e1916b241e145c0c7407980920adc15a815504c601e419b91bb004a09bc0078265179e048407b8fdf1a9638745168e1280f30094137826504ce003c24c82b71b6608d43d98769056a0c8c03c83c300460e149d68083021e46dc342802a8107003c0908bcf01ee295c4f48fdf1b22352a03cc26f04ca009400782b71b6608d43d587b7056a0c8c19f82f3054601e44a8802504ce0adc6d982350f62223c15a82910d221ae46a6807b0106424418992ab1de2053c2bd4079893257bc5e78121049a38646a58e1d1c360ed488e815d116a383470b8b591c25012615a8025001e318c15b8db3046a1ec43ef87ab10160c8c164829b047a0b6c1388281003a05241ab833905da0bac0638cf100920f0c03c916b05360a7c052802505220e0c28b81bf07d60c742d883992112421c3e087e511423f7453082fb14c501e601283c3018e1264269902109b2009416c823d056e0ad41c1838501e237f40c485b100e2116c1ec811b015501266d982350f621f7c164827106ae0bb414084d709aa45ac01d8517236d00ee01280a5047a00742fa849906f2455c1c4845b077e1fca010c021207100462fa8010804b002c01f807905720124137814d047a00eca98802480f30124137814d047a00eca98829100f2045c11e8275048209fc03d83cf014a12640118005043a049c45c8d5d1abe13e43099691286e0b443ed87d710da1fc496195f4824f087424c864b014a0da44a892170cbe133493e916314b61b04365846310e2141c89187fb02fe05e203dc0a50382293c536895d1ac231748c182d080f3012401d827504fe0ea40a681170c7a0124137823d2a62090413380790756355c84889510d025214a458b5b2a3501e60a6811726d62544359951b0d621724834403b809209fc03c8111057201ec3e88dd1046a1ec4447823d06be328472c8e55148a1a4401d869d1cc100ee24c80f5004600ea07aca4f024e04fc4ae407b809208f413f835f12c23284032826880f3012411e824104de09fc132814d022e18f403d816712c21f4418b87ab0f6e04cc3008079114e5044725407999761f4418b87b30f121eac3db80cf149a04cc3008ca11aaa395c7ef8c4f02a2056407a800700f2149c7bb4167847a09fc4b0936b026702a452c407b862e1ecc3c48cad1aca3a740cf914b195238e48868901251203e474083a9195d01260058133003a05340aa8fef28ba012403d81198d5e029407781c51cc101ee7f7945d00f50126024814d02aa047c63382b91fde00147e982370f621f7c09984790e220884a2e8357025606441648243265e277c038808b0d5e3984176805592ee11da024c13302aa088408c814d28ba045c31e80550266053414e8243028601245bf40559f7e575402a407b8932007426b80a501de071403d413382ce475c0998f43029a05547f781950d760eac1e5881e832b05340aa8fef018e084405281670266044400e8499035206540778d69180106560aa813302ce3d0cab592c90e8650044394167826606540a6816702aa002c7f786bb003a4d8c0dd86af036906ee35d8b4b0d5e2c8a0b3cdd1059200740a6849900164d8c11a87b30f62201c3ef815506ae3fbcad480a5036a343474e816705da32542d28b2682cf32b474e9523119238e2099c00b0266475c0dd83ab0796257459381668377002c0aa813323ae007424c814d00163fbc1ab80c7014a0c5c3d887eb022e06a40dd81b505e60cb46a881bd074635a454e8a55261a2ad20dec6910d621acc09e81bd0236147c6be8c7a838b35a485641bd85421e041048fac82670a6c0a6801d02aa3fbc0de81c5169604cc039895c838b031c08581b5101a059c25e8b26837b3fbc063801d093206a40da81bb995a359474e8ca90236452a0dac0a503670dfc6b4880c83630d5c348813d05da20aa0d4c0a5047635a44b3419f995a359474e8b4b251253d204cc013179253fc04c414d829a065e15a800a829b) (ReplayFast.packedGroup 6 0x273410680010326399c7888c4901e61a949ee87f120f25392000c00b0066004409882330f661da400b801b004a01ac3c48001047615e44e6820d0322013c026804b0012162c3d6887b0f561f2c0b6832312ba0e141e6859f006e1174225803b07f20fbc1bd957900fe3c9201dcd07177e343c291855302e20a6201bc58b1a5e0fe41f78f2d2af2140c4b2402d80363622012c3bd1e21006e00b801b004a00b4008813102da00dc0169329079e257201bc58b047615fc01982330f661da43c48323002200dc035804d009e27340008191041a00ec04a804507f20fbc924828d0606167cae2954112b225941a481710a06148a01dc57f006608cc3d9876900d6273410687890002013c02691f90f56202c7878c41024211740c98f150a320fac41681751df900de1d480111e1e38c4014885108ba3f9c083402d8122057473040279f9a546a012c017004a4ca41e783e4804b005c00d80110262162c2bf803304661eb443d87b10fbe1ecc3b487ab10161edc0b683232472240411d802500d6001c026804f139a06441068027024203940b5804507de0a349248777052a02942cf87e32b8a55046ad895912ca313c0bd4027841a15fc01981930342009c0168adf0d4a4f740f694e50ff241e2016cbf11cc613a41f5883102ea3972013cc331e1a13a41f5883102ea3be2012c01100160ea40e4802921224f4c4e4859f020e3e241ef827f254e254200dcd87002e00cc6aa801b0a4215fc00882330f5a21ec3d987730ed21eac3e5816d064608b46c192391a9e2f0476e86a50aa64f740368007001a0024026804f21ae539425882990c26155410c909f2112087c051401b877a360a00bc03304661ecc403801700360de462c8bf9075232946678c7d29fe56fc794401b8026006c0078017002200cc11987b30ed21e247338f1b1c6605bc0ae8d91220a3ba40d083c308663c5a00dcd89002f005c1bc803304661ecc4038c592bbe0ea49b5815d0131005e0098017002212640b6800b004e09fc19c801d018e006c09e8081004a046c0d4401b802204c4013816d00160ce419982df04fe00740528017001e162cb2586612baa00b43f983c300e6057400d402d869a17d4019801104661eac3e58d551b02361c6a786ff1a9603f4290861305fa0ec2013c017002204c42bf80230d221ac4012802729c200dc1e1802c806f00443488499006608cc3d887df02da0c8c0ae91f524ca539417789cd0592485c81a8960805b00cc0cc8e64804f0044098849902da0c8c0058a6d04fa0a947db927d2a362a1ca8381aa804b002c00881310cba1a440198d87257e435c6bd858f07864f4c1ba81068047055413780cb00f1006e312803304661eac3e5801100360b248ac8e1e8037003c11987ab00220924025816f1cb65a147cd8e00802f004409883a9218a005c2c5857f006608cc3d887df00360fac083868b08460574011835729ca0bac34882c902121982011c01102620ea41f581070016162c0b683230046197418e808c8047135c29f827d0385006e1d4801102da002c00d827f22d60ce46a889c9142d006e007801102620ea420290c5003615fc005802500461acc35885c9254e16642cf8e7f004e1a2a011c00f00220ea42028025004615fc01694eb21223e244a88e6308a2397a016c01102621a2cb258027a70e04dc50b4025802204c41d4800b1aaa108c2cf909127a63e241ef951b12a1008e00881310752431400d857f0046009c85b8024804f0044098800b0d661ac42e492a70b32167c73f868b270e03e405b4025802204c41d484990c9605b419188fd0d1642447c48aa114a200b45384023875200440058d550846167c84893d313923e241ef827f254e26b2010cc97024231dc01b8cde803f0de402b401180160094008801f0042008c0aa826f0482098c01381030285009e1f7800f07f60b1c31e858b0ade3f345e9402380b2047c11082c728d622ec31e81fb04863efa010c01f004a011405a802104fe0a0c181828d06f6004411e8c37058e01d42c58463063d008600f8025008a0c0c1fc837b07de003c04a8011003a05547f78059023e01d4163829f048a162c05280c72cfe55042fa839904da48e43e3823b021605f47dd401f8022009400f82b90c7a162c63182330f661dcc01081d517c651740aa827d04de09042b78023200a0fdc020402384ca162c5f1945d0d2207340c88c63021a1acc358927d0b921b447b081b702422f3c95b891d2bfe057403c4021804a007c15c8c6304661eac3db858b00220084011826504fe09bc139824104ea08f45a7863d004a162c2b785b10522401401385cb0076127403d806f0ba601261f593ae807718f4012858b0ade07d401d806f00830fac2e9403b852201ec8489332804f08ac6a88ed905e6494c127851f027256cc7034023803e0ae40108011003a05547f78023023200743a18443247206a2011c0250b1652345a74021804a007c008802104fe09cc1208275047a162c15c802308c649f45a7402380ea3b6400d822b00464312010c499004a031c00f82b918c608cc3d887df002200740aa8fef035200848eb802701560bfa013cfef0932031c15c813d1aa2046c0de81b51ac90086063858b05720b2416c8dfd03622f4a00fc0250022045c0238021003e1aec013827f01962f7c73040278d76064408b801d02aa)))) (q (q (ReplayFast.packedGroup 6 0x1ac4359951b0b922cf2009ca4d003e0d7c009400f82aa09941bc800f078600445e7816f00ae00bc00d401f800204d4098401b800232246ef8d391ba6091c7ae40198002003400583230d76528415d865d190608ec0aa80a504ce256c498826f04820b1483b802712be014c3fc401380020cec0008db51b6e36846dc8cfd1aaa36ac04d8b6e802300046d7400d800209c44a88dae801300046ed4007a5ca024a001cdbb000300d4003803d000e000c0058011001232ec006823513924f4c84887b304fe08f43b98013000205b45b6802480030004650800b06460aec06780cb0b96029a009c00b0022000c0ce81310b1a02bc043400d8002328465d83ab046a2c9c3d68cbf197a32dc43d80c48013001c0018095002200242cf89c927a600dca7f903704fe09cc0b692b9210657a4000801300ee59b2004c115000f000c0058011000e0024018816c8013003400183f907de001c2cf805d008a004408383832af2003c0008ca10016002401380cb1fae00043578a0b19d100360018011033a077409840078006003c0148019081d000e01a80030752001c14987b3100e316400940038006000400889c904de2662003c003000e167c0008ca1001600347eb815504de032c35d951b034a3f32006c01b04fe09bc006401b80460e0c00d80470006001c000801128f2475c12a8aa5003e008440940238036011c0018007000232840058011139241f403e4021800233b463589d519ad007e1ca83e1054d006e0018007002205b4004801b001a09fc071400d8002003200dc0030002328400889c92122099413f89050196172c972400786f2002c00883c3139242441f1827f047a015c005801107c60c8c0008ca118c608cc4a887b309961dcc05340038006001c633829307561ecc4038c59075600046508cbd196e2e7c65f4007800e000c00cc379079a03fa003c003000e103a004c00b04de0602003c0290007045400183790002002c00382bb296232b41d48001035a05bc3b88c97002e000465081ad19c205bc03494392116184c01c85b50a4214a2003c00318c6001c1d482330f5600440b6858b00023384663836b0b2a4afc348802304fe04ec6188008800f002c63182330f56000c2c58001218a00646708cc706d61654003800901020214006c99902a900260d68bd30cc23dac3128c11192d001e0058003218a006463182330f661dcc26b808506f20004010816f07d6334c4ea81ac800700440018130800300d40004003803e0672000c00d0036000c0008033002232ec11b87ab0f621eb43db87cb0fbe21ec015803b034e2c9c0688e571c4a3b6c76e811d02ca154c003800921ae0bbc14c855505920bcc8eb842904ca0944059403b80ba32ec00881dd033a32d487f819b006e0ea459380b31c4a0bd40a540378b3e272481b82731af230da015c033001a006c65d82370f5a21ec3d987690f561d3c04a8003199e2c9c72b8edb1d6e3e943dd91f9247e4afc0b185f3017e3b4200dc0010006002c00d802b0063071c012402b801e47840078aeb0d760f34545401b801e000c00883a9006e27249e983ef0835003600680031e8e000c0d1800d80060004019800b002208cc3d587ad0f9621ec018800d29620aec1d4801b019238cc78d8f110af2059476e86a50aa6539400380090056051a01bd37b1ddd00c601982330f661da43d5874f0002011c1bc8003045a1264052800d296207ac1d4816f00363ba4a5b8c491e3601448fc923f257e468c07080df0a42055c2f9847d0d510036008800d0339006e73380038036000c01f402b864a0a62012c08f051d006e00d80032651006e0008499000600cc0058e8d0f561edc088801b004a010c61b812d035e04a40dc827104c60554133802b040e066c132807100b6313c95083c901e90096001803f0036000c000802504de0d6c74e80111a2a4b648d68120804b0ea4008819d0932002c00e815513923fbc0928bed09ae0ebc0da80852995006e001803f0002002c15d800307522f5ca7f80310025000e000800306f200cc74687af111201a4a6a801a801b007c0004003800600340128000805b05c40444025808e0de4019800b1d1a1ebc444801101fe0f34156859f014a184c02b8069019206742c594d5211215542d885b5239a546c2b7802504ea09fc0c281f1273246fa012c0a5003a51e4294867315550036006800f06f200040198011003e3a7404e80691c6246b400dd0891c3216dca528efc802f09bc00e400d800600cc746800f06f21ebc44487ab0e9e000407f809d00d20f0ca6a85512112184c30885550ab216dc2da91cd001a005c00e823d04de09fc9088078802f14a48ed8697247e396a006c7b30ee61da43d587cb00660044036890100d6038406f8e27000e002402782970532028c0758060800700041bc83a901fd000600b801b0002069c0018b271db5000e019801104661ecc00b801b001a00040d3857904761eb443d87b10fbe201c0b6832317f203446bb8e5701b61a949ee859127460bc2000c017003600340198011026208cc3d887df0f661da43c4858b000239f471b8d9d1e624894091930b1e521174779863b1e6e167c2b783eb17a61a447e682f106ae000a000c01700360004006c0911961000600b801b004a15e4019801104661eb443d87b30ed205b4191822d047601ac003800d005a) (ReplayFast.packedGroup 5 0x5da003c0010176001c972800d1ad20292006c0a5150e259c16b8ab4800f000400180bb200a523c3a182770d0200040a080c7027a523405e80a5000e35a45438967164a0332001c001000602ec000800d025a005c110803d01a6022c018871109a643ac7a089df0082017424b4017801e12640d480a50bea111c00c803502ae005c82282528033003c0088001018e12640d48157002e094c0778225020a1a7c0f9944104b9005e00081a9088e031c05285f51ad202f446390ad0f8e04140758a64801b12640d4800d002205740144015800202942fa834d04a62adc55a90ad017a1a5c082821f14c9003600084990352002c05285f5000a328401080250172184c0a9815b020a003411080d302da32b416c803f006600549618d6910ca08940f980e704b900561298a6505ee03b2006cca102a60294063811b001a35a4134400d84a658d4076400b806a008c0ae801e800700040a08499017602940d4800b001a005400c8bed00aa532c0d98002801b00040a08743004d002e0008141018e04f408d8028800f4b942e580dc80030044065800700020042003c00703b2005c15280d70c12133c1e780490015000600381d9003a005c01d80d714b602a415292170a0e003435d800b079e0fac000400d81ae003452d80a9054a133402d811700a6013403440078022001c065403780ca09ea003c1d9000e172c01b80a5212200ec3458a6d0382257452780ad150500de00385cb03b200ec848804f1ac1001e003821d000a076400b801d00960a9401d804f14b6485c9e98045006e0ecc01c4045a00a1aec61f8044806f0294396836909324b0c05488710ff60184b2f8fb70646045c01b927d08c605a44ac4061814a4b0c435877d10d21e3c4ad88dd11be060c0c380b0809709c46b08006804f5004025400b804e002a02dc1270015007600e81d700150166132807280af09940f34055810a002a029c9bb0015014613289c8800300046ee404f80022afa026c00125b9012e1329038808f09947b44045aa36002a021c00b00024cf2020d369001500fe1329254807b4ee4005403b847a007201cc001258100de32f800a806b00046da403380023202018c12b001500be0008dee8057000469e4029800234e2012c00118d9008e0008c8e80430004648401f8002350200dc0011be1006615c800a802b0aec0054013800236f2007c00119110036000800b0646003434880190932133c266815504e2098c133827d04de090400793ad00260aec00a8f73205a147c9158dca8027000400584cf064612649d69493099a004c00f927d2a361b2ca5481ab0396402a009c0cf0016133424c83a90026)) (q (ReplayFast.packedGroup 4 0x2942fa834d017a231c3e3802d03da05cc5314005802200040528003017600143968fef01a6031c0c680810012065c028800b000e003a005c04f0381001e0f480a50bea02f446387c71f862244003895d14be055c07540098002000c05d80051fde034c063818d0102002c004800e8017029411281c1047616940054009814a1cb42fa834d017a231c7e18891000e25745458a5f02ae002c34b80c2800f029401b917a800b0004052808104ba2af44b682d71519000e00080030176001c02c800504a6003411284bf0011003600080a504a61ce402c85f50d760504a4695b1027a0514325825d018e083c097811b013e010c0bb832300ae0dfa002c00d0d5e000405280051ad202ea002c00d0d5e000400680bb000e01641d480031cc20004856810514ca029455a873311d223ac10980bb017a17d41a68005003600bc34b80150322034c55b80130a921b74376878d0eee20ec26180e500be2a7200ac001018e2ad434f90ad020a0294399880d002a054c021400d800202ec0038059000640143a18141291a04f40a280c7023600aca008046800f000405d80a50bea001c12981c1001a089406c84ba801b000400381c104a602ec05285f500060d3435d9005291e1d0c0a0813d0c9609dc12e80c7095e19b43409441042207cc79e810100ae) (q (ReplayFast.packedGroup 1 0x3fbc06980bb031a001403184c9018e1264007801103d202942fa8157000e097453580bd042a231a003c00102ae0204a2f943b03d2001c0338268800f) (ReplayFast.packedGroup 0 0x2000c7eb80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32219 : (runProg 6 (evenMask 217) (s32219,get4 s32219 0) p32219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h68 h76 h82 h84 h86 h88 h92 h102 h104 h106 h116 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R (R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92) u116 116)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u19 := (R u83 Z917 83)
  have good : Claims4 f s32219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z5142,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6507 u40 40) u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2841 127),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2217,(R (R Z6749 u68 68) u82 82),Z2217,Z2217⟩,⟨(R u127 Z3050 127),Z7688,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4752 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,(R (R Z5569 u26 26) u106 106),Z1470,Z1470⟩,⟨Z2354,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2354,Z2354⟩,⟨(R u63 Z3235 63),(R (R Z7802 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4974 u26 26) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1737 u38 38),(R (R Z5846 u106 106) u126 126),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2549 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z787 79),(R (R Z5316 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2083,Z6596,Z2083,Z2083⟩,⟨(R u88 Z2900 88),(R (R Z7581 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3847,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1267,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1267,Z1267⟩,⟨Z2246,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z2246,Z2246⟩,⟨Z3087,(R (R Z7717 u40 40) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4798 u22 22) u86 86) u126 126),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1499,(R Z5634 u106 106),Z1499,Z1499⟩,⟨Z2401,(R (R Z7017 u40 40) u104 104),Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z7833,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z689,(R (R Z5020 u76 76) u126 126),Z689,Z689⟩,⟨Z1813,(R Z5994 u68 68),Z1813,Z1813⟩,⟨Z2652,(R (R Z7190 u82 82) u92 92),Z2652,Z2652⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 (R u83 Z950 83) 84),(R (R (R Z5335 u22 22) u26 26) u86 86),(R u84 (R u83 Z950 83) 84),(R u84 (R u83 Z950 83) 84)⟩,⟨(R Z2134 u106 106),(R (R (R Z6641 u40 40) u104 104) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),(R Z7638 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3878,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1337 u92 92),(R Z5427 u26 26),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2262,(R Z6846 u68 68),Z2262,Z2262⟩,⟨Z3124,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),(R Z4893 u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5737 u106 106) u126 126),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨Z2493,(R (R Z7050 u82 82) u116 116),Z2493,Z2493⟩,(R u127 Z3296 127)⟩,⟨⟨Z712,(R (R Z5056 u76 76) u126 126),Z712,Z712⟩,⟨(R Z1840 u40 40),(R (R Z6141 u40 40) u104 104),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2727 113),(R Z7246 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3538⟩⟩,⟨⟨⟨Z148,Z3749,Z148,Z148⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z5356 u22 22) u86 86) u106 106),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2151,Z6712,Z2151,Z2151⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R (R Z7668 u40 40) u92 92) u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨Z364,(R (R Z4275 u22 22) u86 86),Z364,Z364⟩,⟨(R Z1390 u92 92),(R Z5532 u26 26),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2313,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z2313,Z2313⟩,⟨Z3189,(R (R Z7776 u40 40) u104 104),Z3189,Z3189⟩⟩,⟨⟨Z581,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z581,Z581⟩,⟨(R Z1631 u24 24),(R Z5785 u126 126),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2525 113),(R Z7117 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3328⟩,⟨⟨(R u15 Z732 15),Z5091,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1901 102),(R (R Z6322 u40 40) u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z7276 u40 40) u82 82) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z758,(R Z5150 u106 106),Z758,Z758⟩,⟨Z1977,(R (R Z6543 u40 40) u104 104),Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R (R Z7446 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5379 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2224,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z2224,Z2224⟩,⟨(R u127 Z3061 127),Z7693,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4785 u22 22) u26 26) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,(R (R Z5576 u26 26) u126 126),Z1479,Z1479⟩,⟨Z2361,(R (R (R Z6975 u40 40) u92 92) u104 104),Z2361,Z2361⟩,⟨(R u63 Z3244 63),(R (R Z7821 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4978 u26 26) u76 76) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,Z5853,Z1765,Z1765⟩,⟨(R u113 Z2573 113),(R (R Z7156 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z794 79),(R (R Z5322 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2099,Z6612,Z2099,Z2099⟩,⟨(R u49 Z2917 49),(R (R Z7605 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3858,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1280,(R (R Z5406 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2250,(R Z6829 u68 68),Z2250,Z2250⟩,⟨Z3094,(R Z7724 u116 116),Z3094,Z3094⟩⟩,⟨⟨Z491,(R Z4831 u106 106),Z491,Z491⟩,⟨Z1510,(R Z5649 u126 126),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7021 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R Z7840 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z693,(R (R Z5037 u76 76) u106 106),Z693,Z693⟩,⟨Z1818,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1818,Z1818⟩,⟨(R Z2670 u20 20),(R (R Z7227 u82 82) u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3467⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3724,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u83 (R Z969 u81 81) 83),(R (R (R (R Z5339 u22 22) u26 26) u86 86) u126 126),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z2139,(R (R Z6645 u40 40) u104 104),Z2139,Z2139⟩,⟨Z2961,(R Z7642 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,Z5462,Z1341,Z1341⟩,⟨Z2273,(R Z6851 u68 68),Z2273,Z2273⟩,⟨(R u63 Z3140 63),Z7755,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4908 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5764,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2503,Z7074,Z2503,Z2503⟩,(R u127 Z3300 127)⟩,⟨⟨Z716,(R (R Z5076 u22 22) u86 86),Z716,Z716⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6184 u82 82),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2738 113),(R Z7252 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3543⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3760,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1151 u19 19) u24 24),(R (R Z5361 u22 22) u86 86),(R (R Z1151 u19 19) u24 24),(R (R Z1151 u19 19) u24 24)⟩,⟨Z2155,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2155,Z2155⟩,⟨(R (R Z3016 u106 106) u126 126),(R (R (R Z7672 u40 40) u92 92) u104 104),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4297 u22 22) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1413,(R Z5539 u26 26),Z1413,Z1413⟩,⟨Z2327,(R Z6874 u68 68),Z2327,Z2327⟩,⟨Z3195,(R (R Z7780 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z588,(R (R (R Z4949 u22 22) u76 76) u86 86),Z588,Z588⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5821 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),Z7124,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3357⟩,⟨⟨(R u15 Z737 15),(R Z5104 u26 26),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1923,(R (R Z6422 u40 40) u104 104),Z1923,Z1923⟩,⟨(R u102 Z2791 102),(R (R Z7280 u82 82) u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u15 Z762 15),(R Z5165 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2002 u40 40),Z6564,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2860,Z7467,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,(R (R Z5391 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2237,(R (R Z6762 u68 68) u82 82),Z2237,Z2237⟩,⟨Z3071,(R (R Z7698 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z459,(R (R Z4789 u22 22) u86 86),Z459,Z459⟩,⟨Z1483,(R (R Z5583 u26 26) u126 126),Z1483,Z1483⟩,⟨(R Z2370 u38 38),(R Z6981 u92 92),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3249 127),(R (R Z7825 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R (R Z5005 u76 76) u106 106),Z671,Z671⟩,⟨Z1789,Z5864,Z1789,Z1789⟩,⟨(R u49 Z2595 49),Z7162,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5326 u22 22) u86 86) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2108,(R (R Z6632 u40 40) u104 104),Z2108,Z2108⟩,⟨(R u49 Z2930 49),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3864,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1286 u81 81),(R (R (R Z5411 u22 22) u86 86) u126 126),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2254,(R Z6834 u68 68),Z2254,Z2254⟩,⟨Z3100,(R Z7731 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4857,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5712,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7030,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7846 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z703,(R Z5043 u76 76),Z703,Z703⟩,⟨Z1826,Z6066,Z1826,Z1826⟩,⟨Z2700,(R (R Z7233 u82 82) u92 92),Z2700,Z2700⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3730,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2143,(R (R Z6650 u40 40) u104 104),Z2143,Z2143⟩,⟨Z2986,(R Z7647 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1362 u19 19),(R Z5505 u126 126),(R Z1362 u19 19),(R Z1362 u19 19)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6855 u68 68),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3165 127),Z7759,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z567,(R Z4919 u76 76),Z567,Z567⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5772 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),(R Z7107 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3319⟩,⟨⟨Z720,(R (R (R Z5081 u22 22) u86 86) u106 106),Z720,Z720⟩,⟨Z1871,(R (R (R Z6205 u40 40) u82 82) u104 104),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z7256 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3559⟩⟩,⟨⟨⟨Z194,Z3764,Z194,Z194⟩,⟨(R u88 Z1158 88),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2162,(R Z6737 u68 68),Z2162,Z2162⟩,⟨(R u63 Z3023 63),(R Z7676 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z406,Z4359,Z406,Z406⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5544 u26 26) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2343,(R (R Z6881 u68 68) u116 116),Z2343,Z2343⟩,⟨Z3199,Z7790,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z621 15),(R Z4963 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5834 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,Z7132,Z2541,Z2541⟩,Z3375⟩,⟨⟨(R u79 Z743 79),(R Z5111 u26 26),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1958 102),(R (R (R Z6465 u40 40) u92 92) u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2811 63),(R Z7285 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z5183,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2025 u104 104),(R (R Z6575 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7471 u40 40) u104 104) u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z258,Z3832,Z258,Z258⟩,⟨(R Z1260 u26 26),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2242,(R Z6788 u68 68),Z2242,Z2242⟩,⟨Z3082,(R (R Z7713 u40 40) u104 104),Z3082,Z3082⟩⟩,⟨⟨Z470,(R (R Z4794 u22 22) u86 86),Z470,Z470⟩,⟨Z1494,(R Z5601 u106 106),Z1494,Z1494⟩,⟨Z2378,(R Z6998 u116 116),Z2378,Z2378⟩,⟨(R u127 Z3254 127),(R (R Z7829 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z682,(R (R Z5014 u76 76) u106 106),Z682,Z682⟩,⟨Z1799,(R Z5872 u126 126),Z1799,Z1799⟩,⟨(R u113 (R u83 Z2633 83) 113),(R Z7167 u116 116),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3704,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5330 u22 22) u26 26) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2125,(R (R Z6637 u40 40) u104 104),Z2125,Z2125⟩,⟨(R u113 Z2943 113),(R Z7633 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3874,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1324,(R (R Z5415 u22 22) u86 86),Z1324,Z1324⟩,⟨Z2258,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2258,Z2258⟩,⟨(R Z3120 u92 92),(R (R Z7741 u40 40) u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z512,Z4878,Z512,Z512⟩,⟨Z1538,(R Z5731 u126 126),Z1538,Z1538⟩,⟨Z2477,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2477,Z2477⟩,⟨(R u63 Z3272 63),(R Z7852 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z708,(R Z5051 u76 76),Z708,Z708⟩,⟨Z1833,(R (R Z6076 u40 40) u104 104),Z1833,Z1833⟩,⟨(R u49 Z2707 49),(R (R Z7237 u82 82) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3742,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1069,(R (R Z5350 u22 22) u86 86),Z1069,Z1069⟩,⟨Z2147,Z6668,Z2147,Z2147⟩,⟨(R Z2990 u26 26),(R Z7651 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4253 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u83 Z1381 83),(R Z5517 u26 26),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2295,(R Z6859 u68 68),Z2295,Z2295⟩,⟨Z3183,Z7765,Z3183,Z3183⟩⟩,⟨⟨Z576,(R (R (R Z4940 u22 22) u76 76) u86 86),Z576,Z576⟩,⟨(R Z1627 u24 24),(R Z5778 u126 126),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2518 49),(R Z7113 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3324⟩,⟨⟨(R u15 Z727 15),(R (R Z5085 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1896 u38 38),(R Z6212 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2764,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2764,Z2764⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3793,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u83 Z1168 83),(R (R Z5370 u22 22) u86 86),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨Z2204,(R Z6742 u68 68),Z2204,Z2204⟩,⟨(R u63 Z3036 63),(R Z7683 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4740 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1456,(R (R Z5565 u26 26) u126 126),Z1456,Z1456⟩,⟨Z2348,(R (R Z6894 u40 40) u104 104),Z2348,Z2348⟩,⟨Z3203,(R (R Z7798 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4969 u26 26) u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1712,(R (R Z5842 u106 106) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2545 49),Z7136,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3393⟩,⟨⟨(R u79 Z747 79),Z5125,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1968 102),(R Z6488 u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2826 63),(R (R Z7291 u82 82) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),Z5144,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6540,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2846 127),(R Z7429 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5376 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2218,(R (R (R Z6752 u68 68) u82 82) u92 92),Z2218,Z2218⟩,⟨(R u127 Z3051 127),(R (R Z7690 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4757,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R (R (R Z5571 u26 26) u106 106) u126 126),Z1471,Z1471⟩,⟨Z2355,(R (R Z6939 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u63 Z3237 63),(R (R Z7818 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4975 u26 26) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1750 102),(R Z5848 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2550 49),(R (R Z7153 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),(R (R Z5317 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2084,(R (R Z6602 u40 40) u104 104),Z2084,Z2084⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7590 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3848,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1268,(R (R (R (R Z5402 u22 22) u86 86) u106 106) u126 126),Z1268,Z1268⟩,⟨Z2247,(R (R Z6823 u68 68) u92 92),Z2247,Z2247⟩,⟨Z3089,Z7719,Z3089,Z3089⟩⟩,⟨⟨(R Z483 u26 26),(R Z4816 u26 26),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1500,(R Z5636 u106 106),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7018 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z7836,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z690,(R (R Z5029 u76 76) u106 106),Z690,Z690⟩,⟨Z1814,(R (R (R Z6001 u40 40) u68 68) u104 104),Z1814,Z1814⟩,⟨Z2658,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2658,Z2658⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R u83 Z951 83) 84),(R (R (R Z5336 u22 22) u26 26) u86 86),(R u84 (R u83 Z951 83) 84),(R u84 (R u83 Z951 83) 84)⟩,⟨Z2135,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R Z7639 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3879,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5432,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2263,(R Z6847 u68 68),Z2263,Z2263⟩,⟨(R u63 Z3125 63),(R (R Z7752 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4900 u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1552 u86 86) u126 126),Z5748,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2499,(R Z7052 u82 82),Z2499,Z2499⟩,(R u127 Z3297 127)⟩,⟨⟨Z713,(R (R Z5073 u22 22) u86 86),Z713,Z713⟩,⟨Z1846,(R (R Z6142 u40 40) u104 104),Z1846,Z1846⟩,⟨(R u113 Z2731 113),(R Z7248 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3539⟩⟩,⟨⟨⟨Z152,Z3756,Z152,Z152⟩,⟨(R Z1075 u81 81),(R (R Z5358 u22 22) u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2152,(R Z6713 u68 68),Z2152,Z2152⟩,⟨(R Z3013 u126 126),(R (R (R Z7669 u40 40) u92 92) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4276 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1400,(R (R Z5535 u26 26) u106 106),Z1400,Z1400⟩,⟨Z2318,(R (R (R Z6867 u40 40) u68 68) u104 104),Z2318,Z2318⟩,⟨Z3190,(R (R Z7777 u40 40) u104 104),Z3190,Z3190⟩⟩,⟨⟨Z582,(R (R (R Z4946 u22 22) u76 76) u86 86),Z582,Z582⟩,⟨(R u88 Z1646 88),(R Z5788 u126 126),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2526 113),Z7118,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3351⟩,⟨⟨(R u15 Z733 15),(R Z5101 u126 126),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u102 Z1905 102),(R (R Z6323 u40 40) u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7277 u40 40) u82 82) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u15 Z759 15),Z5152,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1989,(R (R Z6544 u40 40) u104 104),Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z7451,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3814,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5380 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,(R (R Z6758 u68 68) u82 82),Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z7694 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4786 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1480,(R Z5577 u26 26),Z1480,Z1480⟩,⟨Z2364,(R Z6977 u92 92),Z2364,Z2364⟩,⟨(R u63 Z3245 63),(R (R Z7822 u40 40) u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4981 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,Z5858,Z1770,Z1770⟩,⟨(R u113 Z2575 113),(R (R Z7157 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3420⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3683,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z810 u76 76),(R (R Z5323 u22 22) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2104,Z6624,Z2104,Z2104⟩,⟨(R u49 Z2920 49),(R (R Z7612 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3860,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1282 u81 81),(R (R (R Z5407 u22 22) u86 86) u126 126),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2251,(R Z6830 u68 68),Z2251,Z2251⟩,⟨Z3095,Z7726,Z3095,Z3095⟩⟩,⟨⟨Z502,(R Z4852 u106 106),Z502,Z502⟩,⟨Z1516,Z5699,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7027,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7841 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z694,(R (R Z5038 u76 76) u106 106),Z694,Z694⟩,⟨Z1820,(R Z6024 u68 68),Z1820,Z1820⟩,⟨(R Z2671 u20 20),(R (R Z7228 u82 82) u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3725,Z88,Z88⟩,⟨Z1023,(R (R Z5340 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2140,(R (R Z6646 u40 40) u104 104),Z2140,Z2140⟩,⟨Z2965,(R Z7644 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z3883,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1344,Z5469,Z1344,Z1344⟩,⟨Z2274,(R Z6852 u68 68),Z2274,Z2274⟩,⟨(R u127 Z3162 127),(R Z7756 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4910 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5768 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2504 u104 104),(R (R Z7075 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R Z3316 u126 126)⟩,⟨⟨Z717,(R (R Z5077 u22 22) u86 86),Z717,Z717⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6192 u82 82),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2739 113),(R Z7253 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3553⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3761,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1153 u24 24),(R (R (R Z5362 u22 22) u86 86) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2156,(R Z6726 u68 68),Z2156,Z2156⟩,⟨(R (R Z3017 u106 106) u126 126),(R Z7673 u92 92),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4299 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5540 u26 26),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2338,(R (R Z6875 u68 68) u116 116),Z2338,Z2338⟩,⟨Z3196,(R (R Z7781 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z590,(R (R (R Z4950 u22 22) u76 76) u86 86),Z590,Z590⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5827 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z7127,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3359⟩,⟨⟨(R u15 Z739 15),(R Z5107 u26 26),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1955 102),(R (R Z6423 u40 40) u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z7282 u82 82),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u15 Z763 15),Z5168,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2015,Z6568,Z2015,Z2015⟩,⟨Z2870,(R (R Z7468 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z244,Z3829,Z244,Z244⟩,⟨Z1248,(R (R Z5394 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2238,(R (R Z6781 u68 68) u92 92),Z2238,Z2238⟩,⟨Z3073,(R Z7702 u116 116),Z3073,Z3073⟩⟩,⟨⟨Z460,(R (R Z4791 u22 22) u86 86),Z460,Z460⟩,⟨Z1490,(R (R Z5585 u26 26) u126 126),Z1490,Z1490⟩,⟨(R Z2372 u38 38),(R (R Z6985 u40 40) u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3250 127),(R (R Z7826 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z676,(R Z5008 u76 76),Z676,Z676⟩,⟨Z1796,(R Z5868 u126 126),Z1796,Z1796⟩,⟨(R u49 Z2596 49),Z7163,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z5327 u22 22) u26 26) u86 86),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2109,(R (R Z6633 u40 40) u104 104),Z2109,Z2109⟩,⟨(R u49 Z2932 49),(R (R Z7616 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3866,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1287 u81 81),(R (R Z5412 u22 22) u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2255,(R (R Z6836 u68 68) u116 116),Z2255,Z2255⟩,⟨Z3109,(R (R Z7734 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4858 u126 126),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1527,Z5713,Z1527,Z1527⟩,⟨Z2454,(R Z7035 u116 116),Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R Z7847 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z704,(R Z5045 u76 76),Z704,Z704⟩,⟨Z1827,(R (R Z6073 u40 40) u104 104),Z1827,Z1827⟩,⟨(R u49 Z2701 49),(R (R Z7234 u82 82) u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1048 u22 22),(R (R Z5346 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2144,(R (R Z6651 u40 40) u104 104),Z2144,Z2144⟩,⟨(R Z2987 u26 26),(R Z7648 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4057 u22 22) u76 76) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1363 u19 19),(R Z5510 u26 26),(R Z1363 u19 19),(R Z1363 u19 19)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R (R Z6856 u40 40) u68 68) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3166 127),(R Z7760 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z568,(R (R (R Z4937 u22 22) u76 76) u86 86),Z568,Z568⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5773 u106 106) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),(R Z7108 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3320⟩,⟨⟨Z721,(R (R Z5082 u22 22) u86 86),Z721,Z721⟩,⟨(R Z1892 u38 38),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2750,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2750,Z2750⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3765,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u83 Z1161 83) 88),(R (R Z5367 u22 22) u86 86),(R u88 (R u83 Z1161 83) 88),(R u88 (R u83 Z1161 83) 88)⟩,⟨Z2189,(R Z6738 u68 68),Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R Z7677 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4401 u26 26),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,(R Z5547 u26 26),Z1447,Z1447⟩,⟨Z2344,(R (R Z6882 u68 68) u116 116),Z2344,Z2344⟩,⟨Z3200,(R Z7794 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4965 u76 76) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5838 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),Z7133,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3378⟩,⟨⟨(R u79 Z744 79),(R Z5112 u26 26),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1959 102),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2814 63),(R Z7286 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),(R (R (R Z5313 u22 22) u26 26) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2027 u104 104),(R (R Z6576 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7472 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3837,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1262,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1262,Z1262⟩,⟨Z2243,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2243,Z2243⟩,⟨Z3084,(R (R Z7714 u40 40) u104 104),Z3084,Z3084⟩⟩,⟨⟨Z472,(R (R Z4795 u22 22) u86 86),Z472,Z472⟩,⟨Z1495,Z5615,Z1495,Z1495⟩,⟨(R u102 Z2383 102),(R (R Z7002 u40 40) u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3256 127),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z683,(R Z5015 u76 76),Z683,Z683⟩,⟨Z1800,(R (R Z5926 u40 40) u104 104),Z1800,Z1800⟩,⟨(R u113 Z2634 113),Z7169,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5332 u22 22) u26 26) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2130 u106 106),(R (R Z6638 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),(R Z7635 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3875,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1333,(R (R (R Z5416 u22 22) u86 86) u126 126),Z1333,Z1333⟩,⟨Z2259,(R Z6842 u68 68),Z2259,Z2259⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7748 u40 40) u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4884 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5733 u106 106),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R Z2478 u40 40),(R Z7047 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3273 63)⟩,⟨⟨Z709,(R Z5052 u76 76),Z709,Z709⟩,⟨Z1834,Z6080,Z1834,Z1834⟩,⟨(R u49 Z2713 49),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z5351 u22 22) u86 86) u126 126),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2148,Z6672,Z2148,Z2148⟩,⟨(R Z2991 u26 26),(R (R (R Z7653 u40 40) u92 92) u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z349,(R (R Z4255 u22 22) u86 86),Z349,Z349⟩,⟨(R u83 Z1382 83),(R Z5519 u26 26),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2300,(R (R (R Z6863 u40 40) u68 68) u104 104),Z2300,Z2300⟩,⟨Z3184,(R Z7766 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z577,(R (R (R Z4941 u22 22) u76 76) u86 86),Z577,Z577⟩,⟨(R Z1628 u24 24),Z5779,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2521 49),(R Z7114 u92 92),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3325⟩,⟨⟨(R u15 Z728 15),(R (R Z5086 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1897,(R Z6220 u82 82),Z1897,Z1897⟩,⟨(R Z2774 u38 38),(R (R (R Z7273 u40 40) u82 82) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3794,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1171,(R (R Z5371 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2211,(R Z6744 u68 68),Z2211,Z2211⟩,⟨(R u63 Z3037 63),(R Z7684 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4744 u76 76) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1464,(R (R Z5566 u26 26) u106 106),Z1464,Z1464⟩,⟨Z2349,Z6896,Z2349,Z2349⟩,⟨(R u63 Z3232 63),(R (R Z7799 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4971 u26 26) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1733 u38 38),(R Z5843 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2546 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3394⟩,⟨⟨(R u79 Z748 79),Z5138,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1969 102),Z6499,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2834 127),(R Z7292 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),Z5146,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6541 u40 40) u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z7437 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1216 88),(R (R Z5377 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2219,(R (R Z6754 u68 68) u82 82),Z2219,Z2219⟩,⟨(R u127 Z3056 127),Z7691,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4764,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1473,(R Z5572 u26 26),Z1473,Z1473⟩,⟨Z2358,(R (R Z6964 u40 40) u104 104),Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R (R Z7819 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4976 u26 26) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1751 102),(R (R Z5849 u106 106) u126 126),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2551 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z792 79),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2086,(R (R Z6603 u40 40) u104 104),Z2086,Z2086⟩,⟨Z2912,Z7595,Z2912,Z2912⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3849,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1273,(R (R Z5404 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2248,(R (R Z6827 u68 68) u92 92),Z2248,Z2248⟩,⟨Z3091,(R Z7720 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4819 u26 26) u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1503,Z5639,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z7838,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z691,(R (R Z5035 u76 76) u126 126),Z691,Z691⟩,⟨Z1815,(R (R (R Z6002 u40 40) u68 68) u104 104),Z1815,Z1815⟩,⟨Z2664,(R Z7200 u82 82),Z2664,Z2664⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R u83 Z952 83) 84),(R (R (R Z5337 u22 22) u26 26) u86 86),(R u84 (R u83 Z952 83) 84),(R u84 (R u83 Z952 83) 84)⟩,⟨Z2137,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2137,Z2137⟩,⟨(R u113 Z2956 113),(R (R Z7640 u92 92) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3880,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1339 u82 82),Z5451,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2264,(R Z6848 u68 68),Z2264,Z2264⟩,⟨(R u63 Z3127 63),(R (R Z7753 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,(R Z5749 u126 126),Z1553,Z1553⟩,⟨(R Z2501 u104 104),(R Z7070 u92 92),(R Z2501 u104 104),(R Z2501 u104 104)⟩,(R u127 Z3298 127)⟩,⟨⟨Z714,(R (R (R Z5074 u22 22) u26 26) u86 86),Z714,Z714⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z6143 u40 40) u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2732 113),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3540⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,⟨Z1129,(R (R Z5359 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2153,(R (R Z6714 u68 68) u82 82),Z2153,Z2153⟩,⟨(R (R Z3014 u106 106) u126 126),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4285 u22 22) u86 86) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1401,(R Z5537 u26 26),Z1401,Z1401⟩,⟨Z2319,(R (R (R Z6868 u40 40) u68 68) u104 104),Z2319,Z2319⟩,⟨Z3192,(R (R Z7778 u40 40) u104 104),Z3192,Z3192⟩⟩,⟨⟨Z585,(R (R (R Z4947 u22 22) u76 76) u86 86),Z585,Z585⟩,⟨(R u88 Z1647 88),(R Z5818 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2527 113),(R (R Z7121 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩,⟨⟨(R u15 Z735 15),(R Z5102 u26 26),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1906 102),(R (R Z6324 u40 40) u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7278 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3644,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u15 Z760 15),Z5153,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1990,Z6548,Z1990,Z1990⟩,⟨Z2855,(R (R Z7454 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5381 u22 22) u86 86) u126 126),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2230,(R (R Z6759 u68 68) u82 82),Z2230,Z2230⟩,⟨(R u127 Z3063 127),Z7695,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4787 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1481,(R (R Z5580 u26 26) u126 126),Z1481,Z1481⟩,⟨Z2367,(R (R Z6979 u92 92) u116 116),Z2367,Z2367⟩,⟨(R u63 Z3247 63),(R (R Z7823 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5002 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,(R Z5859 u126 126),Z1786,Z1786⟩,⟨(R (R Z2593 u82 82) u116 116),Z7158,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3432⟩⟩,⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5324 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2105,(R (R Z6630 u40 40) u104 104),Z2105,Z2105⟩,⟨(R u49 Z2921 49),(R (R Z7613 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z284,Z3861,Z284,Z284⟩,⟨(R Z1283 u81 81),(R (R Z5408 u22 22) u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2252,(R (R (R Z6832 u40 40) u68 68) u104 104),Z2252,Z2252⟩,⟨Z3096,Z7729,Z3096,Z3096⟩⟩,⟨⟨(R Z506 u76 76),Z4854,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5704 u126 126),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7028 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z7844,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z695,(R (R Z5040 u76 76) u106 106),Z695,Z695⟩,⟨Z1821,(R Z6036 u82 82),Z1821,Z1821⟩,⟨(R Z2672 u20 20),(R (R Z7230 u82 82) u92 92),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1044 u22 22),(R (R Z5341 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2141,(R (R Z6647 u40 40) u104 104),Z2141,Z2141⟩,⟨Z2966,(R (R (R Z7645 u40 40) u92 92) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z334 79),Z3884,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1345,(R Z5487 u126 126),Z1345,Z1345⟩,⟨Z2276,(R (R Z6853 u68 68) u116 116),Z2276,Z2276⟩,⟨(R u127 Z3163 127),Z7757,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4911 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5769 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2505 u104 104),Z7077,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3317⟩,⟨⟨Z718,(R (R Z5078 u22 22) u86 86),Z718,Z718⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6196 u82 82),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2743 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3555⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3762,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1154 u19 19) u24 24),(R (R Z5363 u22 22) u86 86),(R (R Z1154 u19 19) u24 24),(R (R Z1154 u19 19) u24 24)⟩,⟨Z2158,(R (R Z6731 u68 68) u82 82),Z2158,Z2158⟩,⟨Z3018,(R Z7674 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4303 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5541 u26 26) u126 126),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2340,(R Z6876 u68 68),Z2340,Z2340⟩,⟨Z3197,(R Z7788 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z591,(R (R (R (R Z4951 u22 22) u76 76) u86 86) u126 126),Z591,Z591⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5828,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3372⟩,⟨⟨(R u15 Z741 15),(R (R Z5108 u26 26) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1956 102),Z6444,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2806,(R Z7283 u82 82),Z2806,Z2806⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z764 15),(R Z5172 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2016,Z6571,Z2016,Z2016⟩,⟨(R Z2880 u40 40),(R (R Z7469 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R Z1256 u26 26),(R (R Z5395 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2240,(R Z6783 u68 68),Z2240,Z2240⟩,⟨Z3075,(R (R Z7705 u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨Z463,(R (R (R Z4792 u22 22) u86 86) u106 106),Z463,Z463⟩,⟨Z1491,Z5587,Z1491,Z1491⟩,⟨(R Z2373 u38 38),Z6987,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3251 127),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z677,(R Z5009 u76 76),Z677,Z677⟩,⟨Z1797,(R Z5870 u126 126),Z1797,Z1797⟩,⟨(R u49 Z2597 49),(R Z7164 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z5328 u22 22) u26 26) u86 86),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2121,(R (R Z6635 u40 40) u104 104),Z2121,Z2121⟩,⟨Z2935,(R (R Z7617 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R Z294 u86 86),Z3868,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1320,(R (R Z5413 u22 22) u86 86),Z1320,Z1320⟩,⟨Z2256,(R Z6837 u68 68),Z2256,Z2256⟩,⟨(R Z3118 u116 116),Z7736,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z510 u106 106),Z4864,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1529,Z5715,Z1529,Z1529⟩,⟨(R Z2475 u40 40),(R (R Z7041 u82 82) u92 92),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3270 63),Z7848,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z705,(R (R Z5046 u76 76) u126 126),Z705,Z705⟩,⟨Z1828,(R (R Z6074 u40 40) u104 104),Z1828,Z1828⟩,⟨(R u49 Z2705 49),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3739,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1063,(R (R Z5348 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2145,(R (R Z6652 u40 40) u104 104),Z2145,Z2145⟩,⟨(R Z2988 u26 26),(R (R Z7649 u92 92) u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4059 u22 22) u76 76) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,(R Z5511 u26 26),Z1364,Z1364⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6857 u68 68),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3175 u126 126),Z7761,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z569,(R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86),Z569,Z569⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5775,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3321⟩,⟨⟨Z722,(R (R Z5083 u22 22) u86 86),Z722,Z722⟩,⟨(R Z1893 u38 38),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2753,(R (R Z7262 u82 82) u116 116),Z2753,Z2753⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3767,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u83 Z1162 83) 88),(R (R Z5368 u22 22) u86 86),(R u88 (R u83 Z1162 83) 88),(R u88 (R u83 Z1162 83) 88)⟩,⟨Z2191,(R Z6740 u68 68),Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R (R Z7679 u92 92) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4733 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1452,(R (R Z5559 u26 26) u106 106),Z1452,Z1452⟩,⟨Z2345,(R Z6883 u68 68),Z2345,Z2345⟩,⟨Z3201,(R Z7795 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4966 u26 26) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5839 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),(R Z7134 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3380⟩,⟨⟨(R u79 Z745 79),(R (R Z5114 u26 26) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1960 102),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2815 63),(R Z7289 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z768 15),(R (R Z5314 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2028 u104 104),Z6587,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7473 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3842,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1264,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1264,Z1264⟩,⟨Z2244,(R (R Z6818 u68 68) u92 92),Z2244,Z2244⟩,⟨Z3085,(R (R (R Z7715 u40 40) u104 104) u116 116),Z3085,Z3085⟩⟩,⟨⟨Z474,(R (R Z4796 u22 22) u86 86),Z474,Z474⟩,⟨Z1496,(R Z5616 u126 126),Z1496,Z1496⟩,⟨(R u102 Z2389 102),(R (R Z7009 u40 40) u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3257 127),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z686,(R Z5017 u76 76),Z686,Z686⟩,⟨Z1809,(R (R Z5927 u40 40) u104 104),Z1809,Z1809⟩,⟨(R u113 (R u83 Z2635 83) 113),(R Z7170 u116 116),(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 (R u83 Z948 83) 84),(R (R (R (R Z5333 u22 22) u26 26) u86 86) u106 106),(R u84 (R u83 Z948 83) 84),(R u84 (R u83 Z948 83) 84)⟩,⟨(R Z2131 u106 106),(R (R Z6639 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),(R (R (R Z7636 u40 40) u92 92) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3876,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R (R Z5417 u22 22) u86 86) u126 126),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2260,(R Z6843 u68 68),Z2260,Z2260⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z7749 u40 40) u104 104),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4885 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1549 u126 126),(R Z5734 u106 106),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R Z2479 u40 40),(R Z7048 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u63 Z3274 63)⟩,⟨⟨Z710,(R (R Z5053 u76 76) u126 126),Z710,Z710⟩,⟨Z1838,Z6084,Z1838,Z1838⟩,⟨(R u49 Z2717 49),(R Z7243 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3746,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5352 u22 22) u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2149,Z6684,Z2149,Z2149⟩,⟨Z2995,(R (R (R Z7660 u40 40) u92 92) u104 104),Z2995,Z2995⟩⟩,⟨⟨Z353,(R (R Z4269 u22 22) u86 86),Z353,Z353⟩,⟨Z1383,(R Z5528 u26 26),Z1383,Z1383⟩,⟨Z2303,(R (R (R Z6864 u40 40) u68 68) u104 104),Z2303,Z2303⟩,⟨Z3186,(R Z7767 u116 116),Z3186,Z3186⟩⟩,⟨⟨Z579,(R (R (R Z4942 u22 22) u76 76) u86 86),Z579,Z579⟩,⟨Z1629,(R Z5782 u126 126),Z1629,Z1629⟩,⟨(R u49 Z2522 49),(R (R Z7115 u92 92) u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3326⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5087 u22 22) u86 86) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1899 102),(R Z6228 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2775 u22 22),(R (R (R Z7274 u40 40) u82 82) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3795,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u83 Z1174 83),(R (R (R Z5372 u22 22) u86 86) u126 126),(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨Z2212,(R Z6746 u68 68),Z2212,Z2212⟩,⟨(R u127 Z3045 127),(R (R Z7685 u92 92) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4747 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,(R (R Z5567 u26 26) u106 106),Z1465,Z1465⟩,⟨Z2351,(R (R Z6905 u82 82) u92 92),Z2351,Z2351⟩,⟨(R u63 Z3233 63),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4972 u26 26) u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1735 u38 38),(R Z5844 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2547 49),Z7141,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3395⟩,⟨⟨(R u79 Z749 79),Z5140,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1970 102),(R (R Z6505 u40 40) u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2837 127),(R Z7423 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),Z5149,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z6542 u40 40) u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2849 127),Z7440,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1217 88),(R (R Z5378 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2223,(R (R Z6755 u68 68) u82 82),Z2223,Z2223⟩,⟨(R u127 Z3057 127),Z7692,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4784 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,(R Z5574 u26 26),Z1478,Z1478⟩,⟨Z2360,Z6969,Z2360,Z2360⟩,⟨(R u63 Z3241 63),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4977 u26 26) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1762 u106 106),(R (R Z5852 u106 106) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2572 113),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),(R (R Z5321 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2089,(R (R Z6604 u40 40) u104 104),Z2089,Z2089⟩,⟨(R u49 Z2914 49),(R (R Z7598 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z275,Z3854,Z275,Z275⟩,⟨Z1277,(R (R Z5405 u22 22) u86 86),Z1277,Z1277⟩,⟨Z2249,(R (R Z6828 u68 68) u92 92),Z2249,Z2249⟩,⟨Z3092,Z7723,Z3092,Z3092⟩⟩,⟨⟨(R Z485 u26 26),Z4827,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1504,Z5647,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7020 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z7839,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z692,(R (R Z5036 u76 76) u106 106),Z692,Z692⟩,⟨Z1817,(R (R (R Z6003 u40 40) u68 68) u104 104),Z1817,Z1817⟩,⟨(R Z2669 u20 20),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R u83 Z953 83) 84),(R (R (R Z5338 u22 22) u26 26) u86 86),(R u84 (R u83 Z953 83) 84),(R u84 (R u83 Z953 83) 84)⟩,⟨Z2138,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2138,Z2138⟩,⟨(R u113 Z2958 113),(R Z7641 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5453 u126 126),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2267,(R (R (R Z6849 u40 40) u68 68) u104 104),Z2267,Z2267⟩,⟨(R u63 Z3128 63),Z7754,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4907 u26 26) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5751 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2502 u104 104),Z7072,(R Z2502 u104 104),(R Z2502 u104 104)⟩,(R u127 Z3299 127)⟩,⟨⟨Z715,(R (R Z5075 u22 22) u86 86),Z715,Z715⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z6144 u40 40) u104 104),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2733 113),(R Z7251 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3542⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3759,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1150 u19 19) u24 24),(R (R Z5360 u22 22) u86 86),(R (R Z1150 u19 19) u24 24),(R (R Z1150 u19 19) u24 24)⟩,⟨Z2154,(R Z6721 u68 68),Z2154,Z2154⟩,⟨(R Z3015 u106 106),(R (R (R Z7671 u40 40) u92 92) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4287 u22 22) u86 86) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1404,(R Z5538 u26 26),Z1404,Z1404⟩,⟨Z2326,(R Z6873 u68 68),Z2326,Z2326⟩,⟨Z3194,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z587,(R (R (R Z4948 u22 22) u76 76) u86 86),Z587,Z587⟩,⟨(R Z1655 u92 92),(R Z5819 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2530 113),Z7123,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3353⟩,⟨⟨(R u15 Z736 15),(R Z5103 u26 26),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1913,Z6415,Z1913,Z1913⟩,⟨(R u102 Z2782 102),(R Z7279 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R Z5156 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2001 u40 40),Z6552,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,(R (R Z7461 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2236,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2236,Z2236⟩,⟨Z3068,Z7696,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4788 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,(R Z5581 u26 26),Z1482,Z1482⟩,⟨(R Z2369 u38 38),(R Z6980 u92 92),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3248 127),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,(R Z5004 u76 76),Z669,Z669⟩,⟨Z1788,(R Z5861 u126 126),Z1788,Z1788⟩,⟨Z2594,Z7159,Z2594,Z2594⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5325 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2107,(R (R Z6631 u40 40) u104 104),Z2107,Z2107⟩,⟨(R u49 Z2927 49),(R (R Z7614 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3863,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1285 u81 81),(R (R Z5409 u22 22) u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2253,(R Z6833 u68 68),Z2253,Z2253⟩,⟨Z3097,(R Z7730 u116 116),Z3097,Z3097⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4855,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5711,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7029,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z7845,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z702,(R (R (R Z5041 u76 76) u106 106) u126 126),Z702,Z702⟩,⟨Z1822,Z6064,Z1822,Z1822⟩,⟨(R Z2673 u20 20),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3729,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1045 u22 22),(R (R Z5342 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2142,(R (R Z6648 u40 40) u104 104),Z2142,Z2142⟩,⟨Z2977,(R Z7646 u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1351,(R Z5498 u126 126),Z1351,Z1351⟩,⟨Z2285,(R Z6854 u68 68),Z2285,Z2285⟩,⟨(R u127 Z3164 127),Z7758,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4917 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5770 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3318⟩,⟨⟨Z719,(R (R Z5080 u22 22) u86 86),Z719,Z719⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6204 u82 82),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2744 113),(R Z7255 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3557⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3763,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u83 Z1156 83) 88),(R (R Z5365 u22 22) u86 86),(R u88 (R u83 Z1156 83) 88),(R u88 (R u83 Z1156 83) 88)⟩,⟨Z2159,(R Z6733 u68 68),Z2159,Z2159⟩,⟨(R u63 Z3019 63),(R (R Z7675 u92 92) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4357,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5543 u26 26),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2342,(R Z6877 u68 68),Z2342,Z2342⟩,⟨Z3198,Z7789,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z620 15),(R Z4955 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5829,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7131,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3373⟩,⟨⟨(R u79 Z742 79),(R Z5109 u26 26),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1957 102),(R Z6456 u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2808 63),(R (R Z7284 u82 82) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z5179,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2024 u104 104),(R (R Z6574 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7470 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z249,Z3831,Z249,Z249⟩,⟨(R Z1259 u26 26),(R (R (R Z5396 u22 22) u86 86) u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2241,(R (R (R Z6786 u40 40) u68 68) u104 104),Z2241,Z2241⟩,⟨Z3080,(R (R Z7712 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨Z466,(R (R Z4793 u22 22) u86 86),Z466,Z466⟩,⟨Z1493,Z5598,Z1493,Z1493⟩,⟨(R u102 Z2376 102),(R (R Z6994 u40 40) u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3253 127),(R (R Z7828 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z679,(R Z5010 u76 76),Z679,Z679⟩,⟨Z1798,(R Z5871 u126 126),Z1798,Z1798⟩,⟨(R u113 Z2632 113),Z7165,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5329 u22 22) u26 26) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2122,(R (R Z6636 u40 40) u104 104),Z2122,Z2122⟩,⟨(R u113 Z2940 113),(R Z7630 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨Z1321,(R (R (R Z5414 u22 22) u86 86) u126 126),Z1321,Z1321⟩,⟨Z2257,(R Z6839 u68 68),Z2257,Z2257⟩,⟨(R (R Z3119 u92 92) u116 116),Z7739,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4876 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1532,(R Z5716 u126 126),Z1532,Z1532⟩,⟨(R Z2476 u40 40),(R Z7043 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3271 63),(R Z7849 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z707,(R Z5047 u76 76),Z707,Z707⟩,⟨Z1832,(R (R Z6075 u40 40) u104 104),Z1832,Z1832⟩,⟨(R u49 Z2706 49),(R (R Z7236 u82 82) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,(R (R Z5349 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2146,Z6656,Z2146,Z2146⟩,⟨(R Z2989 u26 26),(R Z7650 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4107 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1366 u19 19),(R (R Z5514 u26 26) u106 106),(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6858 u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3182,Z7762,Z3182,Z3182⟩⟩,⟨⟨Z573,(R (R (R Z4939 u22 22) u76 76) u86 86),Z573,Z573⟩,⟨Z1606,Z5777,Z1606,Z1606⟩,⟨(R u49 Z2515 49),(R Z7112 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3323⟩,⟨⟨Z723,(R (R Z5084 u22 22) u86 86),Z723,Z723⟩,⟨(R Z1894 u38 38),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2755,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2755,Z2755⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3774,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u83 Z1167 83),(R (R Z5369 u22 22) u86 86),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨Z2203,(R (R (R Z6741 u40 40) u68 68) u104 104),Z2203,Z2203⟩,⟨(R u63 Z3030 63),(R Z7680 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1455,(R Z5560 u26 26),Z1455,Z1455⟩,⟨Z2347,(R Z6884 u82 82),Z2347,Z2347⟩,⟨Z3202,(R (R Z7797 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4968 u26 26) u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5841 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z7135,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3392⟩,⟨⟨(R u79 Z746 79),Z5116,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1967 102),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2824 63),(R (R Z7290 u82 82) u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R (R Z5315 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,(R Z6590 u116 116),Z2029,Z2029⟩,⟨(R u88 Z2889 88),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3843,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1265,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1265,Z1265⟩,⟨Z2245,(R (R Z6819 u68 68) u92 92),Z2245,Z2245⟩,⟨Z3086,(R (R Z7716 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4797 u22 22) u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1497,(R Z5632 u106 106),Z1497,Z1497⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z7016 u40 40) u104 104),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3258 127),(R (R Z7832 u40 40) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z688,(R Z5019 u76 76),Z688,Z688⟩,⟨Z1812,(R Z5954 u68 68),Z1812,Z1812⟩,⟨(R u113 (R u83 Z2636 83) 113),(R Z7171 u116 116),(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R u83 Z949 83) 84),(R (R (R Z5334 u22 22) u26 26) u86 86),(R u84 (R u83 Z949 83) 84),(R u84 (R u83 Z949 83) 84)⟩,⟨(R Z2133 u106 106),(R (R Z6640 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),(R Z7637 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3877,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5420 u26 26),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2261,(R (R Z6845 u68 68) u116 116),Z2261,Z2261⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7750 u40 40) u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4887 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5736 u106 106),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2492,(R Z7049 u82 82),Z2492,Z2492⟩,(R u127 Z3295 127)⟩,⟨⟨Z711,(R (R Z5055 u76 76) u126 126),Z711,Z711⟩,⟨(R Z1839 u40 40),Z6093,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2719 49),(R Z7244 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3536⟩⟩,⟨⟨⟨Z146,Z3747,Z146,Z146⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5353 u22 22) u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2150,Z6688,Z2150,Z2150⟩,⟨Z3006,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3006,Z3006⟩⟩,⟨⟨Z354,(R (R Z4271 u22 22) u86 86),Z354,Z354⟩,⟨(R u83 Z1387 83),(R (R Z5531 u26 26) u126 126),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨Z2304,(R (R (R Z6865 u40 40) u68 68) u104 104),Z2304,Z2304⟩,⟨Z3188,(R (R Z7769 u40 40) u104 104),Z3188,Z3188⟩⟩,⟨⟨Z580,(R (R (R Z4944 u22 22) u76 76) u86 86),Z580,Z580⟩,⟨(R Z1630 u24 24),Z5784,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2524 49),(R Z7116 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩,⟨⟨(R u15 Z731 15),(R Z5088 u26 26),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1900 102),Z6315,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3797,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5374 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2214,(R Z6747 u68 68),Z2214,Z2214⟩,⟨(R u127 Z3049 127),(R Z7687 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4750 u76 76) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1466,(R (R Z5568 u26 26) u106 106),Z1466,Z1466⟩,⟨Z2352,(R Z6907 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3234 63),(R (R Z7801 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4973 u26 26) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1736,(R Z5845 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2548 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3397⟩,⟨⟨(R u79 Z750 79),(R Z5141 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6506 u40 40) u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2840 127),(R Z7424 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32219 ok32219)
