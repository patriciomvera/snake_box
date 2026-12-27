import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26056 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326251) (lf 155653) (lf 155653)) (node (lf 121508719730829) (lf 131951059927056) (lf 121508719730829) (lf 121508719730829)) (node (lf 58829979623499) (lf 1044909887320358920) (lf 58829979623499) (lf 58829979623499)) (lf 13429734148749317144652)) (node (node (lf 79790579942186610048679940) (lf 3195245) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981061849222) (lf 14227767336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131955422773392) (lf 91269397528596) (lf 131955422773392) (lf 131955422773392)) (lf 16443662547)) (node (node (lf 82209907429028706310520840) (lf 107212584878104) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12416606357) (lf 136353669906516) (lf 12416606357) (lf 12416606357)) (node (lf 138003542139083) (lf 828753594659766310) (lf 138003542139083) (lf 138003542139083)) (lf 17249018041)) (node (node (lf 12282159239) (lf 878301994572759086) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 122610311200816) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 129754318340146) (lf 7852630117) (lf 7852630117)) (lf 8658067577))) (node (node (node (lf 1335435) (lf 3178813) (lf 1335435) (lf 1335435)) (node (lf 1319063) (lf 95667712540696) (lf 1319063) (lf 1319063)) (node (lf 51132458688525) (lf 127552476479496) (lf 51132458688525) (lf 51132458688525)) (lf 7584210991)) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999397) (lf 1116994970222805032) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929206034056095482002) (lf 108861583835156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905641320661)) (node (node (lf 1204243) (lf 981891931620196380) (lf 1204243) (lf 1204243)) (node (lf 846777896962130068) (lf 9298122885732774887482) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 6241820701) (lf 134151559610406) (lf 6241820701) (lf 6241820701)) (lf 16846119099)) (node (node (lf 10268893321) (lf 927848738104918074) (lf 10268893321) (lf 10268893321)) (node (lf 173731159187484) (lf 15570108479) (lf 173731159187484) (lf 173731159187484)) (node (lf 6912794663) (lf 115461338054716) (lf 6912794663) (lf 6912794663)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 3408207) (lf 11074117765) (lf 11074117765)) (node (lf 270353) (lf 981870486713860124) (lf 270353) (lf 270353)) (node (lf 12322920481182758518798) (lf 6789140486433576091660) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 62129856913457)) (node (node (lf 9887797112474035109892) (lf 1597475) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8633913991695749628042) (lf 100067235512366) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206549) (lf 7674593222366639472676) (lf 134705007206549) (lf 134705007206549)) (lf 7986896951)) (node (node (lf 1220629) (lf 119859854393384) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 9298276037806919712880) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 134151828045866) (lf 1827031) (lf 1827031)) (lf 141304224719085)) (node (node (lf 6107144219) (lf 1080977171206242382) (lf 6107144219) (lf 6107144219)) (node (lf 17181409464) (lf 6936606350433440595976) (lf 17181409464) (lf 17181409464)) (node (lf 7047258153) (lf 127556905664586) (lf 7047258153) (lf 7047258153)) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 1315106069458231330) (lf 819740899189112860) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 5436465169) (lf 7674674273965792755724) (lf 5436465169) (lf 5436465169)) (lf 141303419314385)) (node (node (lf 11745239183) (lf 981891930814890000) (lf 11745239183) (lf 11745239183)) (node (lf 26941189333009) (lf 138550679928886) (lf 26941189333009) (lf 26941189333009)) (node (lf 16711868569) (lf 7674674287159932289060) (lf 16711868569) (lf 16711868569)) (lf 13872528070710259515448)) (node (node (lf 14295474325) (lf 1597516) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 1004423673115541524) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 16375513136) (lf 1876131) (lf 1876131)) (lf 1007735)) (node (node (lf 33537051025429) (lf 9297843639466133225488) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393151111) (lf 8560027915313891016712) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 134155988795496) (lf 7315742763) (lf 7315742763)) (lf 3227941)))) (node (node (node (node (lf 548875) (lf 3162419) (lf 548875) (lf 548875)) (node (lf 8117414157133615939724) (lf 954842291477512208) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291233317385788735498) (lf 7674674271766769500168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 139104396091627)) (node (node (lf 684626317392527492) (lf 3342701) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 22542605918217) (lf 16643981352) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 9932505108) (lf 1728595) (lf 1728595)) (lf 16846315731)) (node (node (lf 79724190736521) (lf 981891931351760920) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443220147) (lf 138552827412566) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956933029675210) (lf 990883183661023270) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8389615723)) (node (node (lf 1253401) (lf 963877534318641198) (lf 1253401) (lf 1253401)) (node (lf 138001394393259) (lf 14966784056) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443580645) (lf 115461069619256) (lf 16443580645) (lf 16443580645)) (lf 1056889))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269903) (lf 113259898847256) (lf 1269903) (lf 1269903)) (node (lf 59928820162573) (lf 8117504215927661133832) (lf 59928820162573) (lf 59928820162573)) (lf 16175194347)) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 57727649128457) (lf 138546787221544) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135158293) (lf 120956211920916) (lf 64327135158293) (lf 64327135158293)) (lf 16443662549)) (node (node (lf 5570207763) (lf 327715) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675118133396) (lf 9298276008120105762874) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 68725718556749) (lf 8707908129171172032550) (lf 68725718556749) (lf 68725718556749)) (lf 68727329366077)) (node (node (lf 101715094446217) (lf 1135014320964337722) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685107357) (lf 1099000917913403462) (lf 12685107357) (lf 12685107357)) (node (lf 15638257831) (lf 134153036005436) (lf 15638257831) (lf 15638257831)) (lf 3482023))) (node (node (node (lf 1006706695) (lf 3277139) (lf 1006706695) (lf 1006706695)) (node (lf 10805780625) (lf 95667980976156) (lf 10805780625) (lf 10805780625)) (node (lf 131405666967751) (lf 8560036924712169029644) (lf 131405666967751) (lf 131405666967751)) (lf 62129722499121)) (node (node (lf 702640716170477700) (lf 878287698908119056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61026049810447) (lf 116559910174766) (lf 61026049810447) (lf 61026049810447)) (node (lf 47834326425623) (lf 9002758795676143108132) (lf 47834326425623) (lf 47834326425623)) (lf 16712130791)) (node (node (lf 10182728842672787832836) (lf 138551552344104) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 828762948696850582) (lf 9395757068) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 193522637176864) (lf 936849882931986480) (lf 193522637176864) (lf 193522637176864)) (lf 139104664527069)) (node (node (lf 85232590957988797898440714) (lf 981901280086278228) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1597507) (lf 8559919828922833928200) (lf 1597507) (lf 1597507)) (node (lf 8121032745) (lf 120960238452816) (lf 8121032745) (lf 8121032745)) (lf 3424537))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (node (lf 15369281669) (lf 981870486714155036) (lf 15369281669) (lf 15369281669)) (node (lf 663629) (lf 108861046964236) (lf 663629) (lf 663629)) (lf 1153054011731837136)) (node (node (lf 11745222791) (lf 1135014318145765392) (lf 11745222791) (lf 11745222791)) (node (lf 11216124826914795094032) (lf 136351925076026) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136353804877976) (lf 103365099356196) (lf 136353804877976) (lf 136353804877976)) (lf 136905775554793)) (node (node (lf 1677910035) (lf 14362632278) (lf 1677910035) (lf 1677910035)) (node (lf 1515673) (lf 14966620196) (lf 1515673) (lf 1515673)) (node (lf 1892515) (lf 1062970465587003440) (lf 1892515) (lf 1892515)) (lf 2105595)) (node (node (lf 51131384569869) (lf 927820693310341136) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575395639430) (lf 6789149491433807593480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 9002947967751213940810) (lf 15906726091) (lf 15906726091)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 1204357) (lf 1204357)) (node (lf 270359) (lf 85772107743256) (lf 270359) (lf 270359)) (node (lf 981897982089117834) (lf 103363220307976) (lf 981897982089117834) (lf 981897982089117834)) (lf 131957302051044)) (node (node (lf 83572548509828) (lf 3482023) (lf 83572548509828) (lf 83572548509828)) (node (lf 57727649128487) (lf 1116988373152940072) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438020455122562727954) (lf 101165002326036) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2007157)) (node (node (lf 114908697043081) (lf 107212853018652) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685090981) (lf 136355548954736) (lf 12685090981) (lf 12685090981)) (node (lf 1810525) (lf 8560118003799113007142) (lf 1810525) (lf 1810525)) (lf 16980599027)) (node (node (lf 31337759285257) (lf 1135014320159031342) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126003273486450858) (lf 1004423675799896124) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16443547813) (lf 8560226100085774745656) (lf 16443547813) (lf 16443547813)) (lf 2105597))) (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 1826959) (lf 136349643374616) (lf 1826959) (lf 1826959)) (node (lf 100344827939109294114947084) (lf 8707854069482969071624) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943823)) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 1400875) (lf 981901273039798312) (lf 1400875) (lf 1400875)) (node (lf 14832804051) (lf 8560226080294565445652) (lf 14832804051) (lf 14832804051)) (lf 16712114389)) (node (node (lf 10403094675) (lf 107214061027368) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258007) (lf 1080983764853276748) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733455517) (lf 103365502009386) (lf 121510733455517) (lf 121510733455517)) (lf 114852675792889672658288700)) (node (node (lf 10805780617) (lf 119859854393420) (lf 10805780617) (lf 10805780617)) (node (lf 16980091037) (lf 1062972122370768988) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 115462009143366) (lf 16577781927) (lf 16577781927)) (lf 3244301))) (node (node (node (lf 4764852231) (lf 3424597) (lf 4764852231) (lf 4764852231)) (node (lf 319523) (lf 113260167282716) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 828739301008605196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 111225898279995991998988336)) (node (node (lf 85771370446980) (lf 9664225296) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403384971431) (lf 138550143057966) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650899) (lf 11006246948) (lf 16577650899) (lf 16577650899)) (lf 16577880247)) (node (node (lf 10182981046451145187332) (lf 12214255651) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1107986125593821334) (lf 122605479002132) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942181) (lf 990895278289027120) (lf 942181) (lf 942181)) (lf 9445872513900345131228)) (node (node (lf 14698127515) (lf 1117010368419266646) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 8117233999950018412552) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 120960372670546) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490077))) (node (node (node (lf 13745036271621) (lf 3162467) (lf 13745036271621) (lf 13745036271621)) (node (lf 88859811084653856798556166) (lf 9298140883638609985564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436448785) (lf 120955675049996) (lf 5436448785) (lf 5436448785)) (lf 7852679251)) (node (node (lf 26939175854093) (lf 10200834072) (lf 26939175854093) (lf 26939175854093)) (node (lf 12550856883) (lf 14630469708) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278219) (lf 114360215797796) (lf 51133398278219) (lf 51133398278219)) (lf 16712130745)) (node (node (lf 3691175955) (lf 16107462768) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 14966636582) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 8117396152626348228658) (lf 1990851) (lf 1990851)) (lf 2056439)) (node (node (lf 85837127663781805736280076) (lf 95667175669776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047012361) (lf 8560036922513145774088) (lf 7047012361) (lf 7047012361)) (node (lf 16846250155) (lf 8707908152260916215888) (lf 16846250155) (lf 16846250155)) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 188431) (lf 10200875032) (lf 188431) (lf 188431)) (node (lf 51132727140427) (lf 111059801817096) (lf 51132727140427) (lf 51132727140427)) (lf 1957999)) (node (node (lf 2885804043) (lf 3228021) (lf 2885804043) (lf 2885804043)) (node (lf 31339370061861) (lf 981884780365135912) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206034056162730178) (lf 7453331363877431509012) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 13724936103172250681444)) (node (node (lf 936828446616682632) (lf 878301993364799516) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443187365) (lf 9298239972726016966702) (lf 16443187365) (lf 16443187365)) (node (lf 6241869853) (lf 114360350015526) (lf 6241869853) (lf 6241869853)) (lf 16846315739)) (node (node (lf 10330428900450345582600) (lf 981891933365026870) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548349) (lf 14966931530) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 9003056044246666379320) (lf 7986815079) (lf 7986815079)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 2214830097) (lf 9298239960631389061144) (lf 2214830097) (lf 2214830097)) (node (lf 61028331806791) (lf 666609713886167052) (lf 61028331806791) (lf 61028331806791)) (lf 16040714415)) (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (node (lf 129205167055019) (lf 1080983764853276712) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510330785941) (lf 8707908119275567382548) (lf 121510330785941) (lf 121510330785941)) (lf 2023543)) (node (node (lf 12013756563) (lf 13086851112) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 1135043453861691468) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944732) (lf 115460130095146) (lf 138553297944732) (lf 138553297944732)) (lf 139105067245789)) (node (node (lf 1269787) (lf 138551552344140) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 6051162634893771505672) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 134153707094086) (lf 66528037642343) (lf 66528037642343)) (lf 3457297))) (node (node (node (lf 11208302727) (lf 3473751) (lf 11208302727) (lf 11208302727)) (node (lf 1368227) (lf 131951865233436) (lf 1368227) (lf 1368227)) (node (lf 5436465229) (lf 1044912086343614476) (lf 5436465229) (lf 5436465229)) (lf 132507192074449)) (node (node (lf 5301739535) (lf 107212048007184) (lf 5301739535) (lf 5301739535)) (node (lf 130853629149350) (lf 116560447045686) (lf 130853629149350) (lf 130853629149350)) (node (lf 135804116164807) (lf 1062939679261065252) (lf 135804116164807) (lf 135804116164807)) (lf 9150697582724241866934)) (node (node (lf 86321931657349) (lf 12483584058) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279136281) (lf 1004411578487455764) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 14093533232) (lf 1892581) (lf 1892581)) (lf 9335178535360133824700)) (node (node (lf 14698111115) (lf 1135026965952036954) (lf 14698111115) (lf 14698111115)) (node (lf 5839118407) (lf 6789140484234552836104) (lf 5839118407) (lf 5839118407)) (node (lf 136355549880550) (lf 127558113624156) (lf 136355549880550) (lf 136355549880550)) (lf 3490079))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875298439) (lf 12214255656) (lf 127005875298439) (lf 127005875298439)) (node (lf 7583965201) (lf 8117504218126684389388) (lf 7583965201) (lf 7583965201)) (lf 8255332403)) (node (node (lf 44533509398541) (lf 878297595049787416) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308986035) (lf 131955220676686) (lf 16308986035) (lf 16308986035)) (node (lf 12765696388745191309338) (lf 8560226089090658467876) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 136905641238713)) (node (node (lf 12282175639) (lf 16644595832) (lf 12282175639) (lf 12282175639)) (node (lf 67624059232299) (lf 122608163455024) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876069) (lf 114361155321906) (lf 1876069) (lf 1876069)) (lf 2023647)) (node (node (lf 88521223348365) (lf 113259361976336) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 846751500763267080) (lf 1663051) (lf 1663051)) (lf 68727060930637) (lf 3195179))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 90119) (lf 90119)) (node (lf 6936696433977169445004) (lf 136349106503696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 50032947060747) (lf 1098953083654111240) (lf 50032947060747) (lf 50032947060747)) (lf 13429788193594314408012)) (node (node (lf 84122371432583) (lf 3244397) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 14362001448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131955422773392) (lf 93468420816916) (lf 131955422773392) (lf 131955422773392)) (lf 16443662515)) (node (node (lf 82209907429036952849072140) (lf 927848735823216664) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443187379) (lf 138552693194836) (lf 16443187379) (lf 16443187379)) (node (lf 121510733373595) (lf 846767993437683750) (lf 121510733373595) (lf 121510733373595)) (lf 16712016057)) (node (node (lf 14429642887) (lf 878304193596047406) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 129757338239024) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693605) (lf 134152364916786) (lf 7315693605) (lf 7315693605)) (lf 8658067569))) (node (node (node (lf 1597579) (lf 3244349) (lf 1597579) (lf 1597579)) (node (lf 1319055) (lf 100065759117336) (lf 1319055) (lf 1319055)) (node (lf 59928551710733) (lf 129751499767816) (lf 59928551710733) (lf 59928551710733)) (lf 7449960495)) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 57727112224777) (lf 1135009369000722472) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 111060607123476) (lf 1744981) (lf 1744981)) (lf 16712114419)) (node (node (lf 1543675923) (lf 1080971123422527516) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675520901284) (lf 8855419042361449857082) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8389369933) (lf 8560199068592405823526) (lf 8389369933) (lf 8389369933)) (lf 9298289549712696230074)) (node (node (lf 12416393367) (lf 963877535123947578) (lf 12416393367) (lf 12416393367)) (node (lf 1548475) (lf 15571083368) (lf 1548475) (lf 1548475)) (node (lf 16040927463) (lf 120958896275516) (lf 16040927463) (lf 16040927463)) (lf 3293443))) (node (node (node (lf 11074183301) (lf 3440975) (lf 11074183301) (lf 11074183301)) (node (lf 10805813401) (lf 1080949679992406044) (lf 10805813401) (lf 10805813401)) (node (lf 114912858300615) (lf 9002749775282748817420) (lf 114912858300615) (lf 114912858300615)) (lf 70926084186217)) (node (node (lf 9887797112474236461060) (lf 107214597963811) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1433647) (lf 102266258800686) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 8117315080136474017828) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7986798647)) (node (node (lf 15944596496403) (lf 131952334995496) (lf 15944596496403) (lf 15944596496403)) (node (lf 100617327796375) (lf 14966390792) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827023) (lf 8560226092389193351210) (lf 1827023) (lf 1827023)) (lf 141304224719069)) (node (node (lf 3959644171) (lf 1080977173353726030) (lf 3959644171) (lf 3959644171)) (node (lf 140750106329248) (lf 76974940848136) (lf 140750106329248) (lf 140750106329248)) (node (lf 8121098345) (lf 129755928952906) (lf 8121098345) (lf 8121098345)) (lf 3293461))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 10773348921001831055364) (lf 8855256896282189807644) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7583965263) (lf 8117396131735627300876) (lf 7583965263) (lf 7583965263)) (lf 9445818464107210014928)) (node (node (lf 13892722831) (lf 1080953530431176720) (lf 13892722831) (lf 13892722831)) (node (lf 62125695688745) (lf 12482871354) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711852185) (lf 8117396144929766834212) (lf 16711852185) (lf 16711852185)) (lf 13872496543863466164280)) (node (node (lf 14295408773) (lf 13825761358) (lf 14295408773) (lf 14295408773)) (node (lf 12416639129) (lf 1062972117538930708) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 990906273405468720) (lf 1925351) (lf 1925351)) (lf 1007727)) (node (node (lf 33537050976269) (lf 85771570872336) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575865442498) (lf 8707601867903835865096) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 134156257230956) (lf 7181262891) (lf 7181262891)) (lf 3260709)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 1080943082922934288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129207314800843) (lf 8117396129536604045320) (lf 129207314800843) (lf 129207314800843)) (lf 139104396091621)) (node (node (lf 79174032212100) (lf 3285391) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727112241189) (lf 16912449576) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618231379) (lf 990873288056373268) (lf 50033618231379) (lf 50033618231379)) (lf 16846315699)) (node (node (lf 114908697059469) (lf 1080971123154092056) (lf 114908697059469) (lf 114908697059469)) (node (lf 12013838485) (lf 131956025983066) (lf 12013838485) (lf 12013838485)) (node (lf 8191345281055680184474) (lf 1044926379994775590) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8389615707)) (node (node (lf 13745439023113) (lf 981891932828155950) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260109995) (lf 1004423675531460664) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241445) (lf 127555697705016) (lf 15638241445) (lf 15638241445)) (lf 1056881))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 1826971) (lf 116558433779736) (lf 1826971) (lf 1826971)) (node (lf 59929625468941) (lf 8560226073697495678984) (lf 59929625468941) (lf 59929625468941)) (lf 16175194343)) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999369) (lf 954876376337989672) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672045589) (lf 127553281785876) (lf 64327672045589) (lf 64327672045589)) (lf 139104933028069)) (node (node (lf 5570256915) (lf 1335336) (lf 5570256915) (lf 5570256915)) (node (lf 1098981675520786580) (lf 1080977167783411788) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 51132995575837) (lf 9003056034351061729318) (lf 51132995575837) (lf 51132995575837)) (lf 68727329235005)) (node (node (lf 10268876937) (lf 113262784528460) (lf 10268876937) (lf 10268876937)) (node (lf 16980091067) (lf 1099000918181838922) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 8560280145480326545468) (lf 16040911047) (lf 16040911047)) (lf 3383707))) (node (node (node (lf 2617319431) (lf 3293523) (lf 2617319431) (lf 2617319431)) (node (lf 1319065) (lf 100066027552796) (lf 1319065) (lf 1319065)) (node (lf 113813078204559) (lf 765688905688498188) (lf 113813078204559) (lf 113813078204559)) (lf 70926084153393)) (node (node (lf 702640716170477700) (lf 89619861667856) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61026049777679) (lf 117659421818926) (lf 61026049777679) (lf 61026049777679)) (node (lf 1540295949585891350) (lf 8707628904894762926116) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16712130775)) (node (node (lf 10182981046451145187346) (lf 11678277678) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1107986675685277862) (lf 14966423564) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1585337443753263136) (lf 990893079265738800) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 139104664527037)) (node (node (lf 10537361555) (lf 1080980471888609364) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 9002641686692668473352) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 127557308317776) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490073))) (node (node (node (lf 13745036271623) (lf 3490145) (lf 13745036271623) (lf 13745036271623)) (node (lf 125355399856260) (lf 1134992876326453276) (lf 125355399856260) (lf 125355399856260)) (node (lf 7583965261) (lf 111060070252556) (lf 7583965261) (lf 7583965261)) (lf 1153054011731804368)) (node (node (lf 13892706439) (lf 878287699444989976) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (node (lf 16644751512) (lf 8560136017098110894116) (lf 16644751512) (lf 16644751512)) (lf 16712130805)) (node (node (lf 1677910023) (lf 14362894422) (lf 1677910023) (lf 1677910023)) (node (lf 2039993) (lf 1004413778584485924) (lf 2039993) (lf 2039993)) (node (lf 1990891) (lf 1062977062656868400) (lf 1990891) (lf 1990891)) (lf 2105591)) (node (node (lf 85835946946058649289785356) (lf 1080943082922639376) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466157489704943750) (lf 91268592222216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 8707854105766852788298) (lf 15906726059) (lf 15906726059)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 270351) (lf 6862891440528599253016) (lf 270351) (lf 270351)) (node (lf 1053955576127045770) (lf 8117414143935113560072) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 138554573168874)) (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 31338833174537) (lf 837769590141796392) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953392339) (lf 8117396136133673811988) (lf 120410953392339) (lf 120410953392339)) (lf 68727597867123)) (node (node (lf 114909770817677) (lf 10940022812) (lf 114909770817677) (lf 114909770817677)) (node (lf 12685090965) (lf 138554572243056) (lf 12685090965) (lf 12685090965)) (node (lf 6241869909) (lf 103365233573926) (lf 6241869909) (lf 6241869909)) (lf 16980599019)) (node (node (lf 10330320810210796666888) (lf 107214598144054) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126003273486450842) (lf 1062972120223285308) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1099008067021611172) (lf 8560280143281303289912) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 17249018097))) (node (node (node (lf 1409392645) (lf 3424585) (lf 1409392645) (lf 1409392645)) (node (lf 999887088542466190) (lf 138548666662936) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12249124504285802504204) (lf 8707908112678497615880) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 16040943791)) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 10994736874783047434250) (lf 1080980466318344232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443416787) (lf 8707800032884510294036) (lf 16443416787) (lf 16443416787)) (lf 16980549861)) (node (node (lf 14161191059) (lf 100066497314856) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 1117012562409111628) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138553297944788) (lf 7453331375972059414570) (lf 138553297944788) (lf 138553297944788)) (lf 114852675792889672121417788)) (node (node (lf 12416458905) (lf 131954482479180) (lf 12416458905) (lf 12416458905)) (node (lf 16980091037) (lf 1099000919389798492) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 120959567364166) (lf 15503777959) (lf 15503777959)) (lf 3293453))) (node (node (node (lf 4765048839) (lf 3359063) (lf 4765048839) (lf 4765048839)) (node (lf 352291) (lf 116558702215196) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 846753699786522636) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 111225898279995991730552880)) (node (node (lf 85771571798148) (lf 13087408144) (lf 85771571798148) (lf 85771571798148)) (node (lf 131403384971407) (lf 102266795671606) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134423) (lf 936838887815643172) (lf 14430134423) (lf 14430134423)) (lf 16577781975)) (node (node (lf 86321931657363) (lf 12215148598) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 1004400583371014164) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 13288128560) (lf 942183) (lf 942183)) (lf 9445872513900345131196)) (node (node (lf 12550627475) (lf 1135024766928781398) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 8559955857719852957704) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 127557442535506) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522845))) (node (node (node (lf 1140924421) (lf 3195235) (lf 1140924421) (lf 1140924421)) (node (lf 88859811120682653817520134) (lf 9150666010240467468316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 925777) (lf 127552744914956) (lf 925777) (lf 925777)) (lf 7852679219)) (node (node (lf 26939175854089) (lf 10939990040) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282388627) (lf 16107044940) (lf 12282388627) (lf 12282388627)) (node (lf 67626072694859) (lf 127554355527716) (lf 67626072694859) (lf 67626072694859)) (lf 141303956283625)) (node (node (lf 5838921751) (lf 16107044931) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 1099000915765919782) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990819) (lf 103366038880306) (lf 1990819) (lf 1990819)) (lf 2056431)) (node (node (lf 86322065875085) (lf 100065222246416) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047094281) (lf 9002758780282980319240) (lf 7047094281) (lf 7047094281)) (node (lf 15772246187) (lf 8707908158857985982556) (lf 15772246187) (lf 15772246187)) (lf 3326247)))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 516119) (lf 927825091356852248) (lf 516119) (lf 516119)) (node (lf 59928820162635) (lf 114358336749576) (lf 59928820162635) (lf 59928820162635)) (lf 7584211051)) (node (node (lf 5033287691) (lf 3277173) (lf 5033287691) (lf 5033287691)) (node (lf 26940786647049) (lf 1080963973643681832) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 7748479269057321205780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13724918087124272316500)) (node (node (lf 936836693155233932) (lf 878304192388087836) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12684927125) (lf 837769591349788726) (lf 12684927125) (lf 12684927125)) (node (lf 51133398294605) (lf 115459861659686) (lf 51133398294605) (lf 51133398294605)) (lf 16846315707)) (node (node (lf 84122774184073) (lf 1080971125167358006) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860061) (lf 14966980688) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 108864268189756) (lf 7047274567) (lf 7047274567)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 3391821) (lf 10000343173) (lf 10000343173)) (node (lf 270365) (lf 10469310492) (lf 270365) (lf 270365)) (node (lf 61028197556295) (lf 81373255860236) (lf 61028197556295) (lf 61028197556295)) (lf 8855513644349823500462)) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1053944579064422562) (lf 1117024657037197352) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443482325) (lf 747687701318516772) (lf 16443482325) (lf 16443482325)) (lf 8121147495)) (node (node (lf 14161240211) (lf 113262784528424) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 9150566961834990714964) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135028616763703452) (lf 120957688315946) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139105067180253)) (node (node (lf 1946378259) (lf 954876383787122766) (lf 1946378259) (lf 1946378259)) (node (lf 12685090977) (lf 6124949611188743929864) (lf 12685090977) (lf 12685090977)) (node (lf 62129454243881) (lf 114362765934666) (lf 62129454243881) (lf 62129454243881)) (lf 3522833))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (node (lf 1400995) (lf 136349911810076) (lf 1400995) (lf 1400995)) (node (lf 62127843434573) (lf 1062926485121531916) (lf 62127843434573) (lf 62127843434573)) (lf 141303419347177)) (node (node (lf 5301985295) (lf 927831143100301328) (lf 5301985295) (lf 5301985295)) (node (lf 130853629149326) (lf 117659958689846) (lf 130853629149326) (lf 130853629149326)) (node (lf 9076798001593970114710) (lf 1098968476816900132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929)) (node (node (lf 10537345173) (lf 13087752250) (lf 10537345173) (lf 10537345173)) (node (lf 66524279021593) (lf 1004413777510744084) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 14764703792) (lf 1925349) (lf 1925349)) (lf 9445872510601273245884)) (node (node (lf 14698373275) (lf 1117024662070427760) (lf 14698373275) (lf 14698373275)) (node (lf 6912860231) (lf 90169080578056) (lf 6912860231) (lf 6912860231)) (node (lf 136355549880548) (lf 129757136912476) (lf 136355549880548) (lf 136355549880548)) (lf 3522847))) (node (node (node (lf 1677860873) (lf 3342691) (lf 1677860873) (lf 1677860873)) (node (lf 819750800901554310) (lf 12482723880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 132505178595473) (lf 8707800028486463782924) (lf 132505178595473) (lf 132505178595473)) (lf 7718199347)) (node (node (lf 26940249612297) (lf 878301993096364056) (lf 26940249612297) (lf 26940249612297)) (node (lf 8929061901273685835922) (lf 136353267253326) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 8560280132286187012132) (lf 121510733439179) (lf 121510733439179)) (lf 16712114361)) (node (node (lf 14429659287) (lf 16912769148) (lf 14429659287) (lf 14429659287)) (node (lf 67623924949019) (lf 1826864) (lf 67623924949019) (lf 67623924949019)) (node (lf 7315726437) (lf 115460666966066) (lf 7315726437) (lf 7315726437)) (lf 1958111)) (node (node (lf 121506840682637) (lf 116557896908816) (lf 121506840682637) (lf 121506840682637)) (node (lf 50033081294923) (lf 9127198728) (lf 50033081294923) (lf 50033081294923)) (lf 68726792429645) (lf 3244331))))) (node (node (node (node (node (lf 155655) (lf 3211569) (lf 155655) (lf 155655)) (node (lf 8117288054694580748428) (lf 138548129792016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979607051) (lf 97865662087176) (lf 58829979607051) (lf 58829979607051)) (lf 13429788191944845590604)) (node (node (lf 84122371432581) (lf 3260781) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786663461) (lf 14630469672) (lf 26940786663461) (lf 26940786663461)) (node (lf 131955422773392) (lf 828743699055116308) (lf 131955422773392) (lf 131955422773392)) (lf 16577880275)) (node (node (lf 82209907429036952849072136) (lf 963859940656201752) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685041829) (lf 131955757547606) (lf 12685041829) (lf 12685041829)) (node (lf 138003407855819) (lf 11140464678) (lf 138003407855819) (lf 138003407855819)) (lf 9445854497302812360888)) (node (node (lf 14429905047) (lf 107214061273134) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 134155384815664) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564517) (lf 108863999754296) (lf 7852564517) (lf 7852564517)) (lf 1056893))) (node (node (node (lf 1335443) (lf 3277117) (lf 1335443) (lf 1335443)) (node (lf 1826977) (lf 102264782405656) (lf 1826977) (lf 1826977)) (node (lf 59929625501773) (lf 134149546344456) (lf 59929625501773) (lf 59929625501773)) (lf 7449927727)) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 31339370061833) (lf 113254932774952) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327672045651) (lf 114359142055956) (lf 64327672045651) (lf 64327672045651)) (lf 139104664576213)) (node (node (lf 1812111379) (lf 1116999920441557020) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675520901268) (lf 9150666026733141884986) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6241755165) (lf 8560226090190170095654) (lf 6241755165) (lf 6241755165)) (lf 2072701)) (node (node (lf 88520954912905) (lf 981891933633462330) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685107357) (lf 15839518828) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 127555966140476) (lf 16577798375) (lf 16577798375)) (lf 3326211))) (node (node (node (lf 738671712145571973) (lf 3457359) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10805813393) (lf 1116978477548240924) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967755) (lf 91268860657676) (lf 131405666967755) (lf 131405666967755)) (lf 62129722695761)) (node (node (lf 86321394720907) (lf 734170311808974864) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189349415) (lf 11677564974) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 8560036937906308562980) (lf 1761367) (lf 1761367)) (lf 7986667575)) (node (node (lf 15944596496389) (lf 131954482479144) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968418983) (lf 1004418174752014344) (lf 135801968418983) (lf 135801968418983)) (node (lf 193522637176912) (lf 11945787440) (lf 193522637176912) (lf 193522637176912)) (lf 141304224653533)) (node (node (lf 6107127819) (lf 1117005970372755534) (lf 6107127819) (lf 6107127819)) (node (lf 17181409440) (lf 7674476113383164837896) (lf 17181409440) (lf 17181409440)) (node (lf 66528037642281) (lf 134153975529546) (lf 66528037642281) (lf 66528037642281)) (lf 3326229))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 10773348921001831055364) (lf 9297996768450533867548) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436465169) (lf 103363488743436) (lf 5436465169) (lf 5436465169)) (lf 1153054011731837160)) (node (node (lf 11745222795) (lf 1080971122617221136) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688721) (lf 113262180548666) (lf 62125695688721) (lf 62125695688721)) (node (lf 16644751572) (lf 8560118002699601379364) (lf 16644751572) (lf 16644751572)) (lf 13872528070710259417144)) (node (node (lf 7822122132367603810436) (lf 13826023502) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622839) (lf 1099000914557960212) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 1062963868517138480) (lf 1990887) (lf 1990887)) (lf 974959)) (node (node (lf 51129237020685) (lf 9664004112) (lf 51129237020685) (lf 51129237020685)) (node (lf 963883583311200390) (lf 9002749773083725561864) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040960235) (lf 8117504252211544850506) (lf 16040960235) (lf 16040960235)) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 1106053) (lf 1106053)) (node (lf 8117414157133615890572) (lf 1116971880478769168) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120410416439435) (lf 8560117987306438590472) (lf 120410416439435) (lf 120410416439435)) (lf 1135039063399416036)) (node (node (lf 83572078723204) (lf 3441009) (lf 83572078723204) (lf 83572078723204)) (node (lf 31339370061863) (lf 954858784151683112) (lf 31339370061863) (lf 31339370061863)) (node (lf 63227757764691) (lf 97866467393556) (lf 63227757764691) (lf 63227757764691)) (lf 16309182643)) (node (node (lf 114908697059465) (lf 1116999920173121560) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443138213) (lf 136354072559706) (lf 16443138213) (lf 16443138213)) (node (lf 9224371956933029609626) (lf 97867675353126) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8389615675)) (node (node (lf 31337759301653) (lf 1080971124630487086) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001260044443) (lf 1062972119954849848) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443613413) (lf 129754720993336) (lf 16443613413) (lf 16443613413)) (lf 17249050873))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 1237135) (lf 117657945423896) (lf 1237135) (lf 1237135)) (node (lf 12249124504285802504266) (lf 8707800026287440527368) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16175194319)) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 89464347826474012186542088) (lf 1080977167783411752) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1531287651155091538) (lf 129752305074196) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980582645)) (node (node (lf 5570453523) (lf 548904) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 1135020364117164108) (lf 1499191) (lf 1499191)) (node (lf 68725718491165) (lf 11408900138) (lf 68725718491165) (lf 68725718491165)) (lf 68726792364093)) (node (node (lf 12416393365) (lf 116561319460940) (lf 12416393365) (lf 12416393365)) (node (lf 1548445) (lf 1004418179583852624) (lf 1548445) (lf 1548445)) (node (lf 16040911015) (lf 111063962566726) (lf 16040911015) (lf 16040911015)) (lf 3293449))) (node (node (node (lf 4764803079) (lf 3342675) (lf 4764803079) (lf 4764803079)) (node (lf 1319057) (lf 102265050841116) (lf 1319057) (lf 1319057)) (node (lf 8781650092566125297862) (lf 93467883945996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129454063665)) (node (node (lf 79174300680324) (lf 107212047712272) (lf 79174300680324) (lf 79174300680324)) (node (lf 91277957943850287122169870) (lf 131953073193006) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1540295949585793046) (lf 828752495148138532) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 16712130743)) (node (node (lf 10182981044251920580612) (lf 11677491246) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107986675685277846) (lf 1004393986301149204) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 193522637078560) (lf 1044936275599491120) (lf 193522637078560) (lf 193522637078560)) (lf 139104664395965)) (node (node (lf 10537361547) (lf 981902379597906006) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 6936642379230459625480) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 129756331606096) (lf 136905372803303) (lf 136905372803303)) (lf 3277083))) (node (node (node (lf 1140924423) (lf 3514795) (lf 1140924423) (lf 1140924423)) (node (lf 1368103) (lf 8043735265026314502172) (lf 1368103) (lf 1368103)) (node (lf 5436448785) (lf 114358605185036) (lf 5436448785) (lf 5436448785)) (lf 1153054011597586640)) (node (node (lf 13892968591) (lf 89620398538776) (lf 13892968591) (lf 13892968591)) (node (lf 11289920813158002606098) (lf 13825065036) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16644735128) (lf 8707709969688055742500) (lf 16644735128) (lf 16644735128)) (lf 16712130793)) (node (node (lf 3691192343) (lf 14631329882) (lf 3691192343) (lf 3691192343)) (node (lf 16711622809) (lf 1004418176631062564) (lf 16711622809) (lf 16711622809)) (node (lf 1925315) (lf 1099005860212703280) (lf 1925315) (lf 1925315)) (lf 2105583)) (node (node (lf 85837127537679366701088780) (lf 1116971880478474256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7047094343) (lf 7674593206973476683784) (lf 7047094343) (lf 7047094343)) (node (lf 16040943819) (lf 9003056054142271029322) (lf 16040943819) (lf 16040943819)) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 221207) (lf 702645109854011416) (lf 221207) (lf 221207)) (node (lf 1053962173196812426) (lf 8560136001704948105224) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 138554371817700)) (node (node (lf 2885787659) (lf 3539313) (lf 2885787659) (lf 2885787659)) (node (lf 57728185999399) (lf 100060658843688) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605092925651) (lf 103364025614356) (lf 133605092925651) (lf 133605092925651)) (lf 68727597867109)) (node (node (lf 114909770817673) (lf 13087506460) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443220153) (lf 138555109113976) (lf 16443220153) (lf 16443220153)) (node (lf 6241869901) (lf 7305757421183091310630) (lf 6241869901) (lf 6241869901)) (lf 16980599003)) (node (node (lf 10330428900450345598996) (lf 927848737836482614) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126003273486385306) (lf 1099000917242314812) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1892455) (lf 8707854095871248138296) (lf 1892455) (lf 1892455)) (lf 2105593))) (node (node (node (lf 2483134469) (lf 3457353) (lf 2483134469) (lf 2483134469)) (node (lf 1318945) (lf 9297942723055982067736) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 9003056017858387312648) (lf 1695823) (lf 1695823)) (lf 16040911055)) (node (node (lf 15944059559947) (lf 3383707) (lf 15944059559947) (lf 15944059559947)) (node (lf 10994736881380117200906) (lf 1117009263874179112) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14295916693) (lf 8117513229723985657876) (lf 14295916693) (lf 14295916693)) (lf 16980549845)) (node (node (lf 12013723795) (lf 107214597963816) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1135026961187029068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510666338460) (lf 108863060230186) (lf 121510666338460) (lf 121510666338460)) (lf 114852675792886373586534460)) (node (node (lf 12416393353) (lf 136352529055820) (lf 12416393353) (lf 12416393353)) (node (lf 516155) (lf 1099008066416705644) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 127556637229126) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326221))) (node (node (node (lf 9597689991) (lf 3408215) (lf 9597689991) (lf 9597689991)) (node (lf 417827) (lf 117658213859356) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 9395634188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192107241)) (node (node (lf 1171471) (lf 878297594512916496) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 12214435894) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650887) (lf 990882084149395492) (lf 16577650887) (lf 16577650887)) (lf 16577781943)) (node (node (lf 10268876947) (lf 12214362166) (lf 10268876947) (lf 10268876947)) (node (lf 31339772715033) (lf 846758098034458644) (lf 31339772715033) (lf 31339772715033)) (node (lf 876611) (lf 13556596784) (lf 876611) (lf 876611)) (lf 9445872513900345000124)) (node (node (lf 14698111123) (lf 1080983770423492698) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 6125057697579801018376) (lf 1728707) (lf 1728707)) (node (lf 131957033582820) (lf 129756465823826) (lf 131957033582820) (lf 131957033582820)) (lf 3359007))) (node (node (node (lf 1677795333) (lf 3228003) (lf 1677795333) (lf 1677795333)) (node (lf 100617059360903) (lf 9298275991627431346204) (lf 100617059360903) (lf 100617059360903)) (node (lf 663569) (lf 129751768203276) (lf 663569) (lf 663569)) (lf 7986896979)) (node (node (lf 26939175837705) (lf 10201096216) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308953267) (lf 16643981388) (lf 16308953267) (lf 16308953267)) (node (lf 50033349713947) (lf 129753378816036) (lf 50033349713947) (lf 50033349713947)) (lf 17249018101)) (node (node (lf 10268893331) (lf 16107724912) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487963) (lf 14966669354) (lf 33539064487963) (lf 33539064487963)) (node (lf 1597603) (lf 108863597101106) (lf 1597603) (lf 1597603)) (lf 2056415)) (node (node (lf 103914386186381) (lf 102264245534736) (lf 103914386186381) (lf 103914386186381)) (node (lf 1477237857751449608) (lf 93467615510536) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1941613) (lf 9003074078436385194076) (lf 1941613) (lf 1941613)) (lf 3424553)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 10551816850932691550222) (lf 963853888912687128) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 44535388921869) (lf 115457848393736) (lf 44535388921869) (lf 44535388921869)) (lf 7584211047)) (node (node (lf 5033385995) (lf 3309941) (lf 5033385995) (lf 5033385995)) (node (lf 57727649128485) (lf 102259682132008) (lf 57727649128485) (lf 57727649128485)) (node (lf 8929188018558074372242) (lf 8117414150532183326740) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13724936101522781798484)) (node (node (lf 936836693155233928) (lf 927848736091652124) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16443220133) (lf 8855274924974350483510) (lf 16443220133) (lf 16443220133)) (node (lf 6241820749) (lf 127554489745446) (lf 6241820749) (lf 6241820749)) (lf 16846250203)) (node (node (lf 10268893333) (lf 1116999922186387510) (lf 10268893333) (lf 10268893333)) (node (lf 173731159187514) (lf 14966997074) (lf 173731159187514) (lf 173731159187514)) (node (lf 7047274535) (lf 111063291478076) (lf 7047274535) (lf 7047274535)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 2214797329) (lf 819740897712603164) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 8559955859918876213260) (lf 43435743043599) (lf 43435743043599)) (lf 1974385)) (node (node (lf 81000833945388945089052676) (lf 107212852977692) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053937981793255562) (lf 1135039055815114792) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832803989) (lf 6789149506826970382372) (lf 14832803989) (lf 14832803989)) (lf 8121147479)) (node (node (lf 14161436819) (lf 116561319460904) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 9298239996915272777818) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553297895580) (lf 127554758180906) (lf 138553297895580) (lf 138553297895580)) (lf 139105067180221)) (node (node (lf 1946378251) (lf 963883583041880142) (lf 1946378251) (lf 1946378251)) (node (lf 17248526521) (lf 630578717843881992) (lf 17248526521) (lf 17248526521)) (node (lf 66528037642341) (lf 115462277578826) (lf 66528037642341) (lf 66528037642341)) (lf 3178773))) (node (node (node (lf 11208351879) (lf 3391835) (lf 11208351879) (lf 11208351879)) (node (lf 1466531) (lf 138548935098396) (lf 1466531) (lf 1466531)) (node (lf 663631) (lf 1098955282677366796) (lf 663631) (lf 663631)) (lf 132507057856721)) (node (node (lf 9731956875) (lf 927848735286345744) (lf 9731956875) (lf 9731956875)) (node (lf 130853629116558) (lf 131953610063926) (lf 130853629116558) (lf 130853629116558)) (node (lf 16711868629) (lf 97867541135396) (lf 16711868629) (lf 16711868629)) (lf 66528306077753)) (node (node (lf 117108525703317) (lf 622627) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515703) (lf 1004417076045676564) (lf 1515703) (lf 1515703)) (node (lf 1990885) (lf 15570108464) (lf 1990885) (lf 1990885)) (lf 1056887)) (node (node (lf 8043618171440365453450) (lf 1135043458626453624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 7674584199774221926408) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 134155183489116) (lf 1925227) (lf 1925227)) (lf 3178789))) (node (node (node (lf 2751602697) (lf 3211625) (lf 2751602697) (lf 2751602697)) (node (lf 1035927981531652258) (lf 622632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16107839694) (lf 8560280119092047478796) (lf 16107839694) (lf 16107839694)) (lf 16577896691)) (node (node (lf 44533509398537) (lf 878304192119652376) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685090995) (lf 138552290541646) (lf 12685090995) (lf 12685090995)) (node (lf 138003542139091) (lf 8707908128071660404772) (lf 138003542139091) (lf 138003542139091)) (lf 17249018089)) (node (node (lf 12282159251) (lf 16912449603) (lf 12282159251) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 122609103093808) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852597349) (lf 120958225186866) (lf 7852597349) (lf 7852597349)) (lf 1153058960071049438)) (node (node (lf 121506572181645) (lf 117657408552976) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829174317131) (lf 936823494652854280) (lf 58829174317131) (lf 58829174317131)) (lf 110016824881924623630630988) (lf 3260715))))) (node (node (node (node (node (lf 155659) (lf 3244337) (lf 155659) (lf 155659)) (node (lf 8117414157133615939732) (lf 927820693310636048) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291179273090748661770) (lf 101164197019656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13429788193594314358860)) (node (node (lf 684626317392527492) (lf 3309933) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31338833174565) (lf 16107044904) (lf 31338833174565) (lf 31338833174565)) (node (lf 16107839632) (lf 846758097833033748) (lf 16107839632) (lf 16107839632)) (lf 16577880243)) (node (node (lf 82209907429036952849055752) (lf 963877532842246168) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685041813) (lf 136353804124246) (lf 12685041813) (lf 12685041813)) (node (lf 120410684874907) (lf 936839987327270950) (lf 120410684874907) (lf 120410684874907)) (lf 2056315)) (node (node (lf 7896026202252887867526) (lf 927848737299611694) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399583387) (lf 14966734898) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906709733) (lf 114361557975096) (lf 15906709733) (lf 15906709733)) (lf 8658034801))) (node (node (node (lf 1597587) (lf 3309885) (lf 1597587) (lf 1597587)) (node (lf 1269911) (lf 10201169944) (lf 1269911) (lf 1269911)) (node (lf 51132727140365) (lf 9002920909869565952008) (lf 51132727140365) (lf 51132727140365)) (lf 7449731119)) (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 57728186064937) (lf 119852807847976) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132995624981) (lf 115458653700116) (lf 51132995624981) (lf 51132995624981)) (lf 16980549875)) (node (node (lf 3422724115) (lf 1135014318951071772) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476094877844) (lf 9298239979323086733370) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8389369885) (lf 8560280133385698639910) (lf 8389369885) (lf 8389369885)) (lf 68727329366109)) (node (node (lf 10805780629) (lf 1116999922454822970) (lf 10805780629) (lf 10805780629)) (node (lf 16980091067) (lf 16376389748) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 129754989428796) (lf 15638257863) (lf 15638257863)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3162451) (lf 1105927) (lf 1105927)) (node (lf 1319069) (lf 1134992876326158364) (lf 1319069) (lf 1319069)) (node (lf 114912858300559) (lf 7674593209172499939340) (lf 114912858300559) (lf 114912858300559)) (lf 62129722695729)) (node (node (lf 86321394720901) (lf 878285499884830736) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189349391) (lf 113261375242286) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426781003847) (lf 8707610890496253411364) (lf 65426781003847) (lf 65426781003847)) (lf 16712130803)) (node (node (lf 46731190542357) (lf 136352529055784) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 1004384090159480844) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520221159456) (lf 12348489776) (lf 193520221159456) (lf 193520221159456)) (lf 141304224653501)) (node (node (lf 6107389979) (lf 1135020368882270286) (lf 6107389979) (lf 6107389979)) (node (lf 17181376672) (lf 8117197971152999383048) (lf 17181376672) (lf 17181376672)) (node (lf 7584161833) (lf 115462680232016) (lf 7584161833) (lf 7584161833)) (lf 3375385))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1315106069256880132) (lf 954848888547278876) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62127843434513) (lf 8560136003903971360780) (lf 62127843434513) (lf 62127843434513)) (lf 1085498367919587536)) (node (node (lf 13892706443) (lf 1116999919636250640) (lf 13892706443) (lf 13892706443)) (node (lf 62125695639569) (lf 131953878499386) (lf 62125695639569) (lf 62125695639569)) (node (lf 14363033752) (lf 8707691955289546227748) (lf 14363033752) (lf 14363033752)) (lf 13872528070710125199416)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 122606552743972) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892547) (lf 1044956066809086000) (lf 1892547) (lf 1892547)) (lf 14093889000144529899582)) (node (node (lf 51131384569877) (lf 79169937801232) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035941177349128326) (lf 747672308155727880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846266603) (lf 8560226109981379395658) (lf 16846266603) (lf 16846266603)) (lf 3326245)))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 1138821) (lf 1138821)) (node (lf 270363) (lf 1134986279256686608) (lf 270363) (lf 270363)) (node (lf 1053962173398212802) (lf 8707691939896383438856) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1135039063399416036)) (node (node (lf 83572548509830) (lf 3457393) (lf 83572548509830) (lf 83572548509830)) (node (lf 26940786663433) (lf 1080959575597105192) (lf 26940786663433) (lf 26940786663433)) (node (lf 102158438002440724053245970) (lf 8117369114535909539860) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 9224480056519836713138)) (node (node (lf 88520417976457) (lf 1135014318682636312) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443138197) (lf 138553095848026) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956382669815962) (lf 101166210285606) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8255135803)) (node (node (lf 18143619751945) (lf 1116999921649516590) (lf 18143619751945) (lf 18143619751945)) (node (lf 846779546229620890) (lf 14966816828) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15906676901) (lf 134152767569976) (lf 15906676901) (lf 15906676901)) (lf 17249050865))) (node (node (node (lf 1409359877) (lf 3293511) (lf 1409359877) (lf 1409359877)) (node (lf 1826967) (lf 131951596797976) (lf 1826967) (lf 1826967)) (node (lf 12249052440094493458444) (lf 8560280116893024223240) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16175194287)) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 89464347826477860678582280) (lf 1117005965339246632) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1531287651155091476) (lf 134150351650836) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 16712114405)) (node (node (lf 10134659219) (lf 1597480) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 981901273039798348) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766869) (lf 97867943788586) (lf 139103053766869) (lf 139103053766869)) (lf 114852675792889672658419804)) (node (node (lf 101715631349897) (lf 117660831105100) (lf 101715631349897) (lf 101715631349897)) (node (lf 2072765) (lf 1062972121565462608) (lf 2072765) (lf 2072765)) (node (lf 16577781959) (lf 114362497499206) (lf 16577781959) (lf 16577781959)) (lf 3178765))) (node (node (node (lf 2617368583) (lf 3375445) (lf 2617368583) (lf 2617368583)) (node (lf 303139) (lf 10469605404) (lf 303139) (lf 303139)) (node (lf 8191291231262545068174) (lf 7674611223571009454092) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 111225898279995991999184976)) (node (node (lf 85771571798154) (lf 10939924496) (lf 85771571798154) (lf 85771571798154)) (node (lf 91277957943850287122137102) (lf 136351119769646) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134471) (lf 846766893926055972) (lf 14430134471) (lf 14430134471)) (lf 16577880279)) (node (node (lf 10182981046450943836164) (lf 13087653934) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107986675685179542) (lf 1004396185324437524) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 876645) (lf 12616958000) (lf 876645) (lf 876645)) (lf 139104127525053)) (node (node (lf 12550643867) (lf 1080981571400237142) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 81372987424776) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 134154378182736) (lf 136905372803301) (lf 136905372803301)) (lf 3391773))) (node (node (node (lf 1677795335) (lf 3539297) (lf 1677795335) (lf 1677795335)) (node (lf 30239724216359) (lf 9298122869240100470812) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965261) (lf 115458116829196) (lf 7583965261) (lf 7583965261)) (lf 1990771)) (node (node (lf 1187857) (lf 107212584583192) (lf 1187857) (lf 1187857)) (node (lf 11289920815357025861650) (lf 14227767372) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 108862657576996) (lf 1794139) (lf 1794139)) (lf 136905775456441)) (node (node (lf 5838675991) (lf 16107044899) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 1062972118612672548) (lf 16711622809) (lf 16711622809)) (node (lf 1925283) (lf 101167015591986) (lf 1925283) (lf 1925283)) (lf 2105567)) (node (node (lf 85837127663781805736280084) (lf 1134986279256391696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5436399625) (lf 8117315064743311228936) (lf 5436399625) (lf 5436399625)) (node (lf 16846250187) (lf 8560235120479169036368) (lf 16846250187) (lf 16846250187)) (lf 3260711)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 221199) (lf 9297861658262689251352) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 108860778528776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 138554573168868)) (node (node (lf 5033271307) (lf 3178869) (lf 5033271307) (lf 5033271307)) (node (lf 57727112241161) (lf 927841584031383592) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410819158163) (lf 7305757411287486660628) (lf 120410819158163) (lf 120410819158163)) (lf 68727597867093)) (node (node (lf 720655664502898824) (lf 878297595318222876) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416491669) (lf 8855392014166615818286) (lf 12416491669) (lf 12416491669)) (node (lf 8389369947) (lf 108862791794726) (lf 8389369947) (lf 8389369947)) (lf 16980598971)) (node (node (lf 10330428900450345598984) (lf 963877534855512118) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126002723126591642) (lf 14966898758) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7449944167) (lf 8707908139066776682552) (lf 7449944167) (lf 7449944167)) (lf 2105585))) (node (node (node (lf 2483200005) (lf 3162443) (lf 2483200005) (lf 2483200005)) (node (lf 2214830105) (lf 1134990677303197720) (lf 2214830105) (lf 2214830105)) (node (lf 44535523139655) (lf 9003074032256896827400) (lf 44535523139655) (lf 44535523139655)) (lf 16040911023)) (node (node (lf 42333143932939) (lf 3441023) (lf 42333143932939) (lf 42333143932939)) (node (lf 102816082649227) (lf 1135023662652096552) (lf 102816082649227) (lf 102816082649227)) (node (lf 134705007206611) (lf 8560280123490093989908) (lf 134705007206611) (lf 134705007206611)) (lf 9298276040563618513108)) (node (node (lf 14161207443) (lf 107214866432040) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1135039055815114828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135028616763703452) (lf 111062083518506) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139105067245805)) (node (node (lf 6789122479188201341064) (lf 138546787221539) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516151) (lf 5460866824533992112136) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 129755660517446) (lf 1908841) (lf 1908841)) (lf 3375377))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (node (lf 1351843) (lf 119857237147676) (lf 1351843) (lf 1351843)) (node (lf 1712209) (lf 990868890009862156) (lf 1712209) (lf 1712209)) (lf 132507192107217)) (node (node (lf 3154255887) (lf 878301992559493136) (lf 3154255887) (lf 3154255887)) (node (lf 96218677297294) (lf 113261912113206) (lf 96218677297294) (lf 96218677297294)) (node (lf 14430036119) (lf 1044925280483147812) (lf 14430036119) (lf 14430036119)) (lf 16577650871)) (node (node (lf 14295408787) (lf 13087719478) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136297) (lf 14966489108) (lf 66524279136297) (lf 66524279136297)) (node (lf 106994141370981130044981282) (lf 13959299120) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445872513899808129212)) (node (node (lf 12550627467) (lf 1117012567442522202) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 738665108900970504) (lf 1630279) (lf 1630279)) (node (lf 136355080093924) (lf 134154512400466) (lf 136355080093924) (lf 136355080093924)) (lf 3440927))) (node (node (node (lf 2751537157) (lf 3260771) (lf 2751537157) (lf 2751537157)) (node (lf 127005875364007) (lf 11677319208) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965201) (lf 134149814779916) (lf 7583965201) (lf 7583965201)) (lf 8255332435)) (node (node (lf 44531361882121) (lf 13087473688) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550824083) (lf 16912449612) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191374874) (lf 134151425392676) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 16712114409)) (node (node (lf 10268893319) (lf 16644333688) (lf 10268893319) (lf 10268893319)) (node (lf 67624059232307) (lf 122607894986800) (lf 67624059232307) (lf 67624059232307)) (node (lf 8929278100447367282850) (lf 111062620389426) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2023663)) (node (node (lf 121506572230797) (lf 9664299024) (lf 121506572230797) (lf 121506572230797)) (node (lf 180326886932488) (lf 828737101985349640) (lf 180326886932488) (lf 180326886932488)) (node (lf 62129722712141) (lf 9003074085033454960744) (lf 62129722712141) (lf 62129722712141)) (lf 3162411)))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 1319067) (lf 1080947480969150488) (lf 1319067) (lf 1319067)) (node (lf 59929625469003) (lf 120955406614536) (lf 59929625469003) (lf 59929625469003)) (lf 7584211023)) (node (node (lf 5033517067) (lf 3252619) (lf 5033517067) (lf 5033517067)) (node (lf 31338833158153) (lf 1080966172666970152) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929206032956583854226) (lf 8560136008302017871892) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139104933028083)) (node (node (lf 936836693155217544) (lf 963877533110681628) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16443023509) (lf 1135009369000869946) (lf 16443023509) (lf 16443023509)) (node (lf 8389369941) (lf 129753513033766) (lf 8389369941) (lf 8389369941)) (lf 16846250171)) (node (node (lf 101715094462601) (lf 1135014320695902262) (lf 101715094462601) (lf 101715094462601)) (node (lf 1423205656064114716) (lf 14967079004) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7986798663) (lf 114361826410556) (lf 7986798663) (lf 7986798663)) (lf 3260675))) (node (node (node (lf 10000375941) (lf 3359055) (lf 10000375941) (lf 10000375941)) (node (lf 270361) (lf 85767007567900) (lf 270361) (lf 270361)) (node (lf 12322920481182758551566) (lf 6125057699778824273932) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 62129856946225)) (node (node (lf 9887797105876965343236) (lf 13086556195) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1053944578863022218) (lf 1135043453861691432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443416725) (lf 91270471270436) (lf 16443416725) (lf 16443416725)) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 117660831105064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 9298276025712291807322) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827035) (lf 129753781469226) (lf 1827035) (lf 1827035)) (lf 139105067049149)) (node (node (lf 3959660571) (lf 981897981551394894) (lf 3959660571) (lf 3959660571)) (node (lf 12617973920) (lf 6789032397843495747592) (lf 12617973920) (lf 12617973920)) (node (lf 8121032805) (lf 120959835799626) (lf 8121032805) (lf 8121032805)) (lf 3227925))) (node (node (node (lf 13355835527) (lf 3473755) (lf 13355835527) (lf 13355835527)) (node (lf 1351717) (lf 6863008536317934354460) (lf 1351717) (lf 1351717)) (node (lf 7583965263) (lf 97865930522636) (lf 7583965263) (lf 7583965263)) (lf 141303419347153)) (node (node (lf 9731956871) (lf 963877532305375248) (lf 9731956871) (lf 9731956871)) (node (lf 1071952929991475342) (lf 136351656640566) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150809) (lf 8707664933691781955620) (lf 14430150809) (lf 14430150809)) (lf 13872528070710259515496)) (node (node (lf 14295441557) (lf 1335372) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 1004418175557320724) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 15838576688) (lf 1876163) (lf 1876163)) (lf 1056879)) (node (node (lf 1286173) (lf 83572547584016) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 8117306057544056471560) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 129757942218856) (lf 7315742795) (lf 7315742795)) (lf 3195173))) (node (node (node (lf 2751668233) (lf 3178861) (lf 2751668233) (lf 2751668233)) (node (lf 1035923583015338118) (lf 13825065000) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027440272) (lf 9003056020057410568204) (lf 14027440272) (lf 14027440272)) (lf 16846332147)) (node (node (lf 82209907356971112272592904) (lf 89620398833688) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416606373) (lf 131955623329876) (lf 12416606373) (lf 12416606373)) (node (lf 121510733439131) (lf 9003056033251550101540) (lf 121510733439131) (lf 121510733439131)) (lf 141303956185273)) (node (node (lf 14429642899) (lf 16913031292) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 122609640030256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258149) (lf 127555295051826) (lf 7047258149) (lf 7047258149)) (lf 2105473)) (node (node (lf 121508719730837) (lf 119856431841296) (lf 121508719730837) (lf 121508719730837)) (node (lf 43435877294091) (lf 990866690986606600) (lf 43435877294091) (lf 43435877294091)) (lf 13429788193594314408036) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p26056 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97417d42c184b60b021f3c3d107cd0f8e1e883e287cb0f441f2441387a6104a20ac3d30829127e1ea849e8a1f14fc287450b8a7e142a286c53f0a19381e1e98e0687d70f441f54f1786ce3bda76dc58f1d053b1e1ea8ec69d63096c75845758aea3b6a74ec2471d39180e12c86029e2b049c1768e8f029d3c4e08e805d04fd1f3e2a48865115e1f3c1da81bf1c6a07c406a80b3022d3c460ca8f0f90ce1f2645287c89e1b09ec14085ad05b53c2e118877c8feb22943fa4815914a2052784c62f0cc93c1e12583c49e0b1f0c44e4f038b6216a43824f018c12182c2bb42d58efa0b5411943eb80ca16cc1f54eff81d203940144efd8a4208ec3bf8df9037207b473d8bd09df700542af80d29df3159c00e827e9def1b3477ac1790699322e6458d5103c6315a779c0e11c513bc612b85a91d1200341404eef837e07ba6e8c4a91ba13bb62548dd29dcf076406e823290ab1e24773848b10b6217445a88af10c621542a4821109953bae2c385d69dd31e242908bd1047621bc0f787d390561f4a773c1c70e1e122c27b4ee5849206da771c71707213b862a084e49dbf16a42eb4edd8c5618a42bb4c1582f20d2236fc7890a921b7c5e9c867114722944514bd1847614842a44bc1982a2f240f18bd2976f2f045e881e703d22eda5e8cbd103c62f1a5e6c5a90ba52f065e68bc103ca304a76dc567003a0a0276cc21f044e06da76bc03d00b2021a76ac5e1012a155c159887b100320a44004ed3844a08bc0db4ed18266127a767c015003a021a766cec51d913b2e2a084e89d9301641404ec78a7e150424c4ec58b6216b43be42ed84aa0bb2761c243036d3b0638b83929d7f1e441e1449d87aa12723d6c8610f593af601d81ab01193aee1e885a707cd3ae612c85a904f93ade12583af07850b3e06b82ce9d6b1c5c1ca4eb3839e0822758c5f301620afa757c247077d3ab616c8eab8c6e18cc2bb4ea984a6025415a4ea798e231d420f8c6a9d4b109c20e8dbe966f2cdc5fb80f718a12cde07c80fd177d2cc65988517166d3a8e3c187309d4310846ed4e0b84a6027c15a48499c6205323e1c8610f8509962c2824f1092211c44588a90fc6225c132835b0d351f1641487c49007158c2b287228ff7156c2ae87228f7316cc70542cd8b0e16a4389417188f209043c586210772035c1b8886310d222d444887d5100622cc3dc888f059a0b3c08181050ca2194c158859d0096025401685e10af60ad43ff87fb10c2227c3d188750fda002c2ab827302e21b0410e876703721c1c1ca42cd8c420ee417280d705993a7e070811a9d3b0ec474dc79107893a663c584790a953a5e12683c49d2b16040188e429d27160439486049d23160c2f08253012a099c15987f70fb93a3e08f87bc9d1b1c4c3c6877c99ef1bbc37f877c9013027c159411f9152202208cc11f0446046267accf50b0a160c6f14cf599ea160467b4e8b827a128219bc3b7066d3a262c580d29d0f0cec7054e858b163a0e02080d29d03029c2084e7f916a200a73ec54b03da39ee4328e79915e1f3a389c7130e2215da73bca4f0a322bc2683c24d01c20472135ccd31a0e0a245fe40d384ae09aa067c0cf001e034a13fc25904fd39d605384129c1709647054e738f2a0d941e34e719b9a39a46dd4e6f8bde104c20780210e3215da37cc5890df2174a736c217020539ae0e084f89cd3108c6364e678c420b8c32944518a8603b42284e65814e1052731c78d0efa1c442f785769cc337342158c6c90d721b44354e25807e38940144e5f8e1e071c1bf420d81c2093408b420b8416087c1064e498aae39243024e5d8afe099272dc1d30051396631786689caf0444065453b83be14ea72ac7170ef9394e44187e09ca3214c45a87c69c9f0a741314e4d8abe15641f34e4b8aae392643f88a910e1099e127803504cd391e0ff853a9c8b177c3004e43849e099a720c5e10c01220e44f88829c7f1ca434e4e3d8dae06141a641a58c7a12020cdc1a5033608ca71dc65b0caa1df271cc4a90252053a71bc58504cd38d611d821d0a921f5445a88629c67053c718c7e30f83222c3e04837906e22a43d746f38dd21bcc3be4e2f82de1af40cb86e51c5b1f2c43688a69c5718b43344e298c5e0b72713c3b702da1afc19c86e50123204c45a88a0811f0244006808e8cdb1bb437e877c8c0f0f4c71346038b520cfc03082808a9f181c2a786028ccf199c3b6866c9c4f17cc05884129c4b04c4097823288a318e42284e238c720b723adc5430c7211523acc7590ed21d6a710c17906be06da3f9c54308a11e9e3d387f2905f2184417482d915220da3cdc79b105920f6448883c8fef22a43fb4e1f82f608ca43ec5e10bbe34da3d0c7a110911e763ce887c901b1e844064e1d906e22a443f47eb91561faa70dc58b0b1e377a70cc7870dc11fa645487e89c2f202c70ac89f0ff5384e434861791221ee20bfc17f030600a2309c6170ab6184a708c18102fa00a2707c17702ea00a2706c6690b0e19aa705c065050138261d287ab848e0f123d4c62108de1e2c06b82410a96218c43487ab0f52216c3dc888f09f2040c21186509b2f19343248d969c0f07340e884149c0b1dbc3b683d107a61152701c3d31b3a108c6d34e01844608a41044263849e098a6ffc7691bfb073c1c94dfb88e611a423a8a0a9bf31dbc02e80610465) (q (ReplayFast.packedGroup 6 0xb5c3b68637078e3ff61ae8ec89fe71e5c7d483a3057e158c2ad85eb1fe53fee1d78e9a9ff30d7445a8ff7801a005c0684ff586d206da7f9c5d71e113fc60e782329fdf073c1ca4fed8ed21c6c38f8e0d0aed3e8603d8fa09fd718e407684529f9305cc7e44e4f814a1f462f582bc8bb71f440f8452d8a5a17e43c1823b08de3e0c7278f4c8bb317642ac85da9fd3036411c84651f06040e70981029fcf03a413a82dc9fcb09047b0cf6102093f3631c8fcc890303b42404fe38be20afa6b2c4871ac93f8611d846f1f053f7e3e588169fbb17e4458417d82fa0d227edc43f1fb321144344fd78a3e08fc3984fd585ce2a22398c5491e3a1cc27e9c8190ecd3d363c28f4c9fa30f541e9850a9f9f124c0c34fcd81da0b727e5c1cf040d3f2636283369f8f11447588f269f873f0c0cb4f6f9ede210a7e2c1d504651f463e8881c916306fc38688b103e13f0e3e487cc9c9f21a43b18e4e9f83012c2ce8ecc9f7f01e478d4fbd876a206c3d2837f02ce0bac1a64fbb84521432438c79d10e13c9e0768f269f731e8c3ff4fb79e3a15227dac2290239066611d814703322f427d9c13500513ec62ad82bc90bb21744324faf8c5a3de27d6c85310c615327d5c58b0bad3ea63cb8e969f4f05ac0b482ed101a1e7a7d1c1bf1f453e960e581cd00513e8e1cd8f7c9f4305b40cb4e9b849a3a6a420c85d10813e7e2e3807d0f753e762a681999e1e06627cdc7b511113e66367877c9f2f0fec7cac627087d3e4e38d83930d0f1a1c3be4f91848e3e3e3cb83c49f1b1db416e4f8b8e3e0e527c4c7990fba390a7c3c83307e93e161cd86249f07149c3c2854a9cff1e4478342cf90d2223c30b88631cfe0b9c06b86211cce0b3c14b810482e30b940b84f818ee60e527bfc1bf1efb1c341c04f7b8bd60aea70fc5411c3d3de63cb866a9eef16dc7844f75906a21a27b9c15902a600a27b8c53109c93dbe42b84cc9e7f01ec082421781aa085c79f4f6d90d615127b5c24100f63da62a68f0f032d3c7e3c58f1f1d313d9e16b82dd0c660afa7b2c1bf03e239e443285469ec701ec0838f619c2615327afc22d036d3d7638783fb09f13d6e06d84409eb31c842874f578a1e1434249853c8d870f6436281730999189638681bf076a149c3c2823b10c6219440d8e7911160e041bf81ef03e21ccc39888bb012a178433981270172180443f87f7023e1f6c15982ed0d86189443a4f55807e032a458c7330fa622c27a9c70f07013d460bc834e9e9f016413f4f4d9e3e152a7a5c5a904fd3d260da808e9e8f05bc0cb4f458c3e10fa7a1c5b307d13d0638584f89e7708ec79d4f3f87020ac416d4f3d81c20b6a79dce991e7339ec0f84f3781c23ca279ac5890bad3cce05380d09e6307c473d854a9e5f08640c94f2d834208ca795c86b11253ca631782da9e4f18e416d4f258b523b22791c5a70bad1eee08287bb0ca53c8638584f69e3f1ccc78ec88b10c93c6e70981049e330a5c66b4f0d90021f62773c247078d3b5602a805704653b363d187d68ba7161c2e94ea184960f1a44ac21d10f11eee3dd88949cfb18b42294e6f802e021a734c70b1cd5398e06c81049cc31e1472ec5270a91393e44786509c6f18bc16c4e278702207e40f886e91771cc42c087328f9f08ec3e748b987a6398a45bc2531da91ea628a87a8916b096478648558d7a2152459c2591d9922be11d8e7c915b1e242a448ab86b2389a454ce611b91229629f8ee6913f108c75042cf87720b3a166c259059920262f1880891371e5c3344891806e38da436c24f1cb9218620d8e6890570f4c73748298afe393a15ac25305690ace12982b288130f342044339876e0ce2139c25104e509c61288270880f0f342034335876e0cd2199c3b706650986127826085df0954177448f879e123a1eec3cb07b91f5641587d4903f20ac40f4819905620623ddc82b0f750876436821c8fa321b43e847cb90da1f2a005c82900151f9e41487e68f6b20a43da4811905220423d1c8610f451ece43087b290972184425488f9122223a422c891108920d6448883490a322944284857914a215a419c8a51065222e45788ac90bb22bc42e483b915e20ea43ac8b510e91e9645a87a490b722d442d4853916a214a41fc8b5107d206e45a881a902722d440941c99116072243dc88b1135209644588249047227c4114807913e201a3d8c89f0f61201645588048fb722a43ed479991521e62423c8a9108d1d9e45d876690f322e43b34877916e1d9a43ac8b30ecd155e43b855690e721d42ab487190e6155a3edc8710aad1f6643d85568faf21e42ab421d8fb208723eac7db04391f363eb821c8f4b1f5410e41c98f9a0722005c7a500151e8e3d1800a8f3f1e7c00547998f32002a1bec3b506f90dfe1da837e87030ed41c04491879e1242764c2591d913b461ea8ed09d6f0da475b4e878b663a1a74cc2411d31382e2f18e0a9d3f093474f4e8187a63a02745c68d1d1539961e98e6484cf160c1334e4d80b6393272fc3b51cbd39d61e98e7488ab150c22a42bd84b60af215dc25b0575142629f8508882f0f4c20b441187a61042207c3d3081d113e2a1844e889b150c22644538a86114a24cc3d509310a0612c828084fb096413e428384b20a0a15fc25b057d12861ea84a089370f5424d427b84b209ea1f4c3d107d1136e2a084da85f7) (ReplayFast.packedGroup 6 0xb44158825b1ff61b6c0f98a5f0f960f1c1df876b07320e8c15f85630ab615b42f58e83179a3acc7f382f30072341c22b854d10c62194434881b1116223c51e835b147e2a7c29185f91e9a1cd43b186dd0c9d28f63c2854d10c6206c50b8a3f153e17e46c64a17942e28f4672829b1a9928f615482a31999285e5fb8c0d053a2f623e5c6db14be07cc5238785047e09340708209014a3d4c13682b101660d4c1ae87cb147a0e8c50b4a5f841202947f947cb847e05b454e881710d61f2c2a6819708ae01a46834a3d8f0a297c5498a95147a2a6c291839b1fb9297e52f8a6114ca298c1cd8b1c94cb17145324a6196360e6c5304a658f0a148c23785f90a92219c43488a3111e29943724a5f94de171454b8a6114be148c23785f90e1a3d3254bc7850a4e1524433886310ca228c40d888b0dca3dfc3b08b1b0bf21cca537c78514c62c742938f7f103e152250bc24d078a1dbc3b48f8f01c208240528f5306ba0d4c0f98a470f0a08fc1368ffb14de003401c80410502341c2b185a908ae15344338815153a2b7411f87850a9a21a4447886711461f2453c81890b8a1b9c3728a170eca14f429c864f0ca63f3c394829b19d529be10480a503e6034250bc6e70dca285c532c7650c9d285e39487271b5507ce5238785047e09340708209014a3d4c168826d018e0eb475783c51f1e0d4c1ae87690ede1ee453a8d0708ae15344338863102a228c42d8a9d15ba083c0dc81cb03a2073c0f98eb1057e11542ad856b1d060bec19486910dce171454c8a93152a2a5c28b8f5c841f15d43b787691bf208cc1408a17041d291e12680e1041202947a9826d1ff6299452380c7075a3abc1e2835d06d61da43b78a7514dd2c862a68aa3953a206640c886e94eb15d412d80591d9200a42b181cb057e285c1194a6f9cee341a532c209014a3fec126877f0f161e241e3836b1fe62d02523c23f049a038410480a51ea60b4413682b104b602cc7fd8f391ce60d747f383c7077e1dac3b4876f07320e8c75882bf0ab615b47418e2505e600e4683845714ca0d3471e832702ce089c348854d10ce228c53a8aa3148e1f3c288850d14e1291e5238f6d14dd2a8e5518b211edb0d6c40e4a7594ea2ce459485250f9d29961cc823f05d60d0c11981b90a9a218c432881b1cf20df458f8a650a4a07c2179ce1100520bcc1a64f5385ba1db41e283a31ecd3ce610480a504b603841268f39078a1da43b682dd0aea3d4c683803900b23b240148563057e074c17b83929ea7093479c83c50f2a3fec73bc4571ced3ce610480a501c20e8c7b382bf0ac63ace140800d01a139de58a823f0a9a219c40a8a9d15c13896052825b1c49389e05280d09bd7383c7fa4b278476070428c8b239e72152255ec35904ed2a865128a11146606fc11d8f830e1a389a54ec35902da1afc19c4a1784b60adc7d983928dbf1a5c36f4a15830a136a509c23f032d207635e86e084ef05b4801420f8ac60afa09dcea7113e36fa09bc13b026e08ca104c20d01c240243b682dd00b21e5c3ca87690efe09347ff8e9f1ff62a7410483ad07460ef4758820f08fa11542d984df07d1083e75883990bb2038416e80590562115c8028277142a2c8c288820f1eda2072107c4570bb228540348abd1542083c11d8a131efa285a55ec4570bb22854034823f15412a7e54f8abd1efe290a550c4570a96219c419847d08aa0f5c1f484931c7a143c17581b906fa2c9c5508d4b16492c9e2a5886710662c9c73b8deb147e17141fa4e77953e17241fa4deb8a9621a444785f91e9a1d8c2e1864e964f2a8c5938d4b8b8e0fd2591c50915d7124c2754a158a7228547598aeb14e339dc29185250a2a29c2575c23f0c26152c431881b15d628fc1ad8d951b26352c3238af295d72bac6f58ea695d72c8c5878aeb14ba07047a94b238bf22c8c5738a59037e0e0250ac613142a289c805900f946617e4517500b9ad237cc6ca82a71431401675887b920193ace309900515e9082654e820d01c240243b682dd00b21e5c3b787690efe09347ff80691d3e115c7fd83bf06a60da41ae8ec90ac6082411f90110a96219c3e48fcf201e3acc80a900aa01f14e48074fcf9f9e076c1198167032d3f3e75882bf003e02b44528fcf0a1d403e07082dd1d92158c3dc8059201d404607082dd1d92158c3dc80590a22403e809900e8413038416e8ec90ac640442888209142b405c29185271429405e51b8525142d404e07082b7202e08cc1c9813506020c0c80c8186a023038416e8ec90ac61ee402c826d08ae403c15b9015202e08cc1c981350606061c80881672025404680881412033134c261501783b610548065015839e3aca809c3530a72076c1c982eb0a8a219c40a833314454046046803b1951403e758900d88aa11f2759c161040508261048eb32017073415f4a9d841a40243ca824d01c23ffc54e8eb107460efc1b484ec953b3a7c10680e120121db416e80590f2e1e543b7824d1ffe096c272847d09da05ec22a8e0506d2021411987b91c7a02b41798028947f2aa454e8f7f147d402612680e1041a3ffc1e283c707460da41ae900905ba01647648563057e003c04650059622296c29290051629402607082d11ece401e00780170119401675385f91bd7227c6f550038f123da611f8f6896471c343858b22a00317e457a4fff85b6))) (q (q (ReplayFast.packedGroup 6 0x418a82cc7490a7e130429944c9844a08ac29f853520b2080a263c31b0ead105e29f8543016217cc20b443d8e4a14e221dc4c9098e10f421d8894a0e3228c3724fcf8a823f3a837c5410a7e417a836c54109d505360a68f059e0a1a72835d0670a9541a63c584791d32419e7958652a0cb0b1413850638e9214ca099c5410a7e04ca830c6811d8d04ce099849aa0bf0f54745505d8a7e150c82dc5e9081d416629f874f0a65415e02d83e4a0ab2bdc28b8af0a0a71c840ed83948cf319e438682eea0a3092c1b783c69e8701947a1504f8a3e1a5c4568bd30dc141361d58ec09cab1e3c72a4e8f9d1e0bba825c05304e141262ea85d70c5a33da823c7030bad19de33b867b06fd4116719826690974044425880e9c97392c300504383c638e2820c7150a1140fe2f58614a07b17ac308503b83c638cc72150398bd2104a81bc56304fd40d62f984148c0310a43228600a0670aa466d40c3885203dc06150318c7a121a0d9c097084602fa0d1c1b3034608ca817c53303a214f2816c1d10a1d40ae077847ea0531c9434c46cb89da1b2c27350279fa60ce2436c2a310d940962dc8698a0471c9434e4407812e177c203453b8e4a14ea810c24f109a1f9c4484e3f9c7e078c44e87c31c71407e19d8280a03b1c5c3a947a78f4e1f62203c423080d406e26284e49093212413350198d661d4a80bc6d7142940562ad855908860f9c00b84128aa300dc1b98127056a1ff43fb880d0fba0bbc2a88e428fdb09c417488070fd93b4627d8ed0a0271614339826305da047c3ee5011825a19ec248500b8df613b2804c21d10f1401600382eea00317a430a4fff90f622127fcc2ef10221f627fac11f1041013e1288099009e002a7f9c55b0ad61ada7f3c01f002203326fcc0391bf13f76008801f01953f6e00f80d09f9f1b6c2754f0d8b0e3c3271fc4a90ce238fa7d9c6dd0d353e5600880190119394e72986009eff1a0424e4f7d8f5a06240404f0d8cba17422f1c5e31e1a382a05bc0b70f313db600680d29ea720543e64f398ac6183278ec58d0d6e15ac3064efd9c5a0652759c58d0e921ada754c5630c2939f608884869cef17cc05882c090db00c443647a9838e1c3c3d4421d81b608720d2c0ef034938963d187e49c4316cc03282829bf302246f9c017019537c60ad84ec9bd7110c3034de589f639926c6c05b07d135ae32385fe9ad312ec29e4ceb8d021ada66cc8830bfd30ce23d811c986315ec5e6c6470c012cce04a80c0964b0dcc2f08ea88f631ec43f04aa19542098a58ec037163705347188262961b19ec096848e95431a6c43d87e2953f19cc34d4a9b80b209ea54cc47b1cf92a5e1da870d10e91a2e12d825905b11a1e34586868e671c3439947a985ca1ea254ac5eb0c192a4e06d8f9494eb1e842ab4a738ed61ddc3324a6f8d7a05bc2664859848203647ed854c8ebf036442c8853108a218c220875f1161299612583be8e631e143984a6381ba037c0144a61839a072c52fc085010600a2523c1bf0e1a0dfa51ec51507f611646f248b1848211d42a648af8d8a05cc19c47cf85ba3d9c3b68e0884130e6c57341eb849a038410481eb05b60b5c3b683c5078e0eb47fc45db8a4e1e140b687ce841f149c0f841f382de1af426541eb849a10c40f981eb06d2286412681eb06d210c40f98ffb041e176c4588a328ec70bac34883288bb707ac1b4824d0862297c0f98a2e841f07ac1b4824d086207cc52f8a2f041e077c12680e1041202947a981eb06ba1ee41b4843103e6297c7fd87630c26176c2e28a308ec716a475945db83be02942ed81110ec609a606882691d05176e6f88feb08c628a2107c1eb06ba0da4126843103e6297c0708209014a3d4c7fd85db041e0f141d68a10841f0ef4519824d14221dbc3b480a501c2031c309820f14ea073c15f8a310ab63a0c5e688af145e22c62fc8a26915f1d8c2e28a2e8ec735ac619829b19f9176e0f58369049a10c40f98a1883d7093421881f301c208240528f530562096c0598ffb078e0efc3b5876f07320eb41d182bf0ac615b42ed8d0708ae07ac5508763147637e40dc800d0efe37ac0a0815f1dfa22bc2938ab683d7082412d80a5049a03847a983c70ed60efc1d182bf0ac615b42ed8d0708ae10c452f855b179a3a0c1d683990ede1dfc0f982d1056202cc7fd8a1715421d8c0068fe71bf237ac0dc8141116208ec0f58e7b0a9922c652d835714951f2e14f8cd68667149c19947639c4a388414047359e3a1cd22edc03900b20bcc764443186d61e541e34333873622c20f9ca61147a297c2ed81f3148e1e1411f824d01c208240528f5305a209b40598b1114b6149c3b183a3078a0efc3b4835d0f722b7c0b68af50a4e3f84237886710ca205441d843107f211541998afb05d60fec1c981db16191d8e3e5876294c328f452f81f3148e09340708209014a3d4c7fd80c7075a3abc30983c506ba1da43b7820f14ea073c0fb82bf0ab62f3457a85231ad237cc61882a9151128fe28b8b32947b297c0f98a4720022c423e5cae90736296a2edc1f3148e08fc12680e1041202947a982b101660d4c1e383bf0f2a1e5c1cc83ad07460afc2ad85eb1d062f3454487cb200229cc59285271efe06fc2ed47cb8f960a9c14c8cfc8f9733641508d6a8ec72ba44588a5a83e7291c3c2823f049a038410480a51ea6) (ReplayFast.packedGroup 6 0x4a401b82630fba2d6c5ba8b5f1696423c5cc809f0f32011c0268b43007204445948b1a96bf2cc459d8b4516d215fc5a987d3006e1d9c5ce82630fca1f0c09485411636053c0c481e509ce2d7625d8b9e96b700dc3b38b9d04c61f943e187dd049e105c5cc85df0fb619ec5c380370ece2e74094853f06122e3c0a781df03ce2e7c25d853496a72d5c25f8f2b16812d3e1f68b30968f2aac2318ab2968b2d1c5984b3b96762cfc5a182a916f52cee59d8b68966b16447414b29831202223e9cb311682128c59487d3006e15fc5988541167a2e241508263166a1f7c3ce857f2126150c2e583ed0c7a2dfa59ec5410df606d42744b298fa600dc2518b310a8214fc5b88ba709522e741ea8e8b09363b1c5c381210aca0fc45a18ec9065a2cec80947d38b6e2d3c5948b3d0946150429f8b71173a126c76380190aca1f4a59ec4a3028208bc2a087790a7e2dc45ce83d51d163b1c59e834d0aca3b22594cb4f09462cc48308b6d0b222ca41f88b44969f2cc42548b69174e2d1e59f8b4187e22d0a59fc59116512cf63b785410ef23b4c38284e8966b1b6c2724b318a82150c8084b29807a034a4dbc039014a395a404c45d15591f4e140835f06c213a23d0c54109d61d5e35884e68ea315ac2ae86148e4f094c16288088bfb029415e44f183fa14fc25e853487d70fac26381fd0a7e13c429a453b8462089408e44f1897a0faa263c13316950fae3ba876f0a760fac26383eb0a7613c418f85fd176a2ecc3968b788bfb17f4393872b06362e4a2fecbb10e520c6c5c844f187d614ec3bd876f0cca2e8c3bc853f063e0c5c38285fd09e22e145bb86dd167e145459c44f189e2191c5da8b8d0dba2c52278c5fd0a7e13c459e45fd97622e045d98b8b0c8e1b745a044f18a2a2cc21f5c53b02662e8c3ba876f0a8214fc2a18b4707d62d8c5b0857b0eae2d943a887271d022d6c1e685df083e26dc4dc8b3509e22d7c7458b530ce621cc44185fc8eaf14ec0998b4716c22d8c2a1853f1d022d6c20f87750ede0c743ab90548a7704cc29d8edb168d14ee18f831b0eea1dbc3aa858f0c2a17ac29d476789664182300c12d0cf63fe229dc31b04561dd41ca8ba30ede1de45ba8b9f171e0c7c1858317174e1c143aa8b8717121cac1b986dd165104ce29d905d02662d5a187c4b720c104ce3008b6917462e9429d8133169d06963e9876682670694099830f17390696099857b082e14fc2a18b7521262e7412980950bc212f41e787a11c961ebc43f8b9b1e5614cc29a8b430e4a077c01685ff034a02ea5a7c41716ea094c5d1857b082e41ec5a78b5d173a2e7c1e7842b0f4221fc5b38b7a96bb2e8c2ce859b063e2dca5a7c5e104a615ec5ce9093173e0f3c21587270ce239223f6c2c50fd918063008b7a8f4317843ed830f8cf619c45c3830f174d180629d905d17462e543f088830afe14ec20b877b0ede150c33287a1169e2d8c2f0860108fa2d723d0cba30f422e543f088830afe14fc2a1840f0bba2e945e6842b173d2d9e5d28b750bc22f323d0c77b0ede19945d184bd172a1f8444187e50f6600d42bf853f0a86104429a8533081e024c0ef87250bba02ec07780f9090635ac5d7453b8f422d5c5b38bab16fa2e945d1824f0afe00d45ca853b17312df63d08b5716ce2eac01a8ba30afe093c5be8b8304ce14ee21185df012e04cc29d84c121212eae25e905920e92e5601a882896ff11f45cd4b678f422d5c5b3802d16862dbe25e8f2a96cf1e845ab8b670d2212f483a474f8e9e14e25b5c12d05dd2d9e3d08b5716ce2dbc5b54b7986362e525b7d059174d2dae5b7831f17692d9e5ab87a117461dec3b785f50cca2de45b384c1174d2d9e0998b6b16fe2eac3238b85063e2d9a5bfc4230bbe15ec2a18b7f179a221c3d981b301de03e42428bac9757150429f8aff160a122c5854b6b96d60c7c5d54b798f422d5c84a8b99174615ec29f85df084642643da88890c0a3a4c5e687251c8e2de284cc423012e14fc060909783be14d284ac7a1097a2d5a848c3cd0fba2e745d390930ce21f6a844c82d080d14ee29f87e50fc21ecc44180c10a7618122ddc5bb0fb542062ce804b052e09c25acc6bf10e912e62f582be826712e40994b51835a42025a6c541036a13aa2fec5fd0c8e2d423d0c7a116ad0fae2a085430b3a166c5a683eb16b11e865cf90910f413f9623280d91fc91e865d1854117322e9c3d086db0dba42245c450938a82150c2ce859b20232dc41f58b9696770a745bd47a1974e41ec5ce84a509e22e8c04b876f0ef22cec3829011172e0fc45a181a916e209440298301170e1e8401a831716d1404683d8b9d012e15042a183eb07ca2dc4023805b04a22d0c01687a106022e1a3d0c3cd202204b43d04b3b8a8214fc59d815f09d506a601d81a9175301640464b738a82150c5b983eb175142260d684eaa0eb1dbc3bc9075211142468488b9f17321084830853f173a13c45784f2b8a8206ac27346519e561942848c4bf16ad40462789010a11f14fc2a18e80a11b19c47828e38a117044423f47a18f421e7a844c54109cd421e11f87890a9242165e986e4a1071a740ef843c80a301443cc5081897a3b2a83fc16f047e1e147888548a0fb0d6c717507b896a04ca83cc55b057d41de0258798a0eb06b43828ee0a0e715042a190569d53156475450638a7e)) (q (ReplayFast.packedGroup 6 0x2e46827808f211a2e442fc8be317b60a9403d89e497c72f640678c4101ea27da5c8cce717c60a9453d8a3b13ca1c345c848439f0e210a84dc18509d542468488a7e9eeb3dd42a650958666082418a836b2129426650c82e305ce28840f589dea12b17642c9509187b22a0a845c78920a141d63128e5c866741d419982090b1616443b6877706222a1c3828b112116362a83ac333041241d43b683c704960884325858b0b221ddc38283051c360d346c5907b211b277c1738a18a0f70d641ad8a789fab3c442a64e1b9faa280a199c3330c8e41ea199c3331c35422e1ad8ea1145d421653c8a8906b22862199c33320f741d43b6858b0b221ddc3828e751621332e6658ed7845a045a683cd07023a31ee071863a98870fc46db433384121db483a83330c9709341e343338b16164419987770eda1c14621864d151227941e382e50442092c53b8a190c72192c0348ed7157a0d3c53c464b93ca120c63d43338b1616443bb876d0e0a310c32580b307460ebc1d683c714f62a2c51d8235066531ee63d80f5185941d6188820899fb08040674c4385ce171450142098eda082467e8c4307814146842854c9887310c2c4859119e533a617389e29997156c2ac82d1022e2d94070863a98871dcc3b687531996310c6744cc99992153266fc6bf0dc9332643386bf20e1310e3b68c4316262a1c39483c5049609345178a0100f2023c5f24c438ee61db48288729078a1eac125821f049a033c0478c4317ca03d44f28fc5051e0e5466f8cc899d3332c674505980b63aea828ce97209d332e3b9876d0ea6332a7ebca8b0bf229f2665c7730eda0f1410f905120b2332c7eb50619a560a3c61a50518b163692827ca8b05ce281267eccfd0eda0f02327c6bf0c9e1b94451888ca077038416b4cfd8412386c7f68cfca02321a4447864e9fdb1c0c2ec4e758b922a1a104c76d04120f02676ca870b862a22663c0a501990b4610f8229022d082673a82d10c8e2a1c14882a90ab633a4104855b0d66413c65f42098ee61dec3b68753162608243948cc917ca3fb480842d19cea331c67687730eda0b42663c7730eda406473a8ced0ee61db45459045198e29ec1c983031cea16dc2c95013848a080a73ac7730eda16443a990130c9a4184543829105522bcc73a8b132076082273ac55b0ab210a420d8c111a26319473a8d9ca0271dcc3b685910ea64184323901320b22c4c104829120771ca48288d20a02741843238a8705220aa4689897319be41447d985910af215646cf8da91a6235cc608867320263d3c81d8d9b058631942cd88b6a0771dcc3bd876d207539d67a786391ce941863b9876d0b221d4c6d390590522418410490511a3d41863b9876d0b221d4c6d385c720b31dcc3b68a8b198e29ec6659045843e0f12663c39b0f5628ea355c05b07cd0b4614882a9198e411416886ab0ea54156339812705dd41462ad82ff2021413e3b6820906064042809c4491c99337e2ad85592025332e17f839285a3156c2ac8be300b23d3c80f82d12022337c665837315ce171457450458ab615643b68be300b2407c8088fd6a087049c58d503b916604441af8ed684131eac104501385a209fc00b82bca0231dcc1c8839305a202b415e4fed867622ca7ebc3c50f560824173824d1f8b278c4fa839b1409082652c820916253ece2ae85590676407c00c82fa8c030f3c3004fad895242327d0c0352089212601a88488bc70f342f14f9d847e3e727cbc7731fd93d8e11e8f629f0715f47d94f6b8f02413a71fc5811c7d030e01680c28ebf11843af485988ca2162107c23b041d3d763c28fd69e5708f47d04ec788ea3daa75bcbb5119d2df62d18b7c920f08ec48341038482040a59dc51916753a2e01a82629caf00dc1314e4b8066410a10ec3b90439391e06d8f969c67071c7ae48ab8f1222aa6d7c797078d285636b8a14948f0e6c5234d6b84763e0a448c24f1121350e01e8e8887d705041f54a9981c62a62677c7911d6d306e6a182c51a49305e10f822902352f361f68cee976b0b844954bb38c8e2a1a5d8ca1705320a9c5f04aa588ca2a925d7c0950bc20aca5d6c4fb08292eae2c486f71dbd2e4e2d185a50ef92e462938f1e971b1afc19b4b8b8a963f6422047358f1617e439a8fe0970b007c008811303f6032a5c1c07f06aa284a5c0c5670abe17425bec5e50b0e15da5bcc5ab07cd2dde02f8232940f11a423a845d140d1f2e15282ab0f952dce12280df04652dc65b98b7707e22dc25bbcb7318360fb46104b73982e2dc41f98dae96e32d9c6e54b6d8b3a09c25b3c3f307de36d25b2c54301c608ca5b1c25907a216cc3894a1589662852483c5190a91241648289070aed18c6318857682070b9406b847902063a625b0c0d908ce187c2204b5f815e140c20a4b5b814a0afa5a9c249114a297c29f8fc4969f1e548284b45848e0f0a59dc1c1167507be11d81ee967708ec0f84b2b8f12207221bc41b086e2caa58dc67305d907ce3c4823f1f5a07ca3e9c2e702091d9e59885410ece2d5c25f83f109ce06ac5a1476796362e945a28b690afe1d9c5ce8b3b0fa604a401b8b4f169640ec5c7874b16a600dc719826296a714fc0ef81e5173e12ec29b4b4f96622d3c1f68b9a969f2cc45a08b298a86422a58dcb4516d215fc1278767173a2cec59883cb21262d3c5cd8b530fa6) (ReplayFast.packedGroup 6 0xd745278ae315aa149c0df816d1c693d76154828f053633123b0c23f1ed61a5c3b08f5c9dfb3bf437050e98c5a11fa873c7890a9943961a983c0a1c73c442a350e185e238f286cc18506a1394604780710c5a18bc30c90d721b6434c06790e121aa434487189f91cde3944502860b21b139464f880db06b63942871c62f05c201e4562846d017217245e2865917914386067808f0c5a28644f28a7f14fa28ec7378461017211fc5e24e51846e39444fe87810a4e066422e8b8b13f62af41eb90e113e5436e2e790daa1c30d7480b84b11815437e2c3858f0cae428286ec29d1771436e35790c6a1b30ebc0dd50d7875a3e42552c471154943564ef82e11441434e5448a0305c22b3a868c9e305c2292284cca0505c22b42038c76d219e42640388a2ea1331db484c90cf86d23a8284cc071213143360b984caa19705b43e488a3032e0aa466f50c980f22af2863c76d0eee0dac38250c58a322a12861c3650e0942e673d854895771e2455d47cf87460bec19342d387462b9a038d0c305a60624038858f0b0e42ec0478639090a37ec8508a8685a7430c85d86390312023c038858f0b0e15642428dfb16e242841eb90b9216a0f9c16980170f9e33a411b8a7f13ca1e2c2a68fd916c1430e0388ffb0c253dbe2398e12915f0edc3628fd3115d34a60b68d2888833dbc2204e5182de42747288196a1831b74801509d82de427285eccf305363082850d0a105520a745ee50a3844e0d425c6c16d1719428667c829b18552c863c48b20a13b0f6435e84cc964308fc590504f8f161532825c16d032940663c5854490e30ff443842098f0e0822808cb7916e13f8640a83389c27170c7094f3b8d7e0d643724e138f1640442a64b039606148c5774d298f1611cc7b44d0788c62af2575caeb09d9332e0ed81d3093d31ee3c481971c5a1b82327c185069d08262e1864e837b33643f040ff9c2603fa0d2c5a1209501c61048071034a06f2624c76d0c770dac32541bd9a0e0a1414e824d199601a463d84570eda192c2ad8559037a07ac31d8f4f088a2bcc624835306ca0dbc56e8a2f02da2e0c7b487c70eba348e4098338837b341c142829d049a332c0348c7b08ae1db4325855905c606f431c8445158a3d3c3c58f3b189317646948c490846348a79dc35306ca0dbc85190a4837b156c2ac81bc9a0f093463d8ccb150e01a422b876d0c961e2c68381b51431341e1a9835d21411ace433883307ed0eee381909c837b07ac31d41a58eda01c43258209034a0a1414e81bd0eda01c412683c50732069405982e30d660ec41d383bb14922b14561878b047611bc29281bf1e610eee1268639077611f468346b3834a0b8c104829d00e2186435981eb14922b4456287830bf23f84237901087771db412683c50776192a78fc45915e50696038876d0c9601c435980b314761db412683c507322a1c30c8ffb06d60d741d18a8b151229e453d87830d7e0edc0df870d034a083a359c76d049a0eb41e241bb8ee61db480c4071841206ec85d8639049e1db45008af900e20f041e3824708ca29641cc8a0112e60e8c1d78ae7162618946b54071837601c4142829d037b0da41b5835d145e2c444558adc837701c485d863905861db417389f91e3e33a40dd83c1078e08d4231839907460ebc4fa904f037e1c342938d6b1e9a218c432881b1cf23e8c748820e83770b9c142829d06d20dac1ae908d1c3622ac4f94071950e3c7c85d86390eda01c40de83c080e306ec3598f1f19d242ec31c857906d201c278fc76d112b0eb43d541bba17618e43b681bb07820f1c12381bc84c302e453e41bd873242ec16183a3075e2a1c67489e5217a29ec82785271ad606fc38688631e763c7c40d8e911f4506ee2bc81bb037a0da41b5835d07460ebc54390bb0c72186467489e514fe413c53d8a19151229e411c80d90f060ed40df870d112906f62bc83ad037742ec31c87730eda0f143d5875304962a1c51d807186d60d7412789e514fe24b485e8a19209e09845448a7901b21e2c29387e5076e05b455e8e3500e201ac0dd81bd0f4542fe40a8b8ca17b27942338a7e99d333a451d50bb9f0e2a1c50082e1159942e62ac90b50ab6156431d90b787ce03a416b50b5a12a019431c8b78a1670e8c15f50b1898a13aa857c4ed09d612c426d50ad854e0a346624e9f854a0a345ea4c7b8ab6156474f8c7b0235339e05380cc9723015c26d43bb80720eea459c03919cd0eee07083bb11662e4284ac06504fd32e65ea829117c10cfe030833e99671afc7b54cb180c6135c1f44333866619343248cb8866732cc3238cb084130ccc1049095215941d61d183af15ce41d458950ada15a1db41e3864b0496023a856c76d150e0f1c325824b140228bc03c82e1159a18e457c8465090a2f7244ac6bf02da2252855c6030465164e18a8592a1531e24853c23f0a9937ce0068df29f0f3e1c17182e713e1429651082e31431428e85082e3213e2b02850ca79213f05b47b44d078ab615646834b918ef640ec84f808d033e08cc0568b90a13f1dec00b8b911da922ce3b9877b0eda22cc02c836301192e465c8903a867f0cfc140509d8df6164a7c3c9e505ca29da737c07b00fe2792673c0a303ea03425c8c3871ecd0826199820907321db484a83a3075e0eb41e3864b04962e42620c00f1cdd2f8e5108abd1581)))) (q (q (ReplayFast.packedGroup 6 0x255454549518f1201c453c89511cea125456d4955847e439c43187890d7e1a84890495192ae254c76e47618f121d8435090ed151523063c4823f06a62b747fd83ad16262a1c52c85272196219c2a446a98eda444431246a5845a046a312c63321a6082431980710eda1e2435483c7078208d412383990d4a28bc4ef88f111ea28443169119075e28a45128a3308ca18942a646a58d521db41e08399078e091c11a8789041218cc03887770d4a28044f889e30c5a0ee488c83af13f227d450280db037e1c3429385491c6a218c0b68fbd13e51a9627686a90eda0f041cc83c7048e088411a8789041218cc0388be30c5a1a941ac88c1149625444aa8ad722320ebc2328ad320ea2b82460c78917c618ac316862907321ddc88e834d1ca20e8c17a89631dba11941e488c1122a256c83ac62521cd39463bb911d069a0ebc17a897f1db91a9610487890eda0f041e38235048e2f8c110863300e21ddc587911f22461a948468edc97c70e644b7897320ea2962354c76d112a13b43199117161e08fc1a987890c6601c485d862d06ba446435289f113e627d44fc9129077205b40df80db0f991a96038863321764464316823f0f1208243b9876d223e448c8928edd0b261aa41d787550d4a14bc2a48a0710ce218c5f19127107e394288cc76d0746411488c512993ca432c4f951258f1208fc293854910ce449c53d839b2249449e17090cb158144964948a7b125a18925f1ca7700f22f8a891c94f05c224ba88fcbb512954466314877307260e5412e82f9057a008c76e51178c664452352c7730eda144429287550d4a25844af8edc96132c245645115a1aa2862887c17b09c93e1e0a081ec8c0309543004209841231247c34f6f8bf23dba3b0cad90ec22b82235c5c30dc90826319910f1f0e3fec3b68f870c960d4c88a86330c32445c88f91190bf211ac1045121952e29ea88fcac105c629e288ec25904ba0d2a88dcbd30dc5446653e82e31589445e54582e315a144567c3876d2221444e2f28610a2230d74325510f959e0b8c5444f878c663e1a318c6350c6144363c086970dc1442e29081470a8e3c3c0c95109802a008c0685107839e4132347c76d0c32382474e8a25152e28ca24ac7730eee1254354868ea20b0f541e8896b202e255a881c3af0781440647988f70aed43e64bb89790aed258e4b189650aed431e0fb80d0a11b0bd41a6507180720232359c6b3209d3c4617a8ef49ceb1af40b7823f0a9a3da443382a920e11a8611f90e72196219a31bc23f028e3c445e84633a13207ac317908d1cde023c87c80710c6e175431c8dfb090a30ac319875d1c361a84863475d8b8639d2319c62f211a39bc04786391bf6121403886370baa30ac2768633054e0dac60446338c5e01c431b85d50c7237ec7378485185643e43198a870c8e30b4307869f218d1b9e12d825920751b8e373875d0dc543fe1d18a7aa1f318bc319863700e243e487e82e712e225d475550fd91a6233c2bb50f9925624bc75550f78d7a1b9286dc3a3078142368468a2e9c37386c5884bb197620a9450b50d183a2081284ed0e90ccd01c603890998eda433a728ca7f14fa391c5424cc985c227da596c51d0a3e2bda587d0d114752c264fd82e11501164e84c8a8a80e301c472885931ff628ca57ec0a9057901c62c980710c5a2c3c58485cf0cce182c57b8afd19922a2a584ce511ff6164c038862d161211a422e8b2c961343dc2c980710c5a2c242764afd88b22bf2587c07121b639447fd8b0e908338cc4208e46961f43dc038862d0b26115c87c8b098ee618643bb8af7162a2bf43c4823f0a9a219c4318857107e42747238f5b15262c2458783d707f2124c287822709b543ee0b68b82a1ef01c43178e510b2643da87cc07121b613b2871c23f02da438a87bcffb15a143d606d844182e611025c5c45917153ede7db873288830f643628440a1bf12c42874d2589d634942764cc98cce163c317855919923d3c86f4593a1ea164c72880710c5a18bc2ac824d1e2643dc50c8a291462173c22e86670b1e332287bc0711ca21db4325859321b60d4c3168a8915f601fc3c2845d1ed205b41ae8adea1eb01c4728876d1f52192c18885931ca21db432590f5146201c432b83baa1eb01c42c984571ca21db4325835321b60d745448adf00fe43c60b68cf8a0230a741428bf099f31e147b44aed88d22bb2664d0f119f12b96137870d115d164e5728e5100e218b43b6864b0b26199c2db8cc920220d4c3c08523047e152443388331146337c877846900fe0fda664c3530f0228a422e90d706ba2844511823b199140460388e510eda192c8088fa895db117457650f388ba29fa808c62f0c5a4042877c35d14f1164e3b68e510c9601c47d48ae50cb20c442c950eb86ba288a1fbc5c907ed40463c08aed158a289c06d83b921d53496249901695cb01c432b858f0b0e3944316862f0ab209348778f1315ca286451484590b9233e667c82851a492b962ac80710c5e394432b824d1e26404431685870b1e3ea43b6864b21de156c30c8ae49e273d3c789501180e2195c2c3862d00d2047406f9010a1df29f457685c908ba372a572c3530f020e8c1ae82bb21de116453f8ac715ae2b9411f83b90d7e1c348658876a1df2f8c60d90ef21e30a741488cc0a1df2af453c50ed8ec22a02875d0d70746) (q (ReplayFast.packedGroup 6 0x452e3c5824108f215328a4c03b011a066c530856f1c0d3fbe3cb862d08f6038c706866920021fca6a6c3a91fdd335e66b8d4c9ee716bc3be41cd972617420accf4305ba18e45c1415382b2054c77f8233039a3dca8a3c68b00523bfc02c82dca28b37847768caaa2870a1414c8d10a283096416f405f80be0f927fac7871fe938c601b82631c62052289fc62110e92b2e2b48acaa27b159456d4f398ab23ce2898c08b00aa016c2294d4d9a9a44c46664ab580b6022a559cab50b862aca89dc5ef081d41d62f3860e968b0eb41b48b44963b1e1c23990748ecf173c2e6871282a31d9c5d1414b82522c72000c1510002052a89cc5a70ba944de14d8e8aa0d7088c7144c878f1608ec8354ab78252049c6bd4ab183ca07a46434a4194822adc28b8ab09483148452051359c1e2d4a84cc24902b629841014d879b0e362a71fc0331c7d21562898854a12b1c5c84c508d8da242325c6c35917193d6e3138f5a9d17160c74549f18da227c2314c71b0c51193e36b864ea09316cc84a4ff984aa3fe27cfc543209111de23b8f9e9f4f05b47d34b9180b62e4285fd0bf209d42d685a8d5c99af42d4685828719ad42d614a8d048b5b16b485a513388922de2876c65521d944c61458d009ce339c4897d12f0852106c635512f98ea10746e14d0794fe29e45448a191a0e2a1a896c01300360232895c05b16f1067e0cf8232a24700f48924d5ba246356a894c4a918dd449e7768de09a3333c468c828b1b9535666ac8c88a24b163c0695123991212ac6b05121875e3ea2662c7b51112153a5f7cbef198a0a8c1448d26a21b16b413e46518f16194265cccb92219447e53c8a19157a2a2288bc07f032d2fbe5f78bdf051630ba520c5131481404612683af1d7d331667d8297198532e67ae90111971303614f8be697c30cac19d832897ab33146068be117aa0a545ec4c0d981a0a841438bf0981b445c6064cc5a23e0aac149829f1989447e88f8cbd052e339288fc2a30512344288cc5ad04fd445e1458be8a22b363c2548d88a2272f3c61284a91839443678c8c01221a2f5a78cd1131e3232ea889c2a30512342a887cc0105422f5a6accd61095235627edc0111fb54436151828b17cd442e338869c9aa7355c5fd83ef1aa543f65f38bd7050e2fda863c6b5218d43ce1af81791dc943b62d185870ba9439e80b84eaa1a7355c6ae83f317f5431e35684ec92872fec6ae83f11aa51a9e27684e502f6136a0ddc7730eda1d4c0dd86a71db91a3623989428c8b30446d283f31b3d04f6346813c886f191421b4f1f88e63c7c57c4fb79f6e355a85fc78b20cd3d9611d8f649fb33f645494b2f8a322cba85cd10f036d42661d583949b0f361c1f68d84a0eb413c2e190669feb170c3294c5d838214640f74c5998b21b7462e43358d7e0cd27dbcd5d07da354a7dac5870c21194632885469d4f1ab4382481f9ad6207c7d1489f8bda111420748138482204a09dcea70276227c2158dc2902702e44094c6198c203d4604427380a609ca7bac4bd09d93cc60b0820a9cbb1e0472e4f118bf21cca774c24121cd3b5e445872e81ff03fc2a54e758a6213b209ec13d093d39be0ad8ec293f30bc44fc83929ca300e404443e184821e2423a905080cf0f840334dfd878e08841a748ab8c9a22aa5b5c67316d537d622e8469135533a609e90169993149c7db4cc18b1a183263dcf7507e9312611f8c7a97db17e46fa4be381c6113a5c1c5ab07c52c3e1108ed6961317b42094ae581c611f2051c0a3014208ca552c1b5078d27a6552845d13d12b6e02f83e6958f028c86341559c1e05540144a2d843e3ed24fcc2270699258e00782bc92ab1e0429185488d4b088435248138a4a3cc2107c5272172083a319c62f222518ae34b895486fb08ec0df904f103e0df2314c3a90c51164e31b82150b2518a617c8dfc8b27051c77442f599d22962104c209169e2b9456d8633222a18b4104861905ea27e40b68593161213744b18a2d0d8a2e0c1aa87c71026214c19c86c304de2b1a2c9c63313f205b411f8adb0c5a1db47378a070b26442c1a98ee7161d164e11f8e6f140e33e488585931d3a2c3a17ac63315b618a431582090eee0d9417a8494960f2fb414d8cc095b72b6c572cc4904112b6e31990ba9597006c1f3444181b611742204a2d94ee29fc87990f48123024466f4a2b8e9218524fccac114f20b844f9415582aa06da4f8c35f1e2125e612084650a99082684c820892a33324562462980e218a431590fd0c66448c4a8496393fa2a0c1708aca92ab05b435f8efc92a318ac314863300e243f488f8edc8ec33fd41cf46a987aa0f4480b896a8d1f116472346259d06034c01e8118892b0d341a5818104fd08263128ffb0ec228c43c4807111ee082451788f31dba18cc510876d0c4a09341e2864b06a6186451986a914461afc347911905fa125450c8a2515ca28b2347ca310f1228ac7b5910d047622843478a108ec318943b089511ff62c524a8c7610d522b7c0b6807112f2082458889771dba18cc567876d0c4a09341e2864b06a618643c289511602446417e849515122ba45728b0692a31e1431b90d714b5230685f87cc8ec31db4312824d078a192c10486a911821d843168aec8ec30824312876d0c9609341e286a911821e241cc83530c6601c430c8ffb22320bf43b089510d42) (ReplayFast.packedGroup 6 0x69469784231aee17cc05881a99c460af20d2c4291af2108c6bb8579088a10d40d48d7500a616841e58251007632340198d7f170e10ac6be8095034a19846a290810ffe20bc3d183dd02422adc26284fb0ba1069604a84291af2108c6bb8579088a10d40d48d7500a616841e58251007632340198d7f170e10ac6be8d4521020b143ff87f9105e1e8c3f583dd02422adc0d284c509f60a3425085d91ade1bfc7f145d19fc612822bcc4291af206a46ba8579084635dc3038d2f012a014c1e58251007632340198d7f170e10ac6be8d4521020b143ff87f90bb21e8c3f58ab7034a13ec146889f227633dc6b74579884635dc3038d2f012a014c1e58251007632340198d7f085235e45c3842b1afa19646a29081058a1ffc3fc87a30fd62adc0d284fb051a103c89d8d6f19ee456a0d4cd7f085235e45c384231aee405422185a71d7620ac00b8b090cda15e201dcd7f007606a2206c0ab088e10420ffd0811a8906a668684291af22e1c2158d7d084635dc0d48501077619b42158d7d084635dc68681a909f6140477b84291af22e1c0ff8b930af210d42218447081610346ba85a100a6406c1ee8831100217646868e291a8a420415e8d2e8af310a46bc84231aee181c23e847f1a5e18f40778d45058a42043fc880505d20a142eb858b19b90eee32c844508f907fe3b586610af211f20d4cef7085235e42158d7d084635dc1dd81a90ed6198423e844303fe35ec768831f8aca15742e841ff89121a9a0d4c3bb084635dc81a8d2f085635f477b853503fe14cc2148d79113e2e1c0d4831f0efa44ec2bcc4430d4d0c7e2fa87710ea60c7c6a28cdd058a3a421ddc42b1afa3bdc29a81ff0a6617d43c683bb0ee21ba43a943bb884635dc2158d7d170e3bdc2148d79113e14cc3c681a91af60f3c81a8d2f0bc2025429a81df04a20f4c3be85ef0e7244ec20a8d830886111c00b80210b0219c46ba91810b42121c3ed80ef22921ebc602802d017506a67f18ed0807735fc77b84291af22e1c2158d7d084635dc12c85a9007635ec27d8ed1113e15747f186850cc2174445c8532807735fc33784231aee10ac6be8b87085235e401d8c050b523bdc79281a90db610a46bc8b87085635f42118d770bea15e42c591b10b9e33741dd86fd0dda11f46b78445053e1df474585010fc614cc43d90289e4b00b42148d79084635dc2eb858b202a33746ba8d45009a03d414d91370fca3df4276466f9afe16a412c84231aee0f4c5c3866f0ce246cc6c185770bda17bc37985d6835317543308659035217bc2f991650e330a0475c805d05b506a632c86610b5209641e986c70aee46043be87190a6500ee2d481a90076156c5af4ef7885612f46be403b80b200ec7a78ba9011603840cd41a9807601640d48f25011a3bdc2eb40b782520f3c019824f11223e8405b87dca36735fc8d8c5891b050d9e36683669ea705b47a98b8c83e306fc1cd81f086df1e541b751818f1a19648c05081858a2eba7ccc2c5210138ce2b5849e954b092c552485f8a823e62422c68705f518362ae860c84270fec38781c71c6613e442f8213108a10fa8d7c3b3020f091410341018202084c083485d876e05b43ea44f98a96217427c51ad85260a5c37251ab8f2e0f02409c471102546a612684309e231e0c78851a78f2e192a8d2c35d077d468e39e877c97ef0d743274287850e0a245fb4c0d981a340288ac2e50c421e2c8a5847920cd126627e8498992344546484901827a405a47fc90111fe00a2157c5c5055d1096213842518e90bb609682eca343377c2148dcaa33f17a420a519d8ee2136a8c3d18706451ec601a8e430f6202ea8cdc56f0ac218328ccc56d0abe1832530ce0f14c208ca8a0c25b228143d6824864ea0a31b341a64edd9dba199279ac0f5017d030601981e3018122264448e929a471bdc79a48a18c4e43d2108c7890b920d5c1378cdf20a222841088d2298a71e5c2ec4c398bc21812558cab11872079c6294b339f362cca8c1c5410a86460a8cbc12909524656338849083ab075409f51938f2e19928c8d04901da45728c7c52704761cc28c6c221078d2c8e11d8b22a307169c1f141d983b2460a8b6c03922d9462e12683be83b7076c390839286df0dbc12583c2a3130d4c1e151878ac215cc35b51858b121ada8b8c3d30b1a45c28c1c1d5005146063b3877ca2ff0ebc1e2444f889a113c3bb822d09b545f6114850ea2f71c542874fbb889a113c3b98fba9eb3076c7ac51798e321c742bb51778c5a1fca8bac0e308a50096009802502c945ce26784b109f62eb42b58498a2e317a42bb516f807a02327aac1fd1ea945b605380289caf0a8472b42ed8cf60bb28b5c791078145a639485810bfd23060928123024e23028b3c03d00b2022a8b2c6cd0ef941f611e807920f940d60589034a2c711ec0708e2922bb01948ae51618b9e17342bb407180e238328afcd351a7a0fc45fa515d8b660f9a8aac62f1c52455416c515b8ac6156c2eb50aba15638a28acc01701ca455e1408e289fc71a24342877c87130e247f14bbb850a2eea8aac0e5057d3c8e2d482808cff1c0c791467d8cfe19f43be446b8d7a11aa363c6c90d8e15da8a9c79506d63b9a8a8c7931e021b1c34f8704906f121c7e3436786ce3d420d9c1b3106e101a8a7c7950c9545363c8836b1d4d440e3c8836b2205))) (q (q (ReplayFast.packedGroup 6 0x1fe434b84df162d1a363b5864a87eb0284171819b155602145ca90490b923394069855906d236343278add06ae09bc688421186c63052102c6bf0421066e55591a9162246a405082e3159d02868d48a8915560b04050811108ae038c0428249150e1e24839805b00d20f5c1e885c30c9a0fd441a88690a8a144451d819b12563e920cdc19b0409193611d817b8f16170c63d40a18582038c124805b07a2046c0bd83e90b561fcc05085690ac6038c627841482f70b04555805b07a2193412480e31c3e05ec08d80b3010a1a345a98fa5036a2a948c5877f073211cc5218b271571193616080e315562e548d482491c3e06e408d80b3036a137c552918b0efe1e441cc81f51b96193455985c314861484591464d957e291411d820e858341248d48b951556415c02d83e70ab2158c326810d01ba0f44565808514c61b74114817b10123af40da84cf231604fc54682c114812a361c18a41950e2a2453b85c31835202623988088c9b016c1f38b95209219342ac86dd810a034c672464d80b60f9c2b2855920ae05ec5658aab010a09245ca91a907ae0f4470f8b531f4a3af40da84cf09be2a943bf87910d6e14dc3268a410db919364048b470c9a451236ec54510c620fc5468c91228a377436e8a911eb62aba421c8431eb52aae5ca907300b60f445848aab021a11ec7268acb20ae0f9c2d785650f2e3c1c3be8b8b0e7a3b725c5c17b010a09243be8e1f16a6200c5c58e5a99cb06d42e84aab96122e547bc4a8d95563d6c5464cdd8b9231ea536c5150a4a14745364cbf81c611ec08d4c4f810a44d25cad1a90bb2169c82c8b090bae11ec3cb8e0c958b2b1453e82e315e51ba6293823b1e9917462e890ad0dd12e2e70f877d03ae200a282c50509852c26316912a956f17942f3877c951f05b41ac8a129173036c3138b8a814300e400f80210141227e09c80288fbf1f7c1e24831844208b47c683c4905f18bc337482b8ed60f1a403c5e50bd63cf2400cfcd161220021dec389077a1df2402c2230eda0b6a400c60705b1028602d83d1005245b405046818d02127a1cac76907290b163c8901c85670b146274003858a17845b6800305651ffe8d08c728ff30c4418e8d2b051a3662222c5eb08891fae3f58cbf052233ca3f5c29d050a34723efc22305b91bfe1d68eae814302843f946fd8ce60bba374c5d1197a0a4467246858cce082430a866f8f1e19aa2e8c29d228515e63b587770cd5140e1b990050569111625c82bb01520b72209c0e105b91046071862d08f61fca1ddc473209e219c41984731a950d1e1a389e500fe277a1a3c07d00f628620d4c6d721b102de18c830d1c7900ee2118d77085235e405b80ab015e2e1c0d4803b068d06a60d48d75084635dc05b80ab015e10a46bc8b87009a0d1e6028347046606848034347822a06c462041a9885235e42118d77016e02ac0578017170e110c205847f07ca34340d484d7009608cc08a8c0485d3102c6ba403b807606a40ffc3f11ae906a62148d79084635dc05b80b11a5e00ec2058d0d05d2351205bc0b71a1a00ec2148d79084635dc6a281a9180a012c1f882e91aea37ac69741a99a8a02dc686803b03fe2e540d48cdc83ff00ec14886470b3a15ec2148d79170e10ac6be84231aee1f743ef87f70f361e7484085cb1a5e1b6c2f986071bd62d7c21a84471aea014c1ee84c509d606c479641a9807602dc6868d450522191c2118d7707a610a46bc8257007a06a4014808b011a05d40ff41a99a8a34342118d77008e01541748d2f0be606a430342e98522420416287f90fd62db20ffcd4507a604345a9903508221744697844315320b1454740b7807615ec2118d7707a610a46bc842b1afa09642058d751a8a191c1f88c0500b2069405b8cdd007a459c5d481ff021a2d4a05bcd45172a0a7405b41ff84b2383c5d441d584660d3408a81af011d069620a85d1206d02de6a2840b1aea166c3f087df100e1e742e586db034a02dc223810d08fd069602c8f49036a03bc27584ed05d212c4161901704f502de36d80591ade1b746c184bb09ca13b471e81b104f6387c28185d08077108c6bb84291af206946868d7f03fe16a46a2803b002e02c413f820905b500ee6bf84231aee10a46bc842b1afa2e1c01d80b70776075433682658bde140420a41d5a2b6176423d8412807735fc01d81a51a1a108c6bb84291af2102c2158d7d03fe16a412c83d3170e02cc13f82810ba213ec280850304ca405c1a3860303aa08cc0148115008a0eec2c58cf71dbd0d1e6a28b87088a0454119834704121df4330866d0bb111165878ee520a213aa205c44322b902de2bc81a51a1a011c2118d77085635f42148d791afe00ec2d48259191a0f4c5c3827d0ba213ec280847f1af6111420584870cc21df432c85d70b1646c466e84a9016d19662e786c68ba340d479384108af306946868061084635dc6bf85a904ca104420a855b0bde456c7cf905084cb108c6bb842b1afa10a46bc8d7f0076069468685a9191a00cc5c384ef09f6140455b8d7b08fe111424386610efa0d048b28d6f0bae162c8d88cdd095219c48ca8265109107fe223847f00ba16a4070827e834b00ec6468033085235e42158d7d084635dc12881a50156111c20684130c0e13ec2b18d2f156e35ec56d8095079e35d402987a30ffe07fa0d2c26d0af2) (ReplayFast.packedGroup 6 0xf6449d473b8c42187c4c2875f135509ce2d082728c231dc43a94575933e405c4e944f58ba2335a233c51510810e0e1e983d522f50d8e1e883d3148508d61b1882b07060efa118ca91157e249a0f9c1eb046a08c40f98466874b0e9439d41f3865a234c3af801d0ace15d40f990d7123a249c23287850502244471484f5044623ac1b48dae89eb01e41aa909e83e7184448a88d30a220eb48a9816d047a0edc196875f003a159c1e883d307aa1eac5bc876b0ed21db4140902d10620b7426d80d51632152c4318869107e1e9430b81f3128a43244ed41f38f7624ec49f8941128e3d1427a81f28f7708f403c87d28c23234c288875f122a454c61f89031216243430f88ef05ce2e522baccef0c223a742ba88ea8c230ebc3c8801d0ace306c1e2457591a614443af83af0f221eec1e24467846208d446985111556119c3c883af0aea1d7c1ae86110f760f0a233c75f07a20f54233901706ba184455a8923128a273c8a98ee700f205bc4ed877f06b62c647b44ab58ebe313c63d891d137a24ec8a98ab5138931ee6278c7b0dfe244263dc23d11d1313e3bf87831dce249a474c2e701b2187c23b47bb847a091c48e89111246036403c8b190f1623a42a5461186ba008c2b6862f235636bc1d182230c21119e11e875f123226544cf824722a60eb44ce8781126a01e42338f8f1335119e06c84670c3e0b9c2e287ba955708c4555891911f630fe1d683691d5d2e562e29068955708c416a891495470d0414045759d3a2462118c235046215d2474c2e71e3520ae125836302f220ac1a6480987a60f540e081bf12da1cfe7ac895a8aeb234c0ef8023002a03242888575017225822bac92f1df61d7c4b280d912fe08e439f82e712ea11943c280ff00f20a3c14d88f7187e20242ba473f8ebe25947f4897e846308d446981df04621d7c4ba87910472144449782e7075e3c1c58c85710abe15b42b3896512ea440449780d91f7e3a62118c0230ada08c46d791ab04460e9c15f8f2884631e44011856d07a60f5447483c5074e1cfc15f823122fa3ca2474c62f044608945558e290efa0d042ba48df91ae405c46f48c9843e0f0a307c7890a890b5612383ad234908d616a8b950c1e08d440483d107aa439a11ac8d7046a2e54473860f1d3a2ae446488e1075e1e243cb8f8f1e0e088c4638e2904da2a8c483423591ae2e54473860f0f2e23a46278f911f1e3c1c46482350446231c72e8e2910ce09b440a8a9c989f183c1d1856d0aea45525cac36b0c1e2e5400e85671b5e306e1119156972b1e5c31785710ada0d943668e730d56087c1108223044a3f448288f290efa0ebc1c1872297170ebc8b5460f8ebe00742af8567002a0f44242808b0baa2dc216ac2d51d3a183a5bcc7890f16276a307c6ff106e15c400e80230ada159c307862f0f2e382415f872322aa0b6c14083411e15183e4bf8975125e157c2b6860f05ce357c5a3c5f912c10ec612383b11d7d2c9e4a289d50a2e2fba16ac023002a032c16a4b1988ca11e44e14b179232405c48f4acb8ed20f1255fc51913b12ad62e2907c9557008c2b687730e2e184615f82da85ab2aac2af856d156a2ae43088791003a159c55f8231074e2abc8d58f8f203e41aa118c027003a008c2b6856722aa0afc0ee82811e52088c118822d078e0d0416a4abf804615b438b873d057e2acc7c74ab987a60f548204ab58abe15b430a4aab87a62aaa559c2231e512abe3c883a7208a3b02555c13b12c12a46293851712412a3605c81f08e670e6c399475f8c722a32361c3d90ebe1b0a546c3d107a603b422a4a61844e08841034a4587a20f4c3168454948718b4226483783a23f4228dc5290a3627623f9cdd9183e0fc46d9475b81da1d6a39dcdff0f551aae1b283c08b5f0d94366834d044239ca1fac6cd06963c0c24a435f848e0eb410341d588de17e4328417b847e397440c8b8c814341cc050835f16121fcc1fa817b0f261df40ea8ef30e7505ee050835f161216bc8b1879702f516be05083f5011e06c441b43f58b5e0fd43558a418f723f3241bc0a106be41cc584883700b6022c00787971f1e0ef41e3489fa1c23f1a345c2431fe107563dc83f5161220dc2f88b09106e1fcc345907307a2075241bce370e8b464416d41d5a32216cc3dc81850e8a0afc7cb838b071a075241ac5eb21c20afa404c24b0f2e0d8c1e347f9848643423f9cf431f9a415a3a2c05b07a2003c803874515691cee270808e86bf02841af83e783d6023a1afc05b07a202841f38fcd04b203b47a187b907ea3c9c3a2835f21c220da1f3c0a100b60f9c8ae8b790ac61cec16c80e506d242cc53247458492021470f81b5015a227c77a473b9f9a2de416e46dd8e8a1cec3be464d849a39ca050c0a1011e42ec3cb8aa482f719a4335811b8b4e3baa050c20900b60284838811b014246a43268209172a01a41eb9193150e2a2450c8473047e05ea326c05b0142023401e8b9520921faa1fac5af0dae363208dc11b0b5e13546c6411b849a41cc1fa86dd0c9a156435580e3023611ec30946dda0e62adc3cb86128c9b18541fac79123463a6a160c6110275066e39e8ea881430fd40cd82c101c60214124907300d20f5c1e880a1129611cc3268a4914c20eb406290988143412455583f5033602840428b950b92339406985591ff60da46c68b192316)) (q (ReplayFast.packedGroup 6 0x71e1e883d5132a405c4de41c587a20f5446f41678f0a149c0e0823b0a92219473c81f318ba0e640b3818d84761524437894f0772035c71a885d02de44120b3c8d3049a1e142a488670f920f441ea8e970ed60efc1a9835d032a41fc0b3816d09b6265a0b8c97f02d204b4013801d0046005448688ff0a4e1e1411d854910ca39e40ef83d307aa05c44638a8d017223f47ac89090a7207047c384c282e308ec1e883d302e2240c3af8a9917c623e448584570c4217e470941718a4e1e1411d854910ca222c73c886310b620fc40d83d307aa116455589091eb223f41cd81f11f461ccc78882b10846242c5498f3711f105a62b8855f0ada159c880897f0f0a04b41e883d307aa08fc0b4892502c2130c28885310a9226d44eb886710c61f2441f90b113a205c44e2818d148a11544ed8619041207520c6c3d107aa405c4ce816d076e0354111822d01c61e9426d88e7038e1dac79589a7075246220b8c4691c8e07cc4c74169847e25fc3c2812d07a20f4c1ea81690f8e1f2442988672152152422b85110986058437c8a911eb23f442848fbb1236089c3b8891d152e136c21c8a6f123d05a64bf812d07a20f54873816906a60d6437f891882d308fc3c284a307920f441ea818d098614442a4886710c6228c0b8885b151e065c48c88c302ce085410d816f02d214c44cb89931332136c3858f411e421ae443a8401038a1b843728597091e1a5453a418d828205840ca816d123105c611f878507920f5440a8171038a06340b686bf171a3cec54e81950dc20954093857d052e16740258141005e38e426187bd0a221fa408f87db0a922db410e88630c462a5a0c6c78502e2071442b84a307aa24640b084c30a2214c44c98999031a04a4017814f0f7a211c24781e194de0fc487b41c58cea1a4c370418d847e1e142a4886310b60f441e983d5032a41fc0b38215132e3d0426d83fb0eee265403d845501c6235a0b8c815047e0f540b8819502da24640b08ca682e308fc3c284a307920f540a0802f098614442a4886310de0634092814f0f7a047c0f08171038e071410e88c300de1e6210ec6bf171a1bf437041e187920f4c1ea8f590a62246c45e8919038641dc54e418d90b6144401784a307a60f5479081711eb214c448d86f912322a5c3728b8d10ba2a741658597024e012414b8271029e1f0c3f8417187a20f544cc8f3b07e236c2096c691025a243c4ee823f0f12063425d883713b205c42a48515137105c643388a302e20d4c37f418d825a27744878691124e12ec0f98991031a229c0b8835b129106363c4823f07a20f4c1ea886b120e42a44ec84571fa214247dd81b9044e1dc44e3821d09b605bc4e941718f120f441ea86e116561afc2ba412d83e604b421d84bb07a60f540b8850904620f541e985090f0a1a4427c83990e621dac3cb818d121a242447588f912161c2c483839b0772188443188750d7a1afc48888fa831b1e5c1cc83d507a614243c2823f0a92218c432888b11aa0e6c0f0818d13ae276c385872f0bf226d20c6c23f0a92219c45187970ed6063459586e30dc21afc48885c3133524461e883d5202e0d744fc89a291bb0f441ea8981202e26220c6c76b06a60d640c688dd130627e44c048dd8ed60ee471a80d501b638144d089f91329235649289171242248c37c83b90e1644fa398c9150d2213e447b83990f0a078474b8ecf0e622354466893101ae0ee471a48d59d9e1cc411f854910ce1f2446e898f11aa0d6c03c819691bb0ee411f854910ce228c3488ecf0e6238d406a80d701b6239c46e835b0dc629142e288e48e63050401180150316032c5db417182e23f4411888f70d221c1c58c83990ed215c42af856d0ace43e43c28691047e152443388a30e62439437047318d7a1afc88246f987a20f5435e86bf162d05c63b987070ee21e141e883d307aa06e4113822909b611540b8852711d6249448b891f123a08fc1dc816f0d7a19e20b8c21f0ed21c1c3488b19073200742b383c306320d741418e971f1e3b3c37c8bef128e23bc4668911126208fc72e8171073624da0b8c8bf07920f4c1ea8f5902e22c9a33cc627201113e61e983d516321c1c386870b0a1226941d18da2887704b434884bb106e19e441b81410f0a15c42af80230ada159c00a83d1220225b411f870b0a921cc443283991116082c3978b47019a25844ba8a99048a259410383fb08b206e427c412d897604b441b8161087526164e690171331212e76b88648cf3145c29189b0887725b428b8ca8825b1a4425183d5097e10ec1cc8309062a26141188cb5191e04b458c870b109619e258cd18f0e6208fc47549858f0a0f441e983d51fa2142411387710e0e136c1a6918f123e2464475892502de1af41ac823f1df910ee3c283d107a60f544c28c99192e2d5464d8c9d0a4e2a444758fd10a1208fc0dc822704521dc4383877309b6115448f843b123926163488985046232a24c2c78507a20f4c1ea8f591fa2142410f82270ee21da426d8b19073623ac4928985123d2c663c289a711fa268c4c2c6bd02de08fc8c48efc8cf719ec4c24abf81c6115255ac15f06d20c82555c3fb1cd1267e115877c86971b341a54985825a0bbe1b982ef1c2e382a04dc1291c61014604d80509083093c01a80971f1120c631e843509091f4e3c2820e8f771e541e047ab927e) (ReplayFast.packedGroup 6 0x5600a836b004500560398015003a03bc0458027180d01ce00e812d0ace0a0401183d102ce13842718363128a24d449f893d00e62a64779893b126204ae313844080e705cc36283b7117e009c1e483d307aa2334361807300da090423a893b0ebe291449880d5045224e428e854710ce218c4328857102a1e9444584cd0996071419b83390256168424689411eb2143c1c189370e0e25241ba81c30f0a2a5c3d188bb0c461f5a1b1c167025a0d8c1b6802286c700742b38281004e0f841478d4682cf04b401383d1072a059c1d48d85003a159c1408ef307c210441b183d11532009c01183ef07e2362c37b84011b1d0f860138d0e82cf0e5401187030df6007409685670502009c1e883d516ce0f8454c8ef307f61044477893b126a24c449c88a1127e137449e851d02ce438c1f89126882301fc47c826f11f51006013802311de1eac49a893909ba24f428e84a921c5059e011870307a20074096856705020fec12886fb0db60f241ea81671b6236d46dc8671052e16742be893b127221c42e543fb9a3a0fc468b43e1921601fc4a2412d80460d84096439587c20e5447743e180fe01ec46643a9928a242c013801d002a023403f8c06872b01f4463412d80461e540f98ef9231a04b21b1c02707aa3622160c65d1285009e0118b4f004d02262938c86804f23dc0448353004d08763c68ea684271e541e083050b5d06361438c0c8113062400e855f0ace005404481f31df23bec4978355031a175465c418d86a6008c3c983c70442255c096c6cd069d040e3c28548804f453c011c9610046084c22b83631be9008e096851d004604b4081818d004e15c42af83d307aa087435b83950a663d644d486971b890876081821300460b0410e878f031a256c307871710ca1d4c41d85f508590e561e98dbe8583008c1e98dbf0d221c94011812d020606341e983d50e9a36f46ce839518d6183c4338851095e04a40f18033073e209c3e1814903120b021cac023031a02cc217883d10d2183a011c02302060f541e9873e8047084c1d483d11532009c1ca85330abe008c2b6801507a61854066813a872b084c52282290ebe008c2b68395057a42521d4c96507f625b2160c02709d9084e4ba810307a60f5439f8213004e157c2b683d31d3a442429a82c0872b040c4ad421d8756256a109c18d025a009c2b8855f07a60f5435b919904263d6428d853312fe1a5c5f642138ae2157c01386b7031a04b408189a90d2e17e46f1412d804e259a081c02712ce258410985710abe009c08186b7031a1a5c2948ddd004e040c299853d025a1da444a421b9bc637142118c76842725fc081c1030706087c3c8917e820725b40819121031a009c0f9896710aa25844a788d30d5224bc238820512ad071e35f821a838b122c866410396f20ed40c6802707a20f5410e8103135a26cc39d89b111b22154289870f1d320ea44d74103831a009c1e883d307aa084c0e381031396275442a89cf090e113a081c213038e1d7c5bc81030e1e1d7c5bc83b5031a0f441e9851508de151443581c510f21864243844c838b1af435f88dd0f520712081c02707a20f4c4e4898b11c21474237854501ae0b9488a86210482040c43486510c2e108c08283f11b59084e5bc8027086a120c0f984010c3e116c10989c91316238428e82e50482216408186510166218210ec21d038e0f840f98b790802187c1ca440193aa263422c846687c32de41da818d004e0f441ea89ad13661cec4d888550a26118c38789af20320ea680b886316b2264a1cac96d0427145422c8212838f2de41da818d004e26ec4e189bf1356215423785130e1e071c2a286bf10d621e431081f3130d087601383d107aa0e543bb86a6825b0f4c1ea850f205e1422013c18d0752009c26f896a804f0ea4096872509460f441ea84eb202e009c22b88f7043a255c8548867114620543c483d107aa0d6435f8f3b171a1b842df83f10ce61a746d88897108e2c3210ec3d107aa13ac80b802711ee115c55e8956843717241ab83e0804f157c2b385d7004e157c2b683d10d0a3eda013c3d107aa13ac80b812d07a62e0421c844f08021e2410e8027003a008c00a821b21521514484851511fd086e3c4821d07a20f4c1ea886710c61f245b880690822242447d821b1216240c1db85c30c3e37bc6f384f310e9104610e83d3151e26644cd89950822264a247c3af0ea910ee11f8fd4887304b47fd8486882311bc8548863107e28f41fd8f450976379c10c90c11bd1100622e847313850ea68588cef02590e561e883d3157d0b2e3c4890684633c3c456421d8a5e2ae210dc5710abe15b42b383d107aa1af435f8905202e23ea107c23f12a906362b8855f0ada159c87c412d825a159c2af85d7125e0da40f98ef91df613d20b8c7971dcd05a61d48fca82cf0f441e98dac825b0f4c1ea812d12fe05a40ef8171031a3d6429c84c30282059c0f9821a831b25840b8897f02d207cc293878504761524432888b10c620fc0ef855f0ada0f4c10e83990c2a4424897880912b6253c0c6820f0e663c44469842312ea10445498964843b149c3c2823b0a9221944458e7912b60e6c0f887330bea380a10dc5270f0a08ec2a488651cf2219c3e483d107aa07544d2821b032a41fc0b6898484370e8c011856d06a60efc1e082bd043e0e520eac39b1ddd))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8237cc3e309922e7a372c311044a1dbc1e246e187c62e7c25d8b3c8d870f8c5ae4253812a094c02586c28d8f007c15f46c589821402361cfb921011ac61f18b9f0a7e1d3a357c00d04fd1aae1f18b9f09761402354cb57005e2d0a353cb9b07de2d0a32cc1b50a0b150438184ea882f2e6420b8b748a031bdc77043e38a021a9c288822504561aac1f186590a090f8e1f1853f22a61aa21afc16106bd1aae7e786a78d4e1402354ca3f16711a9e3b78b448d4700e406686a1802e022a32cc5110eea1dbc1d981610eaa1ab476545138a261484597451394d2144c53345018a020f8c28c8a4e8a030f8c29f8af087c714041f18543173210645bf4501a0ba1402207c04b009a2cc21f1c6590a8614fc1f1840f1731196620c841f0cb22e6c33ac65d17491966210841907c614443bd876f0cca2e8c2a18b4b173611fc0888b430cb22da41f5858f045618548d785410a863fdc1f286748cb32dec0888b430cb22dd472791630ceb0fc45cb4659806220a41f887dd0cb22cc2282c3b3040d0f8e1f1850508322e6a282c5050bd22e621f1c5050bd22e6421083e3169519663f48f9887c7141432e8ba30ac615042a183e308fe2e5c0888b408ca319c43398b9d20de2e1a282c501174a107c5cc45018a7e150c7408ba508562d2a1e4c5010a090db63c28ec6835f0d741b689f9069a1da41e4419f86d64042043c00f002e02b404381af033d18c635786a30919187e3cb8fe284230d4c8d3401b8ce6160439485e10d3a225c3fb811f0a05004e49583a9119e0b8412b8259002601a403c861f04220da4137818d1975004e1d4892b119e0b84009801b04b218c41378be7010e0da45a78d0106ae25da318c3a91256233c17080130036095c12c821112a606241ae808721f9188e2038e1d1c890f4e12e825907a5187e4798079125517f60318b76891f1e4435a848e8bc70e8c7d442bd816217cc15e45319fee045a0aec53103a20572228d04908a245722dfc7150ea516ae2f8848c8b2f16a42ea45938b563dca2bbc789047e01fc66e4015802a19622bac01522f1076600a81d88ae700548a34571802a3e922b7c0150ecd15b600a91508acf00543634153802a054a2b0c01522c106ee00a81ba82ab00540aa455f802a18c22a4c01516a5151600a8b7c8a53005452f451b802a298a179c01505e5145600a8eaa89f3005478044f3802a3ab2166c0150599133600a8e8c8997005438944af802a384224cc0151c1d05fe00a817e80530054014448d802a15da245c68909fa128223bc25704b232e427a81b504ae09648968cb8842315cc2b0856f0ad2254c108910088d7049c3398ff888cf1dcc33544638ac215a42eb43fb84760fea22dc23b0fa50f863c483e0846b092c11a4287850a0a1a22cc78708d5113e3ca86aa88831a2424c44398f2e3962217c57f1cad10b605283888823005416183a91dfd10061aa90ca87f71e1466443e186b21a821eac2551f4d0e563c4859286f32f34678436f8a461cd219bc2530bc50c8e23a8f6286433d7478c42c9846e3972144c3591e5503260c68cbb199a0a4c5eb403b8076317a010c36f1d3a0082012d0a906b20cdc433402180420dbc06480250f223a6c144892a804b244c11d825d04b60dbc7718959037e0ea41dc825706e60de4677802511e625dc3c4832106a60d744a986bf066e3d4c164887686430dbc12e825706460e5419040c986de032474d88ce81932ed41d4402186de0ea401080131d36233c0648eb71226096c62580b912bd0f46712886c8763107c60f415d84860574103436f84ba096c1b783b112f61e0c1ea83910e0e0f421eac36f12f61e0c1d889590e1a0f461d4892b04de18841dc802507a225dc47986bf1fa62a721d8c3b107aa254a1d8c95307520dbc31083b904ba09640d48211125625ec479895912d21e0c38683b112ee1af443b88a30b8a0d6c87b43b184ba09641d8436f86de3ea44b843d584ba096412d8391071e1dc485143c984420f0a1d8c3650695084612e825904210dbe1ea836f00fa24aa1b7c0130036022c2b0856911960ec41b785d707910f564bd878507523adc1d488cf01ae090423a8f608513006c12b825900263c1c6678d03010e0a245fc43a99296096412d903b075100968a9802487a723b460a893287a3097412b836919de2ad48c3402584ba095c1b5836f06420c8c35880248793095c12c8cb887530f244a583a907a2120a1e4c3c912550f4612c825b1c6d0f264a5825904b638dc4a583a90dce0f441e488e308ca27021e8c5610ad2095c12c85d51a310f264a583a908f2118c46d43b180fa01fc46243a981da18e48a043958d6a0ec46778024864f057c1934383871e087c565839086eb08ec72e436d8ee21dac1d188c907250d8e3c48cde866f1afc0b687c9102a228c0ca8b8d0dc205043b141f3899e3d0a0e2c393071e17c42fe41c381c630ca0b9c6eb0dea1df20b3c04d0b420a3c3f6412d8cae197c33e40ff8f261c0c3354089802a1c6c38f916080e72ac464540278476149423880b901fd008e0c286d7215d007660883f11b49005600a8023004e00740f9894f0c420dac8a99011125e24544bf85c705c6022200ec1f30039009e2398014803b00543c5894f11a6188406b82e5048211dc4974015802a009c47280230f2a0072013c8d300461e4c00ec63b0045) (q (ReplayFast.packedGroup 6 0x1dd616183a9044a0b7436885b105011dbe293907e880309cc140437586ea1004433476798d231cc1f88bc28d37003434d46cb90be1b4c24644d18d96130c26884ea8ec7134439182248ebf01046634755826e12723a7ccab179e0fc465047458b1e40f2368c6d50da2123239fc5ef04491cee2ad8b5a8e6b12ac6ed46318c62179c0b94733888a0b62398c5eb09191cbe00f81868e3f22ac59047018e7a1d1c11246f18de21c0411247138ab63a0a388cd9f18220fbc6cd470f9dbe0d8477847078b1e201c30a46f99e0a053a379cddf1886308a377c6150e22123200ec01d1b351b961df83c104463e32370c2d120251b760df845a8c0f181c73846a98d521dc410e46c58a4a3d92361c58f15291ac62d88aa2837700843c781bb0cc91ab61e8834509921232355c5390a7a15d486f46a98d5a1e343a946a783a60542257c2810ae212bc0a8469b803215ca345d15b057d081e1148223040d1a1e26a82248d0b1dc43b487048cfb07ec0fb81508cef103c1e883288ceb28345048697141d19b641786148cc7163451545ab8b1a1854305878f025a1cdc2d546598e82103a328c5590ac61a1230fcc410bfb06840d88150819b028c06645ab84e612322c9c73d07c516168a791a70bb115fe3cb90ce8113022411245439ae2049c649441d98aa355c20e8d548a833edc89590d28a7f3f646b5450584463d7a27bc17902a10f5635c876b1eee422a1c0c789048201f466e437f849203840a842eda2ea44c20f7c47313d611748ba8aac835f0bc41d181ae8383137c011404f8e1e08ec456886310b639ac1e681c109ee219473c881b10ce20541da8789167607bc1c0837f0cee025c0a2814307aa2c3471a884d009e204454e82ec856f0adc0eb8f8105b513fe2c3913889fb097c282829b053a30d226cc4d909fa13fc11284f122650186030805d02a112962d687452091105e6548ca7094a32ba1dec7891e7638b454743878c5e1e5c1268fa9234e0384779838702a2105c19f91930ab2158c139873d0c290e1e79b91a71f5218bc3cb8387015a0ef425c82bf1e121bbc8ad453b8d9a430a299c70d0736463a282ccdb1ada0a8c60145018b5e10141e885aa80a7014c30f44f180a617f2266c0530b25021e0298086825b014c096417380a605ca264c053156d131e029868a8923014c36e43bd80a60ef221bc0530cd9068e02981a2885f014c42241cd80a607320a9c05302a5105e02990aa8147014c051440f80a619f2202c05322c90fae0298b7287c7014c5c943d980a639521e8c0530d0d0ece0298ff0826f014c09b432f80a63e4a187c0531da909ce0298ec484cf014c67b425180a61332119c0530de508be0298e3a844b014c3be415180a608ca0a5c3530f962ec4887413380b23d2a029c14b0ef61dbc2a1822502a22da423e80531a861992029c22502662d2c1178b570066014c5d383e3173e13242588b9d04a222743e18e4b1c722e3c0ef86b084a3089411783e3173e04cc26484a30296150c23e865d174609440298ba70ca21a6c7c186db169a2e22128c2250a8611f40298ba70afa160433a8ba2845f052c1f18b6f173d0546112854308fe08940998b4b006a014c5d3858502a219441f18b9f0a7e03bc72187b10fc6077c43d85350a72128c8114225844a2e6c2a18f1e844b052c3bd876f044a19ac32c83c6845715942ae85d4836f16843ed40538d56014c5a5908f1732052c1f18b9f0ef61dbc2a18ba30d86418c8398ba5172e04cc5cd8663086d04ce594814a80a70f8c5cf84bb02a21404099803300a5054604b8095082d014e1f18b9f061e2e74094814b20e62e5c280815100a61b845c48ba3052a09441e787990f461f743f8842f04e62da4197830d170d052e5a1822b02960d4c1f18b9f045e15041128031053e099c1d984a3097a06dc27586db174e16143288aa087671504273814b06a60f8c5cf822f0a7e39bc29a426784ce050427884c707c62e7c362826782960d4c383422b87b22da20a5c3d916d2052c5c4822b098e1c0c3538b5684572d0c018824f02960f641f18b9f0a7e150c115905b16962e641e6809704ce12ec2588ba7173a161409483b31746103c1e843b38a8614fc82d8b99079a460c5cb804d1081099e0a5814107b21be4115c3e3173e14fc11584a3097612c45a58ba5174e33d45ce82670ca204a43f18fa110f6420a115c14107c62e7c112822b0a7e14cc29a83b30405052e5a183eb17360f645c483eb0a76052c5d1840f2126150428284f10d522d5c5b4824f0afe21b43ee87e50fce211c27383cd07c62e7c25184bb09622e9c5ce8651025212443ec84050f4513c61f184f1173d14165d1840f17120f642a18189035a1aa45b482a310da1f943d6902b0101052e5b487030d4e0f8c5cf85410a862d5c5cd847d0a0a13945bd865d0312128c25d84b1053633d40a58b9c8d4f0f8c5a88b9e8a77423c5cc43eb88ae1dec3b783eb0a7619ac6fd453b88ae460c3538b9687d7115c29d43d98dca2e245a183d9054a2dea1ecc3eb0ef21b943b7872f0e0a460c389871f0a82150c50e8a1b07b22e5a389c71307c62e7c25e8b4303222d5a397d06d0e3f1c4c37283e3173e12f4769471387c62e7c2a0853f0e3e1c4c273471f8dca08bc2a08225036e139a389c15b0a690fae1f586ab17450fae37285b707d61c1e112822f036e) (ReplayFast.packedGroup 6 0x228445e82e315b918ae3158a3a8bf7023c7fd85fa8c772e2c309462b95160c8453d46278abe114a306cde1095637622fdc4f90c25178e682828b19a1176e02c8a9b01c222d22a5c56b0c1914fe5798a7d0b8a2bd227cc045011d13ce1b28dfc88bb08247bc405187960142121c78108b9054e121815287f3115c1fc438188ea0e02109c35d0425132e23d84f283031c6c0c042b784763982072c0e5056d129e3c48bd088f71b9c00944638c1618240228013091911761ac862a88670edc46042f3a23a0bca20cc4b319d502a63cb8ea0810f02a404343fd801e1a821fdc6d104b20d221fcc41910c10f6e7ff85fe870f129c6eb434f98aa355c2148d5e85fb302414d8ce085f31e4c12e86551011099e27590f51a4907266098d51055236aa09cc13902a1070e3c987048373401c7ca808d09d60c3c5c88aeb03b9060617c8390826737746e8841682571e14425854a808b01148d340db8c161e3c27c84cb10bd013e28c804e81770454086815080eb1b2c112406f8ade099a022c04500de16a47d4824d070e3d2c0998eb9001a01840c0807480df3fec1c3804506ba22aa022c57f06ba01bc779804514ee1c0c17e406f86ba3fec7798353008a03bc0e1845708f601ba03ac21f044e1f4c168406f94ee24a44968a1914f22a2c53f8a7d077205b43c2823f214e036c313812b0a4633e421d886310ca2a0c45c806f00ea20fc3d2883b07b61a3c54981b9024a2a141fc809d07fa1e8c3cc879f0f5e02ec0ef81bf1eae1c8453d40bb839202ec54b84330d8217ec3eb41c3849a070a190c39b07f5070e19081c3023a199c7548adb16e10c86126835d1de601a41a9804514ee286453c816d0642115c53e823f19f2284c54587c91d3a219c51d83418a4a151a190c2fd0f2619ac3ab889c85fb011417e8ffb1fde29fa17ec045143229e40b683b915121afc2f18ffb21ae29ec5458a3b0e1a1e0411b81bf0cf10a1e0c68ccd17b20a3c65e421184fa20f413d41f590ba362a022c57f008906360c6828705360a645f4414b8ade10da022c14b0f1e01120a5c14b0eda011688880448297052c02281f50cc244420fac14b03ea456c3f6889a8277214409d414ba3263de419082fd008a197c754834f0296285c1a08ea9049a0e1c108827e871b13ac2768351896a405a1a7c7070d5e4492190c1f505fa011465c834f09d50bf67bc82fd2326401c0fa810d022a011432f8ea91e9e3cdc40382bf071a13aa17ecfa903ea011417e8a7321360d4217ec1f5008a448c27a84eb05fa06a20fac64d008906061228259002e037c0c081f5022d084606f8017001a1d44030811701a207443ec4045864218ec231915b0a7e08242db82110f2e3ea43258311075e11743f5845709da09347d483990bc60eb42ed87890f2e192c17e8313062a1d8c28884b10a72183c022886710ca02cc4518e790dba337c11f8a4b15c207c456947eb8f2e456c10480710c2a226a29fc63b0f2e192c2f181eb049a3ea41d78fef06423ae41d683110732084422e85db0fd6115c450820515aa292c570853f15ad1fae576826a88bb18ec1908fa9075e3fbc0f585e3075a0e642db821100d21fac22e88a1117a2b545258ae10a7f2b4c2918f650a7e108c1fd47eb95f628a41de8ad68dbb28cc51286dd1421176e5188a5b15be2c542ed8ae886430c843cb8fa90c960e1c18883af11561faa190c63b04221e5c7d4864b070e0c441d788ab19720c844598457114222f456f85c91ab922f61028a3121e22c52450cad10f0a2282459cf7916123eda455d10d04fa3aa48c9463b8f2618ea42cc66b04122162450cac1144201fc84f489d841215023abccbf15321d5c0e148298e2e20a2354c7150449087610e86a88fb3267c0e787d890ef12a46d0456d826e127a0e9c1d30a5113de27b80af0a5108762b686c9043921c6139827c90db2cb458148619b923a94638485d9a1e0a5c60348278f1e209c13e48598c5a150224cc03920e2126401446d38b1a1ada213cc0b1b260a8c6714419884e1064635451394da144a09fc14b142d01161688b0f022e011409f88a501be00a22dac48d0a1b1b4c2da449d8a1a143c258849c8113159c0444855801a005c7d880d290a715642b1896301a5214601184ea8dfb203437e48458ab2159435b475780b641c215dc5f105751a16026804b1a290fd62f88224816f0d8434280b7061a3c5c1b0875707e90d3e36b8185069e0bfc0d448418846367241ec5591ed916fe2df853c871b061436b8151071a089241bc30506220d32417d159057520a63c78752904f182430584cb0f4120261e885608da31b441a647f18da23bd23f6c5870c29014e029840f0985180e116860305b91f9e3ca83111d120f1c1d18213001e088c7788f66895f0c1c2d743eb890e3faa056c0ad057d07d612281f5018e0fac25746a7916628b22c9c58722b6175c2c98614872f1c6c1cb449989321a9a367c78f0d9e0892250c13709411f66264872286f30de467947d381460342397c0170e5d1d8e3cb83a3219e0c4c27684eb0986124c02987628d9f13341f486cf09f11f2e71e8f428f8f05fc27544678ed2119a29dc7950a751ec68528a1e8f57018413d47a98226042c0a847a18da208923bec771070a0d323bdc2d905b60174200469b802e1a6a278c4f107c90d461a782fd06a11de636683610439))) (q (q (ReplayFast.packedGroup 6 0x7a63bb82da81f307a455840f78fd603e407b429f853e30bc1508bde8c6b1b0478e40898b9e0222001c29100050d861b086e6872318d41c842c5874e0b12356c1b50db91a2612d87308c3b004c0228970816f1da405b461b84b2209a2d5c2590b5514063ca850081131e4c04444f7849213da029c79700a5132e12e86ac84a700b4129421d80420872176c61b0c3a1f6a012ca3b004a2a2216ec3c1100a0efa0f4cbb7055207a41768c66804b29e450c823b0f12009207ec2dd0e6608a476040f981fa03e45e341db8fae076c375442f885e089213ac76b04e90e5e3dc875b0d1103de5ff80f718ad0b5e26582d704520e5a3b1c1b500b513c65b284f080cf019c2754081806202021f2c0ed1c4105663b18dce81db3c9c3d840e982b203a407683e48f631ec48ae8559216d2006147828517b91d06085900c839b1cdc3a081cc89fb13f467f903317c907a60f281e9193d0e3e14882a917e507260e48bb700e60aa41c747eb9ac631e407a8c288fb30aa414e8bda8faf3c9c81a875a854733446ae82a317f513a637884e88f633c9c8ae84cb227a0b5a208c41105b51d8e61283f31bc11d5e2c385968d13412413d910d00ba1152286c62110f1114e02e845281cf114c073919e86a341241a88be087230f7c286415196be05421c7ccb703c631f209ed053027a0e441c78689199510962e28e66830300840c0838f0a2a1092080c0b9020109d63b8877700e9054e13a817902a63b0a0fcc1f901990a7e14f82ab19f51b1e6128db907e23782217c5f107161b1c217473f8022007c83c80d28e3330ec353d12918ed13362f085df1a6503ae60880f518c902a605480ea865f0cbc266449589aa1252215c6f30ece10ac3f9455f8abe4212334c2090cd11836022909d0cc90546223815088cb0e2c353418393c6119452840678306019a075c0eb008a18f48d5915317160e8c39f87190d1903ae39f80450c7a13ac3278b8b21ae46ac1d180eb0ec618341c187568ec7280c4ef835913e51d5e47a8a3111e228445198a251f0a3ba2391c23f00491b4623489f681d7011407540b181621b42075c72309d5019e07580668e5b1cb44f743f587ea2d6a391c64f0e4611d44f2473f808a0d1c603460d87061832391c347223d17b62f68a7c8e43028c065471b8b06394c72147198e320a341528bea8e332fec1498d0484c70a641528bdc837b06f413147078b8e2c4236ccfd7150d1aa657a8a7d06ae2b52353c5f10e451a96022847e8d1b24a449689e514762a2c53d86799f0a0ada306c47513bd17b657a835b144d178e229828781d63d2a0c6ccd317fa0a7c6a440c981920a1c0c68e9e8ae72cdc6308d488abf0e0c51883571445143e1f1848c89e718e407682de899b3e2c24644a1874646aa24dc5a90e31125611284cd0db1113624a8eb8884b08a416f40438086034a20ec0e115f90f0e12687950785105e2af844c87f314e425084c285db079c61e413b915210946ed842918e1043e1fc813b10c102360468c7103ce30ea046c1e903c632a202dc08f011a04440879071061e016c3ca86a70789016e20b808f008a1764046907100b6044401c8ba91f2a401c034820905da15cc09c84eb083a361c32783831a0d107620b841d011a3fdc838441d86a602340478111008a41c402d8f95200e00e4104857305da01a474e8aed06ba19e220bc08d20e2016c047804502220e1a1f3c5e916bd0e1e2ec8fb683b30764287417d826a05f21c1d07b06aa2b7a09cd0a5145d04d609a8138826704cc20b84ab070d0de661d8cad0846328a0dcc1b908290d3e1bc8d5484cf183465541dd8f221aa20dcc5ed0e7d069627d849a827731b42108dba822b1e5436684f2811b023c08a914f011a00f408a808f0dfe192c8c5824d0ed60e8c0dc408d822a023c8a784f90bb20454046808f03ba07ac5c5813b0ba21ec45448a77150e2a2c11f86211edd04ee80384f903ba023c04680a1022a18ec0f580591536069409d411586d6023c7fd84f906a602340ee806907ce0d742348678811b023c1a7811508620e0c0ee8267083a0de46aa803d011a023c80380d30ab6105457584eb0d1a2e4220ed12304cf0e0c1a781dd083a0de46aa808f022a115c8c584f90bb2401c04780690dfe192c0f583a30ed606e400681a5223e2a6c27a41a589d62fdc13381a4883b13e431d838386d6023c1a78115083a0c441c1441d869e115c04784f900d20d740f58a9b0bb2178c88f434f811e1a9480381dd083a0d3c81c8c17049a2d92382c22308a9181e7f586068da3200434745fb83b640d21bcc3791abd14fe5208fea86f3108c62a41dd8da21bfc2fd84f900d2023c8a785850c96462c0f5824d0ed60e8c0dc803d0a7e077454d85d10f622a24543911f20f6365a0eec0a109d63e54803808f1a4a06140ee80bb1b0e0de414c8a7c8a7f1b44047914f0b0a13e429f46eb9e4e3ac43ad46e78d9a0bca36ac6d51e9d07be22b81ee8dbb016c8b746d18da20d841a984f900d2289c5798d2915a91a3e81a81db1ced0e0e8b7805700b60bfc01e808f03d60f1442a876b07061a3a29fc53f1ab91b4627c806906ba14fc57a8a27077a2b5233cc679223d1b2e4fb8a7d05ce2bca360c6eb0dea132466046afa16a351a145cd091ace0a2c66a46a18b0e17542b18fb48bc7178c6ae468f89da42bc79881b88cf3) (ReplayFast.packedGroup 6 0x3e61ae87b881b7014c243847f0cae197c06d858f05fe449400686b10992089430a8b6303b60d7410840db820e014c136845717c2036c105836906d603e206dc47f00a6041c5f08397088e0ca474384870cbe195c009826d08ae0f9c0d181630ab23ecc13e80e504ca1bc486b89430dce00940ab8731068e02e486e8bc080a7121c0298311197218f41b4836b21ae0ebc1d187d880a7041c24381a90b1e195c32f801306d20dac27684eb01b6134402984c30992133c2da40db8cae004c23f82fd0722036a0d4c48708ae32e41b4835d06d6435c0124163865219dc0b188b5003206a20cdc27d033621c20d4c3290cee0bec1978eb51d5103e601280f902ad058e34485b1085d055e5088a4b1642296a083c107090d04d60328b630d9d041e32b865f08ae041c1b581ad062e0c0418984ed09d605840ab8163096a104409a8351035104d618b8313004a3e3c65c822107ca4674438410786d60d740d684ed02c2195c18b830106263e3c1118457020e1ee465c8024820f11fc22a81db0d1d019e11c80b903d9018603086b080c70a4416886e106ba0a44062810b018e0b4401082450106011444a81eb0ed21db40338d4d074a0ecc17b82bd02fe018c3a040678522020c44a877f05a207ac062810b018e00841228457026a08440f780c70042019c0834135865204d417d856504fa32e418eca7915121c8c50c42d1875a0a461688e9b06ba0c7412682d1078a1db41488083008203443e980a70e5e011426b8740863b07ac1ae82d10652115c12682eb0106037c13d8cb90a862a2c5448a7902f62862168c31108ae09341ae81eb01be09ec65c83a314fa09341cc829101660b4206fc0df0a610b4653d86c514750a8e2498a70853f1e243c58b1085171d94845428588e629620c3c469030d05d60ba8d78830f11cc579406380c6061a124c773085a3cf2033c0670ae108160228f1e83df020c3e3867c83af17e451a406781060114033847c83a7134c3aa415587a21194112410d8b7e14d2041c3690dfe020a084c76d0ee61d4a05dc801160d028e1a486d51de902163eb82a281072d3c02282050bb202ec0d581a1036a028c272808302120974808864b0eda104c042810d09ea2cfc29e8266821b07bc5448a3b14f22a2c11d86bf0dbd02160aa847315fd020e042824904b2020c070851b23222a6c67481d6810709640418549021a0a043dc85650b620a2c26d410d84b2028c1248e3d050a04d427b845081772d3c102804504ba074c6a181a1036a028c27280bb040a02140e980d30aba2cfc12b810d08ae06ac0d081b50146042480881eb0a920a2c29b813302a90a2e05182490a9215b20e9c205036a16145a78205008a097405184e5021a06840da80bb09ea29f44958a81202214742a485371bb102ee05d810d014609640e98549051614d428982850142359a142c9011c7908165a7828506d2028c124820523150a161b4918b0732404405180450bb204fc5448a8114762a1c5458a7d0d2e0dba113c0450bb1081618d90b882ab055454041ef8a42147c52e41e98f9e0caa0bec25900ca00a20bcc57b0b0237820afc29f084d05565648ad9040a2c02084c64f06ce139206ec27509b5028e61f8249008a03740aa81790146057c04180850212044427185d902fa095c0148499026a1cfc0da834d03d2075a0bec0dd02be0424042808302aa05e412480a3036a05f412c8fdb005105f61968249031205f427a83d30a51057e0af90f302a905de0bb8de10b02377a0bbc57b0afa378a0aac15506d2462a0aac15f02a905d660283f31afd055612480dd02aa02140f7415586d2138c772817702ea3b64282824909be037402283af044e095c020831d02aa029c2ec80d30ab2157465883f9093a1dcc3a08b70844f09241b481eb075e03741d184e31db214141cc80b3008a17643d58bd5023a115c2a18a7b03923d920f7c1a10fa5037606e85632315075e1a4834d0b623c4a06ec497010a020c03481d70ac6092402280ef09be138c0d085fd09e217641bf80bb16ca192c3b5876d01ba09ec113912309ea07bc12e828481bb037417942278bb20e1c562825d0ffd075e113824902be137c16881d7063a08a412b8549010a034c114855d1ff60fe2142ca7714fe4244421425d864e33b20ebc04519de184c113856302be08a402282d109c617641d18cef0946062423b854914e214e412e83091056075c14286a90c562a2c2fc8a86864f1d74383425d82be137c193825d0985158e0da84968a87292451d8a5b040a292a16fcf4305be13cc5c1449784920a460228291023111de23b892a85232b9408b4285850a0a2e54d8ec90bb60dfc2b180ac850b0a2c1488cfb050a349a148c29d0522330a12ec25d20be092424b88a50a51075e67185431b2a324c4248c6283a7075c0e94805874e39fa0e4c527151503e607c81c88fd72a1428b8a8a8fb3286451d8a8913ca24a44968a8b14f63e1416447b18f6236923ebc7d921791ec66f08d7f1a7a006c6ef43b198460ec460c4777984630642118bc284ef2c44517827715b9033606781fb01991b9e3738a268e6327cc5018b2113bd07e6067803f03f11b9e57a8b2115a91b7652482e114751b065688a4906422b0a24ac5e7092a1322355c95114f90bf675486150bd23e3c7c8821f0d550a861e58dac831b0634131c26305f9)) (q (ReplayFast.packedGroup 6 0xaca16cc45d21750b5e7e685b31fd50b466f284fb0ad6103424f8b85026d0b3622180fc811700f4104805b03661a6c04542bd80b2022a02bc03919cd01567288df900aa015c33e42b38ace13aa083c273020d01ce105807284a338f4265864e845f082c06b405f9e8613cc02f82de82b7033c0b0815b22a613b20ebc2e503ad073604184bd02c902ee2c680bb039908a66ea8de3095232b210fc7290569086e2f88cb104a215d40aa83fa8367020c2bf90ba834f1d2425d86630ea23aa42f286311d65039e073905a833b179c37740158cb6161c0228013045e0f8c00a85d682fb020c0d3819d0e4104b62c5859681ef176476f80a8815f016401c808a81130a9c5d9408789f640d203ec58b0cfd01de057861e80cb05646b086c709fa095c043904922ba16cc3dc840b1e86061407680650bd6163c246812d01124232032c6c7010e3d0c3dc86d700ca056403b80a500820d84179817d062e018c7f340778d8e021c8ae843502b2102c10d80f71bee30d46f68c7f00fa01dc0d940f7855217042e38c37184e188c5e54087871e418203ac35d077e04fc1e3876b106d01861b584a0804b08243c88e9d01ae3fec4f2807500c20e9c5578717078a39fc1e8833b04e6087c43884631d6a0224543847906d6009203acffb1d3a1e441048087088a0e9c55787170fbe39fc1e8822521760af4231833d0c1601d4364885313d20092043c05313ca3a7406b820905b229f405c80cf14ee11c41598c4680c30824030808701ee0b6c30d85a905a2194207bc60b0c121e441048f7b057e005c3ba82d1059a119a043c20913ca018485d82d705b617ac5ad82bf002e021c358849103ba431407b40618f2208a411183c500c21c0216bca8714f6279474e879101ae06fc3c5805307820e644098a7c85a3115c2fa8a7b059e2a2c022805317150b3e386839b0dd109ae2c486f7097609ac8c242b5964a0dcc3fe8825073d0abe3fb88208513446c85442858c4242fa141c76b0c2109ae3a18739081e143a10ec3fb050202a210ac0451dbe084e04780a8837b160c0de4183995a32a420f8ca283031d6c27986390d0e3d0a097c12f0f5104563cb8f0880e701cc06b40bb8f1e162439b86090caa19642874043817609aa007c1810b1e010c08a800f1de216a487685d51a46196c2658324801f04540c0858f01a6003c0c1912316e1060e07680e9106a1ee20c0c1150b1e014c04491231e4e45743878b70822b163c08a86330e6504562c79125007a04541888305075602a436182d6822b1b942c782ff0112060206bc11514b2035c2bf8a10822b035c5088cef01ae28440418a5d0512293a06bc2af030629743c28189008a278c141821514b6045451d8079214e427c4318a4b10360d9406b4115830629743c28283042a296c1a990a710c6206c0c48a3b06aa292c06bc1af149a035c3c984051476244c02d844f042604542d78399027e16a417585cf0aea397c52b4215850601144f1818314ba085452a816f147601e41ad8cf8842b0a0c02289e31476060c52e8785047e1534431885b00f20d6c8648cf91496085436d818314ba06241c083d7202e12245758a5714e23c820c1ca3b050601fc0c18a5b2152219c41983f683070a140c184dd14a9060e48982af050628ec14282b5047e060c3e488670a8e14441b583af091e15bc10e42b5855e28ec06b891306aa0b3c52542af947601fc141823f14b2171c35942918ce6049c37c428594760a141418a53047e035c489829114b60ad41678a4b055e43ea167c791080a15bc3bc42b593c601e411f8a590f16452c1dd82cf11d20f5c52483eb14a10abe3e488670a8e14745274291850a278c3c890c914960ebc1ae83c0850b06240cf84ec84fb292451d86dd05c609f20c1c16f222d035e0c18a590c5a294402289e301ae296c10487891fca01f451d41838306035c52d82090c323fd4449886b050a452c4f142858306082406b8a5b0c323fd444688a30b861e1c0418a111e76292c3fa8a3b00fe0d6c157845904da2fdc52a41838306294431682848307118422f827c81af035c5a78a1081af060c52c829101ae278a0c1c0450c5a060c0c489e314a2036412082090c3201ec73187b70c2e20fc434843f0a8e293c067847f0842023c5e24183808a18b40c142919476011452c878b0412186414290a70b8e419a06bc78b0412186423c914b10c621a441f8617111e194c06b8a490c7229447f283f116c1035e23c823f01ad0a0e1418a4e81af035c79f4289850617e431e82f50e4a18f43098d64850711bc238827d94b201144f142658f121e1458a411d8106016c08e42318f162aea0cac23f046206520f7c5e1056907b62d3862683b7020c02d41ad9b9a36ec20f8dc883530d4c8a741a3808a27920cdc04521d1058e1f88a6e8117016c041808a82af19842ec412da07e1cf43a3903d00eb17ac12d862d00ea04b43e88afd002e1b3c22a412d81d21d6a07ec6a508f902262f59125001e12e43a2858f05fe0114029866d0c5e00840448edf01fa1fb2083ce2108a60a0a029c0530cba1a8200cc0110032022a029cf4900a503e614480db9fbe2e32029c05301b60da486340db80a6121c32b812d0cbe1bec2c68315002611fc754861506ba3e3c8b884950e09014e02980cf21ae121a029c4870cbe014c06d80f906ba11fc0cd83a30dd5) (ReplayFast.packedGroup 6 0x1a41888055014101a6022805300d20c44007803f21a601f46a940a180a60c44034800f007342ec86984ff1aa5000618b8001195a0c4401c8055808a3a6c30940398ec6014c01c8311001e0b64869403f83660d1a01cc70300020c5c01c85d90cba32b201cc3170ec601f46528ca107de2f3a016c63d1fd900a627d9096800300a418b8001187500a618b802d195600a465283ed19421ab41f98bce80530c5c0168cab00521d8c5e783f1059a3282016c02906220bfc18b858b0ec61c0c03e8bcf19421764644863d1dbe03d464080b102ce320a014c319062e32bc17f80290ce63232014c31719460c5c2fa800106f20c6465780290e52160417f83cd0bbe181443f88870f6630ec6468c89012e09540168e49179e16540508ffd194200ac640402d805a3cd2000ce850072010418c8317195e00a4394858105fe00fc0008c8d04aa19cc02a80a50ebe3a0c06880450ab6077c5ad8371220e0e7c545897d162620842fb85ba80ab19cc39485811946320c43e8373008e0cdc43f8897204a45a201fc03f06320c5c65780290e520bfc0628c8300aa3232062c04105fe3a0c5638af70ab641345ad40558e5216042f08c3910fe011e3fb811f0ce6140a01fc311063200e418b80290bea1d64657872903062bda01cc319062e32bc01487290bea0c4417f8031008e00fc02a87590072356c741858b0cce0ccc589405580aa1c4c6f2409b80823cca02ac2ff062200c401f804706320c5c65780290e52320c2f0801b06e635646538caf0b0232945b5864919b2202a01fc319062e32bc02382ff062200c40148039062e0c641888029007e0bfc018804700aa32bc2c08c830bc20dcc16682d11942329c30085950b364514040c58b208d015665787290bea1d6401c8133027a32a464183730a3a2c7a023c31705fe323201fc2ff062200c418c8317195e00a464684a30073006c64140378b020f6c34e40318be617ec5ad402b879606da014c31706223252008c56513e20a02003c5530b9500160f9801c800337042118c73018a160c12f8005005600fc01c8cab0002378472187e310f6001c04180c7010a035c50c814702fa2a02003c005005603142c18dc10836372c72187e1110600046f085df000e36948189168800f33f409c4001818a001401c825f010a37040038dd3018a04e4002803f195600e4610841b1b9600ac2c18e430bbe12ec01480010a7a1c9481881bc80031f943e181df000205fc04d40079b82031409c8005007e32ac01c8c210836372c008802b0b06390c2ef800d000e12ec3ee879b049e0f347bf84c5099e36d4026879907fe0f742ca85a101fa34743ad827e800f1f7441680070252374c25b868109de0bdc2044029827212ec0628005007e32ac12f8039010a031c06b8083143202140a38a80800b3704062841b1b96056c6f08139000a160c0148111019e357469e809f0b06177c0fe82011956369401b8551019a3f9c7218d7f0fba1a0c3fb81ef0e4e0dc468e834305f500a60888013014a26dc7aa81df03ee07ec655830f006e00a472181210fca1f0c0a4818900a900166e0815b1bc2106c6e58139000a00c465584c1025e0532018c005018a160c6e08c210062390c3f088830fca1eb43ee882d02b6378420d8dcb027212ec0988d690a6a0bf40108739010212ec610808302ca011a040c0cb012605e2023cc2104be03bc0418113010a0204023804d03b236d426c84e6800b03142c18dc1184200c4721815b0272107c0fe8cab1aba378461080310fca1f0c00081df05361f943d68de1174205fc718809b000a048c09284ad0102213c07d80f30f4905fe251818902cb06448058d8a8003077c0a78001024e06446bf83031b15056e6e0841b027203140ad8c2102ca370420d80c50272056c12f80cf008a02147fd86d882fb031409c85830962374c17a910b09de10f20bcc5df0a7a14d439284ef0bfe20c4204416583be08046d28e950e521f8c41283a082b7372c0888055034203320a6c17d02c904e66e0841f1bb103166e0841f018a376209bc1270ce60532062cdc10846106c6798c731b9601040628cab03fa056c09781cc818b37042118c730836372c09c8da5018a1d7c69e813702f216440bf8725061a35fc33d8dd3096e1eec675417f8ebe34f40bf8373061a35fa0bfce0b055e0e720bccdc1084631cc20d8dcb027236946f08729018a04dc6c5875f1aba05e4610819114ca0b748b591ab13c2075c51c41799aba36943af8d3d1bc2177c0bc872722ce34720bcc7f710fe45a431e8e7c826f0c646d2875f1a7a378408582ff1afd042e093867305dd03162118c730836372c0888c21005e35740858113010604e46d2804104ae2b1c10487a90602077c062817f166a37840bc87291f5a374c09b848b05e606446c584b109d10c060888c21008217d406880d7014a0bcc0c883010632362a179ce9b05e50c060888c21028e06443d882ff1b1504e6020820119fa0344088810b014a3574610820905b60c6c655813903220c446c541398106011409c42fd8e8614f217bc43501f904c63a68d68825f04c40978fdc83a707ec0e9867c85eb40848cb42f38106011480742df8a3e0b7a150c3cd0541096e12d8500858f06fc3c183b9064238d432482c7103d0b9633580530cc90b7e11f810284c3035c13089e485671354074427584ea)))) (q (q (ReplayFast.packedGroup 6 0xc5c37983f31b9a00742518735045203f4267844908821bc4272401d800200140f18007006200bc001812704aa003c02a80fb029e34fc19687c11bd61ee46e18d1f079a025c025879e803700140038729001e0c640bb800300020c5c00d8c7303c6026415a808d1dda099c69e80871b81006e00280070e52003c18c8177000600c40008317003a01b4626809b00360dcc63584a309561c64092802918e1026e0858c4c80db1ca40f18e3f01320ad42558d391a7601b469b808d88460302036c01f07e2028200fc4cf003d007600280070e52000c000801d03c604941b88eb1001e00740028007000600040f18031005e049c12a876300da0d3c05e406d8c8e03d415481a3150d019643f9168803b0014003800f063205dc0018673000200c412a831706a60074255871918e2021c63583cd0bbe0194439888322d2191c62a40658b36167463481f3188900763948673005e049c12a8291026e1a74046818b112e22645a4811f1106410c82a8377003a31bc0438c6b079a177c8b487db0c860bb42cc859d204d0076423867304aa0f3c8ca8b0d09de40d463585df22d21f6c32182ed0b3a22ba003c007001e0c646f14007800e0c646b04007803a1c0c113801d0e06162c2db8007000a00c4007831106320d4c76f8065051e3482032c9e713da1b8c453886b00ca115c03685110c1d01b63ac872d1bb901962348dce803b001c3b1831902b201940369031003901b618c876302b20c5c1b58062803b068c4f5400b808a048a003c031063203d463b80411d1203bc3af8005000200c40178003024e09543b1831900da1b1c0ac8d41059a37141e68121013e3ee2002c319062236a401880010006049c3b1831105fe0c6418b80050166001c00587111b3600741e5858b0e063b7c0318d4f1a2603ac129828f1a62279c058884080170c4400080030062001400780a5000e19cc017812704aa0f5c04d8d9f00fa369416680fd1b3a10d41e685df012e101c7e088390016344a040c1570219001e00783111b4d0016188800f1b4e0c4400080030ce60014018800700fa077c63287030b161604017812704aa020476f85d90b2a1a1402280410252032c04980a7099a0a847664081810200161888763000e077c00e812f0c8a0c442f08581000904be63281291a61001e3b183110262191409785e10b02001a098c581025e17843b18311000e0074002c005059a3672002c3110ec600746d280030ce60004018802f024e09541e6809f0262344c0028f4300163684262884d09522c32098c3cd013e3f02003c0030ce600c412a83110b16353c3818fab1dbe16542d38d131b360f2c3d38006825f0004018802f0006049c097814f0f7a047c82a83710622319401f8d30825f000418884a3095612a46d18c651a623684741875f0252156c2ae8138813700c418883f31b3601f46d240318ec60c440188c1080c701142ec8062806304c400080030ec60c6418b8031184a1ca45fa801b06e6042c25184ab2226049460c8029183d00c6098876306220c6418b809b184a04bc018822e825f077c0948bb681371d8c18c8c250262000c3b1800f00020c6418b86730b021ca409788970d3a128c88980870266026c01f8e830ebe18a42ad8139883a074a099cc1917861ddc060412f8262000c3b1800f0002047c82a8371007e2f0c71f812f183904c63b1800f184504be04387770182306204dc12917ea042c04d8c1882230dcc09240318e5216040018763001e000418882ff183e12ac00d8bf51d0a00c41d881108253010471340998066078c148403f8e763a0a001c76305fe301400182ff007e0fbc03e8d74807f000c2c582ff1af203f438185d91dbe01146a2803b9f9a00fa003c04d0b420a3c832400385fe003c6c082ff1afe0bfc3b18c0505fe0c646c1812f0e52160409480990ec6003c0008311062e001c36d80631a8a191c0988d7b0962000c62f803b01ea282c0dd8674800712c4323875f05a234bc43e85ff10fe1fdc3f480031a1a07cc0ff41318e5212a43388e3f006e317c2f0875f1a5d001e17f83191b060264097872907e235d41668d770bbe35142c082a90c8e17fc442888110f61e740038698825f0bfc1888d7282530bfc1888d7301320bfc00787630632360c6bf8129062230146c08d7d083e00ec6bb80311a8a34bc32385e122d221fc3fb87e9000634341f882e882530bfc6be82ff0632360c188800f0eb21cac094836b167104a62e48aa881330bfc3b18174803f12c40d2801f22e5012602480990f3104963b090548183177c04b8e931f360302091c2a9176504861b9809f03dd044e39486730d3a2264441854e8017049c12a88110016410c026832d0f72366a05ecd5517f631541e680970bbe22243e287b50292002c03580bc82230a44339802f0d3a308c60c8c211132177c4418c3117f503ee3398f1481a300cc0178bc2818f1c640f188771b5103161238202814b16046d340a19b6e34d410f8c6880d3072c2838e331c0d01560f18033024e19cc1b98e8f029d00e600d810b1b85003e89180550b1e0c44312800f0072163c02a86250622003c76d806900020c5c0508bb7014a2ef40f18bf8814b163c02a862506220b641b581b31dd63e3c03e85a5044242ba050c58f00aa1894188800f014201f46a990d704f9028622e90d280ab014c188805480d3) (q (ReplayFast.packedGroup 6 0x1d6c143405d80ba09e40538454816320bc15f40ab812227ca053c2250aea06e2052c7630143162437b857f0429027e7a8805a813b09cc13f409b85860ea428a40999bf6120c6ab4097840a038c08e40938126082431686550a81024e30585e9008a004c38085670b2619aa048c78913be08fc0b683590122219c45685110126281474e80d70c6e14644fd89ff0e2a123a049c8ad0a221afc7b582b70a2e27ec06b89ff03a20d7a048c6bf06b205b43c487c9102a228c5098339235a2792040c589081e1232036c5a71a450086040874b00da00842a24081a3363ce4040406d80da1cdc11940818a8a16242e980810919023604190c681171d2425d81730da5021e1f185d68103179c119403d807a0af203bc0ab00ed01fe1f4844b1c3d01f619a87810121014603d823d10ce21a43e48617032e0864028406d8e96008405d406981b6284a032c2eb0d22050401540558a4e08ec6b58e7b03e1014611e8f3e809708dc8254047963a170c239828a806b18c40e1400b801600d40f586ca8083207c34980398d7622da01bc5d90059002e53e80350f2e00e41e382231c5201042d485b704da46ac0228247019e0e642bf805b0c7a00dc36d895d13ee17b451380d70ae601e459b87891f3a42a414490031e1a0e540a18c0f177e219c0b587f500160ab2020c0350f2e00e41e382231c5209b479491ab0afe016c31780370db611ec784866b027e17ac22b858f075e3aa4373819d0f4100e63cb80350c5e011417285b70afe011401b89f7144e01e41de835d15a900de01b8af715ea2d3c0208039006a011c31785cf0b9a012c0268a7d144e0d1c56a835521e101363178e7304b62aca025c457140e3c9c12d853e808f1b2c020caf5007200ee381914e806f00ec022803680772bd401c80350d9611ec317814a80732bd401c803b03d600d201dc03504122bdc36581151ef217d422b803b007f435c06b403b859e01845714039806a11ec10480370f1e1994304860b15ea159c8a6403784122bd4365878d006a020c209805b1d3a09341068e9b0c9a037c1248400806b2b1402286aa80630adc43388a30c4221ac43185270f0e0d640bd86bf02da1c7c79d8a971c3200240ca859d0b7a1c24235402f805e1abc016c02d00b606d42e8808b005900be3b1802d805e32e401882a7005900c6018802f19722fc4146802c806300bc65c82a5005900be65c802f005a0aac1498d0a805f32e45f38c01052a00b600081f480570ca40008324805318b47f585e2803f162c03e85a7025a16b47a191911dbe1ee4824866109aa3ca410d8436803b20a4345401ba1121f72007ca2700fe29f2005c03511223e8438d87dd016a15543cc400987721432003c19b090d00160228212800716a422640018006003c00080091abe162c018876306320c5c3818edf01fa018c01d400380020024018800f1b9a0fbc03e8db6800300240168007000a000c00085e1008e0192000c001000600c40038581000a1ca401781270016006c0f18099094600740c481490f7e208c1d0401d80121c0c276401b80120c5c18c80010006001400380310b021ca4742807d005e00a4093835318e22d24634801d009a077c14884a30e32006c63585df003e05240c7818b005621fc2ff402b879619cc0938255023e1e6402887db0056410c04e87cd0b3e3f8200fc5810ce609543de811f0056410c622832d1de100760048e85000a001c3948581000619cc0008031005e049c12a800f06220bfc18c831700fa007425184b101321a740898c6f18d2225c1e7804d108e1e648ca84ef080640d4635401d8e061604040801d022639c4303868e803b1ca4254801f010e00747388a6b028e0da451b401f818e1a9c6e380c30852331200ec2830212077429a400b8002000c018802f000a001c01487290b0234ec0058c4d1c7e023404c8d391a6e128c27d853500370c4418b80690189002e74280098006001c3398005000200c4017801b003a16043948029003e002400582910d3a077c44b8129108e34ec01c80370bba21f473280a7175a13bc8cb8d388073191c69640098e52160433983730bc24154023880b10fe225c70a85ff0d3207bc2dc800908d5002e01c80010062007c005814703be006c067808314320aa4696400b8072000400380310006001400e802f005200fc69d80d70072000400384a90062007400f8d390946006c020804b045a03340058d2c8097006c02081d30aba034a01fc729022100e600080070952128c018801d003e006c18882ff062e04a43af803f1d06011412281cf220e18a40e285590db205a407082970cfa074c19f8d1a80531ca42c084ab03ce0a4200fc005000e00740018001003e415440588230e520e7200fc01b000a000c1b88373007e34f200ec00f063205dc00d8003000e19cc12a8001062e377c01c9055101e203400e8735045200a402580a7003e2eb46db85dd0b360f2c2ab404b800200c40178003024e09540078dc3079a1e8c025804d1a3e07cc6db4029862e0c640078229000e000439a84a30062024c13481f71886003c18882ff003e133c6e18441013e0e4c014401d8002001c001801b0072415408f800f000a00740184039800a000c007837106e600a601f8d3e803b010401781270f7a053c0ef81291a7e3ccc01c401b801e006c00087630062001c18c8ddf18ea) (ReplayFast.packedGroup 6 0x113c20290bb13ca088c12382eb07320e1416d847901ae29ec158837c803b005c0018b4f143205b400b800306d62e2c3dd90ff076a005c0018a8b169e286411f800d0f16454c21880d7049a0adc0df81c9073627944318b2301e21e9200bc017003a2794120800d0c7a386c3c390bb0412452c431881b003e0d7402681af0dfe2a2c53d862b01ae0ed4386839b042e18fc0df8fbd0d7221d200fc00d002e00744f2914b10ce228c40a886f10c611e4120863d1c361e1c85d82c314f20edc35f801f0abe28641b18e19157a2a745c6816d0c8216e403580f304e210ec43a84330faa1fbc1bd86fc803f003400b801d13ca452c431863d1c361e1c1b48cef14ca1bfc54583a314f618ac31f8a96803b003431e801721760b0c70d85c505ce00744f9835701220d8c1b48cef114e1bfc502886b056e035a00ec8d10f0e0d7402681af0dfe28144fa8fc501ae06fc15b85330642116c43186930d2a18fc324801f152d005e0068083049a005c1df901103d6429400e82e3159e17141ad8ad1129a0e641d683a301ae2b0c36081bf08b6149c29986490b020104843401f8072207a00ec083001a07ac8528017049a0f1c3b583bf073240444968a8914ee2a2c11f83ad0746035c53d8031037e0724164870d14f20b1c43182191f79005e041800d03d6429400b826d003a0b8c567871f007500760f5801704da020c00690a515121c7c8774017810600340f590a506a618f400b8a89047e0974239908b0d7e43ba00bc00d0c7a00da006c00d150e15fc50c801714f205b402289e5003a007c545802506a60db2012c00d003a007c543804502e20184346401f97160034543861d041200940379192803b0034543857f1432005c53c816d008a2794544855f0f123b1a00bc00d150e00fc0068017009a2a2a00bc1df001a2a1c0228725035e1a32006c0170746000c30e8017001a2c4400e8add003e29948b58eaf162600b406b401f8006187400b800d1622007456e801f1626009c1d280d706d200b611d878906ea28ba013c61d002e003400f8b1300062c4400e8add06ae0bac2ec825d005a09b403e401f8c3a005c006801d15ba000c5888aaf100a3a6c1758a2f01f2024200ec1af002d00362bf80450006003451889df035e071c511400d8f2e01140018209003a280c1708079035e0e8c567838315be46ac3ef800d02da0b942d4849b05723bac0408f69058a099200ec57f008a00740d780aa803b1e5c022820905c201e400e81af07462b048d583bd0b6e0b9200ec003003a00363cb80450412115c334866b001a3baa00ec07906b615fc02d87970006082400e80710cd630240008edf008500763cb80450006082400f83a7155e0f6438b91ab0fbe03941a2877b05ca014c181801c803f007c1f081af15c1007e03c835b00061e5c0228209074646ac17281af04121e5c1d187df0f7246ac3c080450afe382406b823b00b619743018f231be63e741ea8141215e2eda00bc01701ae435c00b80d7003e009c500805d06a6000c588836906ba28bc56e80790d7e05b4624405d86a63a74589800316221a4434b8aff02c20da41ae83ad145e2b74015807902da0bac03440279d3a2c4c0018b11010628bc00581eb06ba2b3456e826f153a205c435820e803f005c37f80d6802f005c0ef80cf002e000c00f857f00ea28c44ef8a2521aa06fc3c4805d145203644bc88671146002c409802707320aa415291ab06c643aa02ec05d0dd501d600b801f0afe08ec02d800304120d1c03a8f79005a115c136800b011202e450187310f1214942bb835b0b9206647178c2f07ae27ec0e089fc81132f24153829d177e00045dc40758afe0d1c02d80030112002c05c84eb00ea0d4c14c8383235638f41828bb880eb000c8ad857f00b608245df835d000201d45dd8bb88113000c2bf834700b6280c048835b13e60d7460340758b5202c424d403b86ba2b0200fc01715ce007c01d8a2e80bb0f5c1c0403b849628044b9896f06d20f1c3c886791625007e00b8a0104722b9c0df80031c3642ec0c4835b00f2016c01d8fc70ae62be406c8ae7076a007c7e1403b95ce42ec104845700760b6c158818904ee207c589804d86ba2e2a01dc4812175007e0b6835d15b9005e0228ae7049a005c059801f08ae025a00fc04500aa3fec5894017808a020c517800300b60934587811908ae005c2ec8074802f2a1c56e83e11621003616b8a0680072d3c02d800d000600bc00b801f06d604fa00fc7b90f2a08441b590db0dd5005e0018b4f00b614ec1b285af061a2ec2001c36b000600ec24385cd0b9e001c009800d169e016c3ca801f009a02a475c827f0d9a005c02e404d8f2a0f042e685cf001a013405e8f26803f17342e78b4f00b6007c06487b9009a412200fc01f0151000e04482230076004c0068b4f00b61e5438183c1000608ac6fd82630b1607b42ea40038b9e38ac8bb85e901261bb417c903f01523c9c00140898f2a1c0c1e3400d811200343ca80fd0cd102f68ac80bc811300345a7805b0f2a0dac32583c1018242ec1a38dfb185a098c60480890fce30aa006cb4f00b603f4006863b00023c7c85087570085003602280fd169e016c3ca820900e203fc33583c70dda173450382210992098c17c8e89001a0872060c64b090902f61c48436817714fc13d40b58bd608d415f40a788aa))) (q (q (ReplayFast.packedGroup 6 0x637f8001009a115c041804506ba454c1d682310639013637f805f0002076c0424037854621b2012c025054a0a9c615402598120aa46c8402198b600ec043400b8dee089c37b800b062a02842ec400b80160094243400b8016348c2d185690dee456c2b2826b004a00846fd8d57019e0132012c0590141002e69185a30ad21bdc8ad856504d601b42c4804f00a23a74530820b0832211406e84eb02ba131c73285d9006e03dc0128047007619840054051897e37c2027cd230b4615a437b915b0aca09ac1168e0103f2081a002c57f000900ee02780031aae00ec029404f807601646fd404b80c2355a024c55b0ad617a420b404380063eda005cd57035a002a014d049005100b66fd806a805700b4579804f009214ac0158043145e051c11b836b078640441d18b1315ce040c73d81d4805b2bcc02780490a56010c5178147046e077c0018a011bf600b42a3886510d239e430b8e6d00cd00ae579804f009214ac0218a2f028e08dc0158b0502de2c4414f88ad0c6e21941a983591cf22b740d78ae7037e07540338b1320222802024c04f009228040218a2f046e2bcc001807b08da040430b8869068101260248043145e012c03e8b10809706a4024c043145e013c11b8af300562c140b7897312de14940288b13056e1e143b7886710c621940a281430f92206c4458f4700ca2c4402583b50e1a14cc5238fa3037e0e6c71a88bb153e012444b4065846e0adc43387c91e8e228c42b878503c1014657f804f15e614940158b05008628bc11b805116221af404990870f92215c0b18f4680a3013c5798525008628bc11b8003033e28046fd80510a8d013e06b804f22a62c42027c0d701021e240218a2f047e00ac5828af302de148c1d682d515ba0d6403f819500ca01c2025c79515ce0dac86d404384960da40418a0119de2c4c1df83ad0112035a015c043005633bc51740439626010c02583530086035c0158a2f010628041258089077d012e06b8b13005628bc0258aff06d21e140158a2f010628041208dfb0a9a218c270881b162232cc0278adc809700ac26f8a2e808700ac5178083140213845888a87038e01d2015c02b1402012c14f8b110006010c03ec35b150d00ae015803b0dfd012e8a9802b80562c4c06b878500962bfc26e8b110592219c3e488151146022c1ae807c811700ac58980d700962bfc26e8b110592218c40d8867114620543e48785009e01f656e8a9d0d7e2a3c8d68a86809f022c71e404b81ae00ac5898527046e0b7c0a3886710ca1f2473c81d515ce035c0a3802b162608dc0d783a315ba05b4025824303260d4c58883c300f62802015d1031622035c14f802b0a42051c253886710ca1f2473c804f15ba0d740d7901115ce28040df806715e5013e1ac804a805708dc262800315fe00ac56e80930f920244434861706ba06bc03e901115ce2c2c500804f1bf60c8c03d810503c63cba049c867059601f4585402b8d6a00ac4338091808242a2015c3590f9220540258b8d02820bac1d7802a81170bac1788a4715cd02264b9896f0cf20b4a040ce9d162501fe7e48819115901d616a8adc805b00b457940738006250a038c81d17a622b2037c58b000203da02fcfed00b3000c3b18bfb008a15fc1a340578f0e1092013c2150bb1006612c81528023448c00180110ec6016c2bf8a65154a020c0d587470ed63ce42a583fd0132006404f8f4f016a3c9a00cc05b010600640f44011802202043094011808a016c0da8013014a009c00881a70d46015c017810f14f9009e01381db00b1009e552805a8023016c0418011004e016632f8486804f163402d8059002202440da8089004e179c2d59074804f09642c68273013a45c4344818101f9004600180590b1a016c0da808900ea06840d58083015e024401387690dea022c00884df1e86355c503800300b23fac05d80a3061201ca013c05b0106024405780590b1a06d404480751756096434885f5034e3aa403f806f0c623d3c140819d22e20944259805f0a12043c0238dcb004e01c2044c2590aca022414040918006016475e80af0e961d2403940898ad61a0c3f8408183b6000c3a58749011e1a8c0d580728023004435b407f8c6a0114009858d1d5218543188ff280af0114017808f034206c40d583fd0bd201dc81c8415200215642c6805700fe070c04487f904c20202044c1510af101fe02280570bd20ff420a9039011e06840d881ab011207443fc830f00fe2eb47b881510af2136a044ca8900060114130808798b2314203bc077010e40e203bc04500ee02a2043c0450c5a01e4337408180063152020c04108ea1b4203ec7150a5e123a00bc1e5002d01e62bf848680eb026c88c407193ce2aa43f58aa704821c2c095406f9d521a22035c4871aad01a63e5834a80c337ec7d789e880bb12bc227401b9ac232246af8cd11122355400d8c54809b04ec005404788ae37ec5218a06808711d402888b0808301140c3403fa31600ee000836b010601141a9835d03d6016c00185d9007632e471089428077020c0228a1915122a1c11f80468073000c6ab40378dee02942ec403184162edc06b402d8172035a013c5c915e90086010831f0d3e152a012c80307c5007e21b8086803b0f1c7398c52802f2ccc720400d990a000e00b80030f2a003431e8209003a29e43268e730b5e) (ReplayFast.packedGroup 5 0x41e4801f069e003c5de40099c7a16bc2754007800e000c016857f00ba13aa003ce3d000600b418391aa800300041ae8bf700b6001c0c38009025a0632004c00117ee001c0c3805b06ba009401640078f2e002400a802910b100061ae8e3d035e010c36b800101fa001c019879702e210d41128003006a003426e80170016009c01787fb0782349418384430035005e26e835d02e200d43cb805b035e2fdc0c2803d20920aec0118031142a0e3400b400d86ba00043cb8033000e03f40068185211a2fdc36b84ed006e004e112803b00261c74010403786ba00cc0b8886d0a7a3762006c00d0b6e0d745fb86d70002016c00380330f2e00f40b88225006a412401884ed016e0112018d017008612c4215400d8b6e0d7471e8bf7144e0004019803d02e200d4824805b202e00dc00684b10fe5003606b85b715de14f4022814706160c1400682ab00610116436853d02bd00be017806e8013002421c4043801200fe001802c807b002408a4021894a1ee40aa80688027004c010401f803e0982003c01f000d00ee0098560806b007c0674013803e004a011c023215e1dc4438402f803e00bc047402d803e00b2017cd43007a00bc6a18003003e01e40254033875e01648b5402b8012183200bc0090c7a05dc3a787f30de6457c3b380d1002d00862b085ef014d00060008486803f01140018001030e355a00cc57f09f1005657680fd007100463338009808a004c004801108ae2bb402480150fda006200ac01108ae0024576862d008a011c0738013009200ec305878f0e2a007c00a822500ee09d200fc0091fd6011400980490c5a182c38a87a1020d006600480428023004400180090582355a004c03b0012004431680190076161c32d801f0236179c17c80690f7202a200cc03b0032412405440198c5a00ac0228013007617d415980ed01d23f342f584d7099e0f7c3dc834d0066197c166822504a205541c5858f0b1a02b41fa8003006a04fc2858a890042098400c8e74806700ec44f402b808a004c01d860b005618b40088135015100ae01d8009a2ba004405440018002023400483af00010026041802b000200ec3ac81db00123dd4031402ba0220002004c19f0003000c0008457008a00ac06b823b00122a2c126843103d62c5456885c50509002600483a3007d0026001800101ae115c6b58869111e0114015878b00660e6c296824d001100ce022802b08ae29ec126843103d62ba402b8ac28013115c6b58865111639e4431881b10d6149c11d81db01de0ed4167881f00aa1c340df81d5148e02cc04a8ea30066049c08b80bf01aa1ebc3d287f7023e2ebc58d83310011)) (q (ReplayFast.packedGroup 2 0x2400186eb000a351a006c0090001002e00c8073002a110c0084009802a017c02080390886000c00c8942800f010401c400586a61282000c003005a00043cb802a800300fc002803f002a18b43cb8033000e002c0018043003a15fc8d5817109f2088401a8009068a0f44009822509d603dc276877d0ff6) (ReplayFast.packedGroup 1 0x3005a016400c80a9002a00140008396800b006400480a9002a00142218006800b002c0068eb9002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26056 : (runProg 6 (evenMask 217) (s26056,get4 s26056 0) p26056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h48 h84 h86 h88 h90 h96 h98 h100 h102 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26056 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z717,(R (R Z4796 u22 22) u86 86),Z717,Z717⟩,⟨Z1879,(R Z6803 u88 88),Z1879,Z1879⟩,(R Z2776 u22 22)⟩,⟨⟨Z162,Z3811,Z162,Z162⟩,⟨(R Z967 u84 84),(R (R (R Z5201 u22 22) u84 84) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z7058 u34 34) u98 98),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u113 Z2946 113)⟩,⟨⟨Z376,(R Z4088 u102 102),Z376,Z376⟩,⟨(R u90 Z1317 90),(R (R Z5401 u22 22) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2329,(R Z7308 u88 88),Z2329,Z2329⟩,(R u108 Z3116 108)⟩,⟨⟨(R u79 Z555 79),Z4320,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R Z6388 u88 88),Z1471,Z1471⟩,⟨(R u49 Z2546 49),(R (R Z7595 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3598,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z743 79),(R (R Z4937 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1933,(R (R Z6845 u34 34) u98 98),Z1933,Z1933⟩,(R u63 Z2815 63)⟩,⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z985,(R Z5256 u84 84),Z985,Z985⟩,⟨Z2135,(R (R Z7128 u34 34) u98 98),Z2135,Z2135⟩,Z2994⟩,⟨⟨Z406,Z4172,Z406,Z406⟩,⟨(R u90 Z1335 90),Z5697,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u48 Z2361 48),(R (R Z7361 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u108 Z600 108),Z4484,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R Z6557 u34 34) u98 98),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2610 49),(R (R Z7691 u34 34) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5068 u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z2002 u47 47),Z6905,(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z2866⟩,⟨⟨(R Z272 u22 22),(R (R Z3910 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1075,(R (R Z5314 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2181,Z7181,Z2181,Z2181⟩,(R u63 Z3031 63)⟩,⟨⟨Z459,(R Z4236 u84 84),Z459,Z459⟩,⟨Z1376,Z5872,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7452 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3214⟩,⟨⟨(R u15 Z622 15),Z4638,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z6720,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u36 Z2663 36),(R (R Z7745 u34 34) u98 98),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5118 u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u36 Z2037 36),Z6975,(R u36 Z2037 36),(R u36 Z2037 36)⟩,Z2902⟩,⟨⟨(R u79 Z334 79),Z4032,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1188,(R (R Z5351 u22 22) u86 86),Z1188,Z1188⟩,⟨(R u108 Z2278 108),Z7231,(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R Z3094 u44 44)⟩,⟨⟨(R u90 Z504 90),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1424 90),Z6156,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2529 113),(R (R (R Z7530 u34 34) u88 88) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3237 63)⟩,⟨⟨Z677,Z4750,Z677,Z677⟩,⟨Z1809,Z6761,Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R (R Z7767 u34 34) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3553,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z721,(R Z4869 u102 102),Z721,Z721⟩,⟨Z1897,Z6822,Z1897,Z1897⟩,Z2781⟩,⟨⟨(R Z189 u100 100),Z3817,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z973,(R (R (R Z5206 u22 22) u84 84) u86 86),Z973,Z973⟩,⟨Z2083,(R (R (R Z7085 u34 34) u88 88) u98 98),Z2083,Z2083⟩,(R u113 Z2955 113)⟩,⟨⟨Z380,Z4104,Z380,Z380⟩,⟨(R u90 Z1321 90),(R (R Z5407 u22 22) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2342,(R Z7316 u88 88),Z2342,Z2342⟩,(R u63 Z3126 63)⟩,⟨⟨Z565,Z4348,Z565,Z565⟩,⟨Z1482,(R (R Z6456 u34 34) u98 98),Z1482,Z1482⟩,⟨(R u113 Z2569 113),(R (R Z7646 u34 34) u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z748 79),(R (R Z4944 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1940,Z6865,Z1940,Z1940⟩,(R u127 Z2834 127)⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z989,(R (R Z5284 u84 84) u102 102),Z989,Z989⟩,⟨Z2146,(R (R Z7133 u34 34) u98 98),Z2146,Z2146⟩,(R u90 Z3001 90)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4189 u22 22) u84 84) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1339 90),Z5707,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2365,Z7395,Z2365,Z2365⟩,Z3195⟩,⟨⟨Z605,Z4512,Z605,Z605⟩,⟨(R u90 Z1532 90),Z6600,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2624 113),(R (R Z7696 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z789 79),(R (R Z5073 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2009,Z6929,Z2009,Z2009⟩,Z2875⟩,⟨⟨(R Z294 u86 86),Z3980,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1145,(R (R Z5320 u22 22) u86 86),Z1145,Z1145⟩,⟨Z2204,Z7187,Z2204,Z2204⟩,(R u127 Z3049 127)⟩,⟨⟨(R Z480 u26 26),(R Z4252 u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1388 u95 95),(R (R Z6061 u34 34) u98 98),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z7505 u88 88),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,Z3220⟩,⟨⟨Z643,Z4656,Z643,Z643⟩,⟨Z1659,Z6728,Z1659,Z1659⟩,⟨(R u36 Z2667 36),(R (R Z7750 u34 34) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3434⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,⟨(R u90 Z910 90),(R Z5160 u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u48 (R u36 Z2041 36) 48),(R (R Z6992 u34 34) u98 98),(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,(R Z2909 u88 88)⟩,⟨⟨(R u79 Z343 79),Z4048,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1205 u22 22),(R (R Z5361 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z7238 u34 34) u98 98),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,Z3099⟩,⟨⟨(R u15 Z513 15),(R (R Z4290 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R Z6196 u34 34) u98 98),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R u113 Z2533 113),(R Z7562 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3248 127)⟩,⟨⟨Z691,(R Z4776 u84 84),Z691,Z691⟩,⟨(R Z1815 u100 100),Z6767,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2732 113),Z7802,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z727 15),(R (R Z4905 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1919 u102 102),(R (R Z6829 u34 34) u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z2802 u86 86) u102 102)⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3830,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z977,(R Z5220 u84 84),Z977,Z977⟩,⟨Z2108,(R (R Z7108 u34 34) u98 98),Z2108,Z2108⟩,Z2965⟩,⟨⟨Z392,(R Z4124 u84 84),Z392,Z392⟩,⟨(R u90 Z1325 90),(R (R Z5415 u22 22) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2348,Z7340,Z2348,Z2348⟩,(R u127 Z3151 127)⟩,⟨⟨Z579,Z4368,Z579,Z579⟩,⟨(R Z1495 u95 95),Z6520,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2576 113),Z7670,(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z755 79),(R (R Z4950 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1948,Z6879,Z1948,Z1948⟩,(R u127 Z2846 127)⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1023,(R Z5293 u84 84),Z1023,Z1023⟩,⟨(R u108 Z2163 108),Z7155,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u90 Z3007 90)⟩,⟨⟨(R u65 Z437 65),(R Z4196 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1357,(R Z5808 u102 102),Z1357,Z1357⟩,⟨Z2381,(R (R Z7434 u34 34) u98 98),Z2381,Z2381⟩,Z3200⟩,⟨⟨(R u108 Z609 108),(R Z4604 u102 102),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u96 Z1542 96),Z6696,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2635 113),(R (R Z7735 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5080 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2027,(R Z6947 u88 88),Z2027,Z2027⟩,Z2883⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z3987 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1168,(R (R Z5326 u22 22) u86 86),Z1168,Z1168⟩,⟨(R u108 Z2218 108),(R (R (R Z7205 u34 34) u88 88) u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z485 u26 26),(R (R Z4261 u22 22) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1393 u95 95),(R Z6116 u88 88),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2511 49),(R Z7518 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3224⟩,⟨⟨(R u79 Z648 79),Z4688,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6744,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u100 100),(R (R Z7755 u34 34) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3456⟩⟩,⟨⟨⟨Z152,Z3765,Z152,Z152⟩,⟨Z940,Z5186,Z940,Z940⟩,⟨(R u48 Z2045 48),(R (R Z6997 u34 34) u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u49 Z2920 49)⟩,⟨⟨Z356,(R (R Z4057 u22 22) u86 86),Z356,Z356⟩,⟨(R u90 Z1262 90),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2300,(R (R Z7250 u34 34) u98 98),Z2300,Z2300⟩,(R u108 Z3107 108)⟩,⟨⟨(R u15 Z524 15),(R (R Z4302 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,(R (R Z6256 u34 34) u98 98),Z1447,Z1447⟩,⟨(R u113 Z2537 113),Z7574,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3253 127)⟩,⟨⟨Z695,(R (R Z4784 u22 22) u86 86),Z695,Z695⟩,⟨(R u36 Z1828 36),Z6776,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2744 113),Z7830,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z735 15),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1926,(R (R Z6840 u34 34) u98 98),Z1926,Z1926⟩,Z2806⟩,⟨⟨(R u1 Z206 1),Z3845,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z981,(R Z5242 u84 84),Z981,Z981⟩,⟨Z2130,Z7120,Z2130,Z2130⟩,(R Z2987 u26 26)⟩,⟨⟨(R Z402 u88 88),Z4140,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1329 90),Z5507,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u48 Z2352 48),(R (R Z7355 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z591 u44 44),Z4452,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1500,(R (R Z6540 u34 34) u98 98),Z1500,Z1500⟩,⟨(R u49 Z2596 49),Z7686,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z760 15),Z5055,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1983,(R Z6887 u88 88),Z1983,Z1983⟩,(R u127 Z2852 127)⟩,⟨⟨Z262,Z3885,Z262,Z262⟩,⟨Z1064,(R Z5304 u84 84),Z1064,Z1064⟩,⟨Z2169,Z7170,Z2169,Z2169⟩,Z3018⟩,⟨⟨(R u65 Z449 65),(R (R Z4220 u84 84) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R Z5816 u102 102),Z1366,Z1366⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7447 u34 34) u98 98),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3209⟩,⟨⟨Z618,(R Z4620 u102 102),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6714,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,(R (R Z7740 u34 34) u98 98),Z2652,Z2652⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5085 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u48 Z2032 48),(R Z6956 u88 88),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2891⟩,⟨⟨(R u15 Z309 15),(R Z4016 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5345 u22 22) u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2229,(R Z7213 u88 88),Z2229,Z2229⟩,Z3068⟩,⟨⟨Z496,(R (R Z4266 u22 22) u86 86),Z496,Z496⟩,⟨Z1404,Z6136,Z1404,Z1404⟩,⟨(R u113 Z2525 113),(R (R (R Z7525 u34 34) u88 88) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3228⟩,⟨⟨(R u79 Z659 79),Z4708,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1770 36),Z6752,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z7763 u34 34) u98 98),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3465⟩⟩,⟨⟨⟨Z158,Z3773,Z158,Z158⟩,⟨Z963,(R (R (R Z5195 u22 22) u84 84) u86 86),Z963,Z963⟩,⟨(R u48 Z2050 48),Z7018,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u49 Z2930 49)⟩,⟨⟨Z369,Z4064,Z369,Z369⟩,⟨(R u90 Z1268 90),(R (R Z5394 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2319 u47 47),Z7275,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3112⟩,⟨⟨(R u79 Z544 79),(R (R Z4308 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1456,(R Z6360 u88 88),Z1456,Z1456⟩,⟨Z2541,(R (R Z7590 u34 34) u98 98),Z2541,Z2541⟩,(R u127 Z3258 127)⟩,⟨⟨Z708,(R (R Z4791 u22 22) u86 86),Z708,Z708⟩,⟨Z1871,(R Z6795 u88 88),Z1871,Z1871⟩,Z2767,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z718,(R (R Z4797 u22 22) u86 86),Z718,Z718⟩,⟨Z1880,(R Z6805 u88 88),Z1880,Z1880⟩,(R Z2777 u22 22)⟩,⟨⟨Z172,Z3813,Z172,Z172⟩,⟨Z969,(R (R (R Z5202 u22 22) u84 84) u86 86),Z969,Z969⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z7072 u34 34) u98 98),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u113 Z2947 113)⟩,⟨⟨Z377,Z4092,Z377,Z377⟩,⟨(R u90 Z1318 90),(R (R Z5402 u22 22) u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2330,(R Z7309 u88 88),Z2330,Z2330⟩,(R u108 Z3117 108)⟩,⟨⟨(R u79 Z556 79),Z4324,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,(R Z6396 u88 88),Z1478,Z1478⟩,⟨(R u49 Z2548 49),(R (R Z7596 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3601,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z744 79),(R (R Z4939 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1934,(R (R Z6846 u34 34) u98 98),Z1934,Z1934⟩,(R u63 Z2821 63)⟩,⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z986,(R Z5257 u84 84),Z986,Z986⟩,⟨Z2136,(R (R Z7129 u34 34) u98 98),Z2136,Z2136⟩,(R u90 Z2995 90)⟩,⟨⟨(R u1 Z408 1),Z4180,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1336 90),Z5699,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u48 Z2362 48),Z7374,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3175⟩,⟨⟨(R u108 Z601 108),Z4492,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z6560 u34 34) u98 98),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u113 Z2621 113),(R (R Z7693 u34 34) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z785 79),(R Z5070 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2004,Z6916,Z2004,Z2004⟩,Z2870⟩,⟨⟨(R Z273 u22 22),Z3922,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1129,(R (R Z5315 u22 22) u86 86),Z1129,Z1129⟩,⟨(R Z2187 u98 98),Z7184,(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u63 Z3036 63)⟩,⟨⟨Z460,(R Z4242 u84 84),Z460,Z460⟩,⟨Z1381,(R (R Z5992 u34 34) u98 98),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7471,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3215⟩,⟨⟨(R u15 Z632 15),Z4640,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z6721 u34 34) u98 98),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u36 Z2664 36),(R (R Z7746 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z887 u22 22),Z5124,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u48 Z2038 48),Z6978,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2906⟩,⟨⟨(R u79 Z335 79),Z4038,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1189,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1189,Z1189⟩,⟨(R u108 Z2284 108),Z7234,(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R Z3095 u44 44)⟩,⟨⟨(R u90 Z505 90),(R (R Z4282 u22 22) u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u96 Z1426 96),Z6164,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2530 113),(R Z7548 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3238 63)⟩,⟨⟨Z688,(R (R Z4752 u22 22) u86 86),Z688,Z688⟩,⟨(R Z1812 u100 100),Z6762,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z7768 u34 34) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z722,(R Z4873 u102 102),Z722,Z722⟩,⟨Z1911,Z6825,Z1911,Z1911⟩,Z2790⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3823,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z974,(R (R (R Z5207 u22 22) u84 84) u86 86),Z974,Z974⟩,⟨Z2084,(R Z7091 u88 88),Z2084,Z2084⟩,(R u113 Z2956 113)⟩,⟨⟨Z383,Z4112,Z383,Z383⟩,⟨(R u90 Z1322 90),(R (R Z5409 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2343,(R Z7317 u88 88),Z2343,Z2343⟩,(R u63 Z3127 63)⟩,⟨⟨Z567,Z4352,Z567,Z567⟩,⟨Z1491,Z6480,Z1491,Z1491⟩,⟨(R u113 Z2571 113),(R (R Z7649 u34 34) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R u79 Z750 79),(R (R Z4945 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1944,Z6866,Z1944,Z1944⟩,(R u127 Z2837 127)⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z990,(R Z5285 u84 84),Z990,Z990⟩,⟨Z2155,(R (R Z7134 u34 34) u98 98),Z2155,Z2155⟩,Z3002⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1340 90),(R Z5793 u102 102),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2366,Z7396,Z2366,Z2366⟩,Z3196⟩,⟨⟨(R u108 Z606 108),(R Z4592 u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u90 Z1533 90),Z6628,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2632 113),Z7727,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z5075 u22 22) u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2016,(R Z6932 u88 88),Z2016,Z2016⟩,Z2877⟩,⟨⟨(R Z295 u102 102),(R Z3982 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1148,(R (R Z5321 u22 22) u86 86),Z1148,Z1148⟩,⟨(R (R Z2212 u44 44) u47 47),Z7200,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u127 Z3050 127)⟩,⟨⟨(R Z482 u26 26),(R (R Z4254 u22 22) u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1389 u95 95),(R (R Z6064 u34 34) u98 98),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z7508 u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3221⟩,⟨⟨(R u79 Z645 79),Z4664,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6730,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,(R (R Z7751 u34 34) u98 98),Z2669,Z2669⟩,Z3437⟩⟩,⟨⟨⟨Z146,Z3762,Z146,Z146⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5164 u102 102),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u36 Z2042 36),(R (R Z6993 u34 34) u98 98),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R Z2910 u88 88)⟩,⟨⟨(R u79 Z344 79),Z4052,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,(R (R Z5362 u22 22) u86 86),Z1235,Z1235⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z7245,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u15 Z517 15),(R (R Z4292 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6204,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u113 Z2534 113),(R Z7564 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3249 127)⟩,⟨⟨Z692,(R Z4781 u84 84),Z692,Z692⟩,⟨Z1817,(R (R Z6769 u34 34) u98 98),Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z7813,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z728 15),Z4909,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1920 u102 102),Z6835,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2803 u86 86) u102 102)⟩,⟨⟨Z194,Z3831,Z194,Z194⟩,⟨Z978,(R Z5235 u84 84),Z978,Z978⟩,⟨Z2110,Z7114,Z2110,Z2110⟩,Z2966⟩,⟨⟨Z394,(R (R Z4126 u22 22) u86 86),Z394,Z394⟩,⟨(R u90 Z1326 90),(R (R Z5416 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u48 Z2349 48),(R (R Z7343 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z587 u44 44),(R Z4436 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1496 u95 95),Z6528,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2593 u98 98),Z7682,(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4951 u22 22) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1950 u34 34),Z6881,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u127 Z2847 127)⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R Z1046 u22 22),(R Z5295 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2165 108),Z7156,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u90 Z3009 90)⟩,⟨⟨(R u65 Z441 65),(R Z4202 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1362,(R Z5809 u102 102),Z1362,Z1362⟩,⟨(R (R Z2395 u102 102) u112 112),Z7436,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3201⟩,⟨⟨(R u108 Z610 108),(R Z4612 u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u90 Z1545 90),Z6700,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2636 113),(R (R Z7737 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5081 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2028,(R Z6948 u88 88),Z2028,Z2028⟩,Z2884⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z3988 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1171,(R (R Z5340 u22 22) u86 86),Z1171,Z1171⟩,⟨(R u108 Z2219 108),(R Z7208 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3061 127)⟩,⟨⟨Z486,(R (R Z4262 u22 22) u86 86),Z486,Z486⟩,⟨Z1394,Z6120,Z1394,Z1394⟩,⟨(R u49 Z2515 49),(R (R (R Z7522 u34 34) u88 88) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3225⟩,⟨⟨(R u79 Z656 79),Z4692,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6745,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2695 u84 84),(R (R Z7756 u34 34) u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3458⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3767,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z941,Z5190,Z941,Z941⟩,⟨(R u48 (R u36 Z2047 36) 48),(R (R Z6998 u34 34) u98 98),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,(R u49 Z2921 49)⟩,⟨⟨Z359,(R (R Z4058 u22 22) u86 86),Z359,Z359⟩,⟨(R u90 Z1264 90),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2312,(R (R Z7254 u34 34) u98 98),Z2312,Z2312⟩,Z3108⟩,⟨⟨(R u15 Z531 15),(R (R Z4303 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,Z6292,Z1452,Z1452⟩,⟨(R u113 Z2538 113),(R (R Z7578 u34 34) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3254 127)⟩,⟨⟨Z702,(R (R Z4786 u22 22) u86 86),Z702,Z702⟩,⟨(R u36 Z1837 36),Z6778,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2745 113),Z7849,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z736 15),(R Z4929 u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1927,(R (R Z6841 u34 34) u98 98),Z1927,Z1927⟩,(R u63 Z2808 63)⟩,⟨⟨(R u1 Z207 1),Z3847,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z982,(R Z5244 u84 84),Z982,Z982⟩,⟨Z2131,Z7122,Z2131,Z2131⟩,(R Z2989 u26 26)⟩,⟨⟨(R Z403 u88 88),Z4144,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1331 90),(R Z5589 u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2353,(R (R Z7356 u34 34) u98 98),Z2353,Z2353⟩,(R u127 Z3163 127)⟩,⟨⟨Z593,Z4460,Z593,Z593⟩,⟨Z1510,(R (R Z6544 u34 34) u98 98),Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R (R Z7688 u34 34) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1989,(R (R Z6891 u34 34) u98 98),Z1989,Z1989⟩,Z2855⟩,⟨⟨(R Z268 u22 22),Z3886,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1071 u86 86),(R Z5310 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2174 108),(R Z7174 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 Z3023 63)⟩,⟨⟨(R u65 Z450 65),(R Z4224 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,Z5845,Z1369,Z1369⟩,⟨(R Z2399 u102 102),(R (R Z7449 u34 34) u98 98),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3211⟩,⟨⟨(R u15 Z619 15),Z4624,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 Z1644 96),Z6715,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2654,(R (R Z7741 u34 34) u98 98),Z2654,Z2654⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5086 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2033,(R Z6957 u88 88),Z2033,Z2033⟩,Z2896⟩,⟨⟨(R u15 Z320 15),Z4018,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5346 u22 22) u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2241,(R Z7214 u88 88),Z2241,Z2241⟩,Z3071⟩,⟨⟨(R u90 Z497 90),(R (R Z4268 u22 22) u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1414,Z6140,Z1414,Z1414⟩,⟨(R u113 Z2526 113),(R (R (R Z7527 u34 34) u88 88) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3229⟩,⟨⟨(R u79 Z660 79),Z4724,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1771 36),(R (R Z6754 u34 34) u98 98),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z7764 u34 34) u98 98),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3467⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3774,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z964 u84 84),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2066,Z7020,Z2066,Z2066⟩,(R u49 Z2932 49)⟩,⟨⟨Z370,Z4072,Z370,Z370⟩,⟨Z1287,(R (R Z5395 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2326,Z7287,Z2326,Z2326⟩,(R u108 Z3113 108)⟩,⟨⟨(R u79 Z545 79),(R (R Z4310 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1466,(R (R (R Z6364 u34 34) u88 88) u98 98),Z1466,Z1466⟩,⟨(R u49 Z2542 49),(R (R Z7591 u34 34) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3260 127)⟩,⟨⟨Z712,(R (R Z4792 u22 22) u86 86),Z712,Z712⟩,⟨Z1873,(R (R (R Z6796 u34 34) u88 88) u98 98),Z1873,Z1873⟩,Z2770,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z719,(R (R Z4798 u22 22) u86 86),Z719,Z719⟩,⟨Z1891,(R (R Z6808 u34 34) u98 98),Z1891,Z1891⟩,(R Z2778 u22 22)⟩,⟨⟨Z178,Z3814,Z178,Z178⟩,⟨Z971,(R (R (R Z5203 u22 22) u84 84) u86 86),Z971,Z971⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7083 u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u113 Z2952 113)⟩,⟨⟨Z378,Z4098,Z378,Z378⟩,⟨(R u90 Z1319 90),(R (R Z5405 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2338,(R (R (R Z7310 u34 34) u88 88) u98 98),Z2338,Z2338⟩,Z3119⟩,⟨⟨(R u79 Z557 79),(R Z4336 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,(R Z6400 u88 88),Z1480,Z1480⟩,⟨(R u49 Z2550 49),(R (R Z7643 u34 34) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z746 79),(R (R Z4940 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1938,(R (R Z6847 u34 34) u98 98),Z1938,Z1938⟩,(R u63 Z2824 63)⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z987,(R (R Z5277 u84 84) u102 102),Z987,Z987⟩,⟨Z2142,(R (R Z7130 u34 34) u98 98),Z2142,Z2142⟩,Z2997⟩,⟨⟨(R u1 Z411 1),Z4184,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1337 90),Z5705,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u48 Z2363 48),Z7380,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3177⟩,⟨⟨Z602,Z4496,Z602,Z602⟩,⟨(R u96 Z1529 96),(R (R Z6564 u34 34) u98 98),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2622 113),(R (R Z7694 u34 34) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3327⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3684,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u79 Z786 79),(R Z5071 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2006,(R (R Z6922 u34 34) u98 98),Z2006,Z2006⟩,Z2871⟩,⟨⟨Z275,Z3974,Z275,Z275⟩,⟨Z1130,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1130,Z1130⟩,⟨Z2189,Z7185,Z2189,Z2189⟩,(R u63 Z3037 63)⟩,⟨⟨Z470,(R Z4244 u84 84),Z470,Z470⟩,⟨Z1382,Z6008,Z1382,Z1382⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R (R (R Z7491 u34 34) u88 88) u98 98),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,Z3217⟩,⟨⟨(R u15 Z633 15),Z4644,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z6724,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨Z2665,(R (R Z7747 u34 34) u98 98),Z2665,Z2665⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z888 u26 26),Z5137,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u48 Z2039 48),(R (R Z6982 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2907 u88 88)⟩,⟨⟨(R u79 Z340 79),Z4040,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1192,(R (R Z5355 u22 22) u86 86),Z1192,Z1192⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z7235,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,(R Z3096 u44 44)⟩,⟨⟨Z507,(R (R Z4284 u22 22) u86 86),Z507,Z507⟩,⟨(R u96 Z1427 96),Z6168,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2531 113),(R Z7550 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3241 63)⟩,⟨⟨Z689,(R (R (R Z4768 u22 22) u84 84) u86 86),Z689,Z689⟩,⟨(R Z1813 u100 100),Z6763,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2727 113),Z7799,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z723,(R Z4874 u102 102),Z723,Z723⟩,⟨Z1912,Z6826,Z1912,Z1912⟩,(R Z2800 u102 102)⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3828,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z975,(R Z5215 u84 84),Z975,Z975⟩,⟨Z2086,(R (R Z7097 u34 34) u98 98),Z2086,Z2086⟩,(R u113 Z2958 113)⟩,⟨⟨Z386,Z4116,Z386,Z386⟩,⟨(R u90 Z1323 90),(R (R Z5410 u22 22) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2345,(R (R Z7322 u34 34) u98 98),Z2345,Z2345⟩,(R u63 Z3128 63)⟩,⟨⟨Z568,Z4360,Z568,Z568⟩,⟨Z1493,Z6488,Z1493,Z1493⟩,⟨(R u113 Z2572 113),(R (R Z7650 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z751 79),(R (R Z4946 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1945 u34 34),Z6867,(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u127 Z2840 127)⟩,⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z994,(R Z5289 u84 84),Z994,Z994⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z7135 u34 34) u98 98),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,(R u90 Z3004 90)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R Z5795 u102 102),Z1341,Z1341⟩,⟨Z2368,(R (R (R Z7401 u34 34) u88 88) u98 98),Z2368,Z2368⟩,Z3197⟩,⟨⟨(R u108 Z607 108),(R Z4596 u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u96 (R u90 Z1538 90) 96),Z6632,(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨(R u113 Z2633 113),(R (R Z7733 u34 34) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z5076 u22 22) u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2024,(R (R Z6936 u34 34) u98 98),Z2024,Z2024⟩,Z2878⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z3984 u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1153,(R (R Z5324 u22 22) u86 86),Z1153,Z1153⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z7203 u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u127 Z3051 127)⟩,⟨⟨(R Z483 u26 26),(R (R Z4255 u22 22) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1390 u95 95),Z6108,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R Z7509 u88 88),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,Z3222⟩,⟨⟨(R u79 Z646 79),Z4676,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6737,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,(R (R Z7752 u34 34) u98 98),Z2678,Z2678⟩,Z3446⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3763,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z917,Z5173,Z917,Z917⟩,⟨(R u36 Z2043 36),(R (R Z6994 u34 34) u98 98),(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R Z2911 u88 88)⟩,⟨⟨(R u79 Z346 79),(R Z4054 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1259 u26 26),(R (R (R Z5382 u22 22) u86 86) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z7246,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u15 Z518 15),(R (R Z4296 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1436 90),Z6212,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2535 113),(R Z7565 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3250 127)⟩,⟨⟨Z693,(R Z4782 u84 84),Z693,Z693⟩,⟨(R u36 Z1824 36),Z6772,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2738 113),Z7816,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z731 15),(R Z4912 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1922 u102 102),Z6836,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R Z2804 u86 86) u102 102)⟩,⟨⟨(R u1 Z200 1),Z3832,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z979,(R (R Z5238 u84 84) u102 102),Z979,Z979⟩,⟨Z2112,(R (R Z7118 u34 34) u98 98),Z2112,Z2112⟩,Z2976⟩,⟨⟨Z397,(R (R Z4128 u22 22) u86 86),Z397,Z397⟩,⟨(R u90 Z1327 90),(R (R Z5417 u22 22) u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u48 Z2350 48),Z7344,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z588 u44 44),Z4440,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1497 u95 95),Z6532,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2594,Z7683,Z2594,Z2594⟩,(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,Z4965,Z758,Z758⟩,⟨Z1977,Z6882,Z1977,Z1977⟩,(R u127 Z2849 127)⟩,⟨⟨Z249,Z3881,Z249,Z249⟩,⟨(R Z1048 u22 22),(R Z5296 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2166 108),Z7159,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u90 Z3010 90)⟩,⟨⟨(R u65 Z446 65),(R Z4204 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,(R Z5810 u102 102),Z1363,Z1363⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z7444 u34 34) u98 98),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3203⟩,⟨⟨(R u108 Z611 108),(R Z4616 u102 102),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6712,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,(R (R Z7738 u34 34) u98 98),Z2645,Z2645⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5082 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R (R (R Z6949 u34 34) u88 88) u98 98),Z2029,Z2029⟩,Z2886⟩,⟨⟨Z300,Z3992,Z300,Z300⟩,⟨Z1174,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1174,Z1174⟩,⟨(R u108 Z2223 108),(R Z7211 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u90 Z488 90),(R (R Z4263 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1402,Z6125,Z1402,Z1402⟩,⟨(R u49 Z2519 49),(R (R (R Z7523 u34 34) u88 88) u98 98),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3226⟩,⟨⟨(R u79 Z657 79),Z4700,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6748,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7757 u34 34) u98 98),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3460⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3769,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z960,Z5192,Z960,Z960⟩,⟨(R u48 (R u36 Z2048 36) 48),(R (R Z6999 u34 34) u98 98),(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,(R u49 Z2926 49)⟩,⟨⟨Z365,(R (R Z4059 u22 22) u86 86),Z365,Z365⟩,⟨(R u90 Z1265 90),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2313,(R (R Z7255 u34 34) u98 98),Z2313,Z2313⟩,(R u108 Z3109 108)⟩,⟨⟨(R u79 Z539 79),(R (R Z4304 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1453,(R (R Z6312 u34 34) u98 98),Z1453,Z1453⟩,⟨(R u113 Z2539 113),(R (R Z7588 u34 34) u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u127 Z3255 127)⟩,⟨⟨Z705,(R (R Z4787 u22 22) u86 86),Z705,Z705⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z6783 u34 34) u98 98),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2753,Z7851,Z2753,Z2753⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4931 u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1928,(R (R Z6842 u34 34) u98 98),Z1928,Z1928⟩,(R u63 Z2811 63)⟩,⟨⟨(R u1 Z212 1),Z3848,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z983,(R (R Z5249 u84 84) u102 102),Z983,Z983⟩,⟨Z2133,Z7124,Z2133,Z2133⟩,(R Z2990 u26 26)⟩,⟨⟨(R Z404 u88 88),Z4160,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1332 90),Z5595,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u48 Z2359 48),(R (R Z7359 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u108 Z595 108),Z4464,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R Z6548 u34 34) u98 98),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2598 49),(R (R Z7689 u34 34) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z763 15),(R Z5060 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,Z6898,Z1990,Z1990⟩,Z2859⟩,⟨⟨Z269,Z3902,Z269,Z269⟩,⟨(R Z1072 u86 86),(R Z5311 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2175 108),Z7176,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z452 65),(R Z4228 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,Z5867,Z1371,Z1371⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z7450 u34 34) u98 98),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3212⟩,⟨⟨(R u15 Z620 15),Z4628,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 Z1645 96),(R Z6717 u88 88),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2658,(R (R Z7742 u34 34) u98 98),Z2658,Z2658⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5087 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u48 (R u36 Z2035 36) 48),(R Z6958 u88 88),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,Z2897⟩,⟨⟨(R u79 Z328 79),Z4020,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5349 u22 22) u86 86),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2271 108),(R (R Z7217 u34 34) u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3086⟩,⟨⟨Z498,(R (R (R Z4277 u22 22) u86 86) u102 102),Z498,Z498⟩,⟨(R u96 (R u90 Z1421 90) 96),Z6144,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u113 Z2527 113),(R (R (R Z7528 u34 34) u88 88) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3233 63)⟩,⟨⟨Z669,Z4732,Z669,Z669⟩,⟨Z1791,Z6757,Z1791,Z1791⟩,⟨Z2700,(R (R Z7765 u34 34) u98 98),Z2700,Z2700⟩,Z3488⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3794,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z965 u84 84),(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z7031,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,(R u113 Z2940 113)⟩,⟨⟨Z372,Z4076,Z372,Z372⟩,⟨(R u90 Z1315 90),(R (R Z5396 u22 22) u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2327,Z7290,Z2327,Z2327⟩,(R u108 Z3114 108)⟩,⟨⟨(R u79 Z550 79),(R (R Z4311 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1468,(R Z6372 u88 88),Z1468,Z1468⟩,⟨(R u49 Z2543 49),(R (R Z7593 u34 34) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z715,(R (R Z4793 u22 22) u86 86),Z715,Z715⟩,⟨Z1874,(R Z6799 u88 88),Z1874,Z1874⟩,Z2774,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z720,(R Z4868 u102 102),Z720,Z720⟩,⟨Z1894,(R (R Z6819 u34 34) u98 98),Z1894,Z1894⟩,(R Z2779 u22 22)⟩,⟨⟨(R Z188 u84 84),Z3816,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z972,(R (R (R Z5205 u22 22) u84 84) u86 86),Z972,Z972⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z7084 u88 88),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,(R u113 Z2953 113)⟩,⟨⟨Z379,Z4100,Z379,Z379⟩,⟨(R u90 Z1320 90),(R (R Z5406 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2339,(R Z7313 u88 88),Z2339,Z2339⟩,Z3124⟩,⟨⟨Z562,Z4340,Z562,Z562⟩,⟨Z1481,(R (R Z6412 u34 34) u98 98),Z1481,Z1481⟩,⟨(R u113 Z2568 113),(R (R Z7645 u34 34) u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z747 79),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1939,Z6862,Z1939,Z1939⟩,(R u63 Z2826 63)⟩,⟨⟨(R u65 Z227 65),Z3863,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z988,(R (R Z5280 u84 84) u102 102),Z988,Z988⟩,⟨Z2143,(R (R Z7131 u34 34) u98 98),Z2143,Z2143⟩,(R u90 Z2998 90)⟩,⟨⟨(R u1 Z414 1),Z4188,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1338 90),Z5706,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u48 Z2364 48),Z7392,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3194⟩,⟨⟨(R u108 Z604 108),Z4508,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u96 Z1530 96),(R (R Z6568 u34 34) u98 98),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2623 113),(R (R Z7695 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3328⟩⟩,⟨⟨⟨Z88,Z3697,Z88,Z88⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z5072 u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2007,Z6925,Z2007,Z2007⟩,Z2872⟩,⟨⟨Z284,Z3976,Z284,Z284⟩,⟨Z1132,(R (R Z5319 u22 22) u86 86),Z1132,Z1132⟩,⟨Z2203,Z7186,Z2203,Z2203⟩,(R u127 Z3045 127)⟩,⟨⟨Z472,(R Z4248 u84 84),Z472,Z472⟩,⟨Z1387,Z6032,Z1387,Z1387⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,Z3218⟩,⟨⟨(R u15 Z634 15),Z4648,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z6727,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u36 Z2666 36),(R (R Z7748 u34 34) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3432⟩⟩,⟨⟨⟨Z139,Z3760,Z139,Z139⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5158 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2040,Z6989,Z2040,Z2040⟩,(R Z2908 u88 88)⟩,⟨⟨(R u79 Z341 79),Z4044,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1201,(R (R Z5360 u22 22) u86 86),Z1201,Z1201⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z7236,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,(R Z3097 u44 44)⟩,⟨⟨Z512,(R (R Z4288 u22 22) u86 86),Z512,Z512⟩,⟨Z1430,(R Z6180 u88 88),Z1430,Z1430⟩,⟨(R u113 Z2532 113),(R Z7561 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z690,(R (R Z4775 u84 84) u102 102),Z690,Z690⟩,⟨(R Z1814 u100 100),(R Z6765 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2731 113),Z7800,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z726 15),(R Z4875 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1918 u102 102),Z6827,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z2801 u86 86)⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3829,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z976,(R Z5219 u84 84),Z976,Z976⟩,⟨Z2107,Z7103,Z2107,Z2107⟩,Z2961⟩,⟨⟨Z390,Z4120,Z390,Z390⟩,⟨(R u90 Z1324 90),(R (R Z5411 u22 22) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2347,(R (R Z7333 u34 34) u98 98),Z2347,Z2347⟩,(R u63 Z3140 63)⟩,⟨⟨Z576,Z4364,Z576,Z576⟩,⟨(R Z1494 u95 95),(R (R Z6496 u34 34) u98 98),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2574 113),(R (R Z7651 u34 34) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z753 79),(R (R Z4949 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1946 u34 34),Z6878,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R u127 Z2841 127)⟩,⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z995,(R Z5290 u84 84),Z995,Z995⟩,⟨(R (R Z2162 u34 34) u44 44),(R (R Z7136 u34 34) u98 98),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,(R u90 Z3006 90)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4192 u22 22) u84 84) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R Z5797 u102 102),Z1343,Z1343⟩,⟨Z2380,(R (R Z7413 u34 34) u98 98),Z2380,Z2380⟩,Z3198⟩,⟨⟨Z608,(R Z4600 u102 102),Z608,Z608⟩,⟨(R u96 (R u90 Z1539 90) 96),Z6648,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u113 Z2634 113),(R (R Z7734 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3707,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2025,Z6939,Z2025,Z2025⟩,Z2880⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z3986 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1154,(R (R Z5325 u22 22) u86 86),Z1154,Z1154⟩,⟨(R u108 Z2217 108),(R Z7204 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3056 127)⟩,⟨⟨(R Z484 u26 26),(R (R Z4256 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1392 u95 95),Z6112,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2510 49),(R (R (R Z7512 u34 34) u88 88) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3223⟩,⟨⟨(R u79 Z647 79),Z4684,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6738 u34 34) u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,(R (R Z7753 u34 34) u98 98),Z2684,Z2684⟩,Z3452⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3764,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z922,Z5182,Z922,Z922⟩,⟨(R u48 Z2044 48),(R (R Z6995 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2912⟩,⟨⟨Z353,(R Z4056 u84 84),Z353,Z353⟩,⟨(R Z1260 u26 26),(R (R (R Z5383 u22 22) u86 86) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,(R (R Z7248 u34 34) u98 98),Z2295,Z2295⟩,Z3106⟩,⟨⟨(R u15 Z519 15),(R (R Z4301 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1439 96),Z6228,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2536 113),(R (R Z7568 u34 34) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3251 127)⟩,⟨⟨Z694,(R Z4783 u84 84),Z694,Z694⟩,⟨(R u36 Z1825 36),Z6775,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2743 113),Z7820,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z732 15),Z4920,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,(R (R Z6839 u34 34) u98 98),Z1923,Z1923⟩,(R (R Z2805 u86 86) u102 102)⟩,⟨⟨(R u1 Z201 1),Z3842,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z980,(R Z5239 u84 84),Z980,Z980⟩,⟨Z2116,Z7119,Z2116,Z2116⟩,Z2977⟩,⟨⟨(R Z400 u88 88),Z4132,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1328 90),Z5491,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u48 Z2351 48),(R (R Z7353 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z590 u44 44),Z4448,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1499 u95 95),(R (R Z6536 u34 34) u98 98),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2595 49),Z7685,(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z759 15),(R Z5028 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1978,Z6883,Z1978,Z1978⟩,(R u127 Z2850 127)⟩,⟨⟨Z256,Z3883,Z256,Z256⟩,⟨Z1063,(R Z5297 u84 84),Z1063,Z1063⟩,⟨Z2168,Z7167,Z2168,Z2168⟩,Z3012⟩,⟨⟨(R u65 Z447 65),(R Z4208 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R Z5815 u102 102),Z1364,Z1364⟩,⟨(R Z2397 u112 112),(R (R Z7445 u34 34) u98 98),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3208⟩,⟨⟨Z612,(R Z4617 u102 102),Z612,Z612⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6713,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,(R (R Z7739 u34 34) u98 98),Z2647,Z2647⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5083 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2030,(R Z6955 u88 88),Z2030,Z2030⟩,Z2888⟩,⟨⟨(R u15 Z308 15),Z4000,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5344 u22 22) u86 86),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2224 108),(R Z7212 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u90 Z495 90),(R (R Z4264 u22 22) u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1403,(R (R Z6132 u34 34) u98 98),Z1403,Z1403⟩,⟨(R u49 Z2524 49),(R (R (R Z7524 u34 34) u88 88) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3227⟩,⟨⟨(R u79 Z658 79),Z4704,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R Z6750 u88 88),Z1765,Z1765⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z7758 u34 34) u98 98),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3463⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3771,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z961,(R (R (R Z5193 u22 22) u84 84) u86 86),Z961,Z961⟩,⟨(R u36 Z2049 36),(R (R Z7000 u34 34) u98 98),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u49 Z2929 49)⟩,⟨⟨Z366,(R (R Z4060 u22 22) u86 86),Z366,Z366⟩,⟨(R u90 Z1267 90),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2318 u47 47),(R (R Z7256 u34 34) u98 98),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u108 Z3111 108)⟩,⟨⟨(R u79 Z543 79),(R (R Z4306 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1454,(R Z6356 u88 88),Z1454,Z1454⟩,⟨(R u113 Z2540 113),(R (R Z7589 u34 34) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3257 127)⟩,⟨⟨Z706,(R (R (R Z4790 u22 22) u86 86) u102 102),Z706,Z706⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),(R Z6794 u88 88),(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,⟨Z2756,Z7852,Z2756,Z2756⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z742 79),(R Z4934 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1932,(R (R Z6844 u34 34) u98 98),Z1932,Z1932⟩,(R u63 Z2814 63)⟩,⟨⟨(R u1 Z213 1),Z3854,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z984,(R Z5255 u84 84),Z984,Z984⟩,⟨Z2134,Z7125,Z2134,Z2134⟩,Z2992⟩,⟨⟨(R Z405 u88 88),Z4168,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1334 90),(R Z5679 u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u48 Z2360 48),(R (R Z7360 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u127 Z3165 127)⟩,⟨⟨Z599,Z4468,Z599,Z599⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z6556 u34 34) u98 98),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2608 49),(R (R Z7690 u34 34) u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R (R Z5064 u84 84) u102 102),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z2001 u47 47),Z6901,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2863⟩,⟨⟨(R Z270 u22 22),(R Z3906 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1074 u86 86),(R Z5312 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2178 108),(R (R Z7178 u34 34) u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u63 Z3025 63)⟩,⟨⟨Z455,(R Z4232 u84 84),Z455,Z455⟩,⟨Z1375,Z5868,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7451 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3213⟩,⟨⟨(R u15 Z621 15),Z4632,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z6719,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u36 Z2661 36),(R (R Z7744 u34 34) u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z864,Z5115,Z864,Z864⟩,⟨(R u36 Z2036 36),(R (R Z6961 u34 34) u98 98),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z2899⟩,⟨⟨(R u79 Z331 79),Z4028,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1181 u95 95),(R (R Z5350 u22 22) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 Z2272 108),Z7225,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u90 Z501 90),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1423 90),Z6148,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2528 113),(R (R (R Z7529 u34 34) u88 88) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3234 63)⟩,⟨⟨Z671,(R (R Z4735 u22 22) u86 86),Z671,Z671⟩,⟨Z1808,Z6760,Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R (R Z7766 u34 34) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3810,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z966 u84 84),(R (R (R Z5200 u22 22) u84 84) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z7035,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,(R u113 Z2943 113)⟩,⟨⟨Z375,(R Z4086 u102 102),Z375,Z375⟩,⟨(R u90 Z1316 90),(R (R Z5400 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2328,Z7291,Z2328,Z2328⟩,Z3115⟩,⟨⟨(R u79 Z551 79),(R (R Z4312 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R Z6380 u88 88),Z1470,Z1470⟩,⟨(R u49 Z2545 49),(R (R Z7594 u34 34) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3264⟩,⟨⟨Z716,(R (R Z4794 u22 22) u86 86),Z716,Z716⟩,⟨Z1875,(R Z6802 u88 88),Z1875,Z1875⟩,(R Z2775 u22 22),Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26056 ok26056)
