import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 11945787428) (lf 57349)) (node (lf 188431) (lf 123156242071648) (lf 188431) (lf 188431)) (node (lf 129206509478091) (lf 15033172014) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040960235) (lf 122608834625572) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205143287027277830) (lf 3424633) (lf 108863597101106) (lf 9740205143287027277830)) (node (lf 12550758539) (lf 810733705034432536) (lf 12550758539) (lf 12550758539)) (node (lf 981902380672499858) (lf 100063880151094) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 1044940129527726140) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 819744752848519196) (lf 111063828348996) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 109961363914776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 8265060189303468556360) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 846758097832804360) (lf 2105583) (lf 2105583))) (node (node (lf 87971199107220) (lf 12483584058) (lf 87971199107220) (lf 87971199107220)) (node (lf 1630403) (lf 1116978477548437532) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 107758515421192) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 882782497342423052) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597573) (lf 3473751) (lf 990899676335603748) (lf 1597573)) (node (lf 8191210140627507527822) (lf 83570400100368) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 42336231399437) (lf 102266661503034) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144652) (lf 1004410480183771174) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476787339) (lf 3506559) (lf 972880879511109688) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 83567179055128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804250415303) (lf 1116992771468492854) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 1044942878508122180) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243008891726479364) (lf 107214597963822) (lf 8707908145663846449220) (lf 1243008891726479364)) (node (lf 67623924949019) (lf 123155503644696) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725987057693) (lf 119860458373196) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 107756703383560) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 10939662400) (lf 10537361547) (lf 10537361547)) (node (lf 47834058006599) (lf 7896134290838605381660) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 860280996711710732) (lf 7315693605) (lf 7315693605)) (node (lf 3260715) (lf 8560172032700990390284) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 882796790993584166) (lf 2483134469)) (node (lf 1335331) (lf 12080119824) (lf 1335331) (lf 1335331)) (node (lf 130305886822541) (lf 13423247432) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943823) (lf 14966669354) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474236461060) (lf 107214866432016) (lf 15570108472) (lf 9887797112474236461060)) (node (lf 133602945163411) (lf 98966247964696) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769417) (lf 12483264570) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018073) (lf 13556768842) (lf 17249018073) (lf 17249018073))) (node (node (lf 5838675991) (lf 109964250480712) (lf 8707809069770579001418) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 837755296490569756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 123159664394326) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 1044942872669356040) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 13826023502) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 85770229383196) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1044957718492545036) (lf 16577798375) (lf 16577798375)) (node (lf 3178809) (lf 8560262104693537964044) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208351879) (lf 3539307) (lf 103365502009386) (lf 11208351879)) (node (lf 10846928735012479320070) (lf 524304) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1071978770998051014) (lf 16644472952) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056435) (lf 108864469516344) (lf 2056435) (lf 2056435))) (node (node (lf 3154239495) (lf 819744752580083736) (lf 8117477222917199183932) (lf 3154239495)) (node (lf 31339772698647) (lf 7527109335172172431384) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903761928345) (lf 1117005965339246656) (lf 136903761928345) (lf 136903761928345)) (node (lf 1130536563082215610) (lf 15571083368) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 13745439023113) (lf 837769597188259894) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 98966516498460) (lf 516155) (lf 516155)) (node (lf 1013431976714764448) (lf 1117015860944175200) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375377) (lf 1062968266563715080) (lf 3375377) (lf 3375377))) (node (node (lf 121506840682645) (lf 1335408) (lf 121506840682645) (lf 121506840682645)) (node (lf 118760746303684) (lf 12482723886) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196226605860044872) (lf 990896931314827284) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3547567) (lf 107762072190996) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548869) (lf 3408207) (lf 108856349229092) (lf 548869)) (node (lf 1319063) (lf 136352529088632) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 981902372551442478) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 516132) (lf 16040943819) (lf 16040943819))) (node (node (lf 1812045835) (lf 3187075) (lf 8560199075189475590194) (lf 1812045835)) (node (lf 1548459) (lf 7379400274593406222360) (lf 1548459) (lf 1548459)) (node (lf 1761367) (lf 8265042165009354391606) (lf 1761367) (lf 1761367)) (node (lf 7986896983) (lf 909834883244310596) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013707411) (lf 900827138327379996) (lf 8707773037675025088580) (lf 12013707411)) (node (lf 66524816023577) (lf 900803496679899160) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675162) (lf 119860189937736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 990873288056143880) (lf 2056431) (lf 2056431))) (node (node (lf 118757994471574) (lf 102265521045562) (lf 118757994471574) (lf 118757994471574)) (node (lf 11953940561512800755778) (lf 109961632350236) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892547) (lf 1564680) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 7231970430594467725324) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3277145) (lf 13556596772) (lf 1597575)) (node (lf 4362346525) (lf 837755296490422288) (lf 4362346525) (lf 4362346525)) (node (lf 59929625468997) (lf 1008908583192756282) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726093) (lf 1004418176765280294) (lf 15906726093) (lf 15906726093))) (node (node (lf 13624500363) (lf 112161125400643) (lf 13153894456) (lf 13624500363)) (node (lf 32439284424723) (lf 1008889885857529880) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061571270) (lf 1008908577555349562) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295513) (lf 909835989198389318) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 86321931657349) (lf 1335342) (lf 118760544075846) (lf 86321931657349)) (node (lf 94905178124557991190806554) (lf 963853890657894424) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12839492372788972978204) (lf 13691224140) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658034753) (lf 882808885621522440) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 13423370312) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 119857237147676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 1004410478438940684) (lf 15638241477) (lf 15638241477)) (node (lf 3408175) (lf 8707754992490189996044) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 7969840207837843128358) (lf 4630814725)) (node (lf 417827) (lf 12080611344) (lf 417827) (lf 417827)) (node (lf 1062962225558880396) (lf 109963243389000) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 70926084186217) (lf 882810542271004722) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10537246853) (lf 113260637044752) (lf 7305793462074738245692) (lf 10537246853)) (node (lf 8929043885775664726162) (lf 7379517368183718068248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691792317210438467608) (lf 918844280247222336) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056315) (lf 1044946177043005514) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 1474595) (lf 120960372670546) (lf 5838921751)) (node (lf 68723570860061) (lf 1116978477548290076) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 123159932829786) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 990900775847247880) (lf 3178761) (lf 3178761))) (node (node (lf 85837127537679366701088780) (lf 1008919579315667022) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57730333745223) (lf 12080119854) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 1004393986301149204) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 8707908114877520871436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 8707746001783609655338) (lf 13356032135)) (node (lf 15503646887) (lf 8322023440) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092016033906830) (lf 123157382824032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 778296) (lf 16577880243) (lf 16577880243))) (node (node (lf 113259295359110) (lf 927848735823216664) (lf 120958896275516) (lf 113259295359110)) (node (lf 65424633258023) (lf 9150422813661565763608) (lf 65424633258023) (lf 65424633258023)) (node (lf 1117012018962432152) (lf 917568) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 70926889492541) (lf 1044956072647655516) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 31338296188949) (lf 918834390481076278) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564855) (lf 9150404801462079504412) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 107764958093380) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 666609714423037964) (lf 3522833) (lf 3522833))) (node (node (lf 121506572181645) (lf 1335420) (lf 121506572181645) (lf 121506572181645)) (node (lf 127557845983428) (lf 524334) (lf 127557845983428) (lf 127557845983428)) (node (lf 15638257865) (lf 1062972117538930708) (lf 15638257865) (lf 15638257865)) (node (lf 3260741) (lf 118757188632596) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3162451) (lf 127550328602660) (lf 155659)) (node (lf 1269911) (lf 819738698689216528) (lf 1269911) (lf 1269911)) (node (lf 8634058124478226456770) (lf 100067638247478) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15772246187) (lf 115461539381284) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885902347) (lf 3416479) (lf 127555295051826) (lf 2885902347)) (node (lf 1548429) (lf 7895909108658213191704) (lf 1548429) (lf 1548429)) (node (lf 65426781003847) (lf 9150512902146787754038) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 13154115652) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 10940022812) (lf 127556503011396) (lf 12013756563)) (node (lf 1405189058732695576) (lf 918817894384107544) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 53332555817037) (lf 13422788680) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023647) (lf 118753161674760) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 113260637044800) (lf 3959660571) (lf 3959660571)) (node (lf 125907840344261) (lf 900805694897848348) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 120959097602056) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 8560136003903971360780) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3473755) (lf 14764703780) (lf 1335443)) (node (lf 6509830169) (lf 1008892084880637968) (lf 6509830169) (lf 6509830169)) (node (lf 121509793849541) (lf 112162266251328) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211051) (lf 846770194809847850) (lf 7584211051) (lf 7584211051))) (node (node (lf 42332338626571) (lf 107212584452112) (lf 13288128568) (lf 42332338626571)) (node (lf 11289920815357025861650) (lf 819754098428919832) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798001593970114710) (lf 900822188377571386) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417176) (lf 13288333382) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 702645114753925252) (lf 13087146030) (lf 8560262136579375169606) (lf 702645114753925252)) (node (lf 102816351084699) (lf 981868289972715544) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890863261) (lf 1117004865827897420) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249018081) (lf 972880879511109640) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 109964249923656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023060679) (lf 10469998620) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1004413776973873164) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 8117477196528920117260) (lf 3522863) (lf 3522863)))) (node (node (node (lf 107762072780933) (lf 3162467) (lf 7969885243834116915238) (lf 107762072780933)) (node (lf 160531180961796) (lf 1008906378532012048) (lf 160531180961796) (lf 160531180961796)) (node (lf 1695823) (lf 1008918478797406284) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 909832140035276850) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 918820095354028164) (lf 119857706909712) (lf 8117450201319434911804) (lf 918820095354028164)) (node (lf 12685058227) (lf 7896026202248525037592) (lf 12685058227) (lf 12685058227)) (node (lf 136904298930391) (lf 1117002666804314176) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255332443) (lf 14497079384) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429659287) (lf 117659825102934) (lf 127557845188696) (lf 14429659287)) (node (lf 1423205656064114716) (lf 900818891990171676) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1843297) (lf 136354475212896) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 14093533192) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736230924) (lf 113262784905294) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 48933166948361) (lf 1474606) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 1004411578487455764) (lf 1908841) (lf 1908841)) (node (lf 3277117) (lf 972858889278357524) (lf 3277117) (lf 3277117)))) (node (node (node (lf 40133852209159) (lf 3408241) (lf 120957688315946) (lf 40133852209159)) (node (lf 1900710) (lf 13690830864) (lf 1900710) (lf 1900710)) (node (lf 12470404365078690807826) (lf 900819985864589366) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712097973) (lf 882810542942093372) (lf 16712097973) (lf 16712097973))) (node (node (lf 1224996691971784716) (lf 1116982327987077144) (lf 8707854098070271393852) (lf 1224996691971784716)) (node (lf 93696104730989123407757334) (lf 927825091357048856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978123) (lf 1117012562409111616) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227422780) (lf 76969572139016) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 31338296188937) (lf 981891933365026870) (lf 31338296188937) (lf 31338296188937)) (node (lf 11806492703664705601568) (lf 8264979100320919928860) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942183) (lf 122604941836296) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 882782497342259212) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939732) (lf 117658683932758) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 50033081278475) (lf 927851479636181038) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712016073) (lf 97862910623780) (lf 16712016073) (lf 16712016073)) (node (lf 3211591) (lf 8707836061681529323540) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 990895278289027108) (lf 1106053)) (node (lf 1237135) (lf 927825091356721168) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 1008906384169500726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 127556167467044) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9597722763) (lf 3383707) (lf 882808885621522488) (lf 9597722763)) (node (lf 129754989936780) (lf 9150287705672744402968) (lf 129754989936780) (lf 129754989936780)) (node (lf 103367511432038939215052822) (lf 12214829110) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 1004418178778546244) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 1008895937198424092) (lf 8560262135479863541828) (lf 1220629)) (node (lf 33539064422427) (lf 8265069170114444247064) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398229021) (lf 1008916276016054344) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445859000902036996286) (lf 846774590507466760) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959644171) (lf 1597504) (lf 3959644171) (lf 3959644171)) (node (lf 8412634141899923931268) (lf 7896125283639350624284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 860268902083624972) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 107761535320076) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3195229) (lf 1062968266563715108) (lf 1409359877)) (node (lf 10805813401) (lf 376848) (lf 10805813401) (lf 10805813401)) (node (lf 121509793849485) (lf 12080513088) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449960527) (lf 891806191083634730) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887580933094851559428) (lf 13087703056) (lf 13556596792) (lf 9887580933094851559428)) (node (lf 102816485367955) (lf 918833290231250968) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332287348761) (lf 918836586887086138) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130793) (lf 990900776048754758) (lf 16712130793) (lf 16712130793))) (node (node (lf 810733705035423876) (lf 102266661527610) (lf 118760812511306) (lf 810733705035423876)) (node (lf 7010609527555859234970) (lf 1116976278525575192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1008927827197264028) (lf 123159127523406) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3219847) (lf 891820483057057800) (lf 3219847) (lf 3219847))) (node (node (lf 33537051025421) (lf 13691805772) (lf 33537051025421) (lf 33537051025421)) (node (lf 7896134315035445444742) (lf 9150566931048665137180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274535) (lf 945860934504169484) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 120955675049996) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 120957419880486) (lf 2617319431)) (node (lf 1315106069256880132) (lf 102262098051088) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339913230) (lf 14362771542) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332403) (lf 1044940128856637490) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154255887) (lf 10939760656) (lf 7748524327043827548220) (lf 3154255887)) (node (lf 1499191) (lf 9150404799263056248856) (lf 1499191) (lf 1499191)) (node (lf 136903762043033) (lf 1008918473160097856) (lf 136903762043033) (lf 136903762043033)) (node (lf 16846315707) (lf 14764728412) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 123158390014048) (lf 129757942218856) (lf 14429642887)) (node (lf 12685058205) (lf 963869286773473308) (lf 12685058205) (lf 12685058205)) (node (lf 12987084341976450662432) (lf 16644014200) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3195149) (lf 15838576648) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230797) (lf 15033172003) (lf 121506572230797) (lf 121506572230797)) (node (lf 128106595147973) (lf 12214255662) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 12819005460) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440961) (lf 9932570644) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 103366038880306) (lf 40133852274697)) (node (lf 58827831861259) (lf 1015824) (lf 58827831861259) (lf 58827831861259)) (node (lf 120410953375891) (lf 981884780365217846) (lf 120410953375891) (lf 120410953375891)) (node (lf 16644980916) (lf 909830485197799484) (lf 16644980916) (lf 16644980916))) (node (node (lf 1543675923) (lf 98966515769372) (lf 7748524331441874059332) (lf 1543675923)) (node (lf 855784546461073558) (lf 83570400428056) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357895706) (lf 136347495825472) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 972854491231649800) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107210772) (lf 102265520652346) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 581699) (lf 918820090991345692) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 105014769303560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 91268860657676) (lf 3522845) (lf 3522845))) (node (node (lf 270363) (lf 1117012567442522202) (lf 270363) (lf 270363)) (node (lf 99740291179273090748661770) (lf 1117004865827602478) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 103360468844580) (lf 7315742795) (lf 7315742795)) (node (lf 3342663) (lf 11140382756) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 990889780730806308) (lf 90117)) (node (lf 778263) (lf 123158389555296) (lf 778263) (lf 778263)) (node (lf 113813212455051) (lf 917550) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846266603) (lf 111063492804644) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740205143287027277828) (lf 3449251) (lf 8117459203021131530290) (lf 9740205143287027277828)) (node (lf 15772115115) (lf 6715317487938654404632) (lf 15772115115) (lf 15772115115)) (node (lf 1089988771729391762) (lf 7527172402059630149686) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147507) (lf 891820491177246788) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 7748542345840383574084) (lf 5570453523)) (node (lf 35737953558553) (lf 7896107267041817853976) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407855819) (lf 918844282663174216) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 882786895388639240) (lf 2105567) (lf 2105567))) (node (node (lf 972865490711134356) (lf 13087752250) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1663171) (lf 85770228989980) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 108864469516296) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 9395699724) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1138823) (lf 3490135) (lf 1044942872669356068) (lf 1138823)) (node (lf 1318945) (lf 1116976278524854288) (lf 1318945) (lf 1318945)) (node (lf 59929625469003) (lf 900822192135667770) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314408012) (lf 1004413778718703654) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624270987) (lf 3539327) (lf 1044938474622779448) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 900803493190025240) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441649815) (lf 900822184887844922) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 1062957271447273535) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657363) (lf 107214866432046) (lf 111063962566726) (lf 86321931657363)) (node (lf 94902964506261946789871642) (lf 10201464856) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718491165) (lf 123158993305676) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067521) (lf 108856349229064) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 136350381572160) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768226848834) (lf 8043708243428550230044) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 860285394758287372) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 8707745985290935238668) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 11140530214) (lf 4630618117)) (node (lf 303139) (lf 109963242962960) (lf 303139) (lf 303139)) (node (lf 130306960629901) (lf 963880283500363848) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 1044940128319766570) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246859) (lf 10939269136) (lf 15838576696) (lf 10537246859)) (node (lf 133603213598867) (lf 1116991673835913240) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287234073) (lf 1008908579434659898) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712016089) (lf 14966931530) (lf 16712016089) (lf 16712016089))) (node (node (lf 3691175955) (lf 112162266964044) (lf 8707836091368343273546) (lf 3691175955)) (node (lf 1548349) (lf 85766202310684) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 14362214486) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 1062957271447273480) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 963883583041880142) (lf 51131384569877) (lf 51131384569877)) (node (lf 48933166964805) (lf 1116978477817331740) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 1062972117002059788) (lf 15638257863) (lf 15638257863)) (node (lf 3211577) (lf 8707836057283482812428) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 7305793452179133595690) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 119852807749648) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 999912930287337614) (lf 1474684) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990867) (lf 122608834625592) (lf 1990867) (lf 1990867))) (node (node (lf 5301985295) (lf 837759151089598488) (lf 8707773033276978577468) (lf 5301985295)) (node (lf 65424767508519) (lf 7600896311467144855576) (lf 65424767508519) (lf 65424767508519)) (node (lf 1117015867454570696) (lf 14362001472) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727732019293) (lf 15839256684) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 31337759301653) (lf 878304194132918326) (lf 31337759301653) (lf 31337759301653)) (node (lf 516151) (lf 819740898383806492) (lf 516151) (lf 516151)) (node (lf 9445746397716005191840) (lf 136347764326512) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3440913) (lf 1044956066809085960) (lf 3440913) (lf 3440913))) (node (node (lf 121506840682637) (lf 917571) (lf 121506840682637) (lf 121506840682637)) (node (lf 127556839325892) (lf 1116994970222805038) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282196226605860028488) (lf 1004423673115541524) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178821) (lf 7969876226739257507860) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 90119) (lf 3457359) (lf 458788) (lf 90119)) (node (lf 1319055) (lf 702645106632753168) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 1117012562409111598) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 1564708) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 3219847) (lf 115460666966066) (lf 2885787659)) (node (lf 1400973) (lf 7526974227183351070744) (lf 1400973) (lf 1400973)) (node (lf 48934106587207) (lf 112162400469046) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896951) (lf 1004413780731969604) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161191059) (lf 918823944650850332) (lf 115461874925636) (lf 14161191059)) (node (lf 1405158271937331224) (lf 7600977376260437671960) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9224371956933029609626) (lf 123158724870216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 3758391304) (lf 2056415) (lf 2056415))) (node (node (lf 118757994471572) (lf 102265521143866) (lf 118757994471572) (lf 118757994471572)) (node (lf 97926681079912863791333380) (lf 7896107269240841109532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 778248) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 7453331359479384997900) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3293529) (lf 972888576092618788) (lf 1204363)) (node (lf 6509830173) (lf 85766202163216) (lf 6509830173) (lf 6509830173)) (node (lf 51132458639373) (lf 102266661896250) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 1004421475300212774) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 123156241842243) (lf 972885277557686328) (lf 7453250302387237781643)) (node (lf 11289668611578869858322) (lf 83570400280600) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8191327264458147414166) (lf 102262098100282) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440295481) (lf 909835982755938374) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 99516339658901) (lf 1597486) (lf 120959567364166) (lf 99516339658901)) (node (lf 103916399648939) (lf 9150548914451132366872) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977997) (lf 8265105227498765598796) (lf 123709890977997) (lf 123709890977997)) (node (lf 8657969249) (lf 891816085010481160) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 963880284506996808) (lf 12550627467) (lf 12550627467)) (node (lf 118211393167559) (lf 123155772080156) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941733) (lf 891817738975625228) (lf 1941733) (lf 1941733)) (node (lf 3440943) (lf 111060070252556) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 8117414160427787976742) (lf 10000375941)) (node (lf 1368227) (lf 100059853537296) (lf 1368227) (lf 1368227)) (node (lf 1062970472097464460) (lf 927853685504589900) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13577380161132323242088) (lf 882803389875388466) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112710479093893) (lf 1335312) (lf 7453367414664683094076) (lf 112710479093893)) (node (lf 8929061900174174208146) (lf 7527091320773662916632) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12691900407449987498008) (lf 13422362688) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8389615723) (lf 14094426194) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893331) (lf 1474723) (lf 127557442535506) (lf 10268893331)) (node (lf 68723839311901) (lf 819754098697355292) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827035) (lf 14630649946) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 1062958370958917640) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 113260637323342) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933166964745) (lf 109963242962990) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 1004406080929234964) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 81367618846740) (lf 3391803) (lf 3391803)))) (node (node (node (lf 891803995751956615) (lf 3342701) (lf 8560181056392919564330) (lf 891803995751956615)) (node (lf 15503515783) (lf 13422362640) (lf 15503515783) (lf 15503515783)) (node (lf 1728595) (lf 123157382922336) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 1826872) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 13087473688) (lf 127555966140476) (lf 9346855575561)) (node (lf 65424633258007) (lf 837753101896597528) (lf 65424633258007) (lf 65424633258007)) (node (lf 1117015867454455960) (lf 16643981376) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 68726792364093) (lf 1062977068226936936) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759285257) (lf 13087719478) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806208975238779568160) (lf 7379535384781250838556) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876645) (lf 1826879) (lf 876645) (lf 876645)) (node (lf 3195157) (lf 81373255860236) (lf 3195157) (lf 3195157))) (node (node (lf 121508719730837) (lf 1597564) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663051) (lf 7516717102) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 122606686879780) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293509) (lf 120956211920916) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548875) (lf 3195219) (lf 129749620293668) (lf 548875)) (node (lf 1269903) (lf 83567178874896) (lf 1269903) (lf 1269903)) (node (lf 8043708269824413548682) (lf 900819993112412214) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023324234301610) (lf 122609640030244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033385995) (lf 3441021) (lf 129754318340146) (lf 5033385995)) (node (lf 1941693) (lf 8043483061248158040088) (lf 1941693) (lf 1941693)) (node (lf 47834326425623) (lf 123157516910646) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 14966882372) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 13087506460) (lf 129755526299716) (lf 14161240211)) (node (lf 1531963) (lf 9150503878454858579992) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 8265123239698251857992) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 11140382728) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 524323) (lf 6107144219) (lf 6107144219)) (node (lf 112713432342661) (lf 9150485866255372320796) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 127556167467016) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 8707709956493916209164) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 15570108452) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 85770228695056) (lf 4362346513) (lf 4362346513)) (node (lf 130305886871749) (lf 113261777895488) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211047) (lf 882810541734133802) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559941) (lf 89620666875920) (lf 972886377069330488) (lf 15944059559941)) (node (lf 102816619602099) (lf 837768496938434584) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777753) (lf 112162668904506) (lf 1777753) (lf 1777753)) (node (lf 13872528070710259417144) (lf 14966898758) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 810733705035423890) (lf 136352529055790) (lf 8560280150977884684358) (lf 810733705035423890)) (node (lf 138001260109995) (lf 1008889886931681304) (lf 138001260109995) (lf 138001260109995)) (node (lf 123160135155916) (lf 112158508449868) (lf 123160135155916) (lf 123160135155916)) (node (lf 17249009888) (lf 990895278289027080) (lf 17249009888) (lf 17249009888))) (node (node (lf 1286173) (lf 1117002671837872200) (lf 1286173) (lf 1286173)) (node (lf 118210990497927) (lf 8265105201110486532124) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 12818939916) (lf 7449944167) (lf 7449944167)) (node (lf 3162419) (lf 8707773006888699510796) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3228003) (lf 111061815083046) (lf 1105927)) (node (lf 160535408844834) (lf 1116992771199516688) (lf 160535408844834) (lf 160535408844834)) (node (lf 61028197556295) (lf 112162266644556) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200706664) (lf 12819251250) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1171471) (lf 123156241842192) (lf 8560172059089269456956) (lf 1171471)) (node (lf 12148170901) (lf 8043600154838469885976) (lf 12148170901) (lf 12148170901)) (node (lf 123709622509721) (lf 109959484866624) (lf 123709622509721) (lf 123709622509721)) (node (lf 8255266875) (lf 14496292952) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282159251) (lf 117660831875158) (lf 129756868477016) (lf 12282159251)) (node (lf 12685107381) (lf 918833290499686428) (lf 12685107381) (lf 12685107381)) (node (lf 12987084341976450695256) (lf 15033401440) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326217) (lf 14496235528) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 14362894422) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 123157382692910) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 909832138022010900) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 97866467393556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271621) (lf 3441009) (lf 129753781469226) (lf 13745036271621)) (node (lf 1400875) (lf 15033171984) (lf 1400875) (lf 1400875)) (node (lf 12470512451469747699730) (lf 918834384642506806) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16711983285) (lf 1004410481660166204) (lf 16711983285) (lf 16711983285))) (node (node (lf 1224996691971784712) (lf 1116999920173121560) (lf 8707908141265799938108) (lf 1224996691971784712)) (node (lf 100617327796375) (lf 10201071640) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 123152819290176) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 882782497342062600) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48932092846089) (lf 1008913531129298998) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705568800) (lf 837755300114546716) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876611) (lf 81370235961352) (lf 876611) (lf 876611)) (node (lf 3424537) (lf 9395535884) (lf 3424537) (lf 3424537))) (node (node (lf 8117414157133615939724) (lf 1008926174237950042) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 58829174300683) (lf 13422362670) (lf 58829174300683) (lf 58829174300683)) (node (lf 1117020816129425608) (lf 122607492284452) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227975) (lf 8707908119275567382548) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 1062952873400696868) (lf 1138821)) (node (lf 1564823) (lf 10200743952) (lf 1564823) (lf 1564823)) (node (lf 1679437) (lf 100067638640694) (lf 1679437) (lf 1679437)) (node (lf 62129722662989) (lf 1004400584578973734) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10403029131) (lf 3408255) (lf 891816085010481208) (lf 10403029131)) (node (lf 25841409253391) (lf 702645113075236888) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748167) (lf 9150566945342316298294) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 972885278027612228) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182728842672787832836) (lf 89620667564060) (lf 8707836088069808390212) (lf 10182728842672787832836)) (node (lf 67624059232299) (lf 9150512885654113337368) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718605853) (lf 109959485194312) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 11945787400) (lf 2105473) (lf 2105473))) (node (node (lf 6107127819) (lf 117658683621440) (lf 6107127819) (lf 6107127819)) (node (lf 1026930679425286276) (lf 8265060165114212745244) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 105012755988492) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 7748515293456293724172) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3244381) (lf 1062977062656868388) (lf 2483101701)) (node (lf 15100813469) (lf 136347495284752) (lf 15100813469) (lf 15100813469)) (node (lf 130305886871693) (lf 136351522422848) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960495) (lf 909832139498405930) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887797105876965343236) (lf 100066497314832) (lf 14093533240) (lf 9887797105876965343236)) (node (lf 133603213615283) (lf 927840489486008344) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526426882121) (lf 123157785346106) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130777) (lf 1044943978019749958) (lf 16712130777) (lf 16712130777))) (node (node (lf 1237015) (lf 12080119843) (lf 120959835799626) (lf 1237015)) (node (lf 9224227824150620029098) (lf 83571206127640) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510666272924) (lf 13825343566) (lf 121510666272924) (lf 121510666272924)) (node (lf 3227907) (lf 13153894408) (lf 3227907) (lf 3227907))) (node (node (lf 51129237069837) (lf 963882481382768716) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486430125394151096454) (lf 981870488995971100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798631) (lf 990896930777956364) (lf 7986798631) (lf 7986798631)) (node (lf 3309875) (lf 127552744914956) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 129753513033766) (lf 4764803079)) (node (lf 1368103) (lf 102262903357456) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 14631207002) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 1062954527366152242) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 13087244304) (lf 7969885255928744820796) (lf 5301739535)) (node (lf 31339772796967) (lf 819738703387082776) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930377) (lf 112157702848576) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846250203) (lf 14967079004) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 12080930928) (lf 8560280160873489334360) (lf 14429905047)) (node (lf 103916332548252) (lf 981883685282988060) (lf 103916332548252) (lf 103916332548252)) (node (lf 141302345474265) (lf 8265123247394833252438) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244301) (lf 972892974139195400) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730843) (lf 15033172035) (lf 121508719730843) (lf 121508719730843)) (node (lf 128107668906183) (lf 1116992771199516718) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196226605860044900) (lf 9932890132) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473729) (lf 7231970434992514236436) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9739988966106397196292) (lf 3539313) (lf 107764085456946) (lf 9739988966106397196292)) (node (lf 10994736881380318601250) (lf 1117012562409111568) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605092909203) (lf 1008906378532094006) (lf 133605092909203) (lf 133605092909203)) (node (lf 136355684057268) (lf 12616982588) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 3422724115) (lf 98966986522652) (lf 7969885260326791331908) (lf 3422724115)) (node (lf 1107989974220161190) (lf 1116976278525181976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510733439179) (lf 8322416704) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 1044912086343319560) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107210760) (lf 900822190994817082) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 614467) (lf 10469507100) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 105015306240008) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 93467883945996) (lf 3359007) (lf 3359007))) (node (node (lf 270351) (lf 119857707188314) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 13825065006) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742763) (lf 107764957872164) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 11408850980) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 103358120001572) (lf 155653)) (node (lf 86441664369572614215221262) (lf 136352529055856) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314784459) (lf 16643981358) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726091) (lf 111057050353700) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3506553) (lf 111062620389426) (lf 1138699)) (node (lf 15771984011) (lf 6862891440528599253016) (lf 15771984011) (lf 15771984011)) (node (lf 1089990970752647314) (lf 109963377180726) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 1004411581708681284) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 837759151358033948) (lf 7969903274725300846660) (lf 10134659219)) (node (lf 66524816023607) (lf 8043681219631762702360) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 918844283468480584) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 9932275720) (lf 2105535) (lf 2105535))) (node (node (lf 972865490711134356) (lf 981886984287633466) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1728707) (lf 7527172387765978988572) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 122608834625544) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 972854491232010252) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204359) (lf 3178841) (lf 1062957271447273508) (lf 1204359)) (node (lf 2214830105) (lf 83571205406736) (lf 2214830105) (lf 2214830105)) (node (lf 51132458688525) (lf 918836590645182522) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788191944845590604) (lf 12819152934) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476885643) (lf 13086515216) (lf 891820483057057848) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 10200924184) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 118211661586583) (lf 918836583665762362) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 1062957277017636932) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516071190675) (lf 109964249595950) (lf 8707773038774536716358) (lf 99516071190675)) (node (lf 94905178124558541550665754) (lf 136349643374616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406604316) (lf 13691125836) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658034801) (lf 458760) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 10939760704) (lf 14698127515) (lf 14698127515)) (node (lf 98530627489893313900199942) (lf 8265069172313467502620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906709733) (lf 105012756152332) (lf 15906709733) (lf 15906709733)) (node (lf 3326251) (lf 7453376395475658784780) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 7305757421183091310630) (lf 2483200005)) (node (lf 319523) (lf 1474576) (lf 319523) (lf 319523)) (node (lf 1062970472097464516) (lf 1008916279774150728) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407344877774) (lf 97862910672946) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 112710479093899) (lf 109964249595920) (lf 1062968266563715128) (lf 112710479093899)) (node (lf 6863008549520194945170) (lf 98966248063000) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769369) (lf 102262903799866) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956185305) (lf 990902981514461258) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3691175943) (lf 112163273736268) (lf 8707854105766852788298) (lf 3691175943)) (node (lf 35738222026781) (lf 900805692213280796) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 136353804124246) (lf 778327) (lf 778327)) (node (lf 3326211) (lf 13288128520) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569869) (lf 981897981551394894) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259987013) (lf 100067638165550) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 105013292859412) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 8560280119092047478796) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 107763548586026) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 123151745286160) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998050958) (lf 117659824783446) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990835) (lf 111063492804664) (lf 1990835) (lf 1990835))) (node (node (lf 13892706443) (lf 89620398735384) (lf 115461338054716) (lf 13892706443)) (node (lf 65424767508503) (lf 8264979098121896673304) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008925627905540248) (lf 14630469696) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 68727732019261) (lf 15838576735) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31337759301641) (lf 100066497396790) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 7379517370382741323804) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 105013293342740) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457297) (lf 1062977062656868360) (lf 3457297) (lf 3457297))) (node (node (lf 121508719763613) (lf 1597552) (lf 121508719763613) (lf 121508719763613)) (node (lf 1044953874296258756) (lf 109955995140142) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835915977) (lf 1044940126843371540) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195205) (lf 8560172037099036901396) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 115454224302116) (lf 155655)) (node (lf 1564833) (lf 83565970915344) (lf 1564833) (lf 1564833)) (node (lf 129206509461643) (lf 136347764326446) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 778276) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033271307) (lf 3375485) (lf 118759201898546) (lf 5033271307)) (node (lf 1941675) (lf 7600761203478323494936) (lf 1941675) (lf 1941675)) (node (lf 65426915254343) (lf 8265060179407863906358) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798679) (lf 13153894463) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 927831143905607708) (lf 118760409858116) (lf 12013723795)) (node (lf 1405189058732695606) (lf 112160387203096) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956382669815962) (lf 13422690376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 107756703219720) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 112161125400640) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 8043681221830785957916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925315) (lf 1826824) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 103363488743436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3359067) (lf 14093533220) (lf 1335435)) (node (lf 2214797329) (lf 900805692213133328) (lf 2214797329) (lf 2214797329)) (node (lf 59928551661581) (lf 102266661994554) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 1062972118746890278) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1155085) (lf 10939760707) (lf 1044942872669356088) (lf 1155085)) (node (lf 11289920815357227327522) (lf 1116976278525034520) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798002144061571222) (lf 102262903406650) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621024313) (lf 1004413780866187334) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 99516071190661) (lf 117660831105070) (lf 127556637229126) (lf 99516071190661)) (node (lf 103916399648923) (lf 981868289167409176) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890977949) (lf 963882477960216652) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969217) (lf 12616957960) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 981894683016511560) (lf 14698111115) (lf 14698111115)) (node (lf 127007486189767) (lf 10469900316) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676933) (lf 1004411577950584844) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 7748542315054057996300) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 107763280150566) (lf 13221601413)) (node (lf 1400995) (lf 900819985864507408) (lf 1400995) (lf 1400995)) (node (lf 8707854107422429315212) (lf 13691682892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171752) (lf 891817741525762098) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13758472325) (lf 1597456) (lf 107764756545596) (lf 13758472325)) (node (lf 8929061901273685835922) (lf 7600878297068635340824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103972048137830297584074776) (lf 1008916274136809536) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389615707) (lf 14093639762) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893319) (lf 1474627) (lf 129756465823826) (lf 10268893319)) (node (lf 1423172670715281436) (lf 837768497206870044) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1827031) (lf 14630748250) (lf 1827031) (lf 1827031)) (node (lf 3227913) (lf 13556596744) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280076) (lf 113262784806990) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 112162266251310) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 882810540257738772) (lf 15503777959) (lf 15503777959)) (node (lf 3473723) (lf 882786895388770324) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 111062083518506) (lf 13745036271623)) (node (lf 1035927981061849222) (lf 1117002666804314128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63227757748243) (lf 12080611440) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315699) (lf 120959097602104) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 1008913529116033048) (lf 129754989428796) (lf 18143082815497)) (node (lf 65424633159703) (lf 900803493190172696) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 1015872) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227553884) (lf 666609712007053320) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 48929945329673) (lf 963870386754863158) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705601592) (lf 7527109337371195686940) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942181) (lf 1564767) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 7969660049559096819724) (lf 3277077) (lf 3277077))) (node (node (lf 6936696433977169445004) (lf 981902377450422358) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 50033081294923) (lf 136347495432238) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016101) (lf 93464864047140) (lf 16712016101) (lf 16712016101)) (node (lf 3342661) (lf 127553281785876) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3227987) (lf 12616957988) (lf 548883)) (node (lf 1564827) (lf 900803493189845008) (lf 1564827) (lf 1564827)) (node (lf 8634004080183119200394) (lf 918834391621926966) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 120959097602084) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3539325) (lf 8117540267814424346674) (lf 5033517067)) (node (lf 1941645) (lf 8264843990133075312664) (lf 1941645) (lf 1941645)) (node (lf 103366625961301253300994070) (lf 12214730806) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130791) (lf 945863686705791044) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 963859940924637212) (lf 8707809066472044118084) (lf 14161436819)) (node (lf 33539064487979) (lf 918817895189413912) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 1008916275210747976) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 882798990016725000) (lf 1958111) (lf 1958111))) (node (node (lf 3959644179) (lf 1335360) (lf 3959644179) (lf 3959644179)) (node (lf 1026932878649893058) (lf 900805695703154716) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8929278100447367282850) (lf 127550328922120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 7305793435686459179020) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3539291) (lf 15838576676) (lf 1089541)) (node (lf 6509830161) (lf 102258474074128) (lf 6509830161) (lf 6509830161)) (node (lf 112713566560397) (lf 1474624) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 882798991828877354) (lf 7584211023) (lf 7584211023))) (node (node (lf 42332338626565) (lf 13086605328) (lf 1044943972181000248) (lf 42332338626565)) (node (lf 100617462112403) (lf 98966247571480) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287348809) (lf 918836586081779770) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872528070710259286072) (lf 1004418178912763974) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 810731505810817156) (lf 100067639058486) (lf 8707908146763358076998) (lf 810731505810817156)) (node (lf 138001260109979) (lf 9150593950447406153752) (lf 138001260109979) (lf 138001260109979)) (node (lf 1008927827197264028) (lf 1117004866096398412) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3162371) (lf 1044938474622779400) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 109964250021960) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151111) (lf 9150548916650155622428) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986815079) (lf 9396019212) (lf 7986815079) (lf 7986815079)) (node (lf 3195187) (lf 115458116829196) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 115459861659686) (lf 1006706695)) (node (lf 1315106069256880132) (lf 102258876825616) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 43435743043599) (lf 113261778174030) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 11946156082) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 10939662352) (lf 8707746011679214305340) (lf 1140973579)) (node (lf 12685058197) (lf 8264961083723387158552) (lf 12685058197) (lf 12685058197)) (node (lf 136903762043081) (lf 13690830912) (lf 136903762043081) (lf 136903762043081)) (node (lf 8255135803) (lf 14967046232) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 119858848358490) (lf 127558113624156) (lf 14429642899)) (node (lf 103916399665309) (lf 927840489754443804) (lf 103916399665309) (lf 103916399665309)) (node (lf 106390194929471084095537184) (lf 16643981424) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3522827) (lf 14764703752) (lf 3522827) (lf 3522827))) (node (node (lf 103914386186389) (lf 14631067738) (lf 103914386186389) (lf 103914386186389)) (node (lf 57730333745161) (lf 12080611374) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243913) (lf 1004413777510744084) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375425) (lf 846758097833099284) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133315338245) (lf 3457393) (lf 846774590507515954) (lf 40133315338245)) (node (lf 32438747488267) (lf 917520) (lf 32438747488267) (lf 32438747488267)) (node (lf 12470512453668770955282) (lf 927841584031465526) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16644980964) (lf 891817742196850748) (lf 16644980964) (lf 16644980964))) (node (node (lf 1224996691971768328) (lf 89620399226904) (lf 7453376426261984362564) (lf 1224996691971768328)) (node (lf 135801968418983) (lf 981868287690801176) (lf 135801968418983) (lf 135801968418983)) (node (lf 50033349713947) (lf 1117015860944044096) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056879) (lf 891789696731021320) (lf 1056879) (lf 1056879))) (node (node (lf 84626873552489231146975240) (lf 100066497790006) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1597507) (lf 9150422815860589019164) (lf 1597507) (lf 1597507)) (node (lf 942147) (lf 12818087944) (lf 942147) (lf 942147)) (node (lf 3490073) (lf 972854491231846412) (lf 3490073) (lf 3490073))) (node (node (lf 8117414155484147122316) (lf 1008926176385433690) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291233317385855918146) (lf 1008916274136809518) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925227) (lf 12818251812) (lf 1925227) (lf 1925227)) (node (lf 3260743) (lf 801731996492808228) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 13153894436) (lf 1204357)) (node (lf 1826967) (lf 981868287690473488) (lf 1826967) (lf 1826967)) (node (lf 51132458688581) (lf 1116992775226589238) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930637) (lf 122606687027238) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 3441023) (lf 12616958008) (lf 11476770955)) (node (lf 61026049810471) (lf 98966247424024) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804250415315) (lf 9150593966940080570422) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 990899682979577924) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182728842672787832836) (lf 89620667662364) (lf 8560280149878373056580) (lf 10182728842672787832836)) (node (lf 32439015923739) (lf 927825094444171288) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057741) (lf 113263388508236) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067577) (lf 972875381952888840) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 119857706909760) (lf 6107389979) (lf 6107389979)) (node (lf 1026932878448541828) (lf 918820094212669468) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 122604942032908) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 7969876222341210996748) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 97867675353126) (lf 4630585349)) (node (lf 15100813465) (lf 100067638165520) (lf 15100813465) (lf 15100813465)) (node (lf 130306960629957) (lf 12080611392) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927727) (lf 12819185706) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797112474236461066) (lf 107214597963792) (lf 14496235576) (lf 9887797112474236461066)) (node (lf 133602810945683) (lf 12080840728) (lf 133602810945683) (lf 133602810945683)) (node (lf 48934106505241) (lf 12483166266) (lf 48934106505241) (lf 48934106505241)) (node (lf 136905775456473) (lf 1062972120894373958) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1677910023) (lf 12080930880) (lf 127556905664586) (lf 1677910023)) (node (lf 9224227824150620029082) (lf 1116976278794076184) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123160135041180) (lf 13825441870) (lf 123160135041180) (lf 123160135041180)) (node (lf 3260675) (lf 972885277557686280) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 112161125695564) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466154191170060422) (lf 1008892086760243228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 1004423672578670604) (lf 6912794663) (lf 6912794663)) (node (lf 3326259) (lf 129751768203276) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617434119) (lf 3309929) (lf 882798990016839722) (lf 2617434119)) (node (lf 30239724199943) (lf 109955995140112) (lf 30239724199943) (lf 30239724199943)) (node (lf 113813078204559) (lf 15033860192) (lf 113813078204559) (lf 113813078204559)) (node (lf 13651140118578511626290) (lf 103360468844600) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 3154239499) (lf 734172511369134104) (lf 8560181066288524214332) (lf 3154239499)) (node (lf 31339772796951) (lf 837753097870065688) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622395033) (lf 1117004865827602496) (lf 123709622395033) (lf 123709622395033)) (node (lf 16846250171) (lf 15570821224) (lf 16846250171) (lf 16846250171))) (node (node (lf 7896026202252887867526) (lf 13087703152) (lf 8707908156658962727000) (lf 7896026202252887867526)) (node (lf 1564735) (lf 1008905283047260188) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 1117010363654537302) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293453) (lf 990910671452045320) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 15033983072) (lf 88521223348365) (lf 88521223348365)) (node (lf 128107668906181) (lf 102258876825646) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 14966489108) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506497) (lf 103364025614356) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205138888510980100) (lf 3424627) (lf 8707746006181656166450) (lf 9740205138888510980100)) (node (lf 10994736874783047434250) (lf 136347764326416) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361344659) (lf 100063074844726) (lf 133605361344659) (lf 133605361344659)) (node (lf 16242213044) (lf 12819333180) (lf 16242213044) (lf 16242213044))) (node (node (lf 5570207763) (lf 98966516031516) (lf 8117459212916736180292) (lf 5570207763)) (node (lf 1107989974220161174) (lf 83571205734424) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003542139091) (lf 136347764326464) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 1062926485121237000) (lf 2105595) (lf 2105595))) (node (node (lf 119307280507029) (lf 900827140340645946) (lf 119307280507029) (lf 119307280507029)) (node (lf 680003) (lf 1008892084880932892) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 97862910623752) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 97865930522636) (lf 3440927) (lf 3440927))) (node (node (lf 221207) (lf 123158389456992) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 14362001454) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 122608700391460) (lf 7181262891) (lf 7181262891)) (node (lf 3195211) (lf 1062942977795899428) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 107756703383588) (lf 286725)) (node (lf 1319067) (lf 10939760752) (lf 1319067) (lf 1319067)) (node (lf 120410282221707) (lf 1015854) (lf 120410282221707) (lf 120410282221707)) (node (lf 15906726059) (lf 122609103093796) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 3539321) (lf 7969903264829696196658) (lf 1006739467)) (node (lf 1053944578863022218) (lf 702645109048705048) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 7896107283534492270646) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 909834889686761540) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 89620667170844) (lf 8117477227315245695044) (lf 10403094675)) (node (lf 66524279136281) (lf 8265042148516679974936) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 117661166649416) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 945837291111350280) (lf 2056439) (lf 2056439))) (node (node (lf 118757524684948) (lf 1008908582051905594) (lf 118757524684948) (lf 118757524684948)) (node (lf 1613893) (lf 7600959364060951412764) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 111063492804616) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 1044912086343680012) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3211609) (lf 13288128548) (lf 1335431)) (node (lf 2214830097) (lf 98966515712016) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710733) (lf 12483723322) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314358860) (lf 14966636582) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624369291) (lf 10939293760) (lf 909834881834975288) (lf 13624369291)) (node (lf 1466419) (lf 981868287690653720) (lf 1466419) (lf 1466419)) (node (lf 135804116164759) (lf 12482773050) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 1062972120760156228) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 113262784528430) (lf 115462009143366) (lf 99516339626131)) (node (lf 94905178124558541550600218) (lf 10201563160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105181121531399715726917660) (lf 136353133035596) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8658034785) (lf 118753161838600) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 927851487487967304) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 117658213859356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908965) (lf 882810539720867852) (lf 1908965) (lf 1908965)) (node (lf 3359023) (lf 108861046964236) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 103365233573926) (lf 4630683653)) (node (lf 352291) (lf 123157382692880) (lf 352291) (lf 352291)) (node (lf 990904631520952460) (lf 109963243290696) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946281) (lf 846774592856358962) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758472331) (lf 112161125400592) (lf 1062977062656868408) (lf 13758472331)) (node (lf 8929061901273753084066) (lf 819738699360550936) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426767385) (lf 1116994970491748410) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153058410315186392) (lf 1004423676739420234) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5838659591) (lf 113262785364046) (lf 118761349382226) (lf 5838659591)) (node (lf 68723839311931) (lf 10469359644) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 14362312790) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 972886377069330440) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 1008919577168183374) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 40136939708425) (lf 102266661453870) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 122605478903828) (lf 16040911015) (lf 16040911015)) (node (lf 3309881) (lf 8707854071681992327180) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 8560172049193664806954) (lf 13355901063)) (node (lf 12282290311) (lf 136347495432208) (lf 12282290311) (lf 12282290311)) (node (lf 1071978770998018190) (lf 119858848039002) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 1564728) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 900827138058944536) (lf 118759872987196) (lf 13892706439)) (node (lf 30239992635415) (lf 837753101091291160) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570648) (lf 15033172032) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 70926889492573) (lf 15839518828) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 48929945346057) (lf 900827140072210486) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564859) (lf 100066027552796) (lf 1564859) (lf 1564859)) (node (lf 1153045214564909216) (lf 12818571320) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490065) (lf 666609713080860684) (lf 3490065) (lf 3490065))) (node (node (lf 103914386137229) (lf 16644595832) (lf 103914386137229) (lf 103914386137229)) (node (lf 127557845983430) (lf 112155286831150) (lf 127557845983430) (lf 127557845983430)) (node (lf 16712016103) (lf 1062954525352886292) (lf 16712016103) (lf 16712016103)) (node (lf 3227973) (lf 108861583835156) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548871) (lf 3539279) (lf 118753161838628) (lf 548871)) (node (lf 1826977) (lf 98966247243792) (lf 1826977) (lf 1826977)) (node (lf 129207314768011) (lf 837769598329110582) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250155) (lf 1826852) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 3391869) (lf 120958225186866) (lf 2885804043)) (node (lf 15906201741) (lf 85772107743256) (lf 15906201741) (lf 15906201741)) (node (lf 48934106488855) (lf 9150503894947532996662) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 13154902084) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 927848736091652124) (lf 120959433146436) (lf 14161207443)) (node (lf 1405189058262908952) (lf 8265060162915189489688) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1810525) (lf 136352864600136) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 294920) (lf 2023663) (lf 2023663))) (node (node (lf 1946378259) (lf 112163272884288) (lf 1946378259) (lf 1946378259)) (node (lf 11953940561512599404548) (lf 8265042150715703230492) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925283) (lf 115461539381256) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 8117414146134136815628) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3391835) (lf 14496235556) (lf 1597579)) (node (lf 4362346521) (lf 10469212176) (lf 4362346521) (lf 4362346521)) (node (lf 59929625468941) (lf 109963242963008) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 105014769418282) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 89620398407696) (lf 1062957271447273528) (lf 15944059559947)) (node (lf 11289920813158002606098) (lf 83571205586968) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061472918) (lf 8265042167208377647162) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66527500640313) (lf 13289119814) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99516339626117) (lf 123158389325870) (lf 129755660517446) (lf 99516339626117)) (node (lf 138001394393267) (lf 9150566928849641881624) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733389981) (lf 9150593979034708475980) (lf 121510733389981) (lf 121510733389981)) (node (lf 8657838145) (lf 945859281344233480) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 1008916280780783688) (lf 14698373275) (lf 14698373275)) (node (lf 113812943986823) (lf 136349911810076) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876165) (lf 909832137485139980) (lf 1876165) (lf 1876165)) (node (lf 3506479) (lf 7969903243938975268876) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 108862791794726) (lf 13221666949)) (node (lf 1466531) (lf 12214255632) (lf 1466531) (lf 1466531)) (node (lf 1062970472097415308) (lf 963882482523619404) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657395039200723052) (lf 891810589130145842) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13758603405) (lf 117660831105040) (lf 7969876248729490063420) (lf 13758603405)) (node (lf 103915996995733) (lf 100065759117336) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709622509769) (lf 109958679560256) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389615675) (lf 14966997074) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282175639) (lf 1597620) (lf 120960775323736) (lf 12282175639)) (node (lf 1423205656265465914) (lf 98966516006940) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1827023) (lf 15033303136) (lf 1827023) (lf 1827023)) (node (lf 3260681) (lf 972888576092618760) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663780156267462668) (lf 113260637421646) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57730333745221) (lf 113261777895470) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 1004410478975811604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506491) (lf 9932406804) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133315338247) (lf 3375473) (lf 118758665027626) (lf 40133315338247)) (node (lf 1908903) (lf 109959484866576) (lf 1908903) (lf 1908903)) (node (lf 12470512453668972421186) (lf 837769590544482358) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16309182643) (lf 127556167467064) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224988445433233416) (lf 107212585173016) (lf 8560280145480326545468) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 918817891968090136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 117656066375744) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227553852) (lf 76968229961736) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 48932092846101) (lf 963877534855512118) (lf 48932092846101) (lf 48932092846101)) (node (lf 96718788228421268288241696) (lf 102265050841116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876647) (lf 105012755791880) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 76969572335628) (lf 3293461) (lf 3293461))) (node (node (lf 8117288054694580748428) (lf 981902379597906006) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979639883) (lf 8322023470) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638241481) (lf 105015306240036) (lf 15638241481) (lf 15638241481)) (node (lf 3162439) (lf 129752305074196) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 972880879511109668) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 918817891967762448) (lf 1826971) (lf 1826971)) (node (lf 8634058123378647646346) (lf 12215287862) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930667) (lf 122610311200804) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 80396297311661228071944203) (lf 3359103) (lf 8707908135768241799218) (lf 80396297311661228071944203)) (node (lf 15906349197) (lf 702645112269930520) (lf 15906349197) (lf 15906349197)) (node (lf 103367511432038939215151126) (lf 136351656640566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 945863680263340100) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 981874339434151964) (lf 8117540277710028996676) (lf 7748434236364146507923)) (node (lf 33539064487963) (lf 8043708241229526974488) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718605901) (lf 9150593976835685220424) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958079) (lf 11408850952) (lf 1958079) (lf 1958079))) (node (node (lf 6107127827) (lf 548928) (lf 6107127827) (lf 6107127827)) (node (lf 918844288368394372) (lf 112160655638556) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 129755190755336) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 7453367388276404027404) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3178845) (lf 990910671452045348) (lf 872488965)) (node (lf 6510092321) (lf 4295344144) (lf 6510092321) (lf 6510092321)) (node (lf 130306960629963) (lf 123157382692928) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584210991) (lf 891817740988891178) (lf 7584210991) (lf 7584210991))) (node (node (lf 42333143965709) (lf 12080930832) (lf 1062958370958917688) (lf 42333143965709)) (node (lf 133602945179827) (lf 900818891721736216) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526963769431) (lf 9150503897146556252218) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445145505848) (lf 1004421477447696454) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 810733704834072708) (lf 102266662314042) (lf 115462277578826) (lf 810733704834072708)) (node (lf 138001260044443) (lf 1008889887736987672) (lf 138001260044443) (lf 138001260044443)) (node (lf 123160135155868) (lf 119860592590926) (lf 123160135155868) (lf 123160135155868)) (node (lf 3187075) (lf 1062952873400696840) (lf 3187075) (lf 3187075))) (node (node (lf 33537051025429) (lf 13691543628) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466157489772093634) (lf 8265123215508996046876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274567) (lf 14966423564) (lf 7047274567) (lf 7047274567)) (node (lf 3227955) (lf 118756651761676) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1543577607) (lf 3342691) (lf 118758396592166) (lf 1543577607)) (node (lf 1315106069256880132) (lf 900822184887795728) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 113261778272334) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896947) (lf 945860937054306354) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973575) (lf 13087146000) (lf 108864268189756) (lf 1140973575)) (node (lf 103366241173652) (lf 819738702581776408) (lf 103366241173652) (lf 103366241173652)) (node (lf 119311441666201) (lf 981896874993221696) (lf 119311441666201) (lf 119311441666201)) (node (lf 16846315739) (lf 14765514844) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 119859855130714) (lf 129757136912476) (lf 12282159239)) (node (lf 12685107357) (lf 12080873500) (lf 12685107357) (lf 12685107357)) (node (lf 12987084341976450695200) (lf 1015920) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178765) (lf 15570108424) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 14631329882) (lf 121506572230805) (lf 121506572230805)) (node (lf 119310502125765) (lf 100059853537326) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454227529) (lf 9932627988) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408193) (lf 882786895388934164) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852209157) (lf 3482023) (lf 11945836594) (lf 40133852209157)) (node (lf 58827831894059) (lf 16643981328) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222074355730) (lf 12214337590) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136355684057268) (lf 891816086688284732) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 1204243) (lf 107212853067804) (lf 108864805060676) (lf 1204243)) (node (lf 135801968320663) (lf 1008889885857677336) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 123153624596544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 9395339272) (lf 1007727) (lf 1007727))) (node (node (lf 84628054144109948558278664) (lf 100066497888310) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 565315) (lf 900805692213428252) (lf 565315) (lf 565315)) (node (lf 942115) (lf 122606686879752) (lf 942115) (lf 942115)) (node (lf 3490077) (lf 1062926485121433612) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615890572) (lf 119857707090010) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99739700883462732043010058) (lf 13690830894) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255283307) (lf 105015977410596) (lf 8255283307) (lf 8255283307)) (node (lf 3293511) (lf 91263223513124) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 972885277557686308) (lf 1335429)) (node (lf 1564815) (lf 1008889885857349648) (lf 1564815) (lf 1564815)) (node (lf 59928551710789) (lf 100067638738998) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314408036) (lf 846767995786592294) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624254603) (lf 3473791) (lf 945859281344233528) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 819738698689396760) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311441748119) (lf 1116992771199991862) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 1004423676336767044) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243006692703223812) (lf 13087703086) (lf 8707854102468317904964) (lf 1243006692703223812)) (node (lf 67623924949035) (lf 117657945423896) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555702301) (lf 117661435084876) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067569) (lf 103358120001544) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 123156241842240) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 113260167282716) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1004393985764278284) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 8117450174931155845132) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3342685) (lf 846767993437749286) (lf 1409392645)) (node (lf 123156108116120) (lf 102266661453840) (lf 123156108116120) (lf 123156108116120)) (node (lf 121509793800333) (lf 918844287226576968) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 11409285162) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797112474035109892) (lf 102265520603152) (lf 14764703800) (lf 9887797112474035109892)) (node (lf 133603213631667) (lf 1008905282778824728) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882073) (lf 136351925076026) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018089) (lf 13557555274) (lf 17249018089) (lf 17249018089))) (node (node (lf 3691192343) (lf 12080144448) (lf 129755928952906) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 98966515859484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 8265123242996786741326) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 990899676335603720) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 112161125793868) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 1116978477548830748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 1044940126306500620) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 8707809035685718540300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 11408965674) (lf 4765048839)) (node (lf 56628540203047) (lf 112155286831120) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717199) (lf 1474672) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023667) (lf 107764957872184) (lf 2023667) (lf 2023667))) (node (node (lf 5301723147) (lf 107212584632344) (lf 111063291478076) (lf 5301723147)) (node (lf 65424767508531) (lf 7379535382582227583000) (lf 65424767508531) (lf 65424767508531)) (node (lf 136904298930329) (lf 112158508154944) (lf 136904298930329) (lf 136904298930329)) (node (lf 16846119099) (lf 15570108511) (lf 16846119099) (lf 16846119099))) (node (node (lf 1253401) (lf 12080930940) (lf 8707908158857985982556) (lf 1253401)) (node (lf 532543) (lf 98966516400156) (lf 532543) (lf 532543)) (node (lf 1153045214564942040) (lf 1117012562677792858) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326221) (lf 1044953867785797640) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638229) (lf 917539) (lf 103914654638229) (lf 103914654638229)) (node (lf 1044953874296258756) (lf 918836583665713198) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282196222757368004680) (lf 1004418175557320724) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522881) (lf 7969840197942238478356) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 7453376416366379712562) (lf 9740205143286557491204)) (node (lf 10994736881380117200906) (lf 702645107840745496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089990970954113218) (lf 1116992771199598646) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16644866228) (lf 12617244732) (lf 16644866228) (lf 16644866228))) (node (node (lf 3422740499) (lf 107214464581660) (lf 8707755023276515573828) (lf 3422740499)) (node (lf 1107989974220062870) (lf 7527172385566955733016) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138003542139083) (lf 112163608428616) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 81366276538376) (lf 2105591) (lf 2105591))) (node (node (lf 119307817394325) (lf 918836589504331834) (lf 119307817394325) (lf 119307817394325)) (node (lf 1614019) (lf 85769423683612) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 107764957872136) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 846753699786588172) (lf 3473695) (lf 3473695))) (node (node (lf 221199) (lf 1117015865977405536) (lf 221199) (lf 221199)) (node (lf 120410416455883) (lf 14630469678) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261412394) (lf 108864469516324) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3244363) (lf 909824986230177828) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p33612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x476a949c04f23394a462d38676a51f07ac099528d82f2211c3b9c8830ee548f602380fd024248f41c64823909a208a3dfc8830f7d4a2e0308220a513068c0f65287847a13740c4528580d217341df438d86ee0e32941c3690d32053c17e52818a821cbc2aa4483870a120a93fc15124d549f6114834524f706440e552798456213c0e587798fc21de2934c23724d115662a08558a4ef15342a484e2a4eb0da40a782f8a4e7211c440c883110149c60c587e2a4df0ddc023811f247a0e32241c66f090549b60d080c303d949ae2a6869f076212ba241c115090549a62a0872f0aaa47fc1b85267870618442ca51d3809a474a19ec36706794996103821103011e963e987a4873b10c41ce5263841e08740c05261a4b208e410881f0a4bf042c242525d8a9a1524273525b8a96153423f45cb8b96171c38c42af84920aba92cc239030132fe5d78cbf068a33aa92bc3850216120a8dfc385090544c62db805b0bbe01fc7e3c85d0ea321043a84fb38ca21e9e8df87a69f63036415247478b76195c174857904ca1d1c42b433f86ce0cfa7cfc1a303e53e5e2cd85de9f0b091c045827e9ed33da488c83cd21f53da61e983c72261307660e817302da3da260ecf8502d63db2561cac3183a3e7c20f8fc6983b2b0c60e841d1f4530ee1e9859b071930762118ac39f663ec42148f9695632ac45618c1106123072561c303060e30ea558cac315620c1455a52558e0e1bf436352538e3e1bc2928c151095946861bd85fd2342491a88fc4250842447a927c04324894936103924b8422060a924c3670cc2199419d5247848e025413f52458b3e0e3a3cdc42d0b3e17ec1bb82470116010c13f879b071d1fae42087eaa487081c1088188a483472408f476f90821dba91fc5ab0ced48f63f687718fa61dc291dc5850b0e1b8291cc63706ca036415152378e460dba91ac5410e56155a8b4c0cf018645a40308032a46700ec12a5231a3621e12917c3810a9e15341df4fd782e605b47eb47b3812a09f20c5c8890f65061e0c382090315121e08a848685df0d8c177522d8e961f92915c4b9161947f61af91fca45300f41c542c18066462416082fca44f44342168fb6a44b027c2095223834a06842094d3788f234da910c7d5243f22643d3521d82a2062290dd1bf100d48663048644a42f027c20a520ba42a444c9059100a42b4854210841f1f79485689f842d1f55484e3068415082200b436b8594a4233cec7ac841f1e99483e0ff80f0a41b064c27c520b884e107c7cc5209813e105a903cf3b1eb210b477b5205a40a444c2158fbca40b10a42178f98a4073ee48ab842d221d48062a0823723fa155c8ffc7dd1097213442551fd846e0dca8fdc6d5033a0c928fcc54b06ce1b7c38c51f78cde045416441f78cbe165434a867a83eb07d410381f6a3c715e48f1862484af167412b51f58b7a017c1d451f384aa47c603e91ef8f0e1d2e445874aa3db06cc276853aa3d7090c3c28256a3d3219c3c451e7809607a406851e58e6e1f8a8f1c86311122142129c24304a50966121804104b147862fc8620a3bf08e40c2486790fe219a8ecc1b302611e6e8ec879a8e871fac3a191dd8f1a09528edc6a302b60bf23fdc7fb23b322243f151d7838202fa8eac7fb11121e128e9c43f0739474607e8120a39f1a8c0ad84aca39b08ac10285550ef6226442151cb824247263c5876d90da1db28e3c0bf0ff622243ab51b38d721afc38c4885809a0e6209cc775109a2212099c139003a04ca2b3c5490acd1af635e86c50e31189e1c191b28c47189c2b58622a38b44fc22a912ea37317e42118624a3671844054841487370dfc1ee839aa34b1b7419d48038ade17723c8c107020a0882003c0072336469401d91b706fe00d41ce803b0b5a40d2004c5df23721e42003c0d901b6466c8d2803b0012000c8d9841b086a40a42fc83f910061d0c3d1800723550e5e1bf8396a2d3074c0ee80c30442041412580d10066074c0ee9168a2ff093c169917e8f33053c0c044658a9e11923a3c7470f31470e3cb87f790821fda8e0c6fb0ca2225c8dfc89910dd46f644487fa8fdf0dfc1ce47378e6e1fba8ddc7ef2373222442c51b7888240d28dac295207146ce01a919d86fe46728d8c8890f3546be3f887fca34717ec8d14007800e000c2fd827c902f0544110473f8e7e205a8d6c5b7074d216e2ef87398e72216a3dcc73f0f711fc639c87f0a3570a2c7fd51a98ffe21fc40a51a786fe0e6a8d2c03d007640728d1c8630c4946861fc91970f45467e38f86508f27222c3c9519d8b5e0e728cdc03b006e3dca8ccc109026d465e3a18802a32b1e4c445879ca32722243c851918f2222243e047b78f6e1e7e43f879ea31f042c09b518d90921d9643b8764a31705540ac8032a313055c0a98032a30f05340a58032a30b036407951838a960ffc23251818f922264446437186be0dc233fc0a1050d19e633f857f0cf145fe0848665059145f6104821103e545ee11c9179829e06228bbc1a1034a105a8bac42d219545ce12580290b1209b28b8c20b042607ca8b7c3c507a60f3c7a342558486095215fc24b0b0e0afc136516d8e0a1bf40d1833ca2d701848b4c0650441458e0269162a2cf012c09b4f67a2ca459c01b803b1ecd459e8b28eff00823bb28b2c039007e01147775163886a0e728b0c23706dd) (ReplayFast.packedGroup 6 0x1df299bc86f0c9d4cd63af886aa6670a1c14c53318e460d1c96e532f8d361c62996c3ed265718fc22b53298db20cf4334c6690e314c9e31f82a2a64b177c991c7390f0d465e3ee884b0ab11dfe8cb877ea643010c05f531fa43e48e298ec60f050d4c6e36e833ea3d71cd48f5531981b218dc8c252cf86964b3a94ed29d01e14c5e06c80f0a62b14843908556a5d30d2c974531384e648e2988c6cf064d4c3e2d791a6902f153440b530d8e464c2e1b886f3261321b43eb53078252048c019530589a64872981c07901e54c0605f85df0e721d6297fc23725614a96952864ea5fb0fac22b52fb83fe4b7297cc78f0fd94bde8c68558a5eb487c3b052f384320602978c23d0ac54bbe1b7877502f54bb68c482fea5d7038c22c52e98452148495852e78dbe1432972c14f05f94abe31a92aea5c7036c22c83cd0ca14b8606c92dca5bf012c06852dd86e24ad407852db8c6e4ae4954864ea5b31bcc96bc77911294b560a782fea41b48342ab520fa41e0732969c5ad07294b460a0817aa59f1c8c1b852cd847614c42b252cb834a142a964c63508ad4b1e2e683bca58b064c28d84f98d9a13e2961c5a1252a4b068f48624a57f21e432852bd87fe06bc36f850aa5770eac23146f58756119c329c70f095d193632986f50c994ae611492b78e5a0dc295ac7670fb94ace3978370a5631cbc1b891ff0aad4abe06d8456a55b0a4c148844ea55721d432852a98fbe21ea953c23d09ba159a952d2a10ab11dd63ba87dca547155c950c84b10f14a7e8b480f2a53b201c3b0524f8c7e0a92922c0f322d2194291bc73f0fd148a636684f6a42708640c4520d8de6480e4368844a4034a5c8f9d18d01e54736227844907fe14da8d6c851108546861028854a30b03c432791698ed221ea8b0c3ab095d44c606d80f2a23f045433782ca9f63006401281369877012c8b442c186d20b02451c5ab0c5922862a091cc8e8f09143a3489f879a44c244ec03b23e5226e1af9200913348149014897884e447a448c42d249d223e01e8c3a911702548d0439d87060e72444c3651f61220e1af923690ff0ddc922487d86ee48a23d9c5fd0f6521de2a1920c909b0de48d642578486095a420c38324250aae12482aa84a3090c128437386be0dca151c365054509ee123827a84ff091c13f427d848e09f21fec37b07f920ce11991848aaf15042ab43a386f20e8a1d4c37907510bc61b182f084cb09141324263848a098a130c24504c10a961b282a4853f0d9414f43f986f60fe2150c36505410ac612482b0855b092415647e186be45821b7c35f06dd0db61af836c86d70d7c1b5438b86ee0e2a1c4c37707110e3e1bb838e88e70df423943a586f20e921d3c379074d11be1be846e88ef0df423b447186fa11c227cc54309f1115e2a384568ef71f843bd40978fc2025a3efc7e10fbd1ec63f087b08ed31f843b44205909a08123bbc84d0eed2036426880c8fa721344194767909a1d9a3bac84d0ee9005e3e980168f1f1f4c3c7475f8fa61d7a3a9c7d30ea51ef63e987bc8e8321043a0482b908220aa3aec8410eb92066420881890eb21dc43a480b90ee202a3d6c8770f591976441865c903f220c40f486d9122223a417c891105d1f2e44887ca90a32264428474591321d12416c8991059207644c881c900f226440347c991321f2241ec86d107920a643688288fa321b43e847c590da1f1241dc87f10751ffe43f87fe8eb721fc3ad48279116209a3e1c88b0f851e0e44487828e6b222439a48119112204237dc89f0df5218645186fa90af226c37d485591421bea429c89d0df5214644b86fa8cbb21f432e45ff90c217fa2bcc8530af11e0e42885788f03215c2bc477f90aa15e2102c78104091df63bf82048ef71e0c10247558efa08123a2c77b0409025e3aa8096802f1d1400b47418e82005a39ec73d002d1cee39d80168e6b1cd400b529b889e105a94cc04f0fdd0ca61b0832886470d84191432586c20c92193c361064d13de2a184f6892f151424b44958a8a125224cc545093111662a3845887ef0dec1fb43fb86f60fea1fac37b07e911d61be84748aab15042aa45538a82154a940c2372501474e1bf91d2a4a315349285267849a499a92fc38524bd4a5e11a9234a3fb1cbc8fe52478bfa491a911c383244548961c19224890f19bc24352098706482294ac5a104b147ee1b091faa42f0e0c90b51f586f247d2442c37f11090e6e2d4839aa34b0d9c8d244698a9e11a28b1c38322c50e661bf83988a0b152c282439586fe0e5220cc3830831104e1c1841288230e0c20844638a9e118a230c54f08c1119e2a7846685f70da417d42ff86d20bfa180c369060111fe1c2847e86830d9c1a0433b86ce0cea19cc367067109b6125826c8cff093433f42c5849e0b12164c24f059112061c28480877b0e041de44b18a9a12c2257c54d095d12b62a684ac85f30da417c42fd86d20bf2166c24f05990b1e12782c68597093c1654287849a0a1a1dfc381077d0eee1c083ba876f0e041db43b987020ee220ac3830829105e1c18416890b0e1424244a98a9a12a2255c54d0955158e2a485628a1b152c28645098a961422283c54b0a0d142e2a5850aa2ef0e0c8bb45618a9215822afc5490abd15962a48564a50b0e04942527f89ae49fa92dc38524b5473e2a691cea3ef093c8fb51db86d2)) (q (ReplayFast.packedGroup 6 0x16c02483691bca095400c878504da1cdc6cb4de5813e517c75d83c700b6012412a8e6f0f1a1d443f5807f10fa05ac21480d11bca07a47744d978b0a16c490b8451074d363e04580ba9af34a74a388d7f1b2e51cc6c394671b1e17ec6bc4d8fa8e6361ca3a86550cb60124a2f83691b06363c1e282550f1a1fac1c58429085a3644a358d6ea8eb01241bb9475049251dea288780a8eb517c2db8d82a8e7107c024945f04aa1e343f5838b078a360aa38cd75253b4a74a36546f8e860e2aa36d45f1d5d4a7694e8e0aa8d713ec04f8485082e0094a34c58504d9213601e83cd0f1a1fac43e842d083e213294ece8f28d20f3494e887ca8d300ec3a1529d80763b8c216841f04aa21362db83cd00b61e143c687870e6e1d4439c884d00fe01f42ee822d01b6191c94e546786ce519630880a9050d518e2db805b049217ec12a87850f1a1e1c39b87830ea21ce442683a90cb6196432b807f0bba177c31a93bf0e4a208c42a4d9b8b5e366aa30c03b04ad4c962fd87829caf09bc7124e518bfa0fe2589cb1319bb33746474e3b9dae07046ec4cdd86060c1c66e4d9b9b363892701c59d264a095a6d7d1ef00fd36862a380e30409284650883051425366ea2f83670e2e087c1b487ef072a006400d801d006a013c026826d0b0a161c2d885e9050e366c23384149b370d9c1b482cd1b3636841bd808d1bb2362475783c11c16016c1b38369059a090c6d787370e6a0ea407e80fb091246fc72b4daf8f0a4f7a6d0cdd31d5238ec6c38e031ca20de4123808b00b603eca3093de9b3736fc6cc8dab1b4636bc6b78d9b1b420de412480fb00b6025412b94618e821e32a2fc36928bb1734a2dc06904d9501e022816b280d51663029208a8af168412a91e92371515601180d0a8a71d0c1c754518f1e0952a27c62110d651363c78252a89705cc03f54498b524a62a23c08d288b1e343ae80bea8874d1c12a54418b6e0e8aa1fc4fb241150f604a85fd07f550ee04680be99830d141a58cc0a87316bc8e94bd786d22f5c1838aa0a86f11043f754358eda1e2c9ef543387ba0e52a18c6630ce950be1ee942d8b520e52a15c36706d250a608a866f0599509e302862ca84b01343f75423809e0e6aa10c8670c3d33e6a0580ba873311041cc4c7d99f20c1c63e541f90de1942a0ec63705421ec4430541b86ba05940b8941d060e2fb4a0d8a66a83b0d741b48bd71496506e06c92390f5a1df2a0cc16b113d505e33282c6a82b0d146165413a66a02faa08c08b017d503e18a940d8bf63e12a05c75b0f1150260f49166969f198c33e4b4d969e2d341a38b60a80f047c8e48256a80b16b421e8394a8070f342db940180b60ea29f7c21b041a4fbc1ee8188a7ff011408f93fda39209529f7c5a9043608349f753fb878a16dc7cb53f98936495a9fbc5c3077911ce32d810308e54fd60858134a7e70da4609cc13156e0c0c61753f1817e06cc1ad53efa34e013c0c053ed8cc6497a9f5c6370c9d4efe25f93bea7d30d843678850a7cf082c109938aa7cb30bc1a38c22a5bb1cb411992dca7c711ec25846698cda19a29f0c6cf0de50af615e8663022d4f7e0228250a7bb18dc32853db84161192995c0e326554f660a88182a7af01fc9ead1ef04a94f4e0d786df0a114e163909384a7a31cc49e353cfa56a0dca9e6c19127971b3c19253c98e42144c2ab53c78476158a9e2c72f27854d3611a934ca78708d42ac42f18d22052417853c18a4207329dfc1410d0a125a96cc52325b14ef643a86faa777168c1c652d986924b629dcd18900660ad417e53b78a36354a9dac307027e1a1c17853b3897e35029d6d3ad16494ec60ad84b0a41b1b3490651458d0a1ad20cfc19f03d9441e5618897220e10b48a251438226043c1104fc3a2863f0c210911a9777147428f851117752a2e9d8851d0a422a2a9d8cb150a3e2a6a9d7c4c31a1d4eb62608b00a757147428f8bb0a753068c1aa81eca74f0d9c0d18220a74b14b42b253a383460cfa9d0c1a5080a142a99fc079267d4dfe0a4937e83bf077c3c8539f809e04d29cec3270f971f2c3eb5365a6ca0e2a959c23725654dd6332867a865348e49ba8328a73708cc91c93998e5a487c3ea8372a72f089c38f80b726854cde4289336a41f089c3b38777241d4e568c680f0a6734ce4078539380b209920bdc07902f54c561159314a7231b34379538f901621229c6c0cf06ae3e7a9c5c0cf03d94e260ad84aea70f054425753858aaa480c3785345845a4d12906c72124194e0e1c283830a0d4e060d181f0a6ff1a44177537d880e06b4285533d8c6a1d843b3880710f24cf29bcc3ff26f14dee0a4869123414de637e87010a16084c2325377a5ae07329bac7cb0f514b660c886cf25b207329b9c15122c14dc61b087c90e8a0c9409d82a705f94dbe109850a8eff116422b85b70efe0fea9b6c0bb26d71d7c3f6536984fe01649b3c7410f454d962ef93638e721f929b0c6dd05060cfa994c36726514d7e3b987d906e54d761d78462a6b7069429681f2a6b306bc19e53578afa4d562c5867aa6a7108486f529da53a115a9a8c371039a4d3e3bb87dca69b036c078534ba43e48e49a4c27305314d1e97c838ca68b18d406d9184a687187498c531183224c429a0c19f034200ca988c34926214cfe09f817aa67b11641e48650a677198c92b53398eca) (q (ReplayFast.packedGroup 6 0x9746108377048a0d7407d87350122359c7388a3ea5f31f7c4435233887250fa3c0c2b10f7a1e028a2c7290d6a221c3ef83729f2f1ca41b9487f885221fa774c57d0b1619d2752c36706d2303c6088345169539c611993389cbf036411993309caf0d246534d799af2382a6bfc16b1afd36e68c982629aff0f4c9374d79854e36e42d18ee905a6397c6e680451af24f7c3c6876f1afe047a6dcd42b1f2e39c40248e571b72366407e8da504aa1e343b7811f02d635ba72bcdd91af23a7420d804906ce0da412a878d0ede04840d98e569d3b0124a294e958b0e15fc2f94d7981ee35e2743c307061231da738cf971b4e373414a8ea51d0e0a447384e87808a50ac74a836706d209543c2878d0f1246c43b788670cca0b3472f801d005645140d981c301a23a7420d84391d0e48cc1458e32a46717ec3128349248d451607e811b1aff05ac6bf4f9786d245fa54fc30506122a7a76ec61d23093abe74180969d43016403f4e8384b609c272bc6651c770b3400e802b01a1389621d94589bff1e3c12b485d89de0fea04bc0971b110c8671d9410812f0c847718e0b1cae167471282530f0a1cdc75087870e721e343f587512362517c75785b710ba090c04b83cd00b637fc2ee85df074e01f474787250c6a10cc2ff87b31d7d365e2c3826c90bb0c84771828d1c790c8642e94671c4a517c7578e3d0bf60c8242ece2528be21747574d6da3d2188242ecebf0bf20c861908e531cae16dc1bc8e0b0b3a090c12987850f1a1e0c3a8865510ba37640228e671b1205ac637c3cd1c6d0c867058e570b3a090c04b8e2528be086c38682150e263a0c6cb8321009a10d421f850b1f2e0de42db82550f0a31bc75f85f90f06195432d8ecb0b5e11fc8d3867509aa12ba637cd97012e0c842208ee297af1884435d45110d50c8676e8e831c16395c2ce836706ba0da412a87850f1a1e1c39b87510e723e5c1bc85b71ada362473383cd00b601fca3185df0bba0ea40af8309060e1a9c34286ad17ae506c637832128393e5ea368e249dbb3b8c6cb8097051a38f421e8e831c16395c2ce841b052609543c6875d1b66504476b81c51cf93aee35785de9b2f3a3c7418e0b1cae167412a8e0b1cae167404b841b1c4a517c3c687eb1b2e0e2a754d2f904ad3a8670580491d1e382c0208097088236ca741ce0b00763622740c3e7234d39d60b7811e9bff382c01d8097083637fa72bce571db937fe6ff838a9cdf16849194e618b6e177272cc0bf266a46e270cd1af07f138463d1875d282137fe72b8e2528be0f4c1e38eba9bf747bc9ef4df78cc646fa6fac6eb28ad37be012801905aa04d26f2c3c71d5d025e712826f012d36ae33185949b37162c1434d838d8617ca6bcc36706d251aa3aac03d0fda1f943a9873900fe0c1c7cb46078ea238da04bcd9b012e181c2ce859b1bf5181e75085a31c31025e04b8edc851f1efc3aa40979c4a366c04b828f1af2517c6f786a70b5619c46c18e831bca181a6c1d45f06d245cc125804904aa35ec3c687eb1b060f4c43e8df50b62165430282951b55360ea2f8d829beb012412a8d7b0f0e360c39c83d31f2d208640588208c0f3894a2f8d9b1d0616dc121861506d2094c3c2878d0f0e46c43a887390bbe1774392862d0b0a1814303826d1d0e38cc02987b31afe18dc01d85ff00f9217ea26885e9bdf38946cd83171af1371608187349aeb0124a2143f38af60fca42ec36706d2042416646d38282451431cc13902f117fe9f587a711110fce2c2862c812f35e41478dfb012e0c5e2d586750b1618b213cc5ab0ce9025e353945f1bfe386430a8df50ce235d41e285b706ee00f402d889f27f605ac42c885d1b8a1cdc0c587510fd60b4c16a83a7075201f41c58def1bee036c244824924ae384432d81030f060ac439a863904f20fcc36983170162025c2ff4e4d89f611fa147d45f0e0a1c4c1478dfb1c3237fc1e286791c9a1b1c2708c409c9b0a3ca2f8dff1bf638641e28df507c64fca721c0fb023d35ee0248d7b04a938de02d807e9b2701140b593d6851f35e4a2f94711cb2364c14783c71c6e39bc726828d1c85393672682931d0138de0249354851f3964024945f1d760f4c12a878d0fd60e2c1478e3728be398472682931ce939361b38369062a30846078c23060a0c0c1f28c6109c22aca147c28f28ce36ae6d584211d51364ea2f8d931b063934a38d45f1d063a846bf85b706d200ec1e6805b04aa1e343c387510e7201fc2ef815f0d4e2ac472f53558b6e16ac1e682550f0e1ce42ef86a726aa18b294ec04307164daca084ec98032009409a4e59a53a517c7648e591c9b012412a87870e724fec6dfc6a70cf135ee3c3873927f535e61b383691af23b746df8d7b1c9a0094a35c665059939366bd945f06ce0da41368587059a04247268e831bf6373412980451cbe1e343a88d7f1cb7016c0b5807e9c9b0d9c1b4826d0b0e0b3408480f71c9a37149378df502d635d2726c049268e095a6bdd45f1c9239346f78e5b009209544268d7aa53b0d9c1b48eeb858e0b142c3802504d93ba61b38369282e3922764c36706d2505c7264dbfa8be36fc7418de5879a35fa6dfd45f1b2f0f141e98d829af3517c6bc8ea11d76386477580491b260f1c6cb8dbf085a37926cbd45f1d760f1c0248d971d92107c6f2c74310f9365ea2f8ebb078e) (ReplayFast.packedGroup 6 0xf5c6c24dbd878216dc2b482550f1a1fac6de8deb9c420f5c7594dbd8ad2152c2a7838b0836107c9128e229b3f15342a78e63250a38726cec54d0a9e367a240c54d0a9e37aa1c4cddd0e163b842a584811aea384c6ce8e252932110c7038dfd1c2e166c20e83890fc62044a538df31d5a37726b8cddd0e1635c46de4e9f883a50fa6bacee10b3a35d474f4eb7807601649eb4e9f9bba1c2c75b8e9f1b513adea4c8e929d3f377438594991b6d0e662d6804d07313a2e02691a69c83152c2a78435244938b63858db69ae335c4a4b8da89c03091c2cc93248f03040c32d87809bff071405f470b9c1e37fc3858ee68e8715342a785b90b6e38b2385ce410e161d0c7004d8f8fda1d7c6c74e019dc23804217842d1db6522c7494e01808215242a58e010f1a1d74a0881b30a723a2a3a1c41b1c820104770859d0e864774a0847438e163904770874308363b84745c0410b3a3b6c43585fb0a92152c3128e738a3614846a44743883601042ce84311d261d0c75b4e418e1652447204e0180824d426ffc70b28da106c0208ee10b3a37fc3f68eb71c0137fe0208dff1dc138062a5870b0a9e181420c808528da10cca5080411dc2167474f91dd0836010405f81c5052639ca385c70b1c023b9c7458ec3011a109c763936b1c1d3b1e2a4854b0f1a1d74763536b9dc23b9c74593518b32095297bc3d310f93b1e05f8ebd836614da745c0411c1d38b675e92851c591d561e987549c031c2c6ee94971dc238047638e8b0b3637f2763c0431bf93a2e3858ddd1c023a2c3f6875f0a92152c9a88537083606cc05f808d1c0d3a2e2a4854b1d16106c2994e8b9c02525c7708eb71bf93806a4b8ee10a92152c2ce80410a6614dc20d81b31c021fb475b8e8b011a02fca0594a89d6f0e2c1e98d8c9c0301046ff4deb8b7216dc6f592851c013ab633282d304b93a1611b872f06e647fc9404dd1a6d60e2a6e4c54d0a9e16e42db8dc9250a3742711c54d0a9e16e42db8e23250a3ab2715d2f701e538862a6854f0b7216dc6f4ce21250a3a126eac54d0a9e38ac9428eb69b8f0424165470b9dc2371c6ea8edb1bd236b43858ec728863b3a763c0ad088d37a60568ec71d1610ac2238de38a92152c6efcd211a46144c6944dd5815a4a4c2258ec31db636b46ea84ef1d9d37566ea80ad041e085c2a58ba9052607ca6eac5490a96372e6a485211a99371e6d680ad041e085c6f18dd503de377c2778dcb1bd216642fc885d100a1e3c12c8dc69b9752ac0e282931b9552ae2a58ba8a953167412c54a789de0d72a52c315248d528e332810905a60b2aa50c43728d95276a5085490a9a52746a254a18a9215349d9549f80be16f41d35437809a16b4a1b549d897235429d9c4c527654a360a0823109721c849468554a38f471c1fd549b8bf2108c27783f4888715242a584430a6552662209292a92f10f42d69298a92b10841c754938a92152c5d88d4d0a2a354aa48c54b0a9e523e05486110831523633282caa91710c4a44c54b0a9e104c208801b0afa1fba243c54d0a96121aa43c42b071d52160848134a9070bf417f82b7290309a42ca547f8cca19f2a3ec0e3264d51ee9848556a8f3132441387e48e9b1d6c3a654758e5a18d41199473a4b60dcaa38c72b252e4c2695086508e771d6c39d52ab8e5a0db292dd2ab0fb5370698486f09b634f5404144818a9a152c2404d719ae237026d6c66324b512060858480890f0e142434d719b6251c46b8859b07161fb43c782551b39367e6d692851b3d51c60248d9c9b63106ca368db126a236f2a36c54b0a9e181420853518a92152c2994d7187a635c26d8c41d085636c297dc523016e089c38f834b25f64d42a33cbb128c7144c5d454598dbe06bc19f4add86960d2456e530b8e461b3498552c780d24b1aa2bd3630bb9514e1e7859b1d75514602f826290bb0234212885ca89b170c1dd51dd8eba47728e5d1cb2529206640c87baa88711ac287850509de1094690543f89de3482a0dcb0d098a348a9fec611082d4fee046842701754fce1be810101121cd29d8c533034a14f29aac5330a7a0694286533589d61a5c272432b86560b2a1fcc08d0bf20fe2998c5b7079a016c1d352418b724e4a918c5b7079a177a1fcc42707f13a962fd825524623e12738d24125293926216838a9c671a8c9d84dcd87d20eda6d3c04100763bca6d1c28103560ce26ccc103056235bc12a4d7985a64dd26b4c663181f13ec92f4245848a303c6b44d6f83161e126b4c2911b4d303e1228e0b1af2025c02485a30522368c6cc80fb181e36926b2d2cf0e8a1f52607c2db04aa1e148c9818b055e15c413280591add24e6114935082434ff4090435d82060d7223ac5a3009209521aec65b08e909161228e7c8537368442a425d8b5619f2122cd79041a08541228da303da0b5c04b8ea505b63692122ce0b1af235946e682d71af2392407d80451ad2025c122836706ba0da41458e33062a24e45e38c21181e0a6c173825d27be1e1439a8a3f012239c2717c16d00fd359616b8d649acf00441584d659ca6025c1b383691aca359c16d8c0f18220d1c60f4de78b562d3a6b3c28b1c5d35962d18049012e0d9c1ae8369062a09545e38c21181e1e1414d82e72362359c6b28295147e379c11985fb04fe024499c4d67862a0d9c1b48c0f012e2f1c17382db0536)))) (q (q (ReplayFast.packedGroup 6 0x1a1c31c5511841212b29acc2bb26b1543e34293e88f0309243c0550d83460d54a85c2b306795426125824f05f5541e9f486cf069222343784e178c86385a871c2bb06793e4e8718f9321a904e609c8178aa0b012c0985503895a12a40ac83baaa030e141c084a8a9ff093c1c2866f0b2953f62f886c6a9f7015403e54f9856e0bf2060c305018153de15b92e4a9eb462c25754f3845628aaa78d1bf0a1953be36681930de24b5e96b81ca8e77430485883c521511ad639d80be8c7318e435a54ed8e4e1562a75c02b004a03a2a74c2b323b5539e0ad8300a4f349e42ab54e59dee3eec1e98f98a8a31fdca284c9f86120c0c64f4e27a066389c80e54e384220c02a70c13f05dd537e2858505035246faa6ec6850931536e3958558a9b34a141f14f69840211627afcf691ebd535e787901d07a640caa6ac5b71c05534e25c8d42871f01241c754c1a9823d62a68c79102b9533e19882209b6300ec6d854cd835e069c24254cb807651841e6805b23e153260ad82fea98f13443634db99b721e1277ec03b00823bf2835c3c720d5531626193c2a9873d9489083c7226951be024946ea84350843c454c1a2260f1c89754518b7a5142a5fc209095d52f61048566a97742a479283c7216152e61e5912c910708a41a58882a3bb20bc3eb51d58082477405e41d1a3aa0fea0e7c1cf03f20742a5bc001071552d66aa8ce9060a3252195c2d1065552ce25d8b1ea5df08bc97754b1887e0e5aa57d02f295b40741e88f0ea94f06bc1a0516f9e1e529c80e4f5f9ebe45bc79e54ab80ce128c1de53ada75e4eb28cac687027e46823d1c7510f45098e8ca82628fef1e5c3fb91f4a953109c22b52d1897e4b42a53c3c7204d528601c8f0ca93b0e8424c549582120b22a48c3cd07a643fa3f0d28123fe1f82060c6870d6d02f606080030179522e01e807d245b48b443e5273a4e615627c5c1a30679192e42488750c953e267c5841f1f113e4e2108f92a8af515c1c54c3b849630ea03dc03b00f51e061be8780a89f1684a274d998cb636628e5c041239539c60208e708da712fc369529b8c124a6a160c59105814dae34d936aa90f38948884dff811637fa426c59f10994836289920c8bff18dc2ff4d7b8b3635ea9e0c22b27814cfe116933ea5b71cb496d52e184664b8275ac5bf1d69388e7128e229b7b08d46de5467808a0952a21c043292950fe02194869b430d946d053b78a2a4eda9d7c4c5275d4cb6071932ca62f08cc98b52b1846a4ac29eac5a327a9398e0ab8e629b4f01246d353e38d364f8a9e6c34927994e9611d93a4a74314bc9d052cf84524b3a9adc23b26b54c1611e930491230ddc448488f86ee223a3d9c2470f651f8639787e0a7ab01241c5538fa71e4f544c5834512394f561a3834b12094e3e4bc89a50692241a97bc59b25ed3a762d18e9ca7130f441c6537989f6105a9b5c5930b22462c01983b3095d4d4620180e508c54c963519388a5c716fc2e08718a4ef090c931c7350f0a0942442c5a911090bbe34382eea45f155c9c78458a3a7069428450cb84761582767c06707713b1e108820903dd3ad630085a50b293a0629784849ceb018c1104e6384ce0bfa72dca6b0986286a720cd531a22130c5934e299c52390471283cd222139067118f3a9c5338a47118f389c53389487b4e27878a409a712c3d3078e44b2711cf57078a3d1203dd3d500f50b2e33482ca82f308bc0bc4e21845208cc1178a0a9c3b3874214841f21c1387686884232195386e31a80db0fba1f6c3b3880d10ea4b8c0794e178c821652709c52b07fe4de42b282070416142c703c70908c936f606c9395252d226e397889a9b0b036c31a84589ad7199433a47e5814e140420b470b8c6a51c229fc30506062cd2049c0931daa36b476785d11b7a024c1e4848b073e15341f38d06892716bca124473891611ca1c4cd070972342a090c0fd27fd037e022812081271f947498dbd1b1a0f340498e0f1b0a39aa049cdbd1b1a0f342e883891dce16bc2e88ddd2526106c3858dbd1b1a016c1e68dad090214fc7678e6b1c1e35ac6db803b23a6390476d8ec30bf213bc12b87850f1a1cdc8de875107520fec71b807d0926024c0b8933901be4cc26fed467175537ce32d8e008fcb36f470783c50b360e1c1cf84810ba201241c687e50e72177c35383e324ed367e0af8d9e9bd700748d34de980020e326eac7f70f19372601c8e5a9b7f15342a78de89b7b153c2a68e27250a3aca6cfc6a724b9121e8e484869b0b1674a03800d1b2535fe07e8e749aef012c2d78e809aeb03ec15747038e961daa243c045023d12062dc85b71b3e17442408dd50d5e1c4438186c7090d1d0e0f48534890f0874107949d03122c92240c5b90b6e367c2b485490a9a35dc2438d7509020464931874309ca37ac07e8d7e8e8715342a78e29250a3ad2240c5b90b6e367c6ba8d770ad23774240874322fe0b4c01d815f05b209543c587c51b7e0c3a6bbc5b90b6e367c6c28dc91aee16dc7594d778b7215a42d8854d0a9e4a141db8e1b1aee0f041eb80fb02d649bc7104d858b7216dc2b485b109021d0c0af8d75007609543c687511b0a3aca6cec05304d936162a6854f076e48bc1e0805300fd35d62a6854f1b0a4a146bb47438b7216dc2e8811909021c2c6ce85490a9a13941e08d750e8636f4024803b1c42) (ReplayFast.packedGroup 6 0x469a611c23b0a62308c2b04c2d8c6e341a611c4dd09be033c298823b0aca1c6c9c68c43184630b41a18c611492319c61e93bd84660dc2633c7db10ea34446038d570bb24f72616c4df18c213746368c4926b608ec2b2871b09a6176461e8c2d17aa3194633835f0c6e4f742a286850daa4ef2621c359025607d2611c53104764e3426e84d31886308c62f8c350bb208ec2b2871b06be2f4462c8c270c6e4f742a286850d9e4ef2611c53104764e342b2871b188e4f946118bca9887137c6304c23ab9e308c62186372a1e1f52ae8c2330e5a386c1b855cf985e290c11992b6ab9b18dc15287a71a0d572e31b864f0f4e0a92683c7251a0d3da631f932b2b6e0a92439c6350e4a1764328887310f2207c7b455c9a79e03c28e4c37f070238a22c8c04504aa472408d42bd8b220af27b4c80d1ed10af62c982bd0065571e331847eab8b161c2f955c38b8617caae0c531219556fe1db83bd00c61192adec04f072d56ee3068410ab7351f499595b7901a1eba049c0931dc156d611e84df2b671cc42b355ab8b460482931c24300b2498a654c3812b552f061a38bc096e32dc465455b18e561c8467d55af9a3233341a58b8ea71300e49c4559d85025672accc60b2b3140ee2d1903aab1b07a4ac65561845a5582679c72519e553e634e94f8a9c30c1ca7053598dbe4d62975c63f25d553de34e94f69f171b647c554c98d4653229f1c15527c54e8636d93a0a83b0d94a0e55ad82b61392ac0d58129b556ae2e28594aa53430c7c1842d2151363e6c7838aa76710ac7c14d45a76635146a853b3a76654a2ad4c6090821569ead290f707924442ad2c3c3079e44b2ad1cfb72272108488645bf8b7e1912ad0c3ab2649534ea698d4e8fcf20ec3f3559f883a3eaa28cc5190a3e3522acec1ab2abd566e8a59127079a3d42a69d4d316454a8e39592a30c9d5656aca957c8c971cac3258556ab33171c3225597a56e565695495789ca302547285593862a3662ac8d1ef04a14d1e23a85a300924d1a81dc59f0b3640eaac7c59d0b42168c890558d8096553aac5c05900f5562627584e302a212c2a81c3452a0551ee395947aab0f42a479283d32181403e79690eb07a64332566c30515993f467e8816b201d486622d9218ab0b3f8c0b590aa8cdf461c0c441158cde0452879c0451e05406e2d082549e6f16746c94ea99e6e43cc80d90d5007a3aa497b54b380b601648274c9da9663272ac1c309161d56063959308a4b71cb492d92b8aaff135c90e55398a2a3482a81c191127131d60c0818702a2138a5b4c30718e918e6183863895072a0c5b453af845e0c24abe4a8386122a0a683c5d90ca132765808d071a1d2b5638785c52a0654e229fc53f193a0c2456a53ada75a4ebc590557d8e5a0dcaabdc5a328dd2b2e1828309159555e6396864ea5434a843265577845e05da8cbd19723f955d60848130a54b1cac9525573846e55c6397855923fe4aca7eac16d1fa935166a284b9164955be1ff8462aadb4aa495b5529aa522c82a41d50929055206a84815b299253e4a404cc387020dfc1f24bbd87020dfc1f04b71977a0d1c1a58b70977b330c1a28bbc998f1b3c0c88cc6a5af1b340c9851b09ed331e96b86f296d32da41818a98993b14fc64e4b75998e0d1c1a58b74998f2f0c1a28cc6aad72cf41818ca0a6eb16ac9ba51098a3a155a883ca2914d12b0e10882190156461a38ac7170e2a182c14395510142088244bcac3220e225c217842b221155a602f8264945328a4515834914a9559e30e93e0a3034604988526ba4d61652ab2c5230a323532514c347069628a2ab1c4d30309558611782251455557e1a9833eaabb04c416b5547846e1562a93c1a306ae0cf2a5fc86d0dd94a2e38b87152a8e4a2c136537389ae4dca08ac11509092f161828bc4947b290463083051479299e095925894a71c24387835314970acca93833c944752fc2b34a119446284418483071495288e5338a230606294a513ca490696289aaadca7f06962abaaacc3b500d5555e11d8566a75f057c9d693af098e342aa2ac01928a954ee7a9953b217955561e28e6095072a1c1828a82aaa70d4c1598da2aaa30294aa04cf789d642f2654cb7d19520d2467b4b6d868e2db2aa7c10b02612dae1a38b6aaa9b1994164554b862a222a679c7270e5233ca64fc05b11392b5e56b830515f131f664f8c7caa9316846c951f1807647c4128554780ca54b2828c05b00b24142aa2cf5322520f348a855439cc64ee2a87c5452a1d341e25f8d06a96752cc25e84c71a8952cea598b24aa83182c143553f9ea644341e39128aa7b3d4c88683d322a154ee0b58fe8aa7317141db52d98c3a4b62655ccfb16fe0d246554c87828204fc64342c19cc60b02a7ad50129e92ade1848ab6aa6f16846d84e9fa27244348a38e9f229d2d7e636834b16bd54d659f834b17a954b638b87090e2a1c04a965133a2660f1c88e5533813602641104f698d0a0e847b48498aa630f8c1f484d7077d54be26b9386aa5b172c1365515a30e5454019552b82564982a94c4b7163d549e10882fca75f4ebc6a8552587a63be2a91c02b02615486126824f133a529c4bc551faa1225928c0d18127c1547609d8300aa37082417e551990461f727c5c35505763e2aa8bc80d0fb950260849408aa2b04940c055138b0e162c3224639827e)) (q (ReplayFast.packedGroup 6 0x40048459003212139c678d907f20024234845816d01fa39c2841c5af0cf941fe83f9433084e582283fc42f211d400e840824328c20df407e805b29961e1405887349fff106c8df900309363ffc84796d7285e4222801d0872dae42527ffd1bf09123ffcb6b908320053ffe83f8ffeac135b5c842507fac1241fa841d0832c135824a0146078c0e1e32a19cf1b0836162c2bf87ef072a006cb258427083650cc8009085211a518420a83d70f0a11448408737266150ce84894332119592e20d857f0fde006c2c58f1b0232109c21784b302da5b6c8479091210a592c9bc84152102422ca88848b030e2c7ab6dcf1b02da106c2bf83950782400408ec599007e51843c68db10ede1d4405b807f001a0472b6cc6632daf13ec24256d589c2061a8bcc23d22f15b4e34c92d4a56b4ad4077428f827e0a3ca7056d18c6e3ecc91c56cf868a4ae2b66c3032b295b2e0c8834903995b262be858b0cf921ae435967ead8f0f041ca56c583e250e40f656c3819e07cab60c43f25315afe04681c5084a02fab5ec5f1234d5a16b42940ea5fb1f74406863501b64bf406d87dd0fb61d9c43a80f12bde5aee056861508955ae604995f4a65f153499756b78cd20b3276ec71f1db95ad62bf862c8647064419155e7867a1b6433e40f598fa2ce2077c0ef03f603d235bc7250fb21f6c44088752bce1adab59c363027e1deab58c211067924e639181930a3624e2b57c0db25b94e761a292b903224e72871c6d921c5559e38f9566ad5b15ec2c3867ca5434a8494b56ab8d321b1ab54c4c30ab14c2631b872b261257a2b53c4fd08fd263e08a8e32931b263c4c68032ad4b476c27456a398c20c2455c4e1d9c3a43b2b50c41b06fe5a3c905560f8206583a6b7c1031ade583ab4fc59d04a55a76888842d22b15a6e3028416ad33179c2f68594ad2f1c1c19e54d1a9a20882b4ac42d2069502e0208255281602e26a3cd47097e2c9ab49cb0d1a3e12fc69356918b1e160c316568f8b1a1604316568d8b0a15f42f9568b8d320bf209cc729028204e4af65689a68207b2b43c4dd030d187e10287dd10aa5a1c64092b70c3d5a1e391871d06195a168d8878525295a0e01f81bf017d35b62d08d6d25295a061178233143d59fe2fd8624acfb2e5c69485211a4559ee123808b0e694db69b6887cac5f16b4a13546f886a58ba6dcc5a307a251ba131cdb90ad615a4131827c9b7309546dc87850ade46c413e53238b3a518499192309b7336e412a53858a4208ac9c251ffabd247fcabe5679834a08ec29681f0acef036499c56758d2e12a2b39c0cf089d59c616891daacdf170c1db41ad8b5e15842af82070e6250c40d6566d8cc64942b35c52d219506b628486fd0abd06a60d681a8acd305448ef5667acb61bba3f3c7e70a494dde9bb86f098f316bc33a4af5a3b604548e74ad395ea0c241828ad295eb31e457a566587ae594ab22d64508cd598e1459458acc3198433191d2acbb06bc97384832cb9597e0d7965d8dbe0cf2b2dc8952cb31f7c1b851618d2e13548b052f9a5f21acab2bc5830b2619d2b2ac3491949594e2d78394aca316bc8d3801f0b29593e2d38674ac9b075c0984c79860e31e2b25c3d9072957ae38086ff2bd559263808460835306a40195313a43e4c4a703c2110432381c2865511895612a410c870f08cd4d3ead986972a210dbe9a7836eac8f1184231870f2c8b0864258536f88c2118c384936ea5cf06bc97356438c2a1122b20c6d70db61652b1fc04f234d58f600f80310261548e00d9522ac77170434d85948007151c2a18002ac7320f429256378e62157ab1ac0432c421fec1c556338a8e150c04a85fd07f958c62a385430a8a15046ad83ab1a7d58be02680d0ac5b0094098562b8f1e4a52689c5430a8214bc2988d12ac53218c8dc562781ee04c26eacdd52881000e3f987370ffe1f8c1fb8003071558862a385432c4158962a2854102da1324b0e88111049588e2a385430bf20fd2a20c5470a8a5102b10c08d07ed587e0e08524ac3b150c2a280fd08e1586e1fb91bd106d49ae1bf839124d5586639b9402ac2f016c1d25615813e0342b09c65b08ed58468d8809104fe065439a560f8cb60abab06c6af07aa178ab05c5f907f558263fc878f28c11d562dc80590fc61d54b03d1932725581626c80829ed3038c7b45603a8ca1192b00c3690d321c62affc2290c6e1cb406c93dd10f2496c3b3820503724c5a9fec0a927f957f603495fca2d708f42b0506b8e02119a833d16b04d9418e1e9906a9e2b418c83383cd1e2957f62e683baabf71a7c25755f98cd6199c38c55f78d361c6433584b0abeb198432f8718a49f038c92751978e5e465aaf9c5a50be5465e11b91968d271a543498594abe31cb4419916927b94d7e1b982010fb21dcc0bd533f84660c0c9af933eabdf18d432753cf84664f3a922c23301b61cb431a9244abdb1a1425f86b6abd70eac8b0821908cd4f3e9e780f2a9bb050425f94dc82f708b40bd47758eea55f2af4c72b2785211e39293c3108e212444088750d62579e37c8650abcb0c248fe40838d2e12ba040c08300020202af1c3552745578639884db0abd577e02695dd8b52469aaedc5cd04d957662e4871897e318d431b8bf0abaf112c22395d58b5a469a439c4bb10e5574e26e8560ab9f1cc426f8562aa1f08ccacb4c678af6) (q (ReplayFast.packedGroup 6 0x8e492581ec926712dc4f3464bab6a23b21efc64b07be106cb47893287bf27244f289f507be27724fec4b513510f7e32584b509660dfc1c083df135127e6396865093eb27244ee85d11372143c1bf8383119a590c95049c989662ef44fe493386fe0e041c289c9126627d421389f91f3527261c083851392440c2108fbf09163ea24fec64b11da26a425d95b513cd27e62458f9493eb0dfc1c08383070a43d2499c42d083e24ca4e4c37f07020e1488a848b21fd26ce1c196a091db23b447584bd135123b647689e70966330a499c38107060e147d2848b1f5924be4f388ed897e23aa325c4b313a651dca5e864b2e5e5924475464b870212cca80870f07060e14255821908d20844383850d2e560d8c34094772e1e143c0d9972d11e614e4325971f11da27fc4fc8a09140a24cc2a086cd10aa212ca2548ed844a0e041c1846906c613144fa89c913fa280c2a181930c6a1b348ca80e3125d23a64d784c51365192e1bf8381070623b447488e704560f7c22485d10c2a23bc31a864aac935bf44ee54bd93a6106ca5e84b307020e14255821107065404383850d0a6552f625994bd13a523ce259970f11e6130c26389fe91e712cca3b970f11da13044795141ac924a9a892c4b32dd1440e1c08383070a45042459124a1eb440c24590f4ae6b02dc6de57338fba4b3ab98d73109665c3c1c0838509565404a3b88f304121bfcb7e856713fd5cc625994772e6213144755731ae5a2772b97c4b32a021bfc4dc92cd12255cb625994bdaa021bfc1c08385297a12aa4e6c63713995cae1c083851c6625aab94c2290326072ab79c6cd0e461bc2b58c08d0bfa09faa3bc381070a5c4a3e5c7cb2799505610b8718a5ef1a6417d47b585b61ed4b07522da32655a23dac7b50f2655a23dbc103062a0ac43db9246a3d7068c19c512981fa164288cc5450a8611da882c243008202348f55051848616842fc947690bb1d5c8de885c9f875bcca0a4faf9f863ebc88284271f39407e017802101a13ebe20f8fae97af00ec2d08bd69f5f10b47d7402986fe0e04a9f8bbd0702407c01482d91ea640bc89485a3007a09543c291932af6016cab4889d133226c4492872d0c6e22242ff87af085a1d9c98b458985660bec17c87072d6100a67a98bbd203e259c01485891eeb55ec8174589870209bc82885d1007a3dd48f88251133226c449282330f1a1cb431b86510ea221ec03f87df060655f2014c0290b1243ee13682708eab1d5497b501f86fe48b4855899906fe407c1bf8f3d070243ec5de803b04a21e343a88dc91c6e3f8c181830912ce26cc9918699223209bc16982faa45b2ef44a049338c6e24ca8dad1e5071940ae916807e9eeb0dfc1c1901f2056108420f91b51ee955a62de9568ae4f036411a80f0a72b08d49ca8556ae4b14c40678446ae47139499a84b0ae4308d49514cc38be2330a4e1c381070a15042a28547139223a44e184d32e25233e45e8e33119d5c7eb8f89ff0e562812b8fc7250e4e27f2b8ec23525495c6e8ab910f2e33107c89d57178ece03cab8ac9130a422772b89c15109555c4605b96caae1f1a5ca8052c98a5a5c0290dc0db084210b4964921b2bdd5c360a884d70955573e11e95ceae171a5c2689500ae130d249f05707842208240f85705847a1592b81c6c325215c060d29382adf30f3487e4e8592263a14b7c837f0706111cb4756f986fe0e0c226889713714a369a692f528f93a1674280ad0346260c4668999251a27ac4f2834725b94a3606c892a9d0b266474296f91d0a27ac391894f251a23ac11780ad119a279430e931912555bf626284b92dfa279c34b89d2adff0e041c2813f02825beab7ec4b3097254044e9528d847204ac0f84f8f8a26226a742c94f2706275c8be81f503e60464095823b11d626644ee8f8f130627ac2898e8506120c0c4f3896b21c30accb454e8587020e1494689d3095612cc7424f8f83e608ec4ee938313ae0dfc1c196fd13d6144c7c790d121c2108422389b8adfb26641a389eaadf725ac71989d2adf3033c4dc56f78c3a4a8ab7ac239274d5bce1a58b4ca82b50545a656f18d821cca281c15109b206121cbc7190a060e5a944c35725115bbe1a393e09b570e041d88dab2dbd180630086030e31533e31586290b2933161ac81f499570bcca674bc189f614da5b9ccab17822dcc1a58cc497830d145e056ed83d2432ab75c41f21715ba63989556adcf306c560830318715b960aa96deadc7198c24256e18142028c309558f8e1e1c04363440d81ca1032811d58f207640942cc9022ad3b5a747dd56df8d2e12b2b6ec23d0acd5b6e6b582d6ac97011c1c5447b87020ec40aa84ad08f61652b04c0c32a45359e18a8d6704fd10362068464a9db10dca1354e782a21a5c26c84aca89708ac28a8556904308d4a7644578d0a12fc0a0863501b6115c4108496a86711ac92851cb8d46539a84ac4fb02293846708940ca11316e475d508782e638da83fc0592895400e02d837d0e6e1cd423694029fff17348ed826c823b10b408e907a9ce3183427f8416872f57e4242411d883604749498fd2823b106c738801d0fde16a41cb83c11e363ffc800908d212205b408e4fff883639c400e87ef0b520e5c07b8f1b07ae40048489081299602dc8e54e718836594c21784271e3650cc73884b31ffe106ca17803f07ae) (ReplayFast.packedGroup 6 0x11a406980f1015a0a5c490869925060a6433f83331496247a14bc999116208dc01094db109221d4396802f0ca2280c3b28381070618bc23480d301e208640e68385114a539c31b892d108655c42a0835f0292247c3a28a67037223da017c29b052e175c2e8802f039a1a9c1bf838122e6389c16c87c29163008401481cd114a137c4ee48a5914a174401788df11de26640108029052e07341bf8381116257c43619486914b472414b47c384a61756038830e852f00bc23688e7133223140e6829709be26bc11a80212ae217544da8343068e0d2c4a0897d121204ac0d18239271517560e6829709be26bc01088c5046a55c41a18385070626d41a3834b128225f4484812b25ce14cc930402f805e11b61c0837f039a17c41f143df8c6e22e21bac0db1c5500be010815f00520f7c1c08385124622f4719802f06ea25f44628925135623fc11680d90a8a05043a2876101e50dd60108029039a1b0c8e4407790664bd444440718f861e1a017c02f116a01e4492402f919a22f44758079005e0f7c2c6828711ae18dc16c88cf114a2304038807702e20dd41bf8381070a240c13a826f1c4e266439682510f0a1cd446d86512af20f341e985d51c0211b487c48db90f61f7c95b834711b5240e137837f0702418c78a48eb919a096c0b2817107020e1445e8e3307be248c4be88c51356151447589b091ff06740c889ad12124b2427248eb81b2008431b82a50f5e212c10295e9033a06444d789ad25922422466c1cd004200a43618270917b26641ef89230606258c4b388bd124223ac419822f039a00843b0876510924f144b9970b12de15140a08745033a06444b892c912051eae8c6883287bf266418183df12d5160630e95ca87bf23342c08999129e073415992f704b600843d583df13ba4f0c421921f249e24aa3d5c7ab125523ce39884db29f91eae0e682b325ee096c870813b045e008492787ab0ee600a44f784db023205dc03c89a89173096c152458191722664487891f128e0e041c28e3312a605041c192e711e6073449382191142096c493820b070a0e0c9738957045e0d7c0e680210b0216341bf838113061ebc4258205032623fc230870112ba57a44ac95b3259a136c4a2862d128201e49084983854a18dc4ae492787060e04231490f839a0e041c190e10432260c0e682b325ee096c870821102760e141c192e7070238cc479822f00420dfc49389c513a2244c4878355067209cc14f87ab005227bc3b981190d8605dc03c83e3134d244e1af81931ac922e64cc830311d622e406983810706036406d891f1306249a45cc8eb01a60e041c188b51172244c4c1ca5308d1244e07189c091d7248406c88bc91431a6417f47e1807a40aa14dc5d104e10a5e0108028839b1f840e689e707060e144dc8a05130627ac973871d13ae150c36688a113fa24ac4f289dd0c6e47042ec89a905360a5a450c36512550a5e4898531052d0a6e1c28383039a260c97389d70326146c36689e70e3a28143f089b9136623acb7f82251142270449583650535228611296ff07020e0c231892b01a60d9445047e193d60e141c181cd13064b9c4eb8a0513ce1c744e189e50d9a150c4958365177907364f587e1138627ac0e689cd140a279c38e89132592275c2a186cf06c224ac4f28bbd8c6e4cda4e6c9eb13ce1c743f089dd0a3a270c4ee802113325bbc9019280938718744f247e18fc226e214bc2971d091f863f089c313991f863f089cd839a244a3f0c9dd139a5c044f589e70042275c2898bbd0fc127364dc850f13ce27ac010852f177a27743f0c96b0fc22662498c931139a249a3f0c347060a1f825dec9e713d61c74367836107020e1471988f3140a27744fec021125623344f295e90c6e46b24e1c37f07065c920e6c1cd13d526ce26e8bbc839b06cc1c18385039a143cb8a851b13ae4e0c3bcc505040e080e37e8564839b07341148998839b3cfc10189c3138228144f3871d136624ac1a486cf03220d841bf83830c7e218442b877910da07344fe9708840728144f3871d0d9e26cc0c88361125623344f2822701b218dc45082032a0d3cfe50289e70e3a1b3c4d9819106c20894b7f892b1986270445080d911992286010838107060e1445089dd1c26591c23088f30c5e4682661c547053526ce4dc89b30366407a504c22f2af928164f38381070a1a1434396fa940718dc45a49318c6a18fc49849ffa37648c24fec615015a11224facf3f1e920f147b1496792ce01e445e492386c20d9449149ef86a6274e15982d69267096c927492f86aa4e02479c5450a8627ba476c34924f5233e1c08385119d23a60cb9228853718fc14d4845819e33121f6d4bf1089008625988e907da0084259916b13ba274c25b88ed13cd0a5e1bf8383088a0a5c22348ed93a612d42598cc31351192e31a959687db23b44e94021ae620fb44e989fd004227721f6c02113ba12cc66197311266274a1efc72f0e46280a010d73113a6192c4fa80210c9623cc20d973113a60e041c1892f2d1e27944f5861d22060fb48a089c0804323cc20d83df005e008406892c913ad27d64d484bb13cd192eb98864b13a523ce47983df015a407c2958999122627ac4eb8939869624e2479c531137123a61c0838509560824a8086ff06fe159c1f088f3096651dcb8788e911cd1ede32d87b69393))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc078805b006e023403f874d017d27f628e96f693f308b403c89f1a53e341a3fbc04f27e9178e3fb95688bc3178c2b485e093db00e471749eb8b8a5762010c021299d27a6010969893cf0084b2849e5804259024eec0212c7506a601081a893af0084b4449d180424d02349c0210d25273e01092ec8cdf008433749cd80422b0a4e2c0212905270e010948093830084aa149b9804254524dac0211c2d26ce0108eb4936300849dc49af80424c1a4d6c021187507de01081f6935700848c449a98042461a4d3c021231500ce01080328b2b00842ca4999847a574a47ac24f049623d44b24995849e092c93a4915922a11224c1c2152829260638f934292fb08cc1b948cf8e46233a466c34b119925ee31b89f892e708c4b544971812e5ae24b7c0691ffd25ae210963492cf08dc8ff42c18b260b024b1c2d5251d2586397954692bb19acb53495989ba45e24abc59d28cd254e11b968092a3027ca37494f89a24d3a4a3c4332c5d251639795b0881b190420649418692331a115c22b24f1248e28d94ee85831a7416049218b8e4a2a060c72901812456227852f0831243e18484c5232d240e31b837e91eb49d447248e3a566488415248db92f2064448348c58c6e565a3d3c6370e5648e43d3864e864b241c290899e83f30c940fc893c915f1b2436686cf2a4107e645781f9064a24a4127824b049a1c8c46d88b712a2256c11993bd0a8a18dc3ee87d5243e23140c6891506720bec4818936918b24a445b80d906ca093c12588e3121e0812457c32512bd07e6192895f049e0c9412591cb115e23d446281f90e46236c1b887d5122b487c127824d031a0ce44948365116e24d44ad8937247218dc367831d10a22224171907491eb093c125895f11b6391c70f8e5d05b624d2462c32512be22bc127824b23960c9446d88c504524b3c3ee87d5243e238e4948365049e22dc49a895b01b218dc10282a505ce0b8483a48c5864a22bc46d8723049e092c8e58929116e24d44ad88fb277a18dc46287d5124a4fa449b48af927a0c964948365049e00c4126801f05ae0c9445789a5118626844bc80d90c6e1c7c234833b06722484462899d27da1b240c68965120e150c1c2937b133604c4a739656915f0c9412782d7125222bc47189410c6e1cb4127824d271e0ce40c6833b0d920b5c23493ed124224a41b28031003e04c4b2b892329ce23d448a8229069623644f880d926f5245649483651166245406c823326f5250648d834b140d24963ea921f0fba0d9406c823311122446176820491eb15142a189ec91c70464127824b118a04ac45f898911c6595c11992f712c20c0c09f957d0fb21dcc0ba807904e217c44bd48af864a22bc4628980915f0c944f488ad0fae21b448888cd130211a44ea48ad8e464ef496788b2864b093c16b81191252093419289a5140e236431b872d046622bc9de87dd0eee22b448e8191038e02b414c86152b2d22b6494832511b2281c4d2872d049e0b5c45793bd0faa487c91c82750c6e036415287d90ee608cc4568119049604ac47a965725ee25dc09f830320ea40140ba82a9125922be4d28233125203641898365049e092c9c7812b11ea595c97b8977027e0c0c9cd957d062a0c643ee8e4504091d1e11d853112610c964ca824f05ae046439183470e8e0c9444a87df277a0dc4459822f025622ba192c24f05ae04643a383470e461b3c189824d0de21bbc30a8299124a02b449483470e464b844594277864a09dc1934925815a143c06781dd2cae24c4391892925c2249428e88c692631cc42b24747868e1c8c367824d04524b3c0c887dd0fae1ddc43681c70e8e1bba496c03b24c524ae30b878291b7236c462892a9247093c49a897705ae04ac491492b869623ea493c24f04964bda492c929130e397c469492392ca0d2c4804921849e092c126833b06721c1ca71491f8c2a0a623a3c615015a0a6213bc2770e8d243e09d82f892130544b0249038d024fa247fc875049618d447bc29b0ca123be18f82e705d24682475c6810601239e06d93ce91bf08ccabe48db927a257c1a389368c97236c486891d120e1874119864a91b702dc11388db0c6a036cb578edd1349236e4e792fb1321235e3969502919f0d1c9de48cd8a365bca462c24f049a0d5c8f546f98a3e4bfa234c1af08d1116639493ce87430e84403881d08b21be4a4e47ab8f564f12156c2650ae20ab2460c49b258d22f635d86c10e3122e60f488b5813e4b7a3bac7231b820db2379d53f0eea1bcc1e18f4491634b7c9ec48a58a42226a3e1c28906811dd679d86f387960f4487b467f869230f22ebcf8d21d207047ee446d845608a41138a6488d3093c12686df06810e16114822711850e0e29086f28703318c1a58b5686ff1cb4a3941cd8b4a18b2017c02f1e520f34869402f878e0f1479a402980f24f3a010c38513ba008401481cd09be11a4361802f039a1a9c1bf838104e2096c23683831c4e42b499190a488db266423689e5005e239c49288c5045e18dc9cc8888870b0e144cc458d845e1dd40bc4469805e3c921c2c02f0042465a1c1c02f07020f1c1e990b4852f0b4433e402f93ca2664010872d116208dca6d884910ea0a5c498802f0ca10a5e4588021133208dca6d884910ea1d94ab883430e5a22940e6858d07020e0c01786510c9a18bc31b8a030c2a) (ReplayFast.packedGroup 6 0xfbe3ab9410875302b49704385846a089c48c43758e561942176c0d9198d0bae398846508c2082c2b384db09a20ef213bc2270a465c4202fc6812a3a25a2000c1f9068624a41b285830c6e0bac2a0872b00be0e1406c823504ee0004a8792dd25fe55cc95988e3085e1f743ea87db0ece487c43a8833247225ec01b80590bf616642dc83d50c4a218c43488652362464c3a8875d0e725034920807f2822177c0c888ef051d09de11a80d90e56150431b880f100e1ec43b4884310de48e415280f301e257a42ab93eb0ca2016401b842f0bf616641ea862510c621a48d891930ea21d74a06924100fe50440c896b28003160c02f838513220bac11a89290e56150431b92af1b0a14a4996800125464a9427884f30b75000649485e307de0fc41bd80d90482000494b8cc71b7a1c2c421803700b616642db882d0c4a478c43186d12c22400c27b40019252178c11a851509e213cc000934d091e1d9442494da80030dec11a892901b21cac2a0863703f20d0c1b280012612536c1ba8599108600dc02d921f0f9221447088277054900061cf872b0a8224a431b8365049e092c25980010ca2470443c886f0d0212346d0921f02760bb415240018b3216dc1e491b910c621a443287370eba1ce4a0885df000212dc1d445e387e208d406c872b0c6e48e494687af243e212c3b3886f0aae512c07993eb0ca200dc2cc8e588b7712cc1cf89290c6e0d94127824b0bfe193c99b88790d0212346d0813b05db0bb418084af12d9123e11a892901b21cac2a0863706ca4d3499c8761267a123c90f8851054a0bb42f14529870a160c02f8991255e0bac494872b0c6e14a43d7887924724fac32885990b76108c2138dbc8c7f147cb9a45299252264411a80d90ece03c4079872b1096155caf4854106ca4abc6c2808d084a0f2c31f848f040a06ec2948837237a582ca1e87a68c7f036431b863f10de487c91c82a5287a46bc8fa463f8c6e4fac328960b235e500a2ddd43d237a468a02fc8cb05d6160c2dd82350e5624a402f931901b218dc32788790ece03cc01b886f243e20340fc8343241a4a944fe863f1321017e4c8892901b2017c2908cc70c6e4c54421921f054a01643e482350e56212c0d986190a8207e41a18365245e0de44578855124a064413b405f925218dc11a89fd01b21cac4c886a9257e24a406c8637046a27f435487af054a48e430b86190e56150402f880f0ed203cc0788059114e1d3202fc92901b218dc11a89fd0d521ebc15292390c2e1864395854106ca09049578d8506f6025402f8683079a1d349a68dbd0ec2144c37188510efe1a2c34485e28d0724a43d79239255e02541bd8d8501b218dc15285b90c2e186411a89fd0e5615041b2824106ea331c1e485130dc650f43bf88550ffa1a0c42d474d8f9e07e41a1892906ca090401b8e1128221b3c3ab88552c2209da354c617046a212c3b3880d279203cc0788037255e02348e3464b8c3218dc11a89fd01b21cac2a083650fba1f544258767243e57a42ab80f301e248e415286e3006e0f5404585b90c9621422ddc9290b0618dc175823513fa0364395854103f20d0c1b292e92a1e4b7497f95732566238c30c86e30fba1f543ed88510ece487c43a85bb106648e44bd803707aa022c325c6a926010bae49485830c6e07e41a1836504820bac1c280d90c96271c455899f1402151c396950f25ba08cc9de95d10c3a185c3ee87d50ece203490f8833255e361491c82a50e9a00dc02c808d12ea02fc3e682048c9724a41c280d90b060bac31b81f906860d94410890d120e192c2a3872d2a1e4b7411993bd2ba2242c3ee87d50ece203490f8833255e361491c82a525fa1d3401b89750a563844102819d122d22ee494863703f20d0c4af893d12861874a87482183f20d644a547cdac221d5a1c2c2eb116607e41ac88b685d724a42c1863710420bac46488bf11b21c7c0c8892901c6151c0fc8343049e092c1c288c306e21f743ea8da1243e4fa409d82a50d020bb418088ba85d7160c41081b3131225e44d2899111b6151c38f86cf044e24a406c863706ca266c47f88f50f9a1df437d82eb2799266e2a3892901b20d944cd8965027e23fc3be499b8a8e24a406c8365049e092c8e5899b11fe05043be498983f2160c1a189290c6e092c14d925a92eb04fc0a085e2904306cc41081f8924b07e44bc882186a6391a31fd32b25d651f492783cb287a20143fe87530fe238dc25c91f48b1f24a41b2824f0496472c493899b134612dc34291ad1041160e72289cb140e246c494863f0a8e256c2c189f708d2262436781911342235448d8227125218fc2a381f906860d94127824b0e4622b43ee87d51b42214409d8681124a0c044ba458391aa246c113892901b207e41a183650b06163c0c986cd13421c8c45689130faa04ec4288681124a27144ba4e4791f6257c0fc834306b624f42348723259e25543eb86cd0a3621b43784e4583f20d644ad4e2f9352060a23ec6d708fa474a2f5c5a70cf9101e29780c5080e111a033c0671ce917962f585e50b2938ae05b920e9c4f06bc36f83532a15387e0d786df27a6120c19e4e178a3a48d26e0c23924ca07b26d7c0e70065359606480c3134d331e11a9200987712a4992869b05912ef6000800d023d2b0e0248daf08e92816035803294071c7c30e93908e9b)) (q (ReplayFast.packedGroup 6 0x4d2454c5f12899229e052822091370b3c947488b8d9e0d249c24885882a104c306850890d31a5c26a86c690cb2194434817302da3f2a434cf0b02de3bfa432cfd11e212176ae286748127168412940678126019a42dc09313d51e4604988bc8c03024c300439781260e5a3a7c0932de91d0e0498caa8e33024ca6846bd81261af2388c0932d6d1a0e04995f68597024c1654669812654ca325c0932bf117f604995f48bc7024c83345cb812658022ddc09325c5153e049866883bf024c0ef454d81264e9a2a5c0932285152604993288a2b024c2e544f7812626b2240c0932365110e04987908823024c38c4221812608821cdc1910d9e4dda1b7c229068a0dbc93e432b8126019c1dd40bb8022001405d421d9776145210bc6650655083e94a804119f1024e6c682171daa083c08c84810e8638b42a5854909ee3b6c10781190886120429a87431c1e085c049821d0a9a153c36184e714ce4a442c5841124160e6a221c4f71db608742a4854d0a96110c36185370cf2299c27344818836383c7358217041e024c1cd85fd1d250e6e6d685490e22192c3619589078255ec74940938076013c2d791a707823b541cd8ee1012612046cf8e02841f085c10e820f03021a0c76a820f043a060470785bb24ba3b846ee86a70902178a341c5490a9a0f042728ed4842f216c25986831c1e39ac0b9821d041e062427b8edb1b5a00ec2a482170a962af42998537083655ec3a783592d891d3e74c885d1b9e1d3c3b68d7e90b71a0c7078e6b02e6024c2d3803b09ee3b6c2a4854b0a66106cabd885b2b22217683f90871b7d216e10e820f0966062455e84f71db6152c2a4854d1a8a14dc09796bc8e8713dc76d85490a961d0a416c7870e723982410c65b05611f3e62e84b718b11f3601d8e028eab10fc442468387820f541e58ee10d063aca049cee101261d54a3047c38bd216523d3c42d2af51d568f78754888713dc76d84431ae11da61e893468eab00ec750474da3625032385c3071c6d1b462e183be8d531f0c1ad46838a9a153cb37448b891647d2325c54d0a9e0f6cb374325864a2e522fecee10eaa024a27bc4f7292613dc2a4854b0bfa518c5d545fd8a92152c73945e3808a380a2ddc21d041e1b0c0c0925c89ef13dc2a585bb06b2316a2ddc4f70b760d6463145bb89ee1524289835918b913de27b850f041e085cb61458f860632322c1d6a3186113de27b8de28a5348ac68f4515aa722e5a27bc4f71d861074749851509ee3b0c21294371b6d13dea3684f68a2b13dc77384231d8513de2a5854f244a522427b8ea7085e36a227bc4290856370a262c53127a1123e28e889a87e3036c9934385819e07d21c1c6430c820ba2192cb6b16ed0c0656e8a85068e2a1a174c6730ce21652120caa5098a30120aac5fd10ba5afa09dc9ff2805017e16682c905a2516200bcc3b02aa12aa000c01700022362013c7852035000600b800103f2009c1ac8353134a262c48e8a07032208cc49480d903f20d0c1b2824f049618dc39692b907e21f743ea89bf243e1f24444923900be27ec2a191fb0daa08144778851027623ac4bb405f8e5a24a431b81f906860ffc7098a0125624b84a87850f2d75009e4af801783f20d0c00b88b711aa1c7c461835906a622cc45688bf0fae1b3c436805f0c3a231c92980010a42146c01388d280bf1b3c00081f906860e0cb8488d30a46146c46380279c26234200bc9e103f20004013805f06a60d6420d8451068624a400b890512f24ae497487dd0faa261c3e9921f1c2648e44c2888b2589005e38f89290c6e07e4000802700be0d4c1ac841b01b211441a18365049e092c3678325002e08cc95b87dd0faa1f7c90f88890482245c2a1819d040a2144247813b0d020c044804241846627540fc8343256e1f5c43686cf0e3e146c37840178e3e24a406c81f906860d9412782410496229c48388db133a089c2a1851b05d21ddc3e982052d9623b4962922901f202bc0598385100a1ef43c7801704a201740a2960f1fe90e1672883f923010ba6367871f125218dc1b287af0f9e215444493cd0d020ba4a8f43258e3e24a431b81f90002009c02f83590686384c1c283250f5e1f3c3ee923911124adc27b899e864b07e4000802700be0d64709884b0a2a267c19292968a2b0004013805f0e3e07e41ac80011c260d0c1c292b70fb621d44948637049623da234c7db10ea1c7c31b92e927d6192c328405f883624a406c845103f20d0c4ad893d0c6e1c7c11992b70fba1f543ef87d3243e48e4444805f06ae033c49b86cf08d2255429783ff08961854a87446992520d94127824b0a8606744288205091e1a0409d83011269017e0fc835b11f60c4c234888b258a2552013c92901b207e41a1824f0062009c016824b003e14544a188a9137a0d641a986370e3e242c4c6897f044e4ae43678191273a09d43ee87d50fbe1d9c90f87c911124f3402f85451c1a26ec419892d23960aa44b4405f8d9e24a41b2824f04964fa4102848f00bd14562c185150a51160e0fc83431252256c1ac891b134202dc39192e08a5324a431b81f906864e5c30e950f120d14560fc8359117513de2a0892901b20d940fc835906a6241c457897911b6163c9e688ef12c913ce1de8e2889e3147497f448f92222182246c71f0c3a4faa1f8c72d03f20d0c49480b725c1) (q (ReplayFast.packedGroup 6 0x10042ca41e584223d8a0edc1e503b6088287cc1f903ce58f287ac9e50a112ab63878aac9d87043476150e193ca104286ec7310cf1431639896aaa16b4de42c596d6a10f183420b5067a03a5a547b94fdb9fb64f52831c67d20a3544c2fe460d8c1218321c4c389160141169ab88a2a06f3e642129100a0575b24451501f8612318238ac46308c2082c10c87148d070da434c86008ca7194c3414b958a3e2e52801c6f7261924d64e889349f7343a47dc81bf1fd50cc61988d9b9b360b327ffc699136138ce8ed90951c653fd658684c31a453fc60d18e849fab3f54a324fdfa7fa597ca324fdba3ca527a7ead65f291d3f46a3284489f9716748ea4fc18696328a5b7cb6f17620d1c5bd4fbfa22e55ec81b4f759eea44327d6c9b508cd3e96295855b247614527cdc2fb0d3a19d27cac58b2d693e26159833a9ec708240f64f5f8796421a7a5c20b24250d8e11483629e0308bc78049d783f2275a7a4c5a12cfd280e28b8a0280bf199402f4139861204e24e1c6a313850aee36c82ba9e7f0134a5848b980924eea21cc43911710cd63368334890b13ec218857d082e00ac2bf84849e6b0004019451584b614526d5cdab01053cc601e936c9e2b0d7caff4cc386f64412489c36519850d8e2a18912851f0d8c1474f118346579a2bbc57720053c0631b96cc9d67091cb08474386d21d0a09cc4bf027126c6a8489b09ceb39d47598baa9317106c4c54ef1a44e454a776d6eb21850b0e0d382c29dcf31ac61b834b16b920661ae88192c1d26ae17e950913552f6e5ed824b05f13b8689d8fb90842443a76ed00b268e42a276dd2570a19273ea8489ce95b70f2c852498586120c1456d453f8a7e261255fcc37157e0c0c60c458f8b1e2c3a76ac303192532266448b0706063332161c1f905860cfa761c11104410aee15d833a9d6b04940c24eb38a46354a753c2b906713a866a98cbb068e339a161c28305860cf233fc67f184117062c5860f0b82104274cd46521c6499a749c9a7095932c61a28cb091db109c4764e85814a0a1a445c88b194539d62a893ab2cf939ce5a88c2f06963122735cf5d222e0f4c8ad4e5f96ca0d2c63843ed8e420fb42ab4e5d8a3a33b272ccf55221e0f4c8aa4e519eaa05ac7f549eb93d61042723d001205a40a47fd87b72029391605384129c5b08a41b94e0f824e04bc0194de3a43e493a6eed0ed1f1a10b48664dcf8e520db26e1c12d024a00ca6dfcf2d21ce0f2c86b4db785a256b4b454dada842095228ac0970a2936a642d8a009b3f0dec8284d8d89fe14ca6b8cf29213205ac7ed49a5879a3c3a1d8c3b107662692486c1a90a0d085610a890c9a03084405589aa8e33274438c4335866a04441664cf98a422e22670c4430261337666a95731a4532ae15992e4992308746914c8f8bfa19d2341c6832bf61652646d3b3217d3206a0d8d2698fb15ec2c3867498f749c4b074c7380b601648224c3ba06a3dcc2139028983b3e242139174962734046828b850a42340497f8cc88b8317043524acb86022a6a469cb1311a62b2c57748d391a633725edc9ad05f9272e4d692e4938f272c4e34bc1809e5752115c191045511ee9b5847b27c52eee36e86d90bc92dae1a086d913a92d3e0b595aa95bb1b6436e89e895af454c7ac83d122252b461e890a8955b1c1c30989ac950b1b7ca534a778d2a09b2527c5fd247d192e32591be940f100c2324a0180ce0ef223fd4df08fd27fe2ce8590865f1c1c19782fc8a5314a469149fb9ec2446c1e9915c802f47dc00b49f78c061b642ca49eba65e1a7c2ca4989931233f24f0ca6114ee0c14527498598f6261467a42318462284a4eac6dd0b29272e60e8eed02de3be22a5c54b237d271e60e8ef091a7234c1838c72937f14f45e08448937b33a45918303192926ee79290c1079a42c24d6c6a10d3a16524d2c9e50352142a4d1c68715a11836306841093431c943938d14930b0c1c57b497f930a05cc4bf499f9e3e42641e890a0933b2f6c1818aac9337530ca488f43078a3d2a4c8cf2d132243aa4b6c17d02fe0882017c02f12da43224c8c3cd21ad26367e095251f39261e4c390c49317189c905498999020c1c57e498782e605ac7f849859e0205bc798497f82d63f7a4bccf1f1faa42820f1c213041607c20ecc1e303b208824bbd1f90a6525d615c803292db43741e98f2a92d316dc4b442c3858616524b4c59b28ad2596a8989b292bf0424019495b8b5e2d3a4aac63524b5252e4d491de92870c146304487890e4f7a49ec9a7096124de0d48508926b02ac019492d8506184a492c9e50a09247633289e926e9246ea22825081eb31f456b80f4922f33841818c909223228417f85c10be52436386850a921746f4408960b002211c2483c9a7095507462fc81d0865b0cb41988298920b153c1644901a28e423483790e70f6e44e247fd05b208e1bac82c48fba17e427437590c291ef40d481886eb202923d64f2850a866f0cdc14348ed811a083a475d03103823dca0d5c1ab11b7069c01948d99e620f1c86d48d58b4a53b2469c3030612323a468d0a902de3f82465d5a71ebd23262619196918f082c97948c386d2053c11048bf89be45e245ed459022922ee11e81512ac50e3e2d1838e916f019403082209167084c91191770c82119a457c3d3268d22b602d83cd02d600e403f48ab8056) (ReplayFast.packedGroup 6 0x27440f942c78592395c16345d78bae3ee2162c109292a19b416254898a6207d24ebc23b13ad4a2e287928a819b03340284d019a020bf2a43c16f02e63c12a41c16b1e5952066e39495029e1d3aa3bd56921ed51ce13794d8938b34044e2546f81fa03ec84544f784b6025c27b546d98a630c41a38c24a4f71bfc93d5467846a29026a8ccbf175e33ac6a886f91a4d173e4d68595136a17a413483ad0b9d518e11a94f293ef27dc19f4b6796ce2ebc1828b7aa8af053ca25c9ad1389511650880b71505508613794c8a83717a4a0ac26904e1441e1f18a5ba8ba09c2519c4db2dd128a68838a2914b60d1451953e596762a5c1a58af8a78b0d2c52e53c3844e02dc8c253bb8a7645aa9dcc3cd22554ece33f90e8a75710f429e53a7875a190c230539d88ca118c32183bca73326d4232536d88c2118c030952c8baf4db42eb53919ea240b489393232295055601b8154920f042c483538f8d2e53d29c5c0e508cd4e1e1b382c4835306a48554e93aa46553c7494a07806603945034e479c8e40ba925c0a524954e1611d81eca70740540e28f72a703082c2b3537b88b6111a6f2ce8f1bca36229bbcfe11fda0f4c78249dd93ba4e1a38ad4650e294db60e181c51ed54dae39296d0a45f48bc0194719825e1c62327c7250c9d4d3e11d853127193a1611d81f31f3e3a1277fc03d008e3bfa979d2f31a214d0e06180c900654d0606180c92681478e12d809723c54d0611c89af1c5d4cf696391cf28b94cbe109820b03d93f06a9e8fc1079e0f5479d4fc1a2220f447ab4cb1898e12ec5484325864a32c47e0831306920c9268dcccf1a360d2c5c84b4da1d63cb480a932321ad19fe7e1867f1699215631b88549b5f33cc390872b1ac51916322841081cb03946d7532b80c2119a723d34722191ede723957b219a55ec3db53298d0e4512993d27b09594c2e985910094f3060c0f081d7044122ae00d88aa8c8b14543224a2f94c229e41a58a2e815702ac4d34775868e1dd2986cafb167a0d2c54c530ba27a0f4c7a6437786ee0df4885529fa53e4052336c66d27454c1e5b79015268e4332877c7250bfd434679990d107a643ba980d51929b94bd680c934721a132c66588cd299234064abd90d08a33318c2898c5a843b087428c8c90a5e7144c68452ed9a5233541a38cb2a5c7054425689eb8dfe27aa964cce717560d2c6a952bf95662b141a38ab4985330a461b52b9a8b2045419d83390cd65332950c6372b2939d673a967c93d71c1c38789eaa53f55ec866528d86ca59da945cc3516ae318c62d822907024c2a8e1d1c32ad11ede832907b22021edc885528180225a0a93dc7070e1e1c4c4f548bd917a50a293cd5a31ee949ce20d969b0a6a3b82589cb8516253e261598cab0e0e0cea619c6dd1f112aee6308abb061230ca938c3472ae546568ca8dc0a15727942864c1999ce324c1828d508e4f318461b830518311ac639392730e4e1ac2791cc61186a0c1460b45498a923c8c855523f814225b2915d22b247d498ea1486df0229498611e8798a4bb019c110832b01ca00ca925c06704420284019523f86b247a2917c9a900d548ae0959194a44f26b496a51f380b655228f4c12b1b81465606480c3216726a492c48a78142229a855c54923293c9e31191e901253bee7ee9015219a56ac8724ef3819603144d442cb82120b2a500c697298d06c61de8a01004606c24c6c98d1e4e3bec1e78ef29e4f0f441ea8fa099b302541314c97992e0c0c675449d893a0e5a56dcadb1e4e42cc855497380f208d48f989728b1f163c66c52258e46599a370c3330dc1488eb2f8532a42705649094ab7985e2adc63050b3878e42ca909c0e72ab1289e5138a4096c729b41848a1495072a0c5b18a87060e2e02907cd0f16020c246654d0184323402906d3a328b256ea697ccd92b0634ba901c53d1131480685491ffaaf6402a8bbc4b322ed25d6ace89750675273e06480c3139d47ee33480d0a3eb0f4486650cf8506557a791c2830b292b6e7918adb1e41236646c90cea3c7049c27b4eed80d2273a29cca850a713a661448e98940b02ac4e68a0495d73bb48544acba13255ec802444381d2110a180c30115962bf41a28aeaa3ab3c94188c16d1fb101c6188807104a9468e2db87cc8dc3183c37044a7894e152a654d5fd2345194e0a889eb0ca61c3cb368ca8a3970b5433c51c98b5e50c28e3c24d23020ba48ad51bb841a086c0c451b98b8628028d9c4110b7619123e7c7cf18c146b6808957b2159468ea6483b71d9e172417f5195a63616528c6d63f0891462e2568d44a3130064b165187935a0bea8c0c60b0c1e12028bbc3e9275945d676182cca2e7013caee515b8d7e456a791c3d107863c8a8adc5fd0bd5450e31b92a49caf044419f4c8d991a42a26b0c9b508c13416abe837319e63582614cc29068e31aa660c381186932e6046906c96172c2c05b8a8c970b3414664834b17092e7665c8cdf068a2e725b7ccc116de395c6765105a20a0ef2881ca850512597a196c32d036140de9f28c489713332c688834b171133066608b6e9dc33b848819036a1c3156c870853a839b18040e65141a21e55ec81845198a322eaa671cce319d612fc579513b89aa020a88bd029084e40d2838d14920e244ec3db908e96a730c45a9834b18a5441691d885aa20710acacf4f63875a)))) (q (q (ReplayFast.packedGroup 6 0x52a6aca87dd0ece2034a5480f094470eac380870f099e288a2e7c5cf07d13fd67fa8cfea923542417d86650b2946ce30691b2a64317ec13f4dd18086374499047cb8f964b3a959d56d12f54aa64bd92a9256524f634b893ca8cf3a3c74e8e0a804f464c0134da59b4a10ac73653d7860630529e3d1132202108c88753ab88525c6242ec5a710b94e9e20f9122a70f4fdc72e532b8a5a4f1a975c03b27ad48fe0948123049a00cc4e8923ea4975174995826c976b12f45da41178426045a90cd2df23ce4f1a251d1a50946492a0e4c227016e0722643cb8701c62d125d4d2eb2b6e51f25c5ca8906962bb228bc5172aca2ea22e2c5c524312c0e1e68fa68dc32e4c5c584bf1511152e24f854a8a9f153c37084109593321c581814915914a462dc826488f311e491d5273850a0a6275acc510c66319e97f8c30988f3124623861d187d052e0a58eb49307084caa8960290b7216c1de43b99d2a4a4219bc53524e62262052c0a51306183c19b43b787720edc00c8c66931f263c8ed537ba582094a9b6d71b22814d761e08c1a993333b464c83051ab14c966458d27060a3352687cccb190a0c14687530787ba577a8d2c24b00d200ca8afd12f1eb240d4a6591589a2b16bcb1f49f783f227da667cccf2ae63452867c25b012e1e6493285e2a1775324b6984e2a1732e3cab98b769f8b49ec2584e57a34a395a7c9cfc127ee1bca60dc271258e38a24a1c943183514062808e44983b30747c94edb9db63e847e484291f893b6e76d91210856457a76dc42f085a4472761c5870afe17cc87d4e5da58e09c235bc5d90d6d395e15d859492a7088476183308463254c1184e2192a638841168a64822f086408b80e49c43254c1188af68ab31c842ac49a38d0a268a3b5c7f10ed5379e2028594802f4c9400b4da387563582619cce71cba3352118c235046124169c3890495e3354c28b8d48959b221428343af803200941d74a879c422a1a54fcb6b06b528165668af08a7314e41ad4155852605524a0c523128125c60558082926b145413642c380560b0c14348dba8ce30da43dcc7d286242aa3e3d42904d253fa3dbc3391b46236a349d1db1396139a319cc5d189a147463145d5ac12479a2e7c6d107c1067e39884db0d8d055614a828d0c2a00040cf85cf0b5a1754314843d08660e4c34989ad0f6e19d46b594310cbe492416b83930002524c2e883d904de05547a59243024a28120aac7c702aa18ca3e3c4a901ea24043268a9f16de338c43d872d1c4259623dbc5f129251a4e2e785d5072610cc314819f052a0a3433c85ad000217c4349825d0cca3404a4945d5852a173c146819f20560c5c2d685f104e24a4c3f783f31146006413682d9218a30cc2ea81f516de39d487445d59ece1a9c1e093ab036617548608f25217a402c7ec94610b3a05b43c685910ea2003403f45d58baa521c18787c70f8a1dbc3a8878b04a23f3c787811b001a27b22ead02f22a254ec2ea82568b9f067c14a828d0b9e24d43db85ab0cea50c463e865f249225c48dd89990e66111c1f092190bf925c620d83c112e22a7c5b7929e953f45f4ae0918a92e3106c1e08f748f6f24d421b841b0b9e16ac14683c11ad650c43db49358b9e0c5a42fc59d10be177a2e7c5f1033e0fa21d6c26f07d1067e14a828d0c2a00040cf85ab075a0f5c1ee827104b6025c4b88947188618a41c989ad26da173c6b594310cea414438d873309ba18cc54f8155a13a3e0c82f8f252176055485c45cf84e24db412d809700021a9c26d84e10d821aec174864504d624d411f844305ae498c19a85070b9e3532221d523088604c249ac1f522e2049c49a4c43862e228c36086bb0c0125c61ee8271052a0a3412d809707ba16ac33c96c9205609744a386c1072619944b89051219e395ca9645cf8bae37f21d6c001033e0eb4621828d0b5619d49249306875b16ac14a85f109aa1b041d6827107c6441ca39821b0d06173c451937b0bf9310e14a819f03ea45c48be85ab00020eb433c8675188604bc32f94f92cc2441c13783db00d6524411d81f2875b17c426a86c10d7609c41f1910728e60eb417e8683114619940104d4da2563d54818932322a91446288851d1a99067e14a800126ba17c426a84db0d821aec2d594ed033e18a421e8edb0a6e4e9c6f354a7a4ae0b5a6f3c5ab0be20974b568de70cca42ac108968b220d3b6e000829526ba135426d86c10d76067c21e86290b5653b42f88edb274f0ba49d3947304e13b6e9ae8295051a000426a84db0d821aec0cf825d0cca0f042d594ed083610f429795c70f6d067e2d594ed114614f429983f327623e5436d860129e23b6c106819ea6bb0a342d58d6b062e53b4a18841b087a0f043db4b69924e0ba248bcb69122d4836313920c820f041cb264331814a0cc2867c0e726b936be2a88dae94031cc450050718dba433a4afc24f12bd23be1b088ee9db7279476d447b8afe11ea2e0c60b0b812476127891c9b5713546d54633a0e243a2318c6310c661e0a983c3c1260d146628c8c5ca93b1a6c92f549384e251741f349c5875e281a4d6c9ad13892da61848b68953f284407a85ff133b267454f8be8933b26745f643af875e4e2a9edc70127b5524627393ed09613ee6abd90328157084410c80aa9caf26b46804cb9940e0efa48dc08b197119b6020891a83e7) (ReplayFast.packedGroup 6 0x12bc76891bb1a89208e2d0938c8e0b1c1410a820d0ace0f747574225844a5584543463d9d8a38544768dba890b10c424242618b364d9210aceaf1c1608546d982611b110da607d811a84c309847718e8f0b46025c024821504aa1e343a883691da2208c6dc8da50842235473243699d1e1b0c0aa95f32d1a170c6f2957b0836228a130d3f91d1d02ee04b805906d20b6c9c982610ade15c431e8d6d055e004405d866d00f2496c56353f98b46012412a878d0fd62242122c66327f108560568215048916ee2dd86c6a8c7126c6fb4e2d8e5a38b2a2fc0e508c527b61ea89eca8af13ec9fe520d862a025499051c39f3206fc86650b584523e5a68bcd171f9e00e47874e218c6e0a925cac5b70792177a14bc665052d121624287ef0036007485a40a38146039420a41358212466409a8dc703d648340728e2088472e5489e841f08464442870c2d12919108ea1c913d08464552458c1510cd222c27c0c16b02353716a9180d0972b2e547dd459386a6164a23dc58b08f5249e493945e8c170df46e241d18b4207422dfc60b0b7d3a9e2cd9554904700f44114995932a515a710c12b2901129e10484a6834f069c75343319c4208c62a88230822304441984e93846e518a682d0e10a791c66095871891df0c744774d01a3fa34124bad5091a01192eb1e8e92893b1274325454983f215222c9c1f912e911ee2c9847a83e707e40f944a78432129a36fd1c3293d06be0d786df2abd3dbe7b7957b1f01517e34c89c094ef1cc436390c514ed463e1f592ca934b013c8c747c38bde1f0a112c225044e08a450942c9a066269481342bf857e165413482c88b9312b425585c90775469e33991a69a2f00ec0228f049343268468b872f19a1190e32184610b8651362e68270a8270c0c2c653efa7de40cc2cd901ca7df16742d1911099bf337c39687231a65337e66d871f19bd486e92a958f0c253cc61e9859b1e614226356921a83a3109c046929503a217e421394470a364b0a83fc3cd0da53f1e1ea90891f8e41fa9f3c6af02e6227a798d48b00163cc2416c3792cf51b4e02d803b25d6095444e9323105a08b43c287250da658629c6c17325d54d06356918496073bdc5818fba9a33448c1e68f4c972b109c89e451d972a148c28e8b8e972b2e5468c52e78b4a0fcc2f941d984b6025ca2a806100ca076296fc21523ce012c0f491fb2c114a26109820b03dd462e7c181c11fb112862d580690b9a0ef4250945f04961b0430085950cca25ba6e2c2491b891c5e8a583d31ea1055e0ab82f8843f517471441f78dfe1c1c38781f6842b087c10a809704b609c48dd870d8d86217210fc2151a2a3a3c70584750f1a1fac04b825b0e2e087cb04870d03d24624138843923ce106c9ea8de508ca5132386c2151a2a1c3474782951dae10a4771470d842a3454a334215812e096c382820d0e1a50e42d791630aca08549f6928904e2086c38985f1260e462c7685289812e096c9f782708e1b1c34331809704b609c42f8964e8e1b0a541e08e8f1c1655ec2d1809704b609c42f8870d02be3adc6c4470d88363a3c386960925be479c8e9964f0b1648249d58ee2a47f51a41434ebb87aa15c42b68eba869f1c7c396834e801300249204c3d98c2307c1828c3c9f3f09a49134c6789da04522a6c001268107c66338c50830b08e42a681f1030a3bce11c800106ae4a2493680c9135124168f0808d282515362a681f1025645ec1ab82c48a9b08e40f8812905020cfe000866e858b068c162833883e3068c1b3800109be13642a681f1024604a44b680e5067e07ac911920d09064b9c299433f800207c409181a306ce25b409480e5025608e41ab8f9f09ee5b4c19f89050e12544ca4a833c867f1bf4145833e920b0d5c482828b23d507c611c83572512068c0f8854d09be598c299454d8472000491f938d0a9a3bcc944538da47e0d5c9f3523f89c2068c1b38239000205f4091812912da03949c681e92a0248fc453806105060a3448a917304e154069c681e909c2068c1b3896d00020d5c095823923d60b14b6988b7135e028c68a8ead08914e3611c938ca69305549694b9d899e42f25b6cb6d17392de6056934896db54045b68b78aa030d2cb2a4ebda52a1e343ae8785237a01042fc808d07f602fc2768ebc93d727ac25454ff801a01b42c851fb82fe05f48fd54fd8b5e3a2aa79c96f258d4fce2e18d838b4e360a22bd2311cc24cc4a0184571c6d208e1e8907e892f208c10293f3092d20b62ce9461079a20b2a78c59d079a016c97554ef879a39823adc08b0f3e1d6c433940d017e0d24b3f53d78d86593a9abc7a10fa20d420fbc4110f224d5c0fb52b5a56a237a57ac4b315ea3512618c8ab24d92ae661893d71571262e4c58298939f1a644e7917d1141538e55e8c61061230d2a6fc1f91aca0792a6ec3c124014aee07292baa9b719941699481290953660308270a9a300cc13382cca99f033c06487ee99ef4eb467b4dad8b4236b2a66cb0d19fe349c538935f19a9511e020944704b152c631a94b0a98f04bc028538187ce0e52511ca2327011ade35b88dea98709cc12d829e82f7050425e817aa28b08bc25f868506124512a5fc0d90c6e27e2a5ec50f2bc14e0626783ab2bd64e04233535f845a01e4263872906124d7c9e743a181b644c41d08760a963036c1168309275e)) (q (ReplayFast.packedGroup 6 0x21b40dd87310a262fcc03c817b17fa134489880ef17f611ac5fb80b7168e4cac25c8c0688d7029c26884c51c262d1c4a78c0717fe11ac96b4513814e06ec51c83af154a08b4263836b0fae21b43ee94bd0a262d1c05384db147238ac5fb8c07108e58da289c0a709b61cc43a3932b180e2fdc25ccbff1406300a0ddcc01037612e45fe41bb875e2a9451c8c0111922fcc11684c706d61f74406876710961f5405384d512c24bfc0dd8bfb22c20eac10c8c0709e2144c5fb956f17fd06ee287854106be28e41d78aa5045a029c06d934d2262059c3a285f10376301c92a8b470a26300c5ff918f255d12e61d78aa5098e12e4ab944c797a2131c3ee87670fb21dcc51c83af154a08b460186ed18021adc4398bf300f203cc95a8201015a05d408c81bf168e08ec9d448738dda300405384db2dd22d1c1a58c0690e30e7c2e883e68ddb300c39684c70fb621d43ee884b14720ebc552822d252e143c60383472792385c3758be117fe2fdcaf792bd17f5131e1d78aa51412300a25dc9e924a90ebe1d78c012b6a029a1d7c0a717d20ebcab986b7030a12ec5a343af97d22f441d78bf3096a2ff40a884b3180e4ba45a3812b23bd0ebe05385f1014e090627096d507ce0fa4949839314b645ec6dd9282814f131c0538aa5125248ac5e840a7814e1bb45fb40a7898e28e46018be902be30141848241180208ec9d780a702aa08cc3928929259a033c29892fd0e02113c5fd83af072607cc1ac8bd08ddb30146018be90612301c05381550c3a430a120c24112cd131e5a384c70dda301c6018be91472237c3eb886d0466301439280a725d24bec6008bf710e24bf45fd8a23228a2ff2438ca3925f62fdc9748c01108f14ac4668bfe8ddb2a9460184c7014e2fa451c88df0fba1ddc5a38c0725d24bec1a58c0117ee5a1c4cc852b0232143cb948bfe898f2d1c0538be9180a0c241828aa517b2256460084bba5d2301a053cc0514722fcc0538bfb01b612ec55289f9180512ee25d8c0517e6300426088468977029c5f98c0517f6300c439930517f9029e5f98c051472029c25984c7098212ec5528c0117fa08f460187250bb22fa42b096dd0a1e1bfc603925108d63b145fb861d25f619345a388710a5a21b45ff86cd0dd93b162988e13168e2ffc96791dd25ad029e5f98c05014e3004423cc030bb2211c51c40a7814e300a35bcbe917c20d1c60340a797d228e45f98c0512524d7c35b8aa5060a08f45e88bd9029e4c145338799168e04b409280e51186029c1338157054e0acc5f087cb180d029e0968929024a03946e180a727393afe30787909d5f2af41818c16990b0c0c6424e8f9daa2c82743c72925f242d273ed3070abd39b62d092c104a932c665886e0976b00649ce48b1976a2a62303d4610076181a04bc097116116ee04b85ba9ccf025c8ba41f7812e07da670c09719c1399604b91fa914f025c45349eb812e27aa729c0972365216e04b885a8947025c251454b812e152a2a7c0970a9d29e604b8a7892a7025c4a94443812e110a38cc0970e31191604b86449c7b025c971449d812e1272165c097059506c604b81b09c2b025c92e44a7812e129a705c0972209073604b81cc8ca7025c3294dfd812e456a6f2c0972371341604b8d049bc3025c8e34dd9812e46026d4c097210d076e04b81da8c1b025c3064d03812e41422e0c0970b81323e04b8c8e9993025c6d44a4f812e293a4b6c09712d922de04b88b68657025c1954067812e019a3c8c0970f21180604b8600872f025c1cb46bd812e1af2388c0970e2119a604b86688bfb025c2fe45e3812e178a40bc097102d077e04b81de8903025c2404411812e1042110c0970441320e1c48b21097a350257fc3d529712b265648d031992320ca098afe9ba7025c0e98e0f03ba019a6e5c3e71d151da684c90a1200a1da478f4dbb85a646626d9cdfd276e372a6d2c05b0fc10a1e04b88a7050d3646116930293f318d44fc4d89846618d406d94a911bd361e09589c8993f521ca9d4c97854e5382637c9ef2aa6370a621c09720c52c6e1a9863c959f54d45e44a879ec64e62279c3c109e528169d5913f083a455a46cc8d9140a0f2c1e18f28940b43241e88f2a93ab07e42ca82870db20b0a48bd331283d23b61e38c9e90ab16a43f74705a80631bc25f92308c7b07e434c8589149609a4339867113a90d9e562834b15010c865a58c110696307a10dd0dd0ac908561b28854801316e4004420d841a3a1c567830515e5083664b8b248177310c04bc09704b609c470589170b421c1410a821b041a02ec5438041252a1e143c68789237a1dbc3ae8867140a0604a16841b06420d9c47681c10c7a39b2476cde103a2374a31ec705042a50b420d85a111da025c0e081bf1b223b1431e805902d6364c1fc91e12ba22bca1b3c041017e511c0088e651ba63e046c3432188360d9ca3283211c792a1e4768db2817723b46d98a050176399a502c70522e6085205dce0b122e086c10681810ba21c1410a8d891bb202ec75f8431285902ee2d0809700b2364c94a878d0eba1e140c59193011a109c6619683017603f4729942b1d95245e70588ed0e0a08546c48db31dc600ec1498e7d128e094475f878d0eba5afca028ed691db08542d487051d15235648b8a0516351c4e2d08eb68e0b1c1410a821b0e263abc1ec83dd0be2) (q (ReplayFast.packedGroup 6 0x34ac1e0855b0aba3322200cdb50762010c1e289c8821f1b0ca1840318b4e13347668db507621084772842d0b3e198c2a385430ff63b04b6c8e4d09f600c40878d371a42100493d859527ae170c2574421899a3b3433183b11b6a15142a087e71dbe132c3fa82791d821a9c36184212c423b4c7348aa51001132e3f38edf0b5613347668db507620e1c52d8ed90382132ca1847e7899a3b341d883871b6a150c2a0859b104e296c76c81c10fce50fa413c3b10b3636d43fa8ec112d620561e98d8a8feb10dc302937900565b62266cdb50762587439f87e911223b942d584cd17ee1084a768ec0899b0ec4b0e881510760e1c6da85430a82296cb0f8ed8876336d41d883c11d2234542668ddb1c1a1fd476c94050862253c77247f58382106c2a1854114721494760883f08661e3c94a8ee4899b3a442d796c70761132e2a185450a821a9c3618ed31cd205bc29284cb104e20e2242c9b3090110964f596751dd10ec62668db51d22376c3fa84851db207041d896531b6a3b640e083b10a8e150c2a2842510562e8c5d084cf035920ae6da8ed9038215145118b99085e05547724425838216bc2a385450a822e6c5d289191766109421783ab1d823b94758860524f64dcc54a8d8b1c1a2ffc0b687f91da61e3c1ee94611dbd0ec62d785470a8615142a0882b072620dc5d28919176e2ecc1ff83b126dd20de2a38545173e288c5d3482b8a8e150c2a08b87171e384c5c64485890a106c2188ec12c4220143c7843d17e512162d78ddb0a8e46745f49653003a007c7698d8b02da58947668663090a37dc6d18187161628623fac5af1bb6151c2a087f5105646745f49653003a007c7698d8b02da58947668663090a5b8c6fb966b1b4659a458c482b8b5e151c2a185450a82344c218852f0a620e4c4f98d3f1ab658c495d93e31b451fd666281b31b6a1fd47698d8b12b63b64415841b184620dc41f91bd0f1e2f845f9cbf31dc9256e5f48d13086214bc1eb895b0a62151c2a185450a8234fcb238d5a97d3362c415d42f2cca38345f48ede8feb376c6c59625180d13366da87f51d2234541ec83d71b163b7c76980371c1a15142a082571cd21e343578173105613326c0c78f184f518470647f59d623a44949841b009e150c6c58bff0fea1fcc39f883d0ffe2f84b108ee51d8210c476c85271cfe0b5461181b3134a36ec766835d1ca9308e2a185410a49301e4ad8ecc8a4f150c2a081c50dd6149a602c65b02064462601c3cf0b360e32600c7ff2c45180e301848097ff151c2a2961697b3027c04e8bd897fb39946e24bfb907a1fa45fbc38f1c19253e4a78ec097e74a54706494f8a8e253c7064be9a8c237547584b1f8796360251cc08d0a8e150c212961b163d272651c89c897c3106c21996211d812f6671a96331d112f461e38d8a968f151c2a287fd237a1fc43f18de907492c7e2a18541084a587a552c16f1052132a53cc7e9038258e23fdc4212c421feca214a5b9b6a3b642158e9094734794a204a0392ce362a4fcc3c5288127262cf8e4892cf151c2a2805b078e0e924b0c41f2c45253e1fc962b10090ab616d82ac8507055414182989297130c25a8b1e92530194133895290e73c84abd8f0a908f0ef422e8816908b108c8ac40d3986a309c1a38c6280cf034c26e84df10ba019a2acc0012455019e03382390ab2000406480c313520602033cc2301a613742ac80670a9637041ac8c408e9f40b4abd910a8a97594c714452da41630fa0f6c28905163fc40f6406780ce08642ac925880cf034c26e823909a621142a5855b0a5a019c70585591de61d3a422c55904224962377c7091ce211922a5c2390aca1bf42ac80d309ba134c6118181118e49940a694ab1d8e3b3c2c28587273a152c28492088ddb38a462046b7a41617267148c3e8ab3034c26f846b825619e2069c18708d6034a289c8df2a2e3612140c239000249b471740d38972034cb768280898f08ccae442818002034c06480c31295034e4e48c2301a608e4094916b03ae131c14080d31846055414c935b27fa0daa140c0d31846055414c935b27fa144c2a68281241651b22a6c12904720cfa289c23901a6308c8b581d70252131e3f7857b098e512413844c792b2178a235c1eb22d50dae60e8c4c83770d6493640d381a608e42b040d38a5a0dac0a880d303750dae611846b2b7a131c11c836b031111ae23584c7988212e609591df029a493411c83590a9a07b2235cc232ca6477c1b5c14d1f2506ee2579713293a59a2069c151000208e48ef8a79024604a40eb806301ca38542e4858724bd029e603836b0ba2300c51c8be9075e2a940dd80a70be22fcc03c924517f61cb41818bd90d32398c5e88b1b17c2233c3ee87db10961d9c3e98875298a364432686511802034c30e862f17ee11ac9fb846686d7029c1d78aa503762fa45e8830317b2301c601872d0d3228e458d8be1068e233c36787d90fba1f5c3b9876710da1bbc378861d17ee0dac600873111e628048628bf317fa12cc03c814101de55dc96681c1168d0dae05383af154a06ec5f48bd106062f646038c0316362f84367872d1472233c3eb886d068e1bbc30e8bf70de2143c3ee884b0d32398c11689290a4215649e48b4709662ffc422925526fa383a0ddcbe914720ebc552822d014e131c1b587d90fba1f5c3b987670fa6) (ReplayFast.packedGroup 6 0x187e10c86ee8c0700ec87945eb819201422b5c4e92e0a138a2b4ca05278d158e03089288a8f012c133815b23b619a44af45459ade024a2a1c9c3132a13a22a0c66505a219ea293d18b217d13f625995a1275913ee8ce801d1bed085607e89fe8007000c10a44978006125a266c0032519132e00188ee8993000c8d0448580064cda147c003051d11de00191c088e3000c30f446f80063c5221dc0032a0d107600193e887ef000ca0e43f580064ce21e2c00326e10ec600188528747000c3be4205800608121cbc0030e890e36001877a86bb000c37d425d800621820f7c00310ad0776001885083a7257c4d54121847249940f7410f9a1633e46884063a06e47ac73940058b4e17f42ca4003800a3b4c001806300630f6c9f9400380063ac46c580051da6383476f8031115e3a4204dc16b024100c6018804d00670f5c98740059c1a362c002803307a205b408740339d22001401885450a8216bc02683b10782362c0b684c9104a1fbca1b9163237a106c77296231d8100166ed8005013600cc7488031018e4a4a019c03103ba018c02585430a8a00ccaa78e912932345494984351b163b047728ecd07b2106c4858edf0f0a309a019c03103ba081c031804b047a000412e81d30066042c7488d1512a20d720e9c03100a63a44a4c8d151b163b947068e690782208a04dc00503a60004018804b0966026c4d484b30311097601894391d21026e0188099013e026c461881722fe4cec1c6943917b23a5c12e8e4a871b150c2a285410a0e15846ad41d38062074ca9180c525263a420e9c0630062012c25981d32a9e3a44a1c85af1a2a458c2b0963121f2462448641d380c600c402581e703a607a40fc8dd327ea3a4401885af1a2a458c10d835d8a0e58c2031c0031d6100162598003006200143318ddb0096495c031835d072e19a41c68151094a39dc0f3954e872f00c4025835d0cc6495c90e80010216012c019821706ba5634aa785631ba61bfca7a438d8062198c92b804b0006151c04c809f013602740898669102e1294ac68e4f1d7238e4755841d2a950d7611e823b2a9d018e018800102164fb4025806302260d740ee916705aa597c1c68033013e02741cb88050f4a1e3c23a8df11bf23814a528dec872f00c404e809f0a822dc473c96331c610e360189455083638346dc8d8a80c700c4000810b0096000c04c803300c63ac21aec0310cc6495c02584b306ba074c90e954e86bb00c433192570002012c11088172c12269a002cd8b000a05cc734400586ba383402480051d99043e2a2854128f222e2002c5450a8213242a18545104a20a440887e908de15b41c6400380063b7c002810f0b6e27e439b885928a639a2087c10f1da500161cb8e908007001400183c51dc9000e20d810f072e00c42a385430a8a10ec7488ed31d820f0c001856b0ad20fd48d783a28007151c2a1854500062d1c1d2800b07ed00161e280050cc63b94210c155083f5a441f984019366169caf986030b2900160028ecc878b10040878397000a3a447698ecd1b16167c1e2866312ce3b0439b87e310fa4e242148ddb181e3b62200c10f072e2f4458f8e9a878b151c2a2859f083e258400191bd074a1f8ca5b410f872e00140188e911d9a043c2be85ab0b4e3b9476f8e0d078a27e43f987370ffe1f8c4b093d51d8210a49198ed8821f362c0028ecd0802043c76f4401872e3a444b38d810ff10e5e1cb83b18b5e3a2c0184397878200c402685af1b162ffca1b919d22c61fcc772841b18023b02002c031000a013498783971b160f043fe87f117fd00160028e90872f00c4a1c8ed90b5e151ca1b91631dca526c76040058a8e150c2a283b107861004238846f000a0e5a200c5470a8a204c39f87f10fd20e8c1d285691bd10f1e169940887630ec43f1873714050ec62a1854507625874602847108de00142b68655071a0f141e38ed31ae635f46ca82d32e050ec640987f114050e5e006856d236a0e92014c30300510e3e34b86c1072e12c212ed1a91809085e7d880671d91044ea6d8dba80630ec40188ddb042e044c72a866505a620542f58ede842f085c7728db5076210b4abd8e0c822736d410b8ee50226097407b81031d9a5b644a7425d9b6a085c77281130062376c1d8859f1c1a09643c2894f102209746b48ecc84bb150c2a29612842f085c12e8ecc86bb0f446c542178062044c10b81f90b56376c33193ed104e50c427e84851dbd09760188ddb1d5a39541d885430a8a040c32d847710361e3c23a8e0c842f376c2a2854112c6085c8e594e72b6a3502089c0311bb60ec41c385430a8a296c0898ee506ba39fc16a82171c1a3b341c787e3102211bc32a825c86bb3b641d8838714b636d42a18541038a2fec29242178cc60b5412e411387620e1c30a844f1db2296c0188ddb1b6a150c2a088910fd220f42928527036639fc16a81131d9a198c92b8d23026619e4269963682270ec46da88910fc620442a1854508e20d7407b8e5521c2085c189879b1c7d00c66da83b10086150c2a084211dca10b40188ed914f221fa018c3b108423b942cf84cd1d9a198c6da85470a8600c476f84011d62044c76983cf0ff63b04b6c8e4d09f634dc1d58d088227108477280311dbe100475884cd1d9a36d41d8842d0b3e198c1c385450a82518c24d81131c9a2574760844912d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bfc5bd451f8a1e147c76d8b7b0d5e55ca20bc417112d0cde138801904da073463e41f198fa09b20e6c04f0096046400c8337096607340f8827104da51742bd85850c5a153c26d84df09a25ab48bf82d505323f7c9058e291591153e02781cd03e2153c00c827104da16142bd945d0096007c00d862d0b92383c32282890d06441c71488ed17091a0e3538b4c8c8b0b5414c45c9839a07c42a786a704e25174412454f803209c413685870b0a15ec027804b003618b4299853d298e07aca4a852da2064cca28ec51b1a4107c63618336839b0cdc025801f0036006434c81f104de179c2f685f10d8a2444a6496d325ee082410c94ab09ca159444d81cd02660adc4f48fad0d0634142df8298839b4e940e68da905324e742df854e83e31a6419b801904e209a44d981f10a3a1d142e484d1009e012c00d801909e614b22e4c04b00362c6c16a954101760a62296c4df09b604ccb6493a5114636a4296451d80320cdc0f884db09a24e1c26f86991366013c025801b0176147409993a51b521ada28ec04b00362c6c16a931d05310b2e30e871f0bfd07c61388269066e14740f88699136609c419b804f0096006c00c84e523b6528c16981332d9206cc1ab88a305320ccc3a286450596226490589f91c650b2e9f78c3f0b92535ca72845b288e4c2a0f8c699136609c413483370966013c025801f003600640aa83e313f20b2c3068da90b8a0ba48fc8c5128da55cc61981f085970cdc34c827104d226cc02783e312ee006400d804b02aa27e41dd801d28c60f0416585051bbe4502165c6990e12119410982190a0e5a2c165854f0fcd25de00e946309c2012c00d801912c61f9c4e493550e1225dc98e49f99132482c4e4ce710b8a1d124d9c6c1066d25d630e85fe8a3b1a9c027801902521364270853d09e62c4c28e93871a990cde027804b003e006c00c89b3066e383c339897511da1c1c29e4337809e27cc025801b00325b24b56902b1132482c7789379066e09c43838fc104da4cf429e8e3302520e2219bc01b2d92012c027902b2416105444c93791de25ab44f985ed1bfa0cdc22d81292dd21bcca8883889367013c4f989b3139127ce2f883e893935b2400f8019187e3f047c9826f0bda37f435f94c90e12194c55c49b3809e007c00d80191c1e25d438383e91f822c4a4bac67105aa012c00f85f1083e27a44b5cdd905310cde027804b003e006c09992432b6a0cdc29e88f5284e22624b3d5b5026523b644c94271dc11c1e53b8270865f168c47642cb8e0e0cbc17e82cf059520ee97f8a4718d220ec5e943af875e291462e930918bd24de8e99189126d2586000945e8fe31fc46d38f0d006e3dc24afc537088d11fe331847e92bb16dc130495ba75a4e3c1c443bb877613541df494f8822378492a494189ba019c9dd493589da50f2494c0cb00a12466391965b2de51fbeae087ee921b1c7c30e894088c72ab44ba41179ac2118c3318665022d242eb6d867891df229c14c48e38d5e5352303c25729aa181c461c3071add22e636183dd18fa360a409c3a30f5a0a8a239d53b193e47521e1c3c308e648dc45c4729841208648be8ce08e1f51741f146d994a229941818a1e8d633a4c2368b7c883f3e5420f45c18b4242ba25bd4bb240103066aa8ce9296a0c245918c5f0182353c1379275056632f41538067175a0dbe3e58d56818352d46aa8ce906122c8c0a78c5f14ea08cc39480c11a8653a435194c9197a029c12d80d906dd0306a5a8d5519d20c24591814f18be29d41198729014e03640608cab25aa32f412d836f94ce2eb41a28191277a238c3ea86f7078903066aa94b519d20c2459187f500021bfc38780c12d1a0012060c6ff1aaa12dc6748309164652d462f814f14ce2eb41b780c1068655ca1b7c2b3197a0d14ab940c199d2355462f830916460b5c2f88d5514ea33a411985d10182256497291db1a9e1a046a184b70d61030667485f11aaa1ca453a85d1192a52d41b784b30182221c3ef897c86df17c46aa94b5023233a439492430b8232f462f812b175a0dbc28792f11a9e14846ab45c18002170419e86d90dba1f0a2e0cce90be2000462f812b21c60acc4098bad0f8652d42e088b1a60a355c4528d4e915f17c4862489180923bfa420c047008a5282209c8411c8a104cad496e10441218643f8861144e2b3c773930916bd2186ab9886116ba089c523487f948230e45e49309186d2186ab98bd3256631a242bcbf9181a28ec5a4827717c5214e39487231ac5214605b9397099a0644656483d97da28dc5f58bef17ce2d0c5ee8725016e4b62370ccb111621b8241dc233256520e60228dfb00fd20de01f9435023602bc93b482b83822e5a3bcc7790a0d20a63808564904f3d549dc9154904b18cc6a648239f5a2b321e6c3cd1fd9206e0228df4902b1c042324813a1c64c6c3e14811955a0bea400c03b1eb11ffe560861d15891ff64d18ad90d222caa245c5a1288d0f2e1e5848a8ff71ec412e47f99c324cc23fac0010af616147cf47f38d72183400247f1808600f40248eee8fd34a64ae08d4482af099c0ab43a1828208b403c83a085d72b7492a40e788ca039c17547e782aa0a623cdc5092d5a27923c7c66505a6420a3bec29711791dee0118eec8e8b172c39fc93504e11bee1c48fbe8cf719ec1e883cf1ec919ee89083d51e85) (ReplayFast.packedGroup 6 0x1652326d0d125e919162138ebc88874624221424f849e5342251c24b094517beb2b887a8b9307e472b459783f21eda2c1c04b1cc9160615982f88a9f1e4433a4535985e290c9588c448a4f12344c0886f015a4d2a28ed0032b2d145e390910889e7145c5d844d7972e1474694446fa43e24ca1e6c04f19c10cb6b2985f1189a16bc9499425065a3314b29832d146631348ce8271003e007494996d50b5e19c429993b1079a135435d86c11bee0f7c17485c7283647e4388835905ad0f7e2c2860d21550f369d8850f270211cc2e68b0f162a2bbc2ca92ff068e41c4570432d8b5e4d24b29919d006a006494996d5284a0cb429e84db0e0d0cb65cb86a72bc2149c2eb83431cea39445888b0f142e2c5454592b122ae40c430c807086470f347f342bfae0e1d540f2421f82be0724060841b009e012c01a801f003a006c00c821f05b21fd419683c107be09c49f78fc129ae38a4279817f04aa53cc3c583230f8a0a4c3158629201e0afc7e1830a864732a4227844908ba17148c1832287bf0f040a782d904de2444a648597270e45bc12a878523263a7419bd47720990cb610f87f503920304027804b003e0064620815512b2113c22491cd0a6e54c4202826f0bde489a194c74f065240746cc907a865355ec1c58c7b20010c8e8ed8e3319520cb4423421f9e46013c1918c411e46317c0e4804f043e17440608967148a09bc20d8329295a029c5ab8c171d3a30d423782e120990ca62e88860843f087c138432389c227ca0e4c0a7009e04a40e48c5f06461cac11883df0652291406c82ff056e0a6c19b80f287bf29242a880d9056e12cc4f98e4086d7036415b43298652036452243298252317c191872b053608c41948a6101e60adc19bc17315e50ade98495e90ba20adc4214329818204a462f83230e560a6c11881b3083600d452283472e4e03cc194817315790ca6af491431086384498f4323818207243a38c5c85ff0364119872d277a4acc3ea85d1056f487c1ef8270853718dc3b08767243e21e47108651039f096c14d41cd8be21f9ca6182708183013c02581cd0182531c0e4c12929c504e631b80d9130203c43b3887912f619443928cfc8183073400f801b00320dac6e1820d06d6030415b81388183072413794c90032007c00d836b1b86073c0e6804f0096046417d86a105fe030419b828d0a6903062e880c106860894191832906124acc5068a7f25f62aba194c225107a1adc5bd4323844a0c8c41e86b717010c8e37687dd0eee4acc42b42ff84de0bec340822516da337c66a86ed0faa153c6988bf91a6a32dc31b841c827300740e4826f299246fc00c801f00360dac6e181cf0ba20734027804b02320a9c16784d705fe08442c0832319b634b4698813916210c8e02581cd0392006400f801b06d6370c0e7858116da147c14c8273172e089419492b70faa1f241918cb706122b822c0c51f009e012c2c04329809e012c1948b6d0a3e160614c8535a8ca482a194c04f0096006c194851f82aa4b9a194c29904e6519498e850d183a335c5cb8a5f194a2f9c0c986d50651135e11285d10d420cdc139828d28ca135c28f883d0a6a307466a453594524dac65f451f844a147c180830916e9147e60e92b7172e1f54538921f0f9248e41918bde89af2dcc60e8b9719aa34cc3e58cb486d7073c0e4826f02660dac96a92750d3a371a215c94318710dae0e68f22839f07340e783530cf108ae1e08f92839f072413785d1039a013c02581cf08560dac115828d1bb910ae09982250b1228444ce80f5288a036407887610ece487c43c92390c9a105e139891e86d704b4660433785321f9caf9422b85321f9c973421d97922f1463041cf839a07241378c4d003e006c00c8dc30b12234a0e4c04f003209c419b82690392073c10e812d12b24c142798c3e843b07240e685c8839f072419b81cd009e007c00d8019039e160c6408d2f1c1e08ac71394e90a6a08742738e6b1f7d08ae5b6957319a9073e094853d06d604a409681c9039e09c40e6804f082e05541158e1f09ae0fa2115c129025a2db41154417987e38a48078fc111824f4c5b6436b839204b409481cf009e14d410e836b1cb230fa1b5c129025a013c02581550fce4ff45a9836a839307340e4812d0cf107260e7833704e2096c0e6804f0096006c0e494c729c5072609981c91c4e14ec7748317082d07261128119085632fc514830116e61c94184883d0b0218dc2ff88890c3a1ebc6568b830eee06440e4442b8a3e160432290d308563e422c0cb7b0a4633b228fc1190396528c8ed41cb844a072a0e7c33704e2096c0e6804f0096046400f801b00320d0c149851f1b86383c1a982cf044a476c2e492050397160436286ed0fba1f543bb921f039e072c93e80b703fe28d47108a588ddb0dc495b88528d8b1b145d8872306e21f5c3ed886d10ea559c2468b408d8b2efc1848a968b03089441e86b7170628ac5c08b7f01b21c742c046b78d6e2bf467d8cef14d2050442846b799d224349cb8a548c8b19145d786ad061229fc5058a9712ea2a6a322c5231ab20c2459345c999aa349c2a7c3091619147e28f8c4d0526013c025854f0252480a28fc293066e013c0258c4d0a3e153e94788988a3f013c00c8959260a4e1c376422b809e012c08c8c5d189a3544679851f0a9e1be41158ca68a9f)) (q (ReplayFast.packedGroup 6 0xa9c053863701b248e40c6820481c7487c406813f080233fc692815f1a4e5a4c25f868729c24ed45118d1d0c6a077436480e328a2361453840e3854e038ca3e8da1031b09cc265818d068232ca237c727096608bc0af840119fe22bc693969306123e5c51194c90faa347423780a68e4f100467f87271a4e0c2485e84cf228a347a393c40119fe17c426d90c5217a0c0c64541d5880233fc0ea812904721e6499245358c6e029a200c0a708020f0429a94cd00ce2e5c6928cd50e4e29c229ac4012b6a2c3466a8a711a4a14d45cb80a70e4f1be4694453594e201e46928cd50e5a34a46268535267e322c2a98cb3119e1b863ee87671066029a29ad1250803100453844c196364bb2200cd2308022c3466a83c11fea01e425ac7ab014d10066928d2314e2100469385d909824c24053440199aa34a469192e908022e5c25984b5025208e49ec8d1e880334a466a8cdd25da0d2c0c28b9687733f3c7f38fed29e23c12095c15502560ee420085e718f9107e54186e121791006af9867108010ee614981f882570a4c09542bf8252061a095c15507721afc36185a7083e1854621812b2aae384c945855e825705541dc86bf0d86179c35c86010b4e07e462189e9051a492414a8663000a107c0959675264e171470380ab0a6a3454a0282bf0cfe36cc874453592be01440e480d30ed104ae0aa83b90d7e1b0c2f386b90c02169c0fc89e9051a492413794910cc6247420f841b0e4e14d4095874f0eaa4fdc764874508e64afa3aac0d311b11d3e6098063159514d633f874f11b2043c29a474fa7ee3ec43a2c5891df51c9e1dc86bf0d86169c0fc841f08663454a0295dd124a0e1400c8e0b1b6619fc6df85348e431aac2da8e02823b3df408e90928ad71bfc34c856a8e2303240618ffe8e0f08bc9808f9689734a54a30915888ef0364053413988ee306409c80a688ef08344f080011e4648ac3888b67296a1c1c23b9573015a0d0c25c47119e4633ac10689e1000248ac5b394b519324c544248875014e036431b82b70d5e467a383c9e1014e0364a5a86cb8e561b2a36ec29b262d1b2e14d972689731cb411980a701b20bfc0d5829b10925c9c0e2855688ef3c8c10684b309722d9c9748c98827352d410689e101b2019c5b3822708ee03c43b388790eca1f6c31b820d00ce2d9c64c8139259e467c68785d919d511de31b89e101b20d9411380b3015e326437c81390e3e265c675899318ee343c2ec86871a0e27c436e847710de06440c786cb243e0fb237cc34b05fd1b7631b89e101b20d946758c771a0e573443c82e1040904e610681390e024a9a09cc20d09ba04e42e8949282730834a5a80a70c6e27847919687025a000494389a9029a049498284dd044e1b7409c9325138a4a9c4cc85cf0e3610c432889cd262621ba09cc227016e04e236ec0a713c202b4063813926491b6e90f8b7905451b5e33488ee8dab33441a58b928d8b019c58646bd81e61d941d1468f8c8a44f2345d69f08ea4f7c7f24633a76217bc29945e58a56157a25dc6d70db612ea2d2c1910d9e13222c4c97f12f113ceab284f28af3170caf9413782124e7c09481368aa70d542c4950d04d21b745b4454d8d9e1dd227bca871f5911ae11d84d12b6510ae81a957b2225101e96791dd25890fb6444936905450a060949194846f000447a850b18fa16142f2925483ab04a4b6a4121825204820d5c6370f5a21d491c84172af1055e1a982b313de554c0ab804b03565a5c4d841a18be245ca0c1c02b120d04ae094823903060a0406481e4825304a40958c628253068409484b303aa04acab98c34834311ac0c2812b01a504a60ea846b030a0684095806703664954a5181292506101c21583ed184228fc5e38237252e036431b8dbd1086331cb9089fd243e00dc70882a287db1c8436783471482236c49f893b18222f2494b80d90c6e36f41f68843198e27f430b8619243e107401b82a30d1e1a2c3ad8578885730e41a38c2a880f101c3678c21256228fa203c7210de230d444a87df046e0dc2094c1290256019c11c850f0a3218cc9be833e83ab04ac0338c5c8343068411c957f03aa04ac8bd80670be2174410ec7cf217a28f4393821d261210aa1d7c40308910b1644c8c4c83ab12cc2e8812b00ce0eba0d0c1230256019c36a81a103d2033c27b81d5096642ec1458633058a154c87441d58342030c2a641a1825208e4203833f03aa000420389af00c2048c0d086d522e2143c09480e500ce57742e8812b096642ec43f883b0aa606149b082c51d2a0a34a4a89152445101e0ea86d522e2143c11c8001024604a407280670432229c14c85a512ca3d2c259840725ce14cc1f989e50d79101e13781292bba16940ea82190472229c36a85d10256019c00084070c52489c16285530d8907560d081292bba04ac11c81d518811b5614981e703d60d0c09495dd0256019c22788991d6907564b688171bca1bca0d0c1a1025208e400081d50daa19ba0eac1a503aa075c09580670a3243a236ac1a5034604ac25980670a32154e2e88c29128a21fc2a9884910ea1b541a38c6d27ba2f5236acc2b27ba2f1a362c519107621fa35bc74712cd122e36e892c884f109c24543a1897a0e82350c14d030116ee34a85ba88f71a6c23d46678e5a214a301c0190ef501260248602894f199c253469d9a06) (q (ReplayFast.packedGroup 6 0x8b406c83590746131c1b980ad0fba1f549ad87e7101a487c6a593fd04e64cb41518d3b0c5e11842b396652415047e6748a75027a34ec06d855102be100448791971aaa047ca69413d827a317c0a3c0e319d20e8c2478d56827b33a40af81471aae04f47c78d4a827b154429792bd027a32f4a699270828f33a40af8a75061226f42378d54828b451467440cb828e317a062c0c501960004859413d87560ffc9b7411f99d2317c1d185f11402353c09e8c5f1aae047c24780e2823f13540008f8f1a96047c1c98143825e24a209ec67318bd047e2f8852f274236ac4d3925526f902be53a888301662c8c23b80ae81671f643df87dd069629d4119835f0166047c64a8477040a05046a194e90d460b7465e411f8faa08cc1af813f01ff11dc1cb40b38322064c65e8d4b06a6389cb2f8c97192902be44187d90f7e03fc05781fd0322064c1778cbd1a960a9c1a9965e815f03fc44187dd0eee0d2c53a823306be081409e81430292350c05781c72782046445d8d4e815f057c4ef89e3016602bc39e92770eda401408f82d51fb104f609e8145164603fe07f8c9481bf29d405380d906ca278c3538ce91aae08cc114814f0e4632f41b9834706c6037c3ee87d5192a2c8c3b387c902f20d645d687cb03224c4498b82a70552081413a80b3028a052417392771a863fdc4b7890882f3428c802969f0b3a1e1c39c85db0b6a16cc20e414f845229d41198d570e460dcc3ee87670d4e029c06c8b1b06a632540ca8bad0696428c80281792d3e16745918787029e1ce481f825f0bb5065658d8c9506a608a453a82330002355c39183730faa487c3ec87bf0ee6029c06c81851646065468684991a7607346a18e8305e107361d5913b1aca07320cac3c102f60d045008d4282f3428c802969f0f0e1ce46c885e081bf08cc6ab872306e61f643b987d50d4e0d7c1a38363192a04fc1cb819503222eb41ac90a3200a5a7c2ce878701be1ce40bc817507aa17821b1c6cf068e08cc39183730faa1a641e28e63032206740cc8bad1a960d64388935b200a3dfc6a784f10cd908a653a80a701b208cc1d18147175a355c1a58229259e26f43ea8699163632f43678191078908a653a80a701b2051c1b78c95045232f4138814fa59e1f5490f80a7192a096ca2e829f121209cc6a181af02920d8c6a5414787462eb46aa94b506120c1459180ff829e29d40538d5701fe49d42c082a7092903fe6ab92cf0faa487c3ee87670eee0d2c06c87f504660d7c4ef89e304b6099c14f82a504e61bdc31d84c106a632f43e5819104ee09d41e282050d4603fc6a18147262e02ccb3d873d10c61ee4157856d0c424892260cd57259e1f743bb94f700023e2465e87cb04ee0a9c07182d70042370c063829889333a0c92744958f9632f2237c46f08ee1002237c14f08de2eb41b78c5e88df04a492c4401937a2c8c1848d5518be1a641d18b1b175a32f40c883451aae0b7611986cf119e0f143ea4229a59e1f54114835f0f96064416e839686df2c6c9418cbd054e0dba1d1cce906b200041d1828113790e8e1ac8a75014e03641d18cbd046600041408b230612355c6aa87230802233c36786990fba1f54731884b243e0f14388819d1a964d6c6a794c5039a34321d1c359074510061a1834b068e2eb465e83a3874604a40c289ef29690e8e4de8b230c7a0c246aa43419a9e23246864101873216b4a028100848f1fdc09489a4839f090c1249000831b2f948cb8bf482ef2bb43e58ade820358fc0fa40b58b520f64ae1409182523702004c72d031a0c0c00487db277a0504119835f01b20e8c18c80908013036439687650f5a21d46c888331c424fac4bd861b001102460c681cf016a20743b18090816b06343968773103e02443b287670fb621e40bb93bc81230d7c11980d90282073c1cb8091243e388440382470606364498b8833016a05cc036834127261e5c3ca879f04fe491c2b992af0e821b7c080849486831a342de849883ab18749ab932082ef0d7c11980d9028206340e783970122487c71083030e5a4fac246897b0c364c842dc87a10f3a1f443c9873906a249042ef81b7097a05da0e7c72d0ec21f544379317277a4fac24680b726ae50320c6c0d90e5a18dc11988df2b2a4e6c26393cf06fe1f643ea861b00f21efc90f8e210b7200242ef937f10b2132c3a640e3814e33540718a7104663494abe87db10ea18dc396865114e2038c692863719aa08ccabe87d5243e073c44440e381c62c3466a818d06821f743ea87db10961d9c90f887519aa1004691872f14e2036469281d50c6e57a4b938e2110664fac3288b97016616647e34401880233fc4ac84dd047a56cc992434194e208cc95b8d24831b038c5868cd5136e0d0c1408b97069634a2071ccd5045e038c691872f014e063490f87d506e257941b98d27060631342608c8a831b3354071815f080233fc0c6825b249e34741a084b30a5232041d585f1065a0f921a0ccd501c6348c8cb8cd501c60c241818c4d1a4e11bc645418d99aa038c0af818d19165324294834106123134693846f96364bb466e434182be038ca648529232e348a0c6c0e31a460c0c8fe80e31a463494694846914e1038e117835f080233fc692872d0e4e12cc2378c8b060604fc1b987d90fba1f543df921f01c617c4398886924aa29c468f82f126fe) (ReplayFast.packedGroup 6 0x42ac1ff84390b7e1f9a0bdcf33209643c4389901882f3009c92181290b4e17440bc8125025a19d48718b73145205ec317870128e24a9c5b8417b9dd2009c00085a7286238f433a8f4b0bfa1ccc11e92870cde05342e78465138a102c4a041798cee19fc330833c82eb42f484f90752132426c1e19004829f009c0c3413d8d0a3a1a035d431084900c6437919e804f009c3618678804f09bc38683c1117200c4095806b0836009c25b842b05a604f48268f3b203a047c38940df9f8a139a013c70d078222e4018812b00d6106c13784b70856037c01341478426082c101850881af21047e6406b8e1a051c035853d029e0f6c06b806b02aa1b0c2d386790cea3e2c38a83590d86169c14c84391215053e03581470d86169c3194149a96601fa06bc1470d86169c33a87331a0501ae0aa80d707ba15a41ee80d70b4e23b403588b50d860a44091c5a7121501ae06b81470b4e1b0ca18815507ba23b400083db0192030c0a48123116619e41ac952b04de053c0f197071f5a01ac15e414f89ce484c7074123a8be045cb23812309cd05262b4809f116622120a3c0d707b60f7436185a70256051c44c8149029e50c433a8ee90cc248242848207042641ac2b2414f9dd2485a0a4c0d7028e0f740958568828f17a409580d707ba169c0a3814924160a6493386651fbd05260a386c30b4e4b7c48541478d8604ac26e80d707ba169c1378291027e0834a94413f9ad63e6a08fcf3b02d63f82077c45104de047c01380ef225e40d47ed905a804f009c889413daaf640d47878fcf0b3e52cc0b587e0823f42a4858900b1fb6410a06bc3db0782035c08f813d0b3e04fc68b838b0fda1d4cabd81459e1e409c6e48fce827f04f408f80d70d860f6c1e085a71af2037e2cf957b04de037a09ec11f01ae0f6c1ee83c10d86169c87b8f3b203a016c2d08d931fc235e41378026823f04ac1ee83c1085503be2cf957b01bf3c3c8138ff9200221f42de82db2c0e1f8a013cf3b203a413483d803b05b6009c19b40d787ba5372062d693217902ce2d185c0812f08f42698096800f001c0d980b3197602bc673872d14e608cc6a98ea10d9e233c3ee87d70fb61d9c4368875018a07fc0ce8199023e1bc4292883f25ba03cc3af8037017d03166738a73016632ec6a986cf1d42001c11980af018a489430e80cf01c503160598cbb1aa63a846738a73119e1f543e493cb054e037c62e87d90ee6001c05780d7023203bc1ac8b2122fa5a2c74780c51efd03be65d86cf119e1f543e4832704e61f5c436872d0a1e07ac48f93e081af339c53988cf0fae21b436780af01ae331206fcce714e602cc65d8d53119e1f5400380af0e5a08e4094813d0a06324c6a086910a6a107206ac52f0709001e67380af016632ec5398bab2d9e1f543e487dd0ece1ddc0c88b71046627644ed8d530d9e4c449e680d5038e03ec9128617000d03560598cbb19ce29cc6a986cf16e208cc91280ad01aa2eac0598cbb19ce02bcb6787d50f92354c20b931081ab2eac0598cbb19ce02bcb678d530d9e1f5c4368b7101aa035e287925281ab339c53980b316e232ec5d580af2d9e1f543e48d5326220a4c3ee877704ee038c9e686cf0fae21b44068767032208cc4ec89db119a48946a486190c2e037c1ff813f038e03ec003c72d25ba4b8407780d501ae09f40039366827f02b422540df815e1cb41af8a7313b2276c69c86352d5e036c92d81dd0116195c3bf40c582be08cc1af8c931d1e04fc1cb80eb02e902ce62e80b31aa629cc67380af17564b3c3eb886d0faa487c06f81af119a3522059cc5d018a02cc5398ce7015e0d546a98155028e1f540a2921f01c6037c0678298828f057c5048b1b1d1d05163ed8875023f123405340df84e648e405340c5815e031405340cb97764952062cb2118ba339c3968185175629cc1a98d5325924b3c97087db015a06aa059c0af19ce1cb45398d0b014e036462e8b1b192600a4590818517561be46a940af99d203145d680af019602cc6ab97331aae212cada80c5175a4c546a740b3815e032c53a846f137902be62f80b31aaa03145d680af1aad02ce0a480c518be02cc6aa8b23023e350c5d68a751aae220c3ec877302f6037c68640b3964603140598bac823f03145d681451646051c6aa80b3823e355c0598c5e828f05146ab8697028e353c4798b2314ea343403c81471a9e134439880c5175a220c3eb886d0e461a5c0008c5f140219c44f488cd1a9612ec208864111ce34ea0a4c1472b6a353a0a3cd57018a22945d64145818a22c45d6411f818a42d45d640c5823e031209ec12904721e6208fcce914ea047c6868079027a353c26184b4827b317c674811f1a1a29d403c8d570e4604f40a28d43097a05040a38553197a0d1c23792ee828f047c68684bd19d229d46ab8723267e32520a2c46b027b33a408f8d0d14ea4d7c6aa411f823e031659180671a9e04a462f814706b20314048411f98be047c6aa80df8be2037a08fc3a3023e353c0a28ce91aae12fc6a18a231a76053c0a4813c829f33a43918a75045a0dca0a4c3590faa487c0a48c952842126405341498faa487c3ee87d90f7e29d406d835f045a04fca708205054e45b465e831d07e2029a0a2cce9023e353c09e87311aaa0c240a28b9d1a8504f6053811f1a9e4b340aa80e319d2355c391823b14ea)))) (q (q (ReplayFast.packedGroup 6 0x1b44a10812b0b4e17cc1e080b5073e024c2e8806f2152430c80587a72af63e0c04f8aea80df235450880f50c6a3614403886f233e1944396898880630a644b1844e800b001401882d30b4e01bc2f382d50b9217c468a812b0d72024c01382990096582403d81e923ce4624325841b0456066203dc0310126001409582d500de0a64b04804b0b4e179c2f88d150d7e1ae400082e90c1a19c401380b3124a01ec22280d08167497caa784bb259501eeb04804b00024f440678dd30de6256c74f407586b20a62002c005004e11cc0008dfd00de179c2f8812b0d721afc04980270b4e34540998ec911565b244f4869d0cc6199403a829912c6598494d8897089a038a03ac0010bce17c4067934303d25b9423e83bd1b5215a411580ee80df00042f386b90d7e024c01385a7129e376417489e90cca0a24018813311563c44aa04031800a009c2394005800a02bc037826f0be204ac04980270ba200c472d8f5320ae454c81786192b1500c601880a680df02bc00080050aa2179c13785f10d721afc04980270ba201ec1748b09144a39046ec860d26123d4c82b902f20de44e403a806f19b101ee0498ac480631cac31b80d906ea0a6c4379727243e02b491c827305320d0c9548af2800b024c002803106862ccc57b8a1f05fe2aa2018c3430bce17c409586b90d7e024c01385a70ba25ba4ad98001040e0a44144803106b60a5c5b54031ac6e143cb74822500020ba4306807b01ce14ac0188af301662cec54d89551639039e5869653241501ee000807a81671c8c48c8371165a287470d8b1680632c24582891915d900160a485e703f200141748dd904de04ac35f8093004e5ba4ad9820726360c0414c9047202a3cb487390ed016647d43894005806204ac0498027000a3764b7495b32c6e081c287931b053202b455a8a8111ae2aca002c03103f2179c35f8093004e1744002862f2dd22ad4540836724b500c60498a2101262be40fc80310bce09bc2f8812b004e169cb7495b304122444b7382e916764f946ec872305320ea4555407b8706039a018c5e70256024c0188af914422aac06c8b3b0e46131c03d80ad0c5e378414c407b81b225f426386db0fa900c62f880930ba200c45768a15154608cc48140318be23c9401390bd0256024c2d385d107a201ec317803106fe08cc11284c5072a1b14512861d215d00c603d862f02561afc04985d114262a8407c829904e648e490f803115f903e67928027217a02cc568407b9e4a009c85e83d103f2179c137812b0d7e024c3f98de1000a122c14c85f50166267c857807b06022bf4262861d0d8902cea1c8e7c80f702b485e83d1133e417485790072082429c18080b3007639bc02c837b012a1314061927700f6098c3c28eb324323f6407c82330999052604985d1166605241988af712062aa20a4c5e704de17c435c86a70126009c2d3814905b2398ca10891129220ef41088dd926362b9457b830f166e320c3e08347209248b486d414981262ccc0fc85e70256052459b8abf05d2376450f833105322aa406785270b1d05260498a951666287c59b8af70df22aa2049c027030e05240ca86bf0002009c2f38175012612043f984bb27da539cadf409382ea169c0a4817904de06542f3812b2da645fc0139243000204a41458b6b1e961afc68a85d10c5e0a442e2817b065622a456a869d044608f4a2a93ed0bea106c22284ed0a1e0664a578ad7289e024ca3d878516e246f4830943d21bd0666192929e82f71c2435f81290002009c2d386410706194c7d8939c82eb0654484933b0b4e05240bc826f0bce04acb69917f004e490c000812905162dac68a815f05221bcc1928175208e05ec80a4195829221720bcc5a7029205e42e1812b004e17cc0c3812900020654a7393871f620ba416a896a832b009c2d381790292170c2f9818704de5b4c8bf812b0252490c000866327da27a425d8dd90532060e16a86a882f3052442e8149004e061c68a81790de604a40c1812b239a06520c1c027030e1ae435f81491a2a05e43798129000204ac0c181951ca611220cac1291a2a480c58941838bce04ac35f8d150b4e1c243f9918d24162c4a0bcd5b510b9052600080270b4e0f040a785f102f20f640278f4b1af20654145812b04de060c99d8679024a48bc042819902923de4827905b207a3c4c7fc9055006e4a5402d860b0f0905260af81491e4a3d4478d87b51e8905268cd81490e921d2c39b878704a240b41e590268333057c85e9057033240bc389915283333c747ad87b51e8d060e0138f4b0002169c4ee8183050a48ba0cac17907b2053c9498027248606540cc970d22d6169c2f88d7904de49d47a5804f000217440ce80c7245e049410e419d8256009c2e8829905aa08720ccc001004e169c33193ed0f86101411b41958be2053c0bc91cb28721f9a0bdc17b1e563c643da8f2e82f731cc3898ac321a905e62f8814f0252000401385a70bd2490c6bc817905aa0a2454f41798b4e053c2f88d79004e490c09481790a1e19d4a1886610a1226646d94179829e17c40bc826f02560f040af817b0cf2009c0a785f1248617a409480010b4e04940968ee9286238f40ca823d250e19bc0a681990a764a9c3808cb907c10666943814d004e490c2f480010b4e42ac20585ce832b169ca18867500021ccc29e85370bfa) (ReplayFast.packedGroup 6 0x1fc4866800527de3a34375910f28ae0ddc04a8b97017e002c0088087011202e47f081ed106e088c06883970ec242a4070c0f31b22364a05cc05d2226407400a906505163e6494a878523261fc4002911122fe0b4c0f082d90cf24a44353904d016a11743a14095802a419414490cd051606cc8e18fe105a62d4a047c05d2226407400a906505163e6494a8785237a17e40e8808d084e0fec8f6910e80bb00541469064802b0054889805d0526433202ec0152226407402e8f99011e0014888969f0f0a46c47c285f52d6244043f8878d0eba16ac31694ed083637fc887408f80ba3e6404587f1203a0014888969f0f161f143c6875d0ede0c4c18a907b29463f84b41841b1fc2005488990a9000a44442d582730176443435788d11afe0c3c88582d90ef9017600a82952225005679d80e11f3202e480e80150076168485482550f0a46c492380950bf609ec31b827f011e0214009800b0f161f440c591930e6e01740708f9900963a341a780e720f6042407780f90ae209948268f69054a469490f891721ed03e680e803b0b4209543c291930096090c3c180f9000a444207cd2910b6e41348d290f681df0b648bf40e784fe023c008800b04f6359c15582ad05be19643fd82a481c3407401d80150b423a9204ad01d0076017400a85fb0b4209546d68bd70f0a106c8d8940d04fe3e64042829123ce4334375910e80bb00542fd901d0b423f8402290a9023e09543c291b104fe00449ff4015a1524074070831329463f8400291110cca01747cc89570f161e243e28867017200540d98349068a3d2420d811f06160b6471d401581c20c4ca51901d0b42039c0029111203a038418994a31fc217ec02280951b5a191c32485a100ba3e6405c831b12ae1e2c3e28785054e3a34885942905b2047c2c8830f002a1aac2e983b10cba380204ad01d0b4201747cc80e101720c6418d831329463f84002911112ae1e2c3e28785237a46c42fd86eb0dd20d1c88780e7221650a484a811505b24404276830b061a02543d983fd02d2058c355891281cf3f8480e811f2251038602e8f9920f60c5405cc29121990176189901d252a1e343ae80f900ba528c16a808b008202b430a827327e20b5420d8899239607ac4b195b50a71017607c901d0bf6022c85492950f0a46c413e878d0eba1dbc02080ad062618547f080ef00ba504405c841b24160364070907b21c20b44a0b911f0056054c1ad910b1ce2076c6bf94eb221a19e422f879081c33a3418e836901a208b40b586bc80bb03e430a901d0116001488890a9252a1e343ae8fe101de0d0c2fd8785236209f43c488670f161f143a891bd031601040568313036606d40de835b05a241ec07d831f024641ec002901d0c2a1514157910b0aea195432b89bf24ee014c02e80e123b628040f840e1ab8e3934073405d81c241ec854901d0a8a442c2fd85a11d1a413414e805d08e20be425382fa82470b6416d904d28ba43dc4568f3a81f302b420b40efa03a0104056910f1132475a073d101241624d2068c1632151031604581d51c2102d687b91111c525352059c55f0ac21bfca8d40a5892e21e2049c7ff161901be39680d90db900b60bb8b08800b169c002826f012600b409f820c80d708143d78e20805b1744049800500de169c13780a52992009c85e8f25006219e416a8fd902da02cc068802d052219d4035847b016a0142059c8dd11ca23c405988e0814b3c9401390bd00620014052816d23963f62052c031051201bc00285a70a82024c01380a516722a6459e8afb1c5a1f5c43688cd165e2a14574854d0a1e148c2908b0d166a06b495640a58062009c85e806f000a169c2a0834304de024c2e880a50e4a031435988870fbe373c67140c58d020bec4d140a5952e2ca409e8af880df00c400283590cf100c6037803103f200b40028093004e169c42e8d6b0cf219d4774890b04de19848c3828b07c20cec6e9820d16de1da2037c03103f2001404985a71ad60a2c8b1943704de204410680050b4e00c4a67867918fa0a2c6b585c916de4272018c03100de4a4c002812280df00c409580e3053200c401680050126169ca948899241639c4308890b18fa35ac33c8675018201ba018c0050b4e35ac00280c50b4e07e41378ee9230e19e416b80050126039c07a885d0256112401383e10b4e19d432f867918fa174401882731d3228444ce85c5014a18dc06c82a30e363eca073c00510ba0f0420d9200818b169c00286750cc219e442e812b1dd231f40168093072601be14c933305863e2caae402d800a024c01385a70ba2006c015802d00de031406883e110aa4d440358d6b0cf23ba4137918711aa03d431a80e712165574ae087e90a7e08c4ac040e7800a031404985a7005a35ac1378ee9230e03d4037801b004e03441f0885526a2235431a86790ba20d0c16a835908e62a0c92d8af281a3001442e40c5800a217401380c501263c9485e806f005a00ac00d80050b4e17441f087ef2a463f640358d6b0cf23ba40b6826f19c6461caae86670ffa0d0c1b687d911021acc59240c5804e42f4037802d000a024c2d3806b1a8901be00280b50b8604ac068807b0b4e01bc2f983ab0126009c06280c7075d03462d385c300de00b4206826f0b2a19948c3800501260832059c6871d0d01ee575809f2a5101be00285c30046)) (q (ReplayFast.packedGroup 6 0x1f62d791570cf219f4af08c5d0a321484b308b56806303bc04a801300fa0234a4b804f006244fc2d7839c8063525c81a90ed0062174404c9073013a3ef404b83e6813b1674a4b82590f0a46c43c794a5212502660189497206a167487680991f7a0104949878f0836424ca2383491b32453407c8122813310fc04e91e6811b004c04a80ef00fa00c42e8804f0232166408983e7012e16bc949878f073a106c04c808d1f563dcc7be803b28c21e148d8818b241a3dec07c8fb50cb6583c6cf82d90b6216e40818f78811b04640188599022617441f38097009e16bc1ce92930836525c04c878f039e0f040469029210a12e4b4287850f0e41b40c5873901f244dc1be865b2c1e0b64085892b0bb9042e2e885b10b72414c081c0b904d903e694981f9009e091c9f6810b2676198c252852f027e04c2046c113006e046401885990ba20f9c04b804f0b5e0e74949841b292e02643c780f9078204d4800813d011a03b409d408d811a17e4310890510c60d240c591bd0206582c81684ed27d904f6817803727f61d643a5808102e6402a09dd001011a00dc949841b0ba20f9c09e943b0eae46f409d960b09da13d49f6902c827b400437486e52526106c0fc804f03660d2409e88050f4a1ef4a078ffb020640b4123933b0cc61294aa7813f876649ac1428dc28207040c410413d8c8e382404685f90b32582c1fc84ed1b0a4fb4405902d06ba16d43c0413b81d638240468037237a582c1fc84ed1b0a4fb4407902d071a015c3054135811a17e401b841b0b32174428784b9288e35b4107878506920d2c0dc91bd2c160fe46c28809105e48a46cc908d20ee05cc357807081333e3480a90df252a511c2fc808d0f0a35b410791bd0e3e03b4491960a812f10fcb6081e90af614f40f4843923ce1754a2a80992dba025c40a83be82474a4c2d7804f02164cec33194311d02553c34b952e82274a4c20d804f0b5e0e743c79439006216647968f1b1dee3d347878041288e19141a4852b1b324fb47a84031a92e044c018915882274a4c20d804f0b5e0e743c79439006243ac89e8fbb212240cc2d08041288e19141a4852b1b324fb48a540f9873e00c41f3407d802603bc02783dd07ae044c2d7929328720e7420d807d227a3eec7ab912d00b640cc2d094470c8a330c0d984dd2c4d01f600992930836013c2d7839d0f1e50e404a80ef0246044c1eb859900fa3d148918fa7210200dc81394470c8a06cc1a484dd2a9e3664893407d802603bc089804f0b5e0e74a1c83c10b6e01f477b8f4d1e1e217c02080f880fb004ca1c919b002603bc089804f0b5e0e743c783c1023201f4842902902571664a3094cb29e2535436987850f1a1e1c18387370ea21ce42a2845680fb16dc00980ef022650e42d783c100fa3dcca6a80f99b3e1a9c32a867480fb004c07781130b324a4c20d804f01f2382480580130f1e025407781130b3217e409a9293083602343fc845508a6048c37486e50a1e0f040f7807d105e073c09541358b6e0de435592310276216424484910d124cec84582490f0504ae2fc85b706f21664095878280fb00dc02d87490eae38dc03e943b045a05940dc84c88257016c1bc91bd0e6a15dc474960a8247044c1eb83dd1e5a43ac86b8599009e16bc9499439073a106c7c690df01f24052089c113023f106c9494113a92e044c89f843101c5044ea4b83dd22b2044c2ce903482270f5ca4b912f1eb20f748ac804f023e124c089411f87ae525c8978f5907ba4564027843f02273ef481a80f980b653c4661944702be03dc8ec40ef9a2a004a073c28b20d9025600980951a2903861648b030c8a346489e40c189e6135a04ac0130112030404a40d18d1e40ca060c24b009e16bc16a829703ee472c27088ab1bde26ac6cb867c812b004c04480950b5e0b5414b908d012a091c8a3826f07ce3d4c8a8902f0076095c3c2818b2c1e02f616c945c817301a41f340b58782345204ac293239612cc12585af1a2a00141f39255012a0b541239293009e04cc4b196c9273e24dc45581e70896077c22e8418812b495414b81292486060a047c599206902260028270810f4c742084015a476153a009d0a9010e005483282890026106c145805d24163f7c44c824d0cca0b4c0608134810f004c20d801520ca0a2c02e920b1132515c8858289203a00149f78fe1238644a408f90a880270174889901d002a41941458f99252a1e2c3e8878d0eba0a24866800527de3a34047844928ca0c4c04a86e9016a3f848e19683017a0d3400580110026021c0448233106e034410283970fba1d840708372816b0054832805d0516023c22494650626113c05487f1000a4fbc80e8d692216366483d833322fe0b4c33c96ad0d4e1a6435b80b50b8a1e448e78dcd2152180c0e981c92399025600a906505160174047844928ca0c4c14480e723863f8404a81b31b760b4c099821f215102560028313203a0054832828b0fe24fbc83d91031b324fb4885408fa03a0054832828b1f320a240029111011e44047ef80b9012a3f2a05cc01520ca0a2c144808f2202519418980b901ce470c7f08fdf2152042400a90650c22093406080a30225039e02e9113203a0054832828b1f324a543c587d105120d4486640b9802a4194144808f22023f7c31394650c220174889901d05163e6494a878d0eba) (q (ReplayFast.packedGroup 6 0x4a4c0a385af2526124c76392890242467400f801b004e5994b2980df09aa13ec0fc86a703ee35320fcc1a52cc2208a0fbc51115e1037e2d794311dd2037a0a3c23b198a086a09ed19d003e007400d96652ca616bc73a84f32bc204f4a188ee918fa10540a390f508ce081c41441ef9ca242fa0f6d199025252120f5c3cf2af5079e3578b9482f308d41168179199a019c57641e3a5e6342a0efc0051401076e0ed81550c2a18dc2ff95cb14ba28540fd88c51e0256545268b630c7a295c1a38a6e83b70554396871f19a506b60d981ab0836040400993ef253a06b20eace29132207149a441d38c2a010c23681d31a36333a0e9cbf1254a2fd4ad792db1999010e5168b451722321c15b8b8e807b185400993ef253e00f40d695af17e25c7402141c5883638a471182c9128e10f40b68827038a246c33641d1ac7e5b6a0e7ceaf186900b60168a88839b36343c841c78b5e242a0dec0690b9a0eea0dcc42d01c506d6641894b071105d60ba9544811f167404741adaaf63fea0d5c1ad02da0e1c01394e5035506b677b8fb702da0f440d5d3471ee5068644c844f01c505b67b981ab1ed606840b641ab82563edc7cc80ef006205541e08fbd2526106c7b985a104a61e2443386250ade00147dd81ab10bd04ae7cc81ad28463eec07783d71f4e16dc77b81551f7a0f0408c85af0f1e3df40da86750caa3dcc01d8d9f025506d6a118fbb07ae3e9c2db8ef707821a9c3e68f72835b3dac0138fbb1dee3dcc2ce81ad1f4e2c0c02d8d931f0506b67c18f6b1f3200cc00e94631f6a03f40138fbb1ee6501c77b41a1a2ca003407e81a11f6a3bdc0d68fb7004e126c7dd8b031e6e3e0a0d6cef7035a095c8f789ec83571abc7c1416d9dee06d40d5816d1f6d06d69ff859d035b00147dd41ab804e3eeca038f82834303dc07e8df71f6906761b28812832b16040d8418384ce06060008c6e82f7036412e84c90f620b844444179844e08cc5bb417793ea44cc1e996f882eb2bfc7a283c91ead05a61e08e2301de0c8c782403daaf63c3c819803d02d105160a2900a82d355ec4b4902682c711d4128969f00823e820a9c1a708f1053eafe81498af209c209fc6650c86279a09dcbc102aa0a4c09d413d8ef206b4a1884d11bed04ee16b9405073207d42eb8b56826f345416b40cb9a2a03840bf804f0472081c06895cf000216bc6dd8137048e1e6c09d80cb03060cf209dcdb306b64eca09bc0e1041600042d792930ce213dc092817f009e03440d083e704e249548d2928526fa497ca7340e1826e17c409b84e101c24a0ca49413781c203449878019003a013c02681811d8e04dc9418187118e04ec26c8df7027a4e1c233413d830e136406895cf02be1a9c1db93911a9a0ee408780fd090e0b2209dc7090e021cfa09bd30f009e053a070c0e1009e04a46dd40e1830e136424184e101a2573c0af8027261e16bc33294fd052e06043cc801d1d8e0b349e98db31fd6455481891490bae0852068c0e10be20342070c0d109c2563c2d780e1009e1e3c1ce83e71e961194138813592de4a12070d6d501a3034468a818681a3009c26c80d11a2a231cb29930f08622ed2068d40509be3cfc070813701a1038679f8387280a03bc7b384d9076e057c35380e1206a409c2cc889f1e1d038679f838701de3d9c2ce84d9076e057c35380e11f4e227c77b40e189be3cfc1c380ef1ece167426c83b7280a057c353813701c204d209bc4312ca504d6897889f1eb103867b380e10c8a535489140d19f7603448ac412383220812089cf73206a10bc818410b802654a48ff40438086363a081d33d0952473c255869f0422178a07ccb01190a332a04ec0052189026664e90bc811b05f40bf88a70ac626e203ec599100636b2018c0ef07820254009807d07ba0f5c0188f2d21d6435c0aa90ed0b5e1a0c2db8d6b286241e4872909d202a00ec80d87cd118653c2018c0ef02aa00c403e809901de135427086a700260f5c1ee83c1012a013c47d85af2676023409b81331e22034a046c2d311ee02348ac8f59234644ba04cc07d006203bc04a801307ae0f741e0815511f623dc2d78d6b286202348ac8f59225e424c8a6803b0c0d023637591551eaa3534895908f2292151418394f080fb00c407783c1012a004c0aa807d0b5e0234375914f013a35aca18908f229223ec47b85a104a602642a2878d0d5e1d448aa83d91eaa44ac01d870a813b03bc01886a7002602540aa807d011a1bac8a7809991f61bac47b8f550b42094c3c587c50f1a1d4437583c102e600ec9c68eb71c6e0c3c029905922560b64aed408d82aa01f41e08f2d21ce39ec87486e30dce023435388fb02e623dc2d0803b2a6e4e3402d90d707b243ac70185b30b6a07743ea8097a77a01c2046d0e71e5a055403e85af078235aca188c7d20f2439447d88f702e6168401d871304aa23fc3c2878d03161d44b07807f05b2367203ed2930b5e07e402788fb00fa02349f6933b0cc6025caa79243046e49fc6f3409783f2533c9d0917d24d5023694985af22ae454c87681f9009e023433a95e1012e04a4a67800508960a648b892550152184427b89370831025e6d993d316dd023616985af03f2013c2c386710cc2025c04680b30271025e33892930b5e013c09494cf2cc21ca43f4844b053245c437a948e811b36cc87a9243126d) (ReplayFast.packedGroup 6 0xac4ea413b8a8e5322055c4fd1a89020eb4e801307a6481a035cebf03dd010e30e8af8807b0d9417182e500d500560028155002a16b41468221015658fc21e8947088212cc041810d007a0a4c314813b04e2175c4e1945d027e07540214015802a0a54086827104b608843158629015612cc01e841b0c2a270c0a189a1015e343c8548f6f235a21cc79885ff031900561388149002a02ac259808303a5005601e82210c5618a408689c328ba02ac1058293051a0974230964524960ffc95c858700290526086803d0442050e14a829304e218ac314828d138651740e2802e81570014110862b0c520a4c1468155007a02ac0ad81590106106c138826d0b9a08a40ba92b9117a04ec0cc40ab82aa00f411080ab2bf612bc34d8020815702ac086822102861734034802129f23b0a0a1c14901570434002867104e2088403485cd013209b2041c10d007a0884146829502aa0a4c3148101028606b400282710156054c04185cd03dd054e110803d051a0a54149810d02aa04040a180ab000a09c40d691e902a61284b9140ab815610dc8be415382aa0a4c14a810d000a09c41108629035a07bc2e386c10a2a1284338810102860a3401e849f02a63a041c795d6835b0a4c14a810d02aa47a411084eb275a18ac314803d13860a5a01ec03d0219042622d821c807b00140aa8271258e08843158293021200f45e0843d02025b6c6d986a71a9900f60aa8271258e0a4c14a828d0212088420d8e29007a084410781ad03c614dc1928c90841f09c4149828d04420aec010826b041d08460f1812f025a14dc27286fa841f0a4c14682d30b2d00f60aa8271258e38a4110862b0c520a4c14a828d08365b6c02882d70ce207bc04c85c704d608442c981a704b2083c25984e5049a00f40d54211852a055402882210c56042420d82cd002a00ac0c3825f1ee9073e810911d29aa43f206bc46d01ad04260848221051a0a540aa82930c5218ac0319459000a09c496381cf0436084410a829d08fe141214ec221066a04ec223421b8a16141c33587c7294d073ea2c8221083610cc71481ad033104260848221086e0a4cb2e4109844214bc21e841b02aa0a4c0028089258e042206bce9301ae1ac2086c15500c7018c33c41099c520662031c089002e16ac013947f02760a4c14686a709422d34714806280bb019c094823918e9005e33c80050d4e0174146815505260224a2e801702ea018c5a6405d821201747ca904508424312084c01723b616ac0aa862904362f6c9638211021219e40aa86a7000a0a4c0868b4d02ea40da084c5ab002e18a404c821a802f005c084954c821b15fc2c3828d052627da084c017021200941368eeb2a5a161c1468293058e1bf412c8a4e8213055400e95d5021a0554012801723ee09c414e810915b63102084c0170212061c0e7429d8af25b7c9fb401782aa0a7400b90c526e902661348020802f0274af987f50af2005ca718098853b08840028665282a008214bc3310c2a42f407a899d228614fa110c0bb00bb017418b41eba70640c202ec15525a616ac002958f02aa509c31683f3052a0a4c146902b00ba361c7e081eb044206d493c42218442020c09794de83d756fc0f595fd04e107ae232840d076a091c997405d80ba001414a85ab0a7a39d481888ed229e07ac8aa4281aae6298213fd0e320e2051a13ed4df096109ee14881aa84ef0d9406c838c81471f94051896c84eb009c9bb40d7846628c2024c8910092035a06fd093229a40d4839959321d90116022886a8003000406f4265800226b2046c0010119055e000815684c70004231425f8002256a08bc001022d0976000838284b30004175425780024d0a126c0010501092e00084248493000427b42478002383a051c001014508de0008dc2846300047e24229800227aa110c00112e1087e000893c81570004055421d8002271210dc001230d0856000944a842700049c5420f8002281a0d4c0010351039600080e4841b000438c420b800249ea101c0011ec507ee0008d0483f3000455641f78002272a0f7c00105d100860008020839b00044f241cb800227420b6c0011381051e0008594828b4884967413d951a2c743e58ae28247351c6ac412186c2048a08ec5af25264674b298027092602ec00c801b003a00d409080e3003e14f429d84db09ba133c2ae855b28623ba433a8d6b191e195409e87e5082a117c110815d05b205147ec900b04a21e140c5811d28de0aba0a2c0270242594c24980bb233a006c00f853b0a7a136c77485af1ad6156c647852d0cf2006400e80e309ba0d4c09e827104b6133c20a845f0aba1f94110815d05b20d0c33a86552862143c1e080352cca4a4c0e5811d28de0514157413d8b5e19d43308d6b1dd217bc1088bdb0e7d007e2d79653003e136c949813d0cf1007e07181212ca60f048ce8035003e006c05d8493004e16bc1c385332762051c35386bb0d82135427d83df03de19c417481cd0b6205b44228e03222d07beb29814709aa13ec36086a701c60f048ce8035003202ec24980270b5e5994949867d28fe19849c8811d0e7e0b64b0781458f761ee43a8878b04a205120e6c415136a07320a3c5af18fa35ac774919d003e0064013869321f504f61ac890a8243038c090813d0176124c01396652526044c7aa9155225607bca7841218926))))) (q (q (q (ReplayFast.packedGroup 6 0x2d72070cc5118a64ba423488cf172e0614612409381b21874109863f16c208e40708013085a10a49ca407781b218dc049802900ee311c4b9821318a101de61a822d00ee311461f89fd1a2100a6049822d01b218dc0868c35005201dc6248199187d01de6c891692af100a661a872d01261a9c06c8637188e01e46c8802900ee1d843b2825b243e1f6c0ef9239277a09cc1a1800916a6313c60a946d04760e844e788a1274630c430f8c4a801318740048c6481272c3431b8c350466043456280930333543c1a1852682f709dc41a414f84ca37da0a4ca6b05fe332a080ca63143a0c2453d40fd83563fbc3d38012807b18dc06c8365007a05ea07dc989130a55aa037c0f5133a18dc50880d906ca2ac468780fb269e234c07e82a300de09cc11682332bc6262457d8ac700861b2438e8687090903f631b80d90f5e487c3b3886f1b22341c2468b3c80df234c558835301ea267431b8a1101b20a8c710827304b603f4056806f1302262207ec2990a3e09c2037c0ad00dd03ee6878ab101ea267431b8a1101b208945418101054609cc0d780fd015a03ec0c98ad319e2357c1a592dc820318dc06c87af243e1d9c4378d911a0e4c3417f8afa81fb2ac41a98017053103ee31b80d906ca0fd407887610ece487c43c8e211a0e0b8464d8c7f12723282010d57b0025005e0aa8021002a005cae096e9062d005e07e80fb052a0a4c2d5828d29da017400281ab0a1e004c0108017002a18541388fc11a220404103814908e60b4c19c8199064a4d4a0a4c0af044a2bb45c5851c820356cc2b394310dfe4cf425496db05a6327448040fd8b56008400b8293002a56d4b6d801500425b7437f85ab01f656d4a1892510dfa005c11e814b05260a34a76800500ba004c169807b0676240463e841b0a5606c4ad2810081f7008400a855f0dfe158410490cb2c6e45ac02e8017052600142d5829500260524b6d82d328620bf4256841f03d63f04abd405d804200541498387286e251c0778473030e0014a029637219608a42eb814f02ea2a22010c29300c6008407e80fb052a0a3401381d5002a070c9ad805d09d2263c6878edc83870a4c0318295051a009c01080fb03aa03f4080841b017504060cc85ab249219d207ec5ad03a10086013828d052a03ec14981d50526009c14a80630c2a02bc688871f004216b4a02963f0202175c1388a2d04b617fc5a240218d4e004c3f886710176008420d85b104c23ee207dc063004e5134a55802701760084a7c945b04e1039e00893ef29ae3c3c00992df0872106c814887d0fc646c414582911ff64054a5283c7200100e6710888929f50046a1b8493002200e41c38d17006210d420d80e71e1e3d342d085f926f5039ea1b8493009a00cc0088039070e345c0188005086a106c21f803b20620a3c8144039900240d2008c493086a10fca1b829700220a4401c8f591eaa3c147a6881b1e5900e61488011052e53f41e0804d006600142498435083610fca1b80391fde456489790c302d653c201cc0fb01ce00e447d8feb23e644aa07dcfdd21ae47cc84e40398dd6039a008c297052200148198493236e10d481485f9009a00cc8138f0f087e40c47e794fd0782106c80a81c3201605ac45680390e92004407d80fd237a0fec8008c6720590a5ea7e83c1009a00cc0028387092610d420d843f286e00c407391b7206240a4787828fa066409c047962920621cdc8de940309124cec81684ef287a46aa073c0ad01ce44fc8ac8f59225e430c04785b700b6380c44e825529e21ab411687850f0e1cdc39c93310bba4714229918481cf39b42fc85fb01cd0a1e13680888237520c7ee40398072046c3818e3684ff0974acc425984b25672132c5af1bd508ae812907d1b324452114c56127b6157a110c0d9045a0a3a10bd3470025084e635861d18d1010e0218afc837f0d0c4e98b6c832b17f463c418987260e442188264830742b480890c70f4e3e1a0a9c1bf0ede1d74940811a829b035c15f833081d35354858403f838200fca0840a38c82184a03dc07b260a08f403395b5014606248bc8017029a56f41158d0f1ce630fca9482912139028e03d95bd031a028c08682c48147156c03d8217031a56f498280ef0356028c07484ff021a216c62081b9298103a6033853a81470634077807b021a4854626407ba60a08f4033812d024a01ec26f817d0306156c1108229014616142be858b0c1a1a940ca850102a625b420794d901d106562c28609042610249638194845301ec0c695bd01c602ec9054221824a01ec26f8183031a56f428f812d2d1a028c10dd20b01c5060e03d8027043601ec0c6817d09be08f411082291a1e09fc1698ee924ea0a640c1828684ff01ec26f8316845301ec26f821b04424c141678d0f0ad64b92110d5bd1c524c1472e421b80f60634ade8c8d01c501ee11e812d067e56d403381e322f256f4982822b1a1e038c03d851f07e643ea108c01900460cfa0eec71d0d9a146c3788893111a22040ee86470d65083e83881ee8323179c34a86c680db00dc03686b4831f3acc1f780d90322063c1f6420b86ae597a0f1c0190046462411e833e8037006c015919d043a4c3a0e9c35304fd072606494c6838b0c2438341ad825e07220bcc23302f10636094858282b30f042a541538c0a104a0a4c41b11d9050e1a4839a827f) (ReplayFast.packedGroup 6 0x20e03080a1051a09cc13880e719ca02bc676815f09ce029c29d806503262dea032c6cd0e3e156c2ae91892a46096c28780090c6e0fdc15086810f5e1f4c27c83eb0892013c0ca810713622482030c06504e20284073806115e6286c139825b01ca2a9c5498b3101b2051414f4061851a002413880a101ce05fc0968125114e3cd4133853709ba020c0308d1502150396146827304b6143c0049523044a139c2ae855b0a7603941f58449009e0654083954114a62482072c0e5040207f408284f9164d041641888350f5a1f7c14f955b0dd9039633380e502662a4453f8a990d0a0fdc54b40e594361bdc3668a9b155e03640724065851a002499d82710142039c104821902fa041403283cd2a4613a40ae87f120460f0416c82f705e651cc77493330626292c377841b065104ce50d840710ee064c0bd8aae81cb064c0ce40a98326036431b819c8143039c05481550fce0284298929302650286054800904e2039c3f381d703c222dc12382850142229c072812909ce056c0f840e583ae078445b800909aa0834a0d8b68815300240eb81e104e222dc1238085025e049c0d980e7002e03bc0d5816105320394054896109464e720b0d03b070e57f4714898b1ba103ce67986671b5e33d2073c00503d20a2c004827102c254140d380f30782039a079c1e92a0a04148c4804b2aea563421c92df001253ccb91855d1f4a110c079964709d1058613892df018e012c0088009024a469471480e7a5be106c008802101cd021eaa0808682674d6c29893fd04350436834957b1ff902561c3809481ff134426d92c7011103cea91804b1ffe09b2070c01329ae4ddcad5871681070f0407780d30106106c74e800529ad020e071801701a600147e0818d0105034e05a81c6818b0d4c0044091a8d6018a045c359001101e600b8f5880ef136c86240738cf627ea036c5fd0ce21cca033cf771f523bf4a6a406385ae0022030d5b509ba343a014c06104d9002661a8a4506be08cc0318067015e1cb403987dd0faa00243b3921f083601b480f802918c62d5c1c0894d1292029c31b80d925b64b849cd8833040a185c045402980ce057c031813300ce01b46308a45203e080422c816702c2050401480c51fd2133c62c406d8052031403980090fba1d9c52280670466136c35b806d040203cc0b081671fd101b603b80c500e60024014873109b6179452280af08361f743b387d50e5a019c031823306be01e447c88fd16b601b41cb80d9167d01b611981ff032e066c263806d01e501e60628073001200a439884db0bca316c03987d5148a08cc1af819301fd01de062802909b6019c0af809d1d5d01ce057872d148a019c0318029018a237c9de901f0606136c4578320801302bc0338063148a00246308077172e52c403940778fba1d9c03b8063148a2d8462980b7262e2f52039c067203e3184057872d148a018c01483c1018a01cc03c4009818a018c057806702be00a40488b5300122b3a048c7dd148a018c01480c501222d8462994bd1c55024601480c509b61cc452280af00c608cc03b8b970c3a1474287855e80ef02bc52292fb01c5019e0338c61157a56d40624067815e019c3538029148a031403b8ac518ca024426e8a2318ae51d4438851280ef019c0318abd16ae01dc07192cf0fba1f4c062802909ba4a9c4cc86ff0a56316c96b943318b101de0318029148a031497d807700f32d645118b5480ef018c0148a45018a362418289591695019e057868500c600a4522823306be03140338c6316ae0e0455e92fb01c62664287852b0a3a077462d40678d4e00a406294e312b204e2031c0c500ce2af4062802900c628cc80f866718c2288c22881b30782291462f8c5900e708cc1b987d91102207c3b984bf02824b44af681c5277e163402d80730ba60e9c3b591d080c70314033802900ee315462b80631896187403c8009179d01e65228c5504662aecaca8637179d01de03180c5005228cc52280af00ee36240714077818a019c80f8abc80c703143a386788053018c6308029018a1d1c0318c61018a56d455e8a45188201e4057872d07021b849de4029818a018c63080af00ee56d40148bd480ef018c63080af148a034c03b8a45179a4bec59f40d380c6318405780c500ce029c014ca4500520312031ca45018a018c688935f158a019c1c08063015e291468885d904664acc5ea4063815e1cb45228063277a1f6c43a8c41185a029a031c6a7148a02bc11980c50696018c5a8903700ce4d3c55b8c4725422f2a031c34b148a03149af806300ce2d5a031c34b0686291405780c500c608cc54092bf269e1b142938a9c818b291461a8c5d046a02bc39580a70c6e318c974846913fa2d5c9de88df01c60d0c06980030a1e14641c2820b035a07b201ec00524a9000e91a8843243e212c4278637254651ec3958dbd05da48e44448037018a0c6418d8277000600f40b286ab061e4644920408b911201640458037031d024e81c957b223502464ac8c3c801302440048a33144d00260488343186a05541198527186a136c3538ac5115e307c1818f01273636240048a2318ad024661a863701220364a8792dd0c3a02dc5198b608123283c524822f0c3a231203bcc350e5a01dcada8c3504660364396863701c2024ca87957926324f0c1a18879015a212c0488b610a2e)) (q (ReplayFast.packedGroup 6 0xac4f7800504e25174a4980050ce6372c353965308363d9c128878d1ece11cc0d58b4d02a60ee2015c023000a02ec16986730d4e09c4168802505b20ad4133803504ae3d9c128878b0f8a11cc1874025800a0244a2e802b004a372c91f8298806b02ec00282d3030e19cc16886a704e20b6413382f505e6027410a823f00de26c401a82510f161f141878b6f0b1102ee1688023000a09c4008829904fe1e3c035c2990f2201ac199860f04d24ccc0158090807318dc01c40858dda0c243ea8de30279017e0578a6d05fe3342011c023001100beb3980e280470b4c0e180050d161e343a8808900be17ac011802f01760ad4133808504ae275c00a40bb8092517446583e51a1e3c949a3819b1c6e4292042c1c300be09342f5808903660ad41598267035e095c4eb8085053251948bb90230d161e343f58faf0cda3db47ce898d2c9500be011800500be00bcb748014805f017c0e180890bd602ec339824d0366408c014945d11960f94048802f004a29da05dc2b903460964083820e805f070ca14809104964d1c07b81b5036216447f1402985ea0382011c665017609e405d805f0bd6022408b8023018600bc11d80290572068c45b8f34805308ec3328e6718fa00a2017c05f0176070c0028117004602b412680a70182441c67b402383860224a2e8005204612cc02f824d0d161e2c3e887850e6e096c0d980a7053207d499781e504e604444a9850f18fa3ba49c2822304da13ac27380f300a6008c1e08489005e4ccc189834d02820a7ca3e80d901ba0e94a05889d1de905063d7921f10961f542aa853f1a01045e0e1805f049a17ac04482b504ce072c12b938502b213aa05dc05f0386045c00a8295291202ea08bc1c30ce6017c36086bb049a17ac044800501c251740a0828b0186033c45e815b2cf208ec6d48117057224bc0ec8f34822f19940488e67022e53aa0adc1c30112017c2f586bb0ce60384a2e824d0282030c10f910709c905060e185eb0d7619cc070945d05320794088827f270a1e44931870f2e450386179816d042a030c93940cd8222074c6cd40c1942214fc07a80d90d95017e02f809f85a60022037c66924e5017e0e180050012027c044945d014e017c46583e5015e18dc03780c118fa343c1368f251fb24d1c029819b107103063328a770032008c0128141049d01be0c382251a2201bc2c481b12b5e27f4abd406f9716067202fc08900de017c11e84df18fa433a02fc005002a408c004809f01125174037815f014e017c63e826d00a603049758f25220e343a060c0051c51017e0e196f124ca12cc04480090d4e1aec270867309b2120c06681bd00be074c29b8db30b6205dc0bd406f83860014004809f0112517433280c101c231f413c826d00de004cabd841b28aa0a642b1855d113101be1e0806e805f1a2c7968fdd21d600bc87688391b2635c4426909a81c3070c00286a709b6077c2418e29171203367968fdd21d64c8c864909b169e4362037c0a7005e1cec037818481830014004809f0112517405380c1220e13aa060c1c32de212cc044800900921a9c35d8e29018206f402f85371b664d1c0e7405f8572017c13f91f88183005434587870e723cb47ee90eb21da4c8c2f090c92136056cabd816b0085027e002809f05660a9c1f481871f8211cc01640a38026389446080e0813f070c002808905ea028c93080150f32088c13482b3014e5bc406681af039a39d429e80c103a202b404f81a721a2063a0e8c015053251940ea41cd802a031c7e88298819b070c00280cd1cea14f40e840c1802a07bc30681d48147028c05381c30566001415380c0834f2dcc65f81a7145106f65b98a2906d62dc20c7ce1d1921030606081598782085a060c18f1e5a3f74807802d02d64272051c08904d2028c13f806a8147070c044826903de0bd4360860105e6001414c80a3035e19a40ac823e8147001406680a3018105660ef935d042d030604481bd000a056410b40a383de1b0430686010ce6097405181fb039a03040eace5926d907465b7864c838b0b3c004419d815e2bb40ce8a1a83870b4400441b183363c9479e816f1e0506be17a816c834f036407887250535067617f80a683373f5cac240219c5200820cccdc52c12091a0cbd11b0d5e44820cac3c1083600820c9c4df14ed063e1928185997e28a45b994bf0601052e11e873109be22fc339924d029600f4ac780910b7615220bdc85f171243aa0b3c1f902d9058620d8e9d0025057677494310461056eab982ff0db1016609b8008806f18dc06c972105da36f494b8617006e210c90f8e21054601647c287a300fd0516367925282831cc40c8867303a6081cad94133802e4532085ccc50011041e1358f34820b15640044101800e2c9c9748a8e81cf08dc00440e588e6286a069c61d1a2102a60b98310810f032c0694083a31209c40f880612a4600243998065a9d21a8c043406184e2548c004933b09d2139c030852b2526441ca398e2713064c74a32850c80c30a3413982710142039c259811900c2057c27483c10a76020c07280af00ca0c24792900b0b1a015c8f8939b014d01960af84e7015e558405480a7175e064c03240a99aba2f0c6068a7d028202a2072c0af02020c240728d5e82033c94805858d00ae47c40a0939b181103960af83090202302c5dc81452471) (q (ReplayFast.packedGroup 6 0x4cc4a6a81710c6a036c9a0400d801e012c004800504e2003403485cd252616bc21a80558516014e13680c702cd003600880051aed002e0198053000a007401d8023204601cc12a957b01261e143c68787215e41f47d1912102e64e34357818b0ea21d7439c80810016003402a80570bc2380c0388ebb01da02fc15881210b6621e4abc4053804e014c019801d085609c401183c129e5025683e860b2229014e2598033004e007401d82432046266c12a957b0f0a1e343c390af1d463e8c87f91210e6e1d4439c805b2996014ca774033801e3454019803b000a09c412887850316007401183e712de517499d82d92126583c099407da2ba3d7c89a406f807609443c387390f1a1d443c28737003a431c2ce90c7216e1c1485e40539c6e4cc4a6a940301da03ac39081650c6a029432740338076001413882510f0e1ce412d800f009e00740538d1500660f048ac912f22be1674a7790ef29a9007600e803b0012406c00780230112014c037804b23c601f420d9615000a108c1d694f301de21349d3407d803a014c0518089001e09bc1f4957b01dd014e044800f001201f402591e300a6106c5fe407d804601f400e829900a6106c7ef920a80a702540118027011200741e08052812b55ec00e801280ff034c057407d852201be00e806f002606e40d5406f82c20076007802300de007404a8009026e001413883e7292625bc16c933b004642442a2914a807302f4187401d803a01bc007800504e20e1c07783e70b9a096c01d800920361e1c39c878d0ea2008c0538365292625bc018807d252616bc32486470072106c3d68e6d0ade17d42fb885f03de26541ae81230d5642f2037c00f004601bc00e80952526106c004813707ae0014138825b070e00ec80d87850e6e029c018912d1cda016c2b785f91ed20e9a037c00f023e007400282710076406c12d83870f12219c3c28737001e03bc01883d71e92188c73686490ade17e42fb885f014e0fdcadc86ab266242c200ec0b5001f0074007807f0076008c128878d0ede001403790971c863fca037c01d001e01bc03fc0a9130d01be04b803b04a21e343a8801d001e01bc03f4097801e3fba037c3d522a5003e00e800f00de025a051c0051f81025e0448097007609443c6875100ff01fc3b78bbc812f0f040028023007d010e50d834300120d641a98043044a029c17f8a9716762b9c05b85230e46050a037c0a902d642f201fd4f302e9003e01f802300c61744007829100dd003e00e800f0836124c00e800f012e061c01d8009004609443c6875100c60d0c239808106b2029c02181ab016e0bfc54b400f80763f6404b87210b42008c12887870e721e343ae87510f0a062c031834304863fa42398fd31bae4e343578ebb2c1a0204005800f001a015402b8e0300e218c415886490ade08cc96e8e6d0b4a02fa04bc3d51fd1007604b801d268e0e1c051401d8026025c00e8023004e00ec04482510f1a1d448619159115a021489740979fde007600e8097085a008c13d8062812f00741c3803b04a21e343f593d5012e028e1e080270112561c0b580a2812f0e1c13a401d803a004a029d4f31c51007600e85a1004e014c35386bb019a025c0cf96d501ba0f5c06840dd80461a9c01d800900c605ac03883590201034601d80e92181025e3538d11015e1c7c01d800900460224128878d0ea2096c031834306b20d4c05380390f5e1ea490f876710da1f54068816b012e36c2068c0af255629745bb8ca302f2036407881c10289033601186a7004e022401d8fed29aa3f9c042c3d729e5014e00e80c107ae03340608023002216bc2d0803b00120224128878b0f8a1e140c5825b00c60d0c1ac828906a6029c08e91c90cea31f477483930caa197c029816b1b2604e46d882d902da098c4ca94ff044e35d4187830b08060212029c655007609443c2818b0046014c16c8d7520ed014e00882510f0a008c1368053025642c4a37882d20bd033600e80110b42009c259803b011209443c387390f0a1cdc12d82431fb204ac7f68fe707724cc46eb872100b6532ca7785b7280205c40b280db092e1ebc71080a681834c3c00c85af001219d477485431d8502460488d0e81370dac140401d80460f042d0802701120074a7989bb02d205ac011802701120f04b2994f313760024287930f003212cc01d82510f161f14031834301361a9c0688071061e286c93482d906a609b40538fa505fe2cca04dd30f003216bc63e8ee90a8609b200ec0110782594c225930f003a168401380890012030406686c10d7618340f785c70b9a127404d89ba819b008c1e080c10b420224a7980271376472404dc09b2b35030601183c1004e0224a79816881233ba42a1406fa6ee03f201fc0051fd900ae78b81ab1e0a00fc7aa402380460022012cbbd00fd008e011802502aa0172012c2d305a201bc01182d10b5e00ac7928091217a02a40c3800504e2096c060945d004a372c15c825905320334139826b032229dc38d814d01750306011800501224954ac782d10b5e00ac79290bd0152061c138825b05e602742e58215029a1c6c05d82730532458c90d40bb814e286c06c829f243e1f541b98af281230b4c16880230022001413885af121601ae14c827f00d501be0e38022806b16bcb6d402b80461e3c1688023038e008c16880bb05a6) (ReplayFast.packedGroup 6 0xc48f180a122fa06b41eb803504ce07cc11d8000806b002c47b80fa806309c403180310022032406181af220d00c600587e7038e419c88389ef28ca11240714023801600c401a828b00a6419c88380232a46020c030855b00c9014e0058035051600c4833910713de519422481bf001900d63f380ad00620894053910702ae002c0d39014806300443f385af006a013c0988c7d00a5009e0078013004e019c1f48273014e0e1c0e383e729260e7c034800b205e00c45d480ab1a7901a6ae0929280cf009c00983e9051609c41f394930b9a071c005804f202a2dbc14195530b5e0b040a340539dd204fa013c02707d101060058f2d02e6405a013c00b00261f9c02a827104b6029c007804d004e033c8f180c310ca018c50d8b0d035e03d416580fa804f004c3f3804d04e225441f380b90b9a124c2d78052801f00240138271002601040be817f025a049400780690cd2019a034c125025a05fc0be82710fce229c033d1a507c5003e12684dd001616bc80a80a7096619d40de93590a6e003a020c0a7004e004c12684dd096600340e3910713de06f2013c3e90012061c13882d30b5e4a4c1f39493008204d2009c3430026009c25984db014e016e003809b015d014602a804380163c3c8198fcf204e023ca0c4027802600244f9804305220d6416882d5004e09c2021c0772925004e005804300120b4416a827107820d64148828900b6408c028906707c6015409a80e30892042407b800b1e1e3f3c009816b24dd016e05382d105aa09c412d811d0b5e0e4c774867500aa016c09c826303120b041f5840300163c3c7e788eb1ed205ac546405b9dd216bc0fb813880870fa4148800906b20b54168827100b6009e1f38043004d016e8e4829100120d64168827100aa04e416c83e70166010c29d84ed001640b440c900080af002c79290091b4a401a013c53d004d0156005900a808b002c09c900a8077002c8174039801623da015c00b20cd009e005903103563f3c089882a8047113c0f58b968043002c819401d801630ea00dcb8b27ca1764986401794362cec9cd8afc801f36cc818400da02a002e00582950019002e007801b0016022401083ac8017022401194f3001e022400680090046005c031804b0016478cb0a400b801e002c002801b0042484400e4021801e0224004800d0046005c01c80628037124c006400f801e0654007841b0046006c002827129e600760058f252046232c129957b0f0e3d0479e8f390e72079a00dc023011253cc007802708360082007c00d0012008c002804d086a09c400780690b9a53cc1c88054802f0a44006400f800a0034008800900460f9c1488136801b001400b800d0782006c0b1878d0fd6002c90393d500250036138800f0019006e00e9293003a013c006803b04e217340348009004609b4a79896f026a0e44015844b267606a4020801b008a570433a95230581011657a80448037563c00d8ffe808b002c7b08ef90c8a3d3a020cf4b29ee0922015c20308060b0200ec04504e23d9c12887850316008c2d7800d00761734034800b04da25bc16c84fb005629dc33a8655003a3c6a015c00d0046018c144800906b201147b382510f1a1d7401d853d001601e4020802a808b008c006803b00c609c400480438b5e1734034828904da53cc09a839304c610c410185c5016601b201dc27100460212006c00b001a00ec6d3816311961e343f58043240e4f52021c8cb00163c9479e8f3911c63d0201dc03b001a0e1c1f380ee8083008c0c3806300163c9402189c7085e3c240b78f5c8077008c03180a700120d640068187044a09c412d800b01ca02bc06c8e212e2e1eba006c00d0016481c010400d823a003468a83c100120b5420d83870fce029c139827104b6002c79280791eae04ac0188f272586192402085f70e420fda019c5af09d647242718ee902a208c2006cf6704a21e1c39c878d0eba1e148d8802300c6106c1c3800b1e4a0a24053800d078201e47828f57005604ac7a28f170b421c842878e61008a5034a0886370e3e10ea00ed60f1aea3c1a006c02300c60a247b382510f1a1d743c2800b01820034268814f00f23d5c78d8f451e2e3d441bc85b71be5003620d8387001600ac09584311e9a191403c400b802e00cc044800b001a0eb4007c02329e50036002801d001600cc01d902300de09543c6875100fa454c9f3912e80170014006800f0016106c004827100d2015c025818d0331015e01d80090066408c006800f0016106c00e802305aa09149058fdf01bd0036002800f0016106c0048271001a00e6025818d23c63712006c03300165a74005800f003a00cc01d902304aa1e1402b805b001a00e439b80af225e0cbc6bd90892661016e007801d001600cc01d902304aa1e1402b800d00721e1c39c878d0ea21cdc7e48fa900ce0cbc7538e3726621ab49a240578e6e00ec01191211f4643fc02d94cb280602c4244933b012900e60199023003a003c08c818320fe42da006c033003a00141e0802304e253cc4cd400b800a002c006801d001e00ec138902304aa1e2c3e2805700e201ccabd8093215e065c0b9803880e309c4811802305223aa4122828b29e60f04abd810d20fa0c5411540578076002c006902304aa1e1c39c878d0ea21e1439b80ad003a266cabd90af224243fca6594ef1c6e)))) (q (q (ReplayFast.packedGroup 6 0x1f4009834b036e29741108c7080272ddc9948b64801f002c000800d000a09c403182a7000e000c0048d0f00fa003c11d80ad015202f2007c325023600b2006c00700020d0c01980a68017001400780030016003411d80a1126100360058009001e027c00380012312004c145804b0b2e0c9400640138016002400180a7001e09c412d80ff0d4e001c05780b30fe2000401580ef00422574011400f804e002e00181df0d4e00040028089258e002c01a806900ce01b42cd888f26c648c2005c00b052a000c0ef800101124b1c00280490d4e010a005c00b0112096c0318007015e029c00480b300d5002e02486a700020a4c0028089038653cc0284007800e001400180010016003c0ba827123924cf2007c005013a00da005c007000600240008011001e002c02c81c72b7a013cb1f9575178215f4298801280170014005800504e200040e194f2801f001413880030002077c00740139d0a01d2003c0a3000e0024000807704de13a4a648044800f000c00081df000a306a001c0010012001c00193ad0075001e004801d0007000400480a7000e004c01780291a2200540028097009e013423980031715005600280010012029c0038013005e00a4138803928ba00545c480ad0186097c7234015807209c412d8007000200bc0578013014e18dc01e8009002a0a64015827305421ebc425803f0006027ca93946501c6005422440038366004c00a829904e609c412d800700020024053802f005202bc19884730216285458380170a1e000a01fc0af1a221c7c198803f021e155a01cc00704e2000400480a7002600bc01480150d32398c0528269064a02040558075012a0a14047402980a60104014402f8026001c0028009000209c40ba800d005e3f0401b933d00e6027cb2980a52dc611cc06a830080270d0c0038009014e00040098029004e11ca009c013000e001401bc27128ba05d2014c0af003f285417f8aec8027000400480070026022c04181b5003d004e00281c3005d001e0028001014e12cc00a8029006e001c6888013014200e201fcc892b5e014a009c01304e251740008009005200dc99a84e5002a018c035828b117a003413e8b888027002400084e523b6027c0048001005200dc27291db266a398ca6480a5002a12cc03580ab064a004a014c005005100de05384b30116001a014c271006e00a40068271002a12cc00480a70002029413381bd0156139414c91db28ca01ac03b95bd009e0284aeb402984e200a401bd45d001500a600480010109007600084ea801f4b1c0054009801e0024094801d0052029c02d80cb014500a6ada800e803b003c0048129014e56d402d801c803f029c0008343018a00a200ec009001e0074ada80010252043c06b85ed0bce029c2e89243016a0c940578637256651ec666401d8002003c68880af001204a40af80a704e200740878027001a0c94ad78313006e4f14516401d847a137c1088192801f001401f800900c200041388057001e05fc00e801509c6007c8ed813b011a0a6200ec009007e015c007817d02fe09c4000807b003a01e413380990dae039a02bc08700ed003e01f80a70012000400782710252000400f832504ce02c2007d0eb00a6003c357805e807f009c0044033829202ba017c03f04e100260198005001202dc0c384b3014e0414003401d8002007a004c01d0066018c332818704f212cc0828065000a029c0af8001005e01f4004402fa04609c4a2e8e291a1e015c03f802e80cb071c019c0a70116019401940139a2242e4009888b199901960c384b309be001a02dc4b3000d00ce0c384b3003a03140458343014e000400281c3011253cc0198e290051015e6878056805302bc0098ccd06d6297200fcd0f00a9007611e86a124c231f4143401381ae02bc688810f256e49a43eb8caf10da0512000c005000100260de800c800300740aa82710026000400480290126028414c80b9034202848b883d708ce027c00f8fd5089500a6000805b001300740aa827100260004004807100ca024c14c802907ca17348d28285010100a60328071013e563c1389293043a04d41f34009803a000400483e92a46013c04d9492803b0554009806304e20004037801d00d6004405d80c90052441a05dc01d0002016e26d84b3014e001e02d80af000e0dac517401d80020554009806f00c609c405f801d07ca17ac014945c803b02fc0aa8001002601bc0318271299e0a64a49807d005251941c9801d0659005e198802f002e1ba405d40bf82aa000400984730012003418080a529250026120800182aa0004004409181220022035c06b001100a60148008817b06bc00440b984fe002205bc14b001102d60e980088167076c004407580ea0022058c181001102b60e48008811b023400440ab8e220022054c1bb0011029631e80088137249c0044097a34e002204ad4c70011002e00582c88127478c004408f9ffe0022042cdb70011020eb388008810307bc004407d93de002203cd4f7001101de00594d680e70ad40044071824e0022037c673001101b6005900880d3002c803406780164042032c12f00110186096800880a7002c802403580163c2a018c00b201900be0059012804f0b5400440238016409a007c00b202d0006007801304e201540138023006202848f18001113200ba000c02304e2) (ReplayFast.packedGroup 3 0x29da00ac00b000e00140098069217a3f64033804718061fb43b8875308e6009401a40138016001c00180090002005c04e80f8801f009c1a1800b0002001c05780a7001211cc00f400b8002001c68880090016003c009801b00a60074274800501120054050809328ba23ec8be85ab02b9007608c84b3015e344438f82250daa2e2c00a86391cbd006e00580070012005e000920e802b027cb524013800e0a44149802b2402002400781c50016000400396a51a1d003e00584b3000e000c0068063000a0a9c007806900ce014c7ec859b002606ccb3c8115247a00c2009cfd90002001c68880a70012089419286d50036)) (q (ReplayFast.packedGroup 2 0x240038001001616bc048400b8526002400081c3011253cc0088f670d4e001402140098002001c00180090016003c00a8017002642f400d823b193a027c63e91db0112178c08181a527d9006e02980011711005e00a800b00061cc404e8191002e4f4411d81d70bc6022200bc0150016000c002808903c6) (q (ReplayFast.packedGroup 1 0x240038005001a34540e34005800a1cc404e803d012e006439f40078012000468a8009000e000402c8011038e022402e806a800f00240008d1500aa) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33612 : (runProg 6 (evenMask 217) (s33612,get4 s33612 0) p33612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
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
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h40 h42 h68 h82 h84 h86 h88 h92 h104 h106 h122 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z735 15),(R Z4718 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1900,(R (R (R Z5490 u42 42) u87 87) u106 106),Z1900,Z1900⟩,⟨(R u113 Z2727 113),(R Z6200 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3860,(R (R Z7598 u40 40) u104 104),(R Z166 u20 20)⟩,⟨(R u86 Z1057 86),(R Z4907 u26 26),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2131 u106 106),(R (R Z5607 u96 96) u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,Z6522,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z424 1),Z4138,(R (R Z7741 u40 40) u104 104),(R u1 Z424 1)⟩,⟨Z1393,(R (R Z5014 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2330,Z5757,Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R Z6737 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4486 u42 42) u106 106),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5146 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),(R Z5991 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,(R Z6972 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3721,(R Z7253 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R (R Z4748 u72 72) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1931,(R (R Z5521 u26 26) u96 96),Z1931,Z1931⟩,⟨(R Z2776 u22 22),Z6256,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R Z7638 u92 92),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),(R (R Z4955 u87 87) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2223,(R Z5652 u126 126),Z2223,Z2223⟩,⟨(R u127 Z3062 127),Z6558,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4320 u87 87),Z7766,(R (R Z484 u26 26) u42 42)⟩,⟨Z1466,(R (R Z5038 u42 42) u106 106),Z1466,Z1466⟩,⟨Z2364,(R (R Z5797 u42 42) u106 106),Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4542 u96 96) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1770,Z5166,Z1770,Z1770⟩,⟨(R u49 Z2548 49),Z6042,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3522,Z6998,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z7333 u92 92),(R u1 Z41 1)⟩,⟨Z811,(R (R (R Z4815 u26 26) u72 72) u96 96),Z811,Z811⟩,⟨Z1969,(R (R (R Z5544 u26 26) u42 42) u106 106),Z1969,Z1969⟩,⟨(R u127 Z2846 127),(R (R Z6324 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4004 u72 72),(R (R (R Z7670 u40 40) u92 92) u104 104),(R Z273 u22 22)⟩,⟨Z1277,(R (R Z4976 u26 26) u120 120),Z1277,Z1277⟩,⟨Z2259,(R (R (R Z5692 u42 42) u106 106) u126 126),Z2259,Z2259⟩,⟨(R u122 Z3109 122),(R (R Z6603 u40 40) u104 104),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4384 u26 26),Z7806,(R u15 Z519 15)⟩,⟨Z1499,(R Z5090 u87 87),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5839 u42 42) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,(R Z6845 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z689,(R (R Z4624 u42 42) u106 106),Z689,Z689⟩,⟨Z1818,(R (R Z5191 u120 120) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2622 113),Z6092,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3581,Z7028,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3809,(R (R Z7437 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R Z938 u20 20),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2024 u104 104),(R (R (R Z5570 u26 26) u42 42) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6458 u92 92),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u15 Z317 15),Z4070,Z7708,(R u15 Z317 15)⟩,⟨Z1349,Z4993,Z1349,Z1349⟩,⟨Z2288,(R Z5730 u96 96),Z2288,Z2288⟩,⟨(R Z3175 u126 126),(R (R Z6644 u40 40) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z567,Z4422,Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5114 u26 26) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2502 u104 104),(R Z5869 u120 120),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3392,(R Z6876 u68 68),Z3392,Z3392⟩⟩,⟨⟨Z710,(R (R (R Z4662 u42 42) u106 106) u120 120),Z710,Z710⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R (R Z5447 u42 42) u87 87) u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2672 u20 20),Z6154,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3620,(R (R Z7130 u40 40) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3682,(R (R Z7229 u82 82) u92 92),(R u1 Z7 1)⟩,⟨(R u79 Z743 79),(R Z4732 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,(R Z5494 u87 87),Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3866,Z7609,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4911,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2189,Z5613,Z2189,Z2189⟩,⟨(R u63 Z3030 63),Z6539,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4152,Z7746,(R u65 Z440 65)⟩,⟨Z1413,(R Z5020 u126 126),Z1413,Z1413⟩,⟨Z2344,(R (R Z5769 u42 42) u106 106),Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R Z6744 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R Z4502 u120 120),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R Z1733 u42 42),(R (R Z5150 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2532 113),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,Z6982,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z761 15),(R Z4756 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1941,(R Z5528 u26 26),Z1941,Z1941⟩,⟨(R u86 Z2789 86),Z6272,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3939,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u65 Z239 65)⟩,⟨Z1247,(R Z4962 u87 87),Z1247,Z1247⟩,⟨Z2236,(R Z5659 u96 96),Z2236,Z2236⟩,⟨Z3079,Z6570,Z3079,Z3079⟩⟩,⟨⟨Z496,(R (R (R Z4342 u42 42) u87 87) u106 106),(R (R Z7777 u40 40) u104 104),Z496⟩,⟨Z1473,(R Z5044 u120 120),Z1473,Z1473⟩,⟨(R Z2373 u42 42),(R (R (R Z5801 u42 42) u106 106) u126 126),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3271 63),(R Z6829 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4564 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1789,(R (R Z5173 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2570 113),Z6064,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3538,Z7007,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,Z7348,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4825 u26 26) u72 72) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1973 u104 104),(R (R Z5550 u26 26) u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2870,Z6410,Z2870,Z2870⟩⟩,⟨⟨(R u86 Z290 86),(R Z4018 u72 72),Z7688,(R u86 Z290 86)⟩,⟨Z1285,Z4981,Z1285,Z1285⟩,⟨(R Z2264 u42 42),(R Z5708 u96 96),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3124,Z6618,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4393 u26 26) u42 42) u106 106),(R (R Z7819 u40 40) u104 104),(R u15 Z531 15)⟩,⟨Z1510,(R Z5100 u87 87),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5843 u42 42) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3351,(R Z6852 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z693,Z4636,Z693,Z693⟩,⟨Z1826,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1826,Z1826⟩,⟨(R u113 Z2634 113),Z6108,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,Z7034,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,Z7451,(R u65 Z130 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4858 u72 72) u96 96) u126 126),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2029,(R (R Z5581 u26 26) u120 120),Z2029,Z2029⟩,⟨(R u113 Z2953 113),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4092,(R (R Z7714 u40 40) u104 104),(R (R Z349 u72 72) u87 87)⟩,⟨Z1356,Z5000,Z1356,Z1356⟩,⟨(R Z2292 u106 106),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3192,Z6690,Z3192,Z3192⟩⟩,⟨⟨Z577,Z4434,Z577,Z577⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5125,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),Z5915,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3399,(R Z6889 u92 92),Z3399,Z3399⟩⟩,⟨⟨Z715,(R (R (R Z4670 u42 42) u106 106) u126 126),Z715,Z715⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u84 Z2683 84),Z6164,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3637,(R (R Z7153 u40 40) u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3697,(R (R Z7235 u82 82) u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R Z4738 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1918,(R (R Z5510 u26 26) u96 96),Z1918,Z1918⟩,⟨(R u113 Z2745 113),(R Z6210 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3875,(R (R Z7615 u40 40) u104 104),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4915,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2203,Z5630,Z2203,Z2203⟩,⟨(R u63 Z3037 63),(R (R Z6543 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4162 u42 42) u106 106),(R (R Z7751 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5026 u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2350,(R (R (R Z5773 u42 42) u106 106) u126 126),Z2350,Z2350⟩,⟨(R u127 Z3258 127),(R (R Z6759 u68 68) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4522 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1750,(R Z5154 u120 120),Z1750,Z1750⟩,⟨(R u113 Z2537 113),(R Z6014 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,Z6989,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z765 15),(R Z4764 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1955,(R (R Z5533 u26 26) u96 96),Z1955,Z1955⟩,⟨(R u63 Z2808 63),Z6307,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z251,(R Z3976 u72 72),(R (R (R Z7653 u40 40) u92 92) u104 104),Z251⟩,⟨(R Z1260 u26 26),(R Z4966 u26 26),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2241,(R Z5671 u126 126),Z2241,Z2241⟩,⟨(R Z3092 u58 58),(R (R Z6575 u40 40) u104 104),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4360 u87 87) u120 120),Z7788,(R Z507 u106 106)⟩,⟨Z1490,(R Z5050 u126 126),Z1490,Z1490⟩,⟨Z2389,(R Z5814 u120 120),Z2389,Z2389⟩,⟨(R u127 Z3296 127),(R Z6834 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z669,(R Z4580 u120 120),Z669,Z669⟩,⟨Z1799,(R (R (R Z5177 u42 42) u106 106) u126 126),Z1799,Z1799⟩,⟨Z2594,Z6072,Z2594,Z2594⟩,⟨Z3543,Z7012,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3765,Z7365,(R (R Z87 u68 68) u82 82)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4834 u72 72),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1977,(R Z5555 u26 26),Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),Z6418,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4030 u72 72),Z7693,(R Z295 u72 72)⟩,⟨(R u122 Z1321 122),Z4985,(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨Z2274,(R Z5715 u96 96),Z2274,Z2274⟩,⟨(R u63 Z3136 63),(R (R Z6634 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4398 u26 26),(R (R Z7824 u40 40) u104 104),(R u79 Z545 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5105 u26 26),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2454,(R (R Z5848 u42 42) u106 106),Z2454,Z2454⟩,⟨Z3357,(R (R (R Z6863 u40 40) u68 68) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z697,(R Z4648 u126 126),Z697,Z697⟩,⟨Z1833,(R (R (R (R Z5424 u26 26) u42 42) u87 87) u106 106),Z1833,Z1833⟩,⟨Z2647,Z6136,Z2647,Z2647⟩,⟨Z3602,(R Z7048 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z150,Z3827,(R (R Z7470 u40 40) u104 104),Z150⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R (R Z4869 u42 42) u72 72) u106 106),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨(R Z2105 u42 42),(R Z5598 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u122 Z2995 122),Z6494,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4114,Z7728,(R (R Z377 u24 24) u40 40)⟩,⟨Z1366,(R Z5004 u96 96),Z1366,Z1366⟩,⟨Z2303,(R Z5745 u96 96),Z2303,Z2303⟩,⟨(R Z3200 u58 58),(R (R Z6719 u68 68) u92 92),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z582,Z4452,Z582,Z582⟩,⟨(R Z1630 u24 24),Z5134,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2515 49),(R Z5956 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,(R Z6907 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z720,(R Z4690 u126 126),Z720,Z720⟩,⟨Z1886,(R Z5465 u87 87),Z1886,Z1886⟩,⟨(R u84 Z2693 84),(R Z6183 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3644,Z7165,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R Z7244 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R Z4743 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R Z5517 u26 26),Z1923,Z1923⟩,⟨Z2764,(R Z6222 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R Z7633 u92 92),(R u65 Z221 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4919,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2214,(R (R (R Z5637 u42 42) u106 106) u126 126),Z2214,Z2214⟩,⟨(R u127 Z3051 127),Z6548,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,Z4174,Z7760,Z459⟩,⟨Z1455,Z5032,Z1455,Z1455⟩,⟨Z2357,(R Z5785 u126 126),Z2357,Z2357⟩,⟨(R u127 Z3263 127),(R Z6807 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1761,Z5159,Z1761,Z1761⟩,⟨(R u49 Z2542 49),Z6030,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3506,(R (R Z6994 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3743,(R Z7285 u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1959,(R (R (R Z5539 u26 26) u96 96) u120 120),Z1959,Z1959⟩,⟨(R u63 Z2820 63),Z6315,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z3996 u26 26) u72 72),(R (R (R Z7660 u40 40) u92 92) u104 104),(R Z268 u22 22)⟩,⟨Z1267,(R Z4970 u26 26),Z1267,Z1267⟩,⟨Z2249,(R Z5679 u126 126),Z2249,Z2249⟩,⟨(R u122 Z3099 122),Z6587,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4375 u26 26),(R (R Z7798 u40 40) u104 104),(R Z511 u106 106)⟩,⟨Z1494,(R Z5054 u120 120),Z1494,Z1494⟩,⟨(R Z2398 u126 126),(R (R Z5819 u42 42) u106 106),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3320,(R Z6839 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z679,(R (R Z4596 u42 42) u106 106),Z679,Z679⟩,⟨Z1813,Z5185,Z1813,Z1813⟩,⟨(R u49 Z2598 49),Z6078,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3559,(R (R Z7018 u40 40) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R (R Z7379 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4846 u72 72) u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2002 u40 40),(R (R (R Z5566 u26 26) u42 42) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2930 49),Z6438,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4046 u72 72) u126 126),Z7699,(R u15 Z308 15)⟩,⟨Z1341,Z4989,Z1341,Z1341⟩,⟨Z2278,(R Z5721 u96 96),Z2278,Z2278⟩,⟨(R u127 Z3163 127),(R (R Z6639 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4408 u26 26),(R (R Z7830 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R u86 Z1543 86),(R Z5109 u26 26),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R Z2479 u40 40),(R (R (R Z5852 u42 42) u106 106) u126 126),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3373,(R (R (R Z6867 u40 40) u68 68) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z706,(R (R Z4657 u42 42) u106 106),Z706,Z706⟩,⟨Z1847,(R (R (R Z5436 u42 42) u87 87) u106 106),Z1847,Z1847⟩,⟨Z2664,(R (R Z6142 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3616,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3831,(R (R Z7581 u40 40) u104 104),Z159⟩,⟨Z1043,(R (R (R (R Z4888 u42 42) u72 72) u106 106) u126 126),Z1043,Z1043⟩,⟨Z2122,(R Z5603 u96 96),Z2122,Z2122⟩,⟨(R (R u122 (R Z3014 u106 106) 122) u126 126),Z6503,(R (R u122 (R Z3014 u106 106) 122) u126 126),(R (R u122 (R Z3014 u106 106) 122) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4133 u26 26),Z7735,(R u1 Z408 1)⟩,⟨(R Z1388 u92 92),(R (R Z5009 u96 96) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2319,(R (R Z5750 u96 96) u120 120),Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R Z6726 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z588,(R Z4470 u96 96),Z588,Z588⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5139 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5970 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R (R Z6925 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z726 15),Z4704,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1894,(R Z5479 u87 87),Z1894,Z1894⟩,⟨(R u49 Z2706 49),(R Z6191 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3651,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R Z7223 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z737 15),(R Z4720 u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1901,(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),Z1901,Z1901⟩,⟨(R u113 Z2731 113),(R Z6202 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3861,Z7601,(R Z167 u20 20)⟩,⟨(R u86 Z1058 86),Z4908,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2133 u106 106),Z5608,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3019 63),Z6534,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4140,Z7742,(R u1 Z426 1)⟩,⟨Z1400,Z5015,Z1400,Z1400⟩,⟨Z2338,(R Z5758 u120 120),Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R Z6738 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z613 u68 68),(R (R Z4488 u42 42) u106 106),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5147 u96 96) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),(R Z5994 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3722,(R Z7254 u82 82),(R u65 Z24 65)⟩,⟨Z758,(R Z4749 u72 72),Z758,Z758⟩,⟨Z1932,(R Z5522 u26 26),Z1932,Z1932⟩,⟨(R Z2777 u22 22),Z6264,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R Z7640 u92 92),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R Z4956 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2224,(R Z5653 u96 96),Z2224,Z2224⟩,⟨(R u127 Z3063 127),Z6561,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z486,(R Z4324 u87 87),(R (R Z7769 u40 40) u104 104),Z486⟩,⟨Z1468,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1468,Z1468⟩,⟨Z2368,(R (R Z5798 u42 42) u106 106),Z2368,Z2368⟩,⟨(R u63 Z3268 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4546 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1786,Z5167,Z1786,Z1786⟩,⟨(R u49 Z2551 49),Z6050,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,Z6999,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R (R (R Z7336 u40 40) u92 92) u104 104),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4816 u26 26) u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1970,(R Z5545 u26 26),Z1970,Z1970⟩,⟨(R u127 Z2849 127),Z6338,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4006 u72 72) u96 96),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u86 Z281 86)⟩,⟨Z1280,(R Z4977 u26 26),Z1280,Z1280⟩,⟨Z2260,(R Z5704 u126 126),Z2260,Z2260⟩,⟨(R u122 Z3111 122),(R (R Z6604 u40 40) u104 104),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4386 u26 26),Z7810,(R u15 Z524 15)⟩,⟨Z1500,(R (R Z5091 u87 87) u96 96),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,(R Z6846 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z690,Z4628,Z690,Z690⟩,⟨Z1820,(R Z5192 u126 126),Z1820,Z1820⟩,⟨(R u113 Z2623 113),Z6096,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3582,Z7029,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,Z7444,(R u65 Z127 65)⟩,⟨(R Z940 u20 20),(R (R Z4854 u72 72) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2025 u104 104),(R (R (R (R Z5571 u26 26) u42 42) u106 106) u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6460 u92 92),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z320 15),Z4074,Z7710,(R u15 Z320 15)⟩,⟨Z1350,Z4994,Z1350,Z1350⟩,⟨(R Z2289 u106 106),(R (R (R Z5732 u42 42) u96 96) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3185,(R (R Z6646 u40 40) u104 104),Z3185,Z3185⟩⟩,⟨⟨Z568,Z4424,Z568,Z568⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5116 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2503,(R (R Z5872 u120 120) u126 126),Z2503,Z2503⟩,⟨Z3394,(R Z6878 u68 68),Z3394,Z3394⟩⟩,⟨⟨Z712,(R (R (R Z4663 u42 42) u106 106) u120 120),Z712,Z712⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5452 u87 87),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2673 u20 20),Z6156,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3632,Z7132,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z744 79),(R Z4733 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,(R Z5501 u87 87),Z1912,Z1912⟩,⟨(R u113 Z2739 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R (R Z7612 u40 40) u104 104),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4912,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2191,(R (R Z5618 u42 42) u106 106),Z2191,Z2191⟩,⟨(R u63 Z3031 63),Z6540,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4154,(R (R Z7748 u40 40) u104 104),(R u65 Z441 65)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5021,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2345,(R (R Z5770 u42 42) u106 106),Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R Z4510 u126 126),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z1735,Z5151,Z1735,Z1735⟩,⟨(R u113 Z2534 113),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,Z6984,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3730,(R Z7267 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R (R Z4757 u72 72) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1942,(R (R Z5529 u26 26) u120 120),Z1942,Z1942⟩,⟨(R u86 Z2798 86),Z6276,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z244,Z3959,(R Z7647 u92 92),Z244⟩,⟨(R Z1256 u26 26),(R (R Z4963 u87 87) u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2237,(R (R Z5660 u96 96) u120 120),Z2237,Z2237⟩,⟨Z3080,Z6571,Z3080,Z3080⟩⟩,⟨⟨Z497,(R (R (R Z4344 u42 42) u87 87) u106 106),(R (R Z7778 u40 40) u104 104),Z497⟩,⟨Z1478,Z5045,Z1478,Z1478⟩,⟨Z2376,Z5803,Z2376,Z2376⟩,⟨(R u63 Z3272 63),(R Z6830 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4568,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1796,(R (R Z5174 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6066,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3539,(R (R Z7009 u40 40) u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z7349,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4827 u72 72) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1974 u104 104),(R Z5551 u26 26),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2880 u40 40),Z6411,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z291,(R (R (R Z4022 u42 42) u72 72) u106 106),Z7689,Z291⟩,⟨Z1286,Z4982,Z1286,Z1286⟩,⟨(R Z2265 u42 42),(R (R (R Z5710 u42 42) u96 96) u106 106),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u63 Z3126 63),(R (R Z6630 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4394 u26 26) u42 42) u106 106),(R (R Z7820 u40 40) u104 104),(R u79 Z539 79)⟩,⟨Z1516,(R Z5102 u26 26),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,(R Z6854 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z694,(R Z4638 u120 120),Z694,Z694⟩,⟨Z1827,(R (R Z5421 u26 26) u87 87),Z1827,Z1827⟩,⟨(R u113 Z2635 113),Z6128,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R (R Z7041 u82 82) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3817,Z7458,(R Z139 u68 68)⟩,⟨(R u84 Z953 84),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2083,(R (R Z5583 u26 26) u126 126),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z354,(R (R Z4096 u42 42) u106 106),(R (R Z7715 u40 40) u104 104),Z354⟩,⟨Z1357,(R Z5001 u126 126),Z1357,Z1357⟩,⟨(R Z2294 u106 106),(R (R (R Z5736 u42 42) u96 96) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3197,Z6702,Z3197,Z3197⟩⟩,⟨⟨Z579,(R (R Z4444 u42 42) u106 106),Z579,Z579⟩,⟨(R Z1627 u24 24),Z5128,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2510 49),(R (R Z5926 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3413,(R (R Z6894 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z716,(R (R (R Z4672 u42 42) u106 106) u126 126),Z716,Z716⟩,⟨Z1871,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1871,Z1871⟩,⟨Z2687,(R Z6172 u82 82),Z2687,Z2687⟩,⟨Z3639,(R (R Z7154 u40 40) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3699,(R (R Z7236 u82 82) u92 92),(R u1 Z14 1)⟩,⟨(R u79 Z748 79),(R (R Z4740 u72 72) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1919,(R Z5511 u26 26),Z1919,Z1919⟩,⟨Z2750,(R Z6212 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z212 1),Z3876,(R (R Z7616 u40 40) u104 104),(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4916,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2204,(R (R Z5634 u42 42) u106 106),Z2204,Z2204⟩,⟨(R u127 Z3045 127),(R (R Z6544 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4164 u42 42) u106 106),(R (R Z7752 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1447,Z5027,Z1447,Z1447⟩,⟨Z2351,Z5779,Z2351,Z2351⟩,⟨(R u127 Z3259 127),(R (R (R Z6772 u40 40) u68 68) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4525 u42 42) u96 96) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1751,Z5155,Z1751,Z1751⟩,⟨(R u113 Z2538 113),(R Z6018 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,Z6990,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),(R (R Z4767 u72 72) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1956,(R (R Z5534 u26 26) u96 96),Z1956,Z1956⟩,⟨(R u63 Z2811 63),Z6310,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z258,(R Z3978 u72 72),(R Z7655 u92 92),Z258⟩,⟨Z1262,(R Z4967 u26 26),Z1262,Z1262⟩,⟨Z2242,(R (R Z5673 u42 42) u106 106),Z2242,Z2242⟩,⟨(R Z3093 u58 58),(R (R Z6576 u40 40) u104 104),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4364 u87 87),Z7791,(R Z508 u106 106)⟩,⟨Z1491,(R Z5051 u120 120),Z1491,Z1491⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z5815 u120 120) u126 126),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(R Z6835 u68 68),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z671,Z4584,Z671,Z671⟩,⟨Z1800,Z5179,Z1800,Z1800⟩,⟨(R u49 Z2595 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3553,Z7014,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3769,(R (R Z7370 u40 40) u104 104),Z88⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4836 u72 72),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1989,(R (R Z5558 u26 26) u126 126),Z1989,Z1989⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6422 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z300,(R Z4034 u72 72),Z7694,Z300⟩,⟨(R u122 Z1324 122),Z4986,(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2275,(R (R Z5716 u96 96) u126 126),Z2275,Z2275⟩,⟨(R u63 Z3139 63),(R (R Z6635 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4400 u26 26),(R (R Z7825 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R u86 Z1531 86),(R Z5106 u26 26),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2475 u40 40),(R (R (R Z5849 u42 42) u106 106) u126 126),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3359,(R (R (R Z6864 u40 40) u68 68) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z702,(R (R Z4652 u42 42) u106 106),Z702,Z702⟩,⟨Z1834,(R (R Z5427 u26 26) u87 87),Z1834,Z1834⟩,⟨Z2652,Z6138,Z2652,Z2652⟩,⟨Z3613,(R (R Z7100 u40 40) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z152,Z3828,(R (R Z7472 u40 40) u104 104),Z152⟩,⟨Z1023,(R (R (R Z4885 u42 42) u72 72) u106 106),Z1023,Z1023⟩,⟨(R Z2107 u42 42),(R Z5599 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u122 Z3006 122),Z6496,(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4116,Z7730,(R (R Z378 u24 24) u40 40)⟩,⟨Z1381,(R (R (R Z5005 u42 42) u96 96) u106 106),Z1381,Z1381⟩,⟨Z2304,(R (R Z5747 u96 96) u120 120),Z2304,Z2304⟩,⟨Z3201,(R Z6721 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z585,Z4456,Z585,Z585⟩,⟨(R Z1631 u24 24),(R Z5135 u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2519 49),(R Z5959 u68 68),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3434,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z721,Z4694,Z721,Z721⟩,⟨Z1887,(R (R (R Z5466 u42 42) u87 87) u106 106),Z1887,Z1887⟩,⟨(R Z2694 u120 120),(R Z6184 u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3645,Z7170,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R Z7246 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),(R (R (R Z4744 u42 42) u72 72) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1924,(R (R Z5518 u26 26) u120 120),Z1924,Z1924⟩,⟨Z2765,Z6244,Z2765,Z2765⟩⟩,⟨⟨(R u65 Z225 65),Z3882,(R Z7634 u92 92),(R u65 Z225 65)⟩,⟨Z1141,(R Z4920 u126 126),Z1141,Z1141⟩,⟨Z2217,Z5645,Z2217,Z2217⟩,⟨(R u127 Z3056 127),Z6551,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4178 u120 120),Z7761,(R Z480 u26 26)⟩,⟨Z1456,Z5034,Z1456,Z1456⟩,⟨Z2358,(R (R Z5787 u120 120) u126 126),Z2358,Z2358⟩,⟨Z3264,(R (R (R Z6811 u40 40) u68 68) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z633 15),(R Z4530 u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1762 u106 106),Z5161,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2544 49),(R Z6034 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,Z6995,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3745,(R Z7290 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z788 79),(R (R Z4811 u72 72) u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1960,(R (R Z5540 u26 26) u96 96),Z1960,Z1960⟩,⟨(R u63 Z2821 63),Z6318,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z3998 u72 72),(R (R (R Z7667 u40 40) u92 92) u104 104),(R Z270 u22 22)⟩,⟨Z1268,(R Z4971 u26 26),Z1268,Z1268⟩,⟨Z2250,(R (R Z5689 u42 42) u106 106),Z2250,Z2250⟩,⟨(R u122 Z3100 122),Z6590,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨Z512,(R (R Z4377 u26 26) u96 96),(R (R Z7799 u40 40) u104 104),Z512⟩,⟨Z1495,(R (R Z5055 u120 120) u126 126),Z1495,Z1495⟩,⟨(R (R Z2399 u106 106) u126 126),(R (R (R Z5820 u42 42) u106 106) u120 120),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3321,(R (R (R Z6841 u40 40) u68 68) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z680,Z4598,Z680,Z680⟩,⟨Z1814,(R Z5186 u126 126),Z1814,Z1814⟩,⟨(R u49 Z2609 49),Z6086,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3560,(R (R Z7019 u40 40) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R (R Z7381 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z917,(R (R Z4848 u72 72) u126 126),Z917,Z917⟩,⟨Z2015,(R (R (R Z5567 u26 26) u42 42) u106 106),Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z6442,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4048 u72 72) u126 126),Z7700,(R u15 Z309 15)⟩,⟨Z1343,(R Z4990 u126 126),Z1343,Z1343⟩,⟨Z2285,(R (R Z5722 u96 96) u120 120),Z2285,Z2285⟩,⟨(R u127 Z3164 127),(R (R Z6640 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4410 u26 26) u120 120),Z7843,(R u79 Z557 79)⟩,⟨(R (R Z1549 u96 96) u126 126),(R Z5110 u26 26),(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨Z2492,Z5853,Z2492,Z2492⟩,⟨Z3375,(R Z6869 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z707,(R (R Z4659 u42 42) u106 106),Z707,Z707⟩,⟨Z1852,(R Z5441 u87 87),Z1852,Z1852⟩,⟨(R Z2669 u20 20),(R (R Z6143 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3617,Z7118,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3832,(R (R Z7590 u40 40) u104 104),(R Z162 u20 20)⟩,⟨(R Z1045 u22 22),(R Z4896 u72 72),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2125,(R Z5604 u96 96),Z2125,Z2125⟩,⟨(R u122 (R Z3015 u106 106) 122),(R (R Z6505 u40 40) u104 104),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4134 u26 26),Z7736,(R u1 Z414 1)⟩,⟨(R Z1389 u92 92),(R Z5010 u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2326,(R (R (R Z5751 u96 96) u120 120) u126 126),Z2326,Z2326⟩,⟨(R u63 Z3247 63),(R Z6728 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z590,Z4474,Z590,Z590⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),(R Z5978 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,(R (R Z6939 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z728 15),(R Z4706 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1896,Z1896⟩,⟨(R u49 Z2707 49),(R Z6194 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R (R Z7227 u82 82) u92 92),(R u1 Z5 1)⟩,⟨(R u15 Z741 15),(R Z4724 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1905,(R (R (R Z5492 u42 42) u87 87) u106 106),Z1905,Z1905⟩,⟨(R u113 Z2732 113),(R Z6203 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3863,(R (R Z7605 u40 40) u104 104),Z194⟩,⟨(R u86 Z1059 86),Z4909,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2134 u106 106),(R (R Z5610 u42 42) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),Z6536,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4142,Z7743,(R u65 Z434 65)⟩,⟨Z1401,Z5016,Z1401,Z1401⟩,⟨Z2342,(R Z5760 u126 126),Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4494,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5148,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),(R Z5996 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,(R Z6977 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3725,(R Z7255 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R Z4750 u72 72) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1933,(R Z5523 u26 26),Z1933,Z1933⟩,⟨(R Z2778 u22 22),(R (R Z6266 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3894 u72 72),(R Z7643 u92 92),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z4959 u42 42) u87 87) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2230,(R Z5654 u96 96),Z2230,Z2230⟩,⟨Z3068,Z6562,Z3068,Z3068⟩⟩,⟨⟨Z488,(R Z4332 u87 87),Z7774,Z488⟩,⟨Z1470,(R (R Z5040 u42 42) u106 106),Z1470,Z1470⟩,⟨(R Z2370 u42 42),(R (R (R Z5799 u42 42) u106 106) u120 120),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3269 63),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4550 u96 96) u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1787,Z5168,Z1787,Z1787⟩,⟨(R u113 Z2568 113),(R Z6054 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3525,Z7001,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,Z7344,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z4819 u26 26) u42 42) u72 72) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1971 u104 104),(R Z5547 u26 26),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6403 u92 92),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z282,(R Z4012 u72 72),(R Z7680 u92 92),Z282⟩,⟨Z1282,(R (R Z4978 u26 26) u126 126),Z1282,Z1282⟩,⟨Z2261,(R (R Z5706 u120 120) u126 126),Z2261,Z2261⟩,⟨Z3114,Z6614,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z529 15),(R Z4388 u26 26),Z7813,(R u15 Z529 15)⟩,⟨Z1503,(R Z5092 u87 87),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5841 u42 42) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3327,(R (R (R Z6849 u40 40) u68 68) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z691,Z4632,Z691,Z691⟩,⟨Z1821,(R (R Z5418 u26 26) u87 87),Z1821,Z1821⟩,⟨(R u113 Z2632 113),(R Z6102 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,Z7031,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R (R Z7446 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R Z941 u20 20),(R (R Z4855 u72 72) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2027 u104 104),(R (R Z5576 u26 26) u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6462 u92 92),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4078 u96 96),(R (R Z7712 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1351,Z4998,Z1351,Z1351⟩,⟨(R Z2290 u106 106),(R (R (R Z5733 u42 42) u96 96) u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3186,(R (R Z6647 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z573,(R Z4426 u96 96),Z573,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5117,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2504 u104 104),Z5883,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3395,(R Z6881 u68 68),Z3395,Z3395⟩⟩,⟨⟨Z713,(R (R (R Z4664 u42 42) u106 106) u120 120),Z713,Z713⟩,⟨(R Z1868 u68 68),(R (R Z5454 u87 87) u96 96),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2681,Z6158,Z2681,Z2681⟩,⟨Z3633,Z7134,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R (R Z7232 u82 82) u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z745 79),(R (R Z4736 u72 72) u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1913,(R (R Z5508 u87 87) u126 126),Z1913,Z1913⟩,⟨(R u113 Z2743 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R (R Z7613 u40 40) u104 104),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4913,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2197,Z5621,Z2197,Z2197⟩,⟨(R u63 Z3035 63),(R (R Z6541 u40 40) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4158,(R (R Z7749 u40 40) u104 104),(R u65 Z446 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5022 u42 42) u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2347,(R (R (R Z5771 u42 42) u106 106) u120 120),Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,(R Z4518 u96 96),Z618,Z618⟩,⟨(R Z1736 u42 42),Z5152,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2535 113),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,(R (R Z6985 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),(R Z4758 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1943,(R (R Z5531 u26 26) u126 126),Z1943,Z1943⟩,⟨(R (R Z2800 u120 120) u126 126),Z6288,(R (R Z2800 u120 120) u126 126),(R (R Z2800 u120 120) u126 126)⟩⟩,⟨⟨Z247,(R Z3971 u126 126),(R Z7649 u92 92),Z247⟩,⟨(R Z1257 u26 26),(R Z4964 u87 87),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2238,(R (R Z5662 u96 96) u126 126),Z2238,Z2238⟩,⟨Z3089,Z6572,Z3089,Z3089⟩⟩,⟨⟨Z499,(R Z4348 u87 87),(R (R Z7779 u40 40) u104 104),Z499⟩,⟨Z1479,(R Z5048 u120 120),Z1479,Z1479⟩,⟨Z2378,(R Z5804 u120 120),Z2378,Z2378⟩,⟨(R u63 Z3273 63),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4572,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1797,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1797,Z1797⟩,⟨(R u113 Z2573 113),Z6068,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3540,Z7010,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R (R Z7355 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4828 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1975,(R (R (R Z5552 u26 26) u42 42) u106 106),Z1975,Z1975⟩,⟨(R (R Z2882 u24 24) u40 40),Z6414,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z292 86),(R (R (R Z4024 u42 42) u72 72) u106 106),(R (R Z7690 u40 40) u104 104),(R u86 Z292 86)⟩,⟨Z1287,Z4983,Z1287,Z1287⟩,⟨Z2267,(R Z5713 u96 96),Z2267,Z2267⟩,⟨(R u63 Z3127 63),(R (R Z6631 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4395 u26 26) u42 42) u106 106),(R (R Z7821 u40 40) u104 104),(R u79 Z543 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5103 u26 26),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5846 u42 42) u106 106) u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3353,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z695,(R Z4640 u120 120),Z695,Z695⟩,⟨Z1828,(R (R Z5422 u26 26) u87 87),Z1828,Z1828⟩,⟨(R u113 Z2636 113),Z6130,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3594,(R Z7043 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z146,Z3823,(R (R Z7461 u40 40) u104 104),Z146⟩,⟨(R Z969 u87 87),(R Z4866 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2099,(R (R (R Z5585 u26 26) u120 120) u126 126),Z2099,Z2099⟩,⟨(R u113 Z2956 113),(R Z6478 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,Z4108,(R (R Z7716 u40 40) u104 104),Z364⟩,⟨Z1361,(R Z5002 u96 96),Z1361,Z1361⟩,⟨Z2295,(R (R (R (R Z5737 u42 42) u96 96) u106 106) u126 126),Z2295,Z2295⟩,⟨(R Z3198 u58 58),(R Z6713 u68 68),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z580,Z4446,Z580,Z580⟩,⟨(R Z1628 u24 24),Z5129,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2511 49),(R (R Z5927 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,Z6896,Z3417,Z3417⟩⟩,⟨⟨Z718,Z4674,Z718,Z718⟩,⟨Z1873,(R (R Z5462 u87 87) u96 96),Z1873,Z1873⟩,⟨(R u84 Z2688 84),(R Z6175 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3641,(R (R Z7155 u40 40) u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3701,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u1 Z16 1)⟩,⟨(R u79 Z749 79),(R Z4741 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1920,(R Z5512 u26 26),Z1920,Z1920⟩,⟨Z2753,(R Z6218 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z3879,Z7623,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4917,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2211,(R (R (R Z5635 u42 42) u106 106) u120 120),Z2211,Z2211⟩,⟨(R u127 Z3049 127),Z6546,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4166,Z7757,(R u65 Z452 65)⟩,⟨Z1452,(R Z5028 u126 126),Z1452,Z1452⟩,⟨Z2352,(R Z5783 u120 120),Z2352,Z2352⟩,⟨(R u127 Z3260 127),(R Z6783 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4526 u42 42) u96 96) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1759 u106 106),(R Z5156 u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2540 113),(R Z6019 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3501,Z6992,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R (R (R Z7276 u40 40) u82 82) u104 104),Z35⟩,⟨(R u15 Z767 15),(R (R Z4801 u72 72) u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1957,(R (R (R (R Z5535 u26 26) u42 42) u96 96) u106 106),Z1957,Z1957⟩,⟨(R u63 Z2814 63),Z6311,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z260,(R (R Z3992 u72 72) u87 87),(R Z7657 u92 92),Z260⟩,⟨Z1264,(R (R Z4968 u26 26) u96 96),Z1264,Z1264⟩,⟨Z2247,(R Z5677 u120 120),Z2247,Z2247⟩,⟨(R Z3094 u58 58),Z6580,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4370 u26 26),Z7794,(R Z509 u106 106)⟩,⟨Z1492,Z5052,Z1492,Z1492⟩,⟨(R Z2396 u106 106),(R Z5816 u126 126),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3317,(R Z6836 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z676,(R Z4588 u126 126),Z676,Z676⟩,⟨Z1809,Z5181,Z1809,Z1809⟩,⟨(R u49 Z2596 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3555,(R (R Z7016 u40 40) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R (R Z7377 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4838 u72 72) u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1990,(R (R Z5563 u26 26) u120 120),Z1990,Z1990⟩,⟨Z2912,(R (R Z6423 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4038 u72 72) u120 120),Z7695,(R u15 Z302 15)⟩,⟨(R u122 Z1333 122),Z4987,(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨Z2276,(R (R (R Z5718 u42 42) u96 96) u106 106),Z2276,Z2276⟩,⟨(R u63 Z3140 63),(R (R Z6636 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4402 u26 26),(R (R Z7827 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1532,(R Z5107 u26 26),Z1532,Z1532⟩,⟨Z2477,(R (R (R Z5850 u42 42) u106 106) u120 120),Z2477,Z2477⟩,⟨Z3370,(R (R (R Z6865 u40 40) u68 68) u104 104),Z3370,Z3370⟩⟩,⟨⟨Z703,(R (R Z4654 u42 42) u106 106),Z703,Z703⟩,⟨Z1838,(R (R (R Z5430 u26 26) u87 87) u126 126),Z1838,Z1838⟩,⟨Z2653,Z6140,Z2653,Z2653⟩,⟨Z3614,(R Z7107 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z154,Z3829,(R Z7567 u92 92),Z154⟩,⟨Z1037,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z1037,Z1037⟩,⟨(R Z2108 u42 42),(R Z5600 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R u122 (R Z3012 u106 106) 122) u126 126),Z6498,(R (R u122 (R Z3012 u106 106) 122) u126 126),(R (R u122 (R Z3012 u106 106) 122) u126 126)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4118 u126 126),Z7733,(R (R Z379 u24 24) u40 40)⟩,⟨Z1382,(R Z5007 u96 96),Z1382,Z1382⟩,⟨Z2313,(R Z5748 u96 96),Z2313,Z2313⟩,⟨(R u63 Z3234 63),(R Z6722 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z586,(R Z4458 u120 120),Z586,Z586⟩,⟨Z1659,Z5136,Z1659,Z1659⟩,⟨(R u49 Z2521 49),(R (R Z5962 u68 68) u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3437,(R Z6912 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z722,Z4696,Z722,Z722⟩,⟨Z1892,(R Z5469 u87 87),Z1892,Z1892⟩,⟨Z2700,(R (R Z6186 u82 82) u92 92),Z2700,Z2700⟩,⟨Z3647,(R Z7175 u82 82),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z753 79),(R Z4746 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1929,(R Z5519 u26 26),Z1929,Z1929⟩,⟨Z2767,(R Z6248 u92 92),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u65 Z226 65)⟩,⟨Z1142,(R (R Z4952 u26 26) u87 87),Z1142,Z1142⟩,⟨Z2218,Z5648,Z2218,Z2218⟩,⟨(R u127 Z3057 127),Z6554,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4186 u126 126),Z7763,(R Z481 u42 42)⟩,⟨Z1464,(R Z5035 u126 126),Z1464,Z1464⟩,⟨Z2362,(R (R Z5789 u42 42) u106 106),Z2362,Z2362⟩,⟨(R u63 Z3265 63),(R Z6813 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4534 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1763 u106 106),(R Z5164 u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2545 49),(R Z6036 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3519,Z6996,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R (R Z7325 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z791 79),(R (R Z4813 u26 26) u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1967,(R (R (R Z5541 u26 26) u96 96) u126 126),Z1967,Z1967⟩,⟨(R u63 Z2824 63),(R (R Z6322 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4000 u72 72),(R (R (R Z7668 u40 40) u92 92) u104 104),(R Z271 u22 22)⟩,⟨Z1271,(R (R (R Z4972 u26 26) u42 42) u106 106),Z1271,Z1271⟩,⟨Z2251,(R (R (R Z5690 u42 42) u106 106) u120 120),Z2251,Z2251⟩,⟨Z3105,Z6596,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4378 u26 26) u96 96),(R (R Z7800 u40 40) u104 104),(R u15 Z517 15)⟩,⟨Z1496,(R Z5056 u126 126),Z1496,Z1496⟩,⟨(R (R Z2400 u106 106) u126 126),(R (R (R Z5822 u42 42) u106 106) u126 126),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3323,(R Z6843 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z682,(R Z4610 u120 120),Z682,Z682⟩,⟨Z1815,(R Z5189 u126 126),Z1815,Z1815⟩,⟨(R u49 Z2610 49),Z6088,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3561,(R (R Z7020 u40 40) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R Z7424 u92 92),(R u1 Z102 1)⟩,⟨Z934,(R (R Z4849 u72 72) u96 96),Z934,Z934⟩,⟨Z2016,(R (R (R Z5568 u26 26) u42 42) u106 106),Z2016,Z2016⟩,⟨(R Z2935 u58 58),(R Z6451 u92 92),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R u15 Z314 15),Z4050,Z7702,(R u15 Z314 15)⟩,⟨Z1344,(R Z4991 u96 96),Z1344,Z1344⟩,⟨Z2286,(R Z5723 u96 96),Z2286,Z2286⟩,⟨(R u127 Z3165 127),(R (R Z6642 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z562,(R (R Z4412 u26 26) u120 120),Z7846,Z562⟩,⟨Z1553,(R Z5111 u26 26),Z1553,Z1553⟩,⟨Z2493,(R Z5862 u126 126),Z2493,Z2493⟩,⟨Z3378,(R Z6874 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z708,(R (R Z4660 u42 42) u106 106),Z708,Z708⟩,⟨Z1858,(R (R Z5443 u87 87) u96 96),Z1858,Z1858⟩,⟨(R Z2670 u20 20),(R (R Z6144 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3618,(R (R Z7121 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3837,Z7595,(R Z164 u20 20)⟩,⟨(R Z1046 u22 22),(R (R Z4903 u72 72) u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2128,(R (R Z5605 u96 96) u120 120),Z2128,Z2128⟩,⟨(R (R u122 (R Z3016 u106 106) 122) u126 126),(R (R Z6506 u40 40) u104 104),(R (R u122 (R Z3016 u106 106) 122) u126 126),(R (R u122 (R Z3016 u106 106) 122) u126 126)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4135 u26 26),Z7737,(R u1 Z415 1)⟩,⟨(R Z1390 u92 92),(R (R Z5011 u96 96) u126 126),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2327,(R (R Z5752 u96 96) u126 126),Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R Z6729 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z595,Z4476,Z595,Z595⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5144 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),(R Z5979 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,(R (R Z6964 u40 40) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z731 15),(R Z4712 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,(R (R (R Z5488 u42 42) u87 87) u106 106),Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R Z6196 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3663,(R Z7200 u82 82),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R (R Z7228 u82 82) u92 92),(R u1 Z6 1)⟩,⟨(R u79 Z742 79),(R (R Z4726 u120 120) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1906,(R (R (R (R Z5493 u42 42) u87 87) u106 106) u126 126),Z1906,Z1906⟩,⟨(R u113 Z2733 113),(R Z6204 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3864,Z7607,(R u1 Z195 1)⟩,⟨(R Z1075 u87 87),(R Z4910 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2135,Z5611,Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6538,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4146 u96 96),Z7744,(R u65 Z437 65)⟩,⟨Z1404,Z5017,Z1404,Z1404⟩,⟨Z2343,(R (R Z5768 u42 42) u106 106),Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R Z6742 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4498,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1712,Z5149,Z1712,Z1712⟩,⟨(R u113 Z2531 113),(R Z5998 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,(R Z6979 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3726,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R (R Z4754 u26 26) u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1934,(R (R (R Z5525 u26 26) u42 42) u106 106),Z1934,Z1934⟩,⟨(R Z2779 u22 22),(R (R Z6268 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3931 u96 96),(R Z7644 u92 92),(R u65 Z238 65)⟩,⟨Z1235,(R Z4961 u87 87),Z1235,Z1235⟩,⟨Z2231,(R (R (R Z5656 u42 42) u96 96) u106 106),Z2231,Z2231⟩,⟨Z3071,Z6564,Z3071,Z3071⟩⟩,⟨⟨Z491,(R Z4340 u87 87),(R (R Z7776 u40 40) u104 104),Z491⟩,⟨Z1471,(R (R (R Z5041 u42 42) u106 106) u126 126),Z1471,Z1471⟩,⟨Z2372,(R (R Z5800 u42 42) u106 106),Z2372,Z2372⟩,⟨(R u63 Z3270 63),(R (R Z6824 u68 68) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4560,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1788,(R (R Z5172 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6062,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3536,(R (R Z7002 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R (R Z7346 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4822 u26 26) u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1972 u104 104),(R (R Z5548 u26 26) u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2860,Z6407,Z2860,Z2860⟩⟩,⟨⟨(R u86 Z283 86),(R Z4014 u72 72),(R Z7685 u92 92),(R u86 Z283 86)⟩,⟨Z1283,(R Z4980 u96 96),Z1283,Z1283⟩,⟨Z2262,(R Z5707 u126 126),Z2262,Z2262⟩,⟨(R Z3122 u92 92),Z6616,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4392 u26 26),(R (R Z7818 u40 40) u104 104),(R u15 Z530 15)⟩,⟨Z1504,(R (R (R Z5095 u42 42) u87 87) u106 106),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5842 u42 42) u106 106) u126 126),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3328,(R Z6851 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z692,Z4634,Z692,Z692⟩,⟨Z1822,(R (R Z5419 u26 26) u87 87),Z1822,Z1822⟩,⟨(R u113 Z2633 113),(R Z6104 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3586,Z7032,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,Z7450,(R u65 Z129 65)⟩,⟨(R u84 Z951 84),(R (R Z4857 u72 72) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2028 u104 104),(R (R Z5580 u26 26) u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4084,(R (R Z7713 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1355,(R Z4999 u120 120),Z1355,Z1355⟩,⟨(R Z2291 u106 106),(R (R (R Z5734 u42 42) u96 96) u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3191,(R (R Z6648 u40 40) u104 104),Z3191,Z3191⟩⟩,⟨⟨Z574,Z4432,Z574,Z574⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5120 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2505 u104 104),(R Z5907 u92 92),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3397,(R Z6884 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z714,(R (R Z4668 u42 42) u106 106),Z714,Z714⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5455 u87 87) u96 96),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u84 Z2682 84),Z6162,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3635,(R (R Z7138 u40 40) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3688,(R (R Z7233 u82 82) u92 92),(R u1 Z11 1)⟩,⟨(R u79 Z746 79),(R (R Z4737 u26 26) u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1917,(R Z5509 u26 26),Z1917,Z1917⟩,⟨(R u113 Z2744 113),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3874,(R (R Z7614 u40 40) u104 104),(R u1 Z206 1)⟩,⟨(R u86 Z1112 86),(R (R Z4914 u42 42) u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2198,Z5623,Z2198,Z2198⟩,⟨(R u63 Z3036 63),(R (R Z6542 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4160,(R (R Z7750 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5025,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2348,(R (R Z5772 u42 42) u106 106),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4520 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1737 u42 42),Z5153,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2536 113),(R Z6006 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,Z6988,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z764 15),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1944,(R (R Z5532 u26 26) u96 96),Z1944,Z1944⟩,⟨Z2806,(R Z6302 u92 92),Z2806,Z2806⟩⟩,⟨⟨Z249,(R Z3974 u72 72),(R Z7650 u92 92),Z249⟩,⟨(R Z1259 u26 26),(R (R Z4965 u87 87) u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2240,Z5668,Z2240,Z2240⟩,⟨Z3091,(R (R Z6574 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z502,(R Z4356 u87 87),(R (R Z7780 u40 40) u104 104),Z502⟩,⟨Z1480,Z5049,Z1480,Z1480⟩,⟨Z2383,Z5812,Z2383,Z2383⟩,⟨(R u63 Z3274 63),(R Z6833 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4576,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1798,(R (R Z5176 u42 42) u106 106),Z1798,Z1798⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6070,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3542,Z7011,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R (R Z7363 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1976 u104 104),(R Z5553 u26 26),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6415,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4028 u72 72),Z7692,(R u86 Z293 86)⟩,⟨Z1320,(R (R Z4984 u42 42) u106 106),Z1320,Z1320⟩,⟨Z2273,(R (R Z5714 u96 96) u120 120),Z2273,Z2273⟩,⟨(R u63 Z3128 63),(R (R Z6632 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4396 u26 26) u42 42) u106 106),(R (R Z7823 u40 40) u104 104),(R u79 Z544 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5104 u26 26) u96 96),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5847 u42 42) u106 106) u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3355,(R Z6858 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z696,(R Z4646 u126 126),Z696,Z696⟩,⟨Z1832,(R (R Z5423 u26 26) u87 87),Z1832,Z1832⟩,⟨Z2645,Z6132,Z2645,Z2645⟩,⟨Z3595,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z148,Z3826,(R (R Z7469 u40 40) u104 104),Z148⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4867 u72 72) u126 126),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2104 u42 42),(R Z5587 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2958 113),(R Z6482 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4112 u120 120),Z7727,(R (R Z376 u24 24) u40 40)⟩,⟨Z1364,(R Z5003 u96 96),Z1364,Z1364⟩,⟨Z2300,(R (R Z5742 u96 96) u126 126),Z2300,Z2300⟩,⟨(R Z3199 u58 58),(R (R Z6714 u68 68) u82 82),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z581,Z4448,Z581,Z581⟩,⟨Z1629,(R (R Z5131 u42 42) u106 106),Z1629,Z1629⟩,⟨(R u49 Z2514 49),(R Z5954 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,(R (R Z6905 u82 82) u92 92),Z3418,Z3418⟩⟩,⟨⟨Z719,Z4676,Z719,Z719⟩,⟨Z1885,(R (R (R Z5463 u87 87) u96 96) u126 126),Z1885,Z1885⟩,⟨(R u84 Z2689 84),(R Z6182 u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3642,(R (R Z7156 u40 40) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R Z7243 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),(R Z4742 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1922,(R (R (R Z5514 u26 26) u42 42) u106 106),Z1922,Z1922⟩,⟨Z2755,(R Z6220 u82 82),Z2755,Z2755⟩⟩,⟨⟨Z218,Z3880,Z7630,Z218⟩,⟨(R u86 Z1122 86),(R Z4918 u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2212,(R (R Z5636 u42 42) u106 106),Z2212,Z2212⟩,⟨(R u127 Z3050 127),Z6547,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,Z4170,Z7759,Z455⟩,⟨Z1453,Z5031,Z1453,Z1453⟩,⟨Z2356,Z5784,Z2356,Z2356⟩,⟨(R u127 Z3261 127),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4527 u42 42) u96 96) u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1760 u106 106),(R (R Z5158 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2541,(R Z6022 u68 68),Z2541,Z2541⟩,⟨Z3505,Z6993,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3742,(R Z7283 u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1958,(R (R Z5538 u26 26) u96 96),Z1958,Z1958⟩,⟨(R u63 Z2815 63),Z6314,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z262,(R (R Z3994 u26 26) u72 72),(R Z7658 u92 92),Z262⟩,⟨Z1265,(R Z4969 u26 26),Z1265,Z1265⟩,⟨Z2248,Z5678,Z2248,Z2248⟩,⟨Z3096,Z6584,Z3096,Z3096⟩⟩,⟨⟨(R Z510 u106 106),(R Z4374 u26 26),(R (R Z7797 u40 40) u104 104),(R Z510 u106 106)⟩,⟨Z1493,(R Z5053 u126 126),Z1493,Z1493⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z5818 u42 42) u106 106),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3318,(R Z6837 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z677,(R (R Z4594 u42 42) u106 106),Z677,Z677⟩,⟨Z1812,Z5183,Z1812,Z1812⟩,⟨(R u49 Z2597 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3557,(R (R Z7017 u40 40) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,(R (R Z7378 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4839 u72 72),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2001 u40 40),(R (R Z5565 u26 26) u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2927 49),Z6426,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4040 u72 72) u120 120),(R (R Z7698 u40 40) u104 104),(R u15 Z305 15)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4988 u120 120),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2277,(R Z5720 u96 96),Z2277,Z2277⟩,⟨(R u127 Z3162 127),(R (R Z6638 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4404 u26 26),(R (R Z7828 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R u86 Z1534 86),(R (R (R Z5108 u26 26) u42 42) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2478 u40 40),(R (R (R (R Z5851 u42 42) u106 106) u120 120) u126 126),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3372,(R (R (R Z6866 u40 40) u68 68) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z704,(R (R Z4656 u42 42) u106 106),Z704,Z704⟩,⟨Z1846,(R (R Z5432 u87 87) u96 96),Z1846,Z1846⟩,⟨Z2659,(R (R Z6141 u40 40) u104 104),Z2659,Z2659⟩,⟨Z3615,(R Z7108 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z156,Z3830,(R (R (R Z7571 u40 40) u92 92) u104 104),Z156⟩,⟨Z1038,(R (R (R Z4887 u42 42) u72 72) u106 106),Z1038,Z1038⟩,⟨Z2109,(R (R (R Z5601 u42 42) u96 96) u106 106),Z2109,Z2109⟩,⟨(R (R u122 Z3013 122) u126 126),Z6499,(R (R u122 Z3013 122) u126 126),(R (R u122 Z3013 122) u126 126)⟩⟩,⟨⟨Z406,(R Z4132 u87 87),(R (R Z7734 u40 40) u104 104),Z406⟩,⟨Z1387,(R Z5008 u96 96),Z1387,Z1387⟩,⟨Z2318,(R (R Z5749 u96 96) u126 126),Z2318,Z2318⟩,⟨(R u63 Z3238 63),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z587,(R Z4466 u126 126),Z587,Z587⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5138 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2522 49),(R Z5968 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3456,(R Z6915 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z723,(R Z4698 u120 120),Z723,Z723⟩,⟨Z1893,(R (R (R Z5474 u42 42) u87 87) u106 106),Z1893,Z1893⟩,⟨(R u49 Z2705 49),(R Z6190 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3649,(R (R Z7176 u82 82) u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R Z7252 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),(R Z4747 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1930,(R (R Z5520 u26 26) u126 126),Z1930,Z1930⟩,⟨(R Z2775 u22 22),Z6251,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R Z7637 u92 92),(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),(R Z4953 u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2219,(R Z5650 u120 120),Z2219,Z2219⟩,⟨(R u127 Z3061 127),Z6556,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4316 u26 26) u87 87),Z7764,(R (R Z483 u26 26) u42 42)⟩,⟨Z1465,(R (R Z5036 u42 42) u106 106),Z1465,Z1465⟩,⟨Z2363,(R (R Z5796 u42 42) u106 106),Z2363,Z2363⟩,⟨(R u63 Z3266 63),(R (R Z6818 u68 68) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4538 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,(R (R Z5165 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6040,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3521,Z6997,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3749,(R Z7332 u92 92),(R u1 Z40 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4814 u26 26) u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1968,(R Z5542 u26 26),Z1968,Z1968⟩,⟨(R u63 Z2826 63),(R (R Z6323 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4002 u72 72),(R (R (R Z7669 u40 40) u92 92) u104 104),(R Z272 u22 22)⟩,⟨Z1274,(R Z4975 u26 26),Z1274,Z1274⟩,⟨Z2252,(R (R Z5691 u42 42) u106 106),Z2252,Z2252⟩,⟨(R u122 Z3108 122),(R (R Z6602 u40 40) u104 104),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4379 u26 26) u96 96),(R (R Z7801 u40 40) u104 104),(R u15 Z518 15)⟩,⟨Z1497,(R (R Z5088 u26 26) u87 87),Z1497,Z1497⟩,⟨Z2401,Z5828,Z2401,Z2401⟩,⟨Z3324,(R Z6844 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z688,(R Z4618 u126 126),Z688,Z688⟩,⟨Z1817,(R Z5190 u120 120),Z1817,Z1817⟩,⟨(R u113 Z2621 113),Z6090,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3575,Z7025,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R (R (R Z7427 u40 40) u92 92) u104 104),(R u1 Z104 1)⟩,⟨Z935,(R (R Z4850 u72 72) u96 96),Z935,Z935⟩,⟨Z2019,(R (R (R (R Z5569 u26 26) u42 42) u106 106) u120 120),Z2019,Z2019⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6454 u92 92),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4064 u87 87),(R (R Z7705 u40 40) u104 104),(R u15 Z315 15)⟩,⟨Z1345,Z4992,Z1345,Z1345⟩,⟨Z2287,(R (R Z5724 u96 96) u126 126),Z2287,Z2287⟩,⟨(R u127 Z3166 127),(R (R Z6643 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z565,(R (R Z4418 u26 26) u126 126),Z7849,Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5112 u26 26) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2501 u104 104),(R Z5868 u126 126),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3380,(R Z6875 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z709,(R (R (R Z4661 u42 42) u106 106) u120 120),Z709,Z709⟩,⟨(R Z1865 u104 104),(R Z5445 u87 87),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2671 u20 20),Z6148,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3619,Z7123,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3854,Z7597,(R Z165 u20 20)⟩,⟨(R Z1048 u22 22),(R Z4906 u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2130 u106 106),(R Z5606 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R u122 (R Z3017 u106 106) 122) u126 126),(R (R Z6507 u40 40) u104 104),(R (R u122 (R Z3017 u106 106) 122) u126 126),(R (R u122 (R Z3017 u106 106) 122) u126 126)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4136 u26 26),Z7739,(R u1 Z420 1)⟩,⟨(R Z1392 u92 92),Z5012,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2329,(R (R Z5754 u42 42) u106 106),Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R (R Z6731 u68 68) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z604,Z4478,Z604,Z604⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5145 u96 96) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),(R Z5990 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3464,(R Z6971 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z732 15),Z4716,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1899,(R (R (R Z5489 u42 42) u87 87) u106 106),Z1899,Z1899⟩,⟨Z2724,(R Z6198 u82 82),Z2724,Z2724⟩,⟨Z3665,(R Z7219 u82 82),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33612 ok33612)
