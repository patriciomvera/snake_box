import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s42811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224653533) (lf 891800693055733792) (lf 57349)) (node (lf 864779649745649816) (lf 1144013269854871604) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472885) (lf 9298167921729048674362) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313305) (lf 6493947543058389352456) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 1155085) (lf 9482761497348356702400) (lf 9445669811227397324848) (lf 1155085)) (node (lf 6789194545579406164104) (lf 9371657643955939688476) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 581699) (lf 1112477078017802248) (lf 581699) (lf 581699)) (node (lf 16711999689) (lf 5682263784414951669772) (lf 16711999689) (lf 16711999689))) (node (node (lf 5838659603) (lf 3375413) (lf 5838659603) (lf 5838659603)) (node (lf 4362477613) (lf 8264916056523206393896) (lf 4362477613) (lf 4362477613)) (node (lf 7583965257) (lf 806232304564568090) (lf 7583965257) (lf 7583965257)) (node (lf 110621361578709332567638062) (lf 8781587004781436207116) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 33537319477261) (lf 3408231) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515577) (lf 9297996777246626889772) (lf 1515577) (lf 1515577)) (node (lf 8255152219) (lf 1112503469786923068) (lf 8255152219) (lf 8255152219)) (node (lf 8389566549) (lf 720660608680460314) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1335443) (lf 115457138711704186634747966) (lf 9445723845626832846880) (lf 1335443)) (node (lf 55528894341157) (lf 6862945483724127797272) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 9372081002112122585152) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652128) (lf 8707583853505326350344) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 3288440841) (lf 3178765) (lf 9445624781828193304636) (lf 3288440841)) (node (lf 7315365933) (lf 6862999529118679597084) (lf 7315365933) (lf 7315365933)) (node (lf 126458200129735) (lf 1112510063367127048) (lf 126458200129735) (lf 126458200129735)) (node (lf 1117024664419893416) (lf 693631314334793740) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 48930482233353) (lf 3277119) (lf 48930482233353) (lf 48930482233353)) (node (lf 8855301943827497320616) (lf 9371756729744811786280) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14698569875) (lf 1071955127940530202) (lf 14698569875) (lf 14698569875)) (node (lf 70926084186193) (lf 7674539170375017906196) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 121506572230797) (lf 3408241) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416524441) (lf 9150539918246993887276) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605853) (lf 1112518863621029958) (lf 68725718605853) (lf 68725718605853)) (node (lf 974951) (lf 9445525683944693301274) (lf 974951) (lf 974951)))) (node (node (node (lf 11074183301) (lf 70927023808577) (lf 8781496945983028166692) (lf 11074183301)) (node (lf 6912598055) (lf 8264952076524132401176) (lf 6912598055) (lf 6912598055)) (node (lf 1581121) (lf 8412724221582542372950) (lf 1581121) (lf 1581121)) (node (lf 1876195) (lf 8117360100739585015816) (lf 1876195) (lf 1876195))) (node (node (lf 1812127763) (lf 3326229) (lf 8117504250012521594950) (lf 1812127763)) (node (lf 130304812916909) (lf 8855337961075482624028) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399305) (lf 1112485874379390988) (lf 14027399305) (lf 14027399305)) (node (lf 62129722712109) (lf 6936714439023520940044) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 7896107275837910876200) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587207) (lf 1112510064977739808) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248952557) (lf 7674638249566820237332) (lf 17248952557) (lf 17248952557))) (node (node (lf 8117414157133615890572) (lf 3391869) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1126003273486450842) (lf 8855301942174068244526) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890928797) (lf 1153057308252569680) (lf 123709890928797) (lf 123709890928797)) (node (lf 8255135803) (lf 8707800036183045177370) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355901063) (lf 141304358904001) (lf 7674692308155511570480) (lf 13355901063)) (node (lf 97318121824421) (lf 8265105198911463276568) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744801) (lf 9372026979807314968678) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400242012121219110) (lf 9445624753240890982408) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 83418980732527781374738436) (lf 3326245) (lf 8781641085360360095824) (lf 83418980732527781374738436)) (node (lf 11142328850567662002214) (lf 6862945487022662680606) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7315529805) (lf 1071955127001006092) (lf 7315529805) (lf 7315529805)) (node (lf 1135039063399416036) (lf 7305757406889440149516) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 981886983818403986) (lf 3277149) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93696104730989123072213014) (lf 9372062974519473537064) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526426882073) (lf 936847140595564592) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007267) (lf 8781541973183208931348) (lf 2007267) (lf 2007267))) (node (node (lf 35736342749209) (lf 1080949679992627228) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221912093) (lf 8855301945472603127860) (lf 35738221912093) (lf 35738221912093)) (node (lf 12913288357932333449294) (lf 8781280757807751200776) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 70926889361469) (lf 6936768493214165762080) (lf 70926889361469) (lf 70926889361469))))) (node (node (node (node (lf 155655) (lf 139104664527037) (lf 9445624766435030515744) (lf 155655)) (node (lf 1008911880453079192) (lf 1144052852273938499) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 103915996946589) (lf 8855392024062220468288) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010313249) (lf 693629115311538184) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 94568470126724) (lf 3260675) (lf 1153018270220746800) (lf 94568470126724)) (node (lf 1342130966965370924) (lf 7084306414808068325404) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15302557896) (lf 1112485874110955528) (lf 15302557896) (lf 15302557896)) (node (lf 16175112393) (lf 7305577262904345001996) (lf 16175112393) (lf 16175112393))) (node (node (lf 14429659287) (lf 3359031) (lf 14429659287) (lf 14429659287)) (node (lf 7583834161) (lf 6641611585233067819048) (lf 7583834161) (lf 7583834161)) (node (lf 131956429430984) (lf 806241100657721370) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203773452463) (lf 1071933684510818316) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129237020685) (lf 3244397) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543145) (lf 9150449846254446313516) (lf 4362543145) (lf 4362543145)) (node (lf 745499) (lf 1112510066856788028) (lf 745499) (lf 745499)) (node (lf 16980582645) (lf 9445453626350655242266) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1409359877) (lf 140204578824383) (lf 7305703376888051138596) (lf 1409359877)) (node (lf 95119098552483) (lf 7084324427007554584600) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341871) (lf 9371909869724328706120) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 6936714436824497684488) (lf 6913040483) (lf 6913040483))) (node (node (lf 5436219405) (lf 3293453) (lf 8781587031169715273788) (lf 5436219405)) (node (lf 59926672416805) (lf 9371756723147742019612) (lf 59926672416805) (lf 59926672416805)) (node (lf 126458200121478) (lf 1112519958971924488) (lf 126458200121478) (lf 126458200121478)) (node (lf 893035) (lf 9445426597056309575692) (lf 893035) (lf 893035))) (node (node (lf 84122774184073) (lf 3440961) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080969475564863656) (lf 8264979106917989695528) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 51132995624981) (lf 1112485875721568288) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323012656) (lf 7305631310497920057364) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 121506840682645) (lf 3359091) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 9150548925446248644652) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726983244) (lf 135803645395024) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023655) (lf 8117414153830718210074) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1543577607) (lf 70926889590897) (lf 8707755005684329529380) (lf 1543577607)) (node (lf 15503515811) (lf 9297969744653746339864) (lf 15503515811) (lf 15503515811)) (node (lf 70922862567457) (lf 9371954913417183887446) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369789605) (lf 7305757404690416893960) (lf 15369789605) (lf 15369789605))) (node (node (lf 10403094675) (lf 3244315) (lf 1062958370959065158) (lf 10403094675)) (node (lf 130303739076749) (lf 8855401011470265925660) (lf 130303739076749) (lf 130303739076749)) (node (lf 630851) (lf 891811141905858572) (lf 630851) (lf 630851)) (node (lf 110016824881924623630630988) (lf 8117306059743079727116) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 50029859659795) (lf 3178833) (lf 50029859659795) (lf 50029859659795)) (node (lf 103916265447589) (lf 8265096200508301541416) (lf 103916265447589) (lf 103916265447589)) (node (lf 135254360342678) (lf 846775147242684452) (lf 135254360342678) (lf 135254360342678)) (node (lf 141303419347121) (lf 8781442893991406600212) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2080595991) (lf 3383707) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026797) (lf 8855446057362144362542) (lf 35738222026797) (lf 35738222026797)) (node (lf 1008927827197329564) (lf 1153052358504087662) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980598971) (lf 1062934181703254042) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 22541666164743) (lf 141304224686305) (lf 8781496952580097933360) (lf 22541666164743)) (node (lf 11879653543) (lf 9298122867041077215256) (lf 11879653543) (lf 11879653543)) (node (lf 141300197728433) (lf 9372081032898448162936) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040911047) (lf 8781587002582412951560) (lf 16040911047) (lf 16040911047))) (node (node (lf 83418980840616371656237060) (lf 3522857) (lf 9445804936808404729936) (lf 83418980840616371656237060)) (node (lf 16040452263) (lf 8264916051025648255006) (lf 16040452263) (lf 16040452263)) (node (lf 7315496973) (lf 806229005626982420) (lf 7315496973) (lf 7315496973)) (node (lf 1135039063399366828) (lf 8707709956493916209164) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 18143888236557) (lf 3211615) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515671) (lf 9371729710346070769708) (lf 1515671) (lf 1515671)) (node (lf 66526426865689) (lf 1112510066051481648) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023651) (lf 8707800032884510294036) (lf 2023651) (lf 2023651))) (node (node (lf 6509830169) (lf 864783491928686632) (lf 6509830169) (lf 6509830169)) (node (lf 68723570810925) (lf 9150548929844295155764) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 6051198663690790535176) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419804) (lf 8117360113933724549152) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 548883) (lf 9445872513900345131196) (lf 8781587015776552484896) (lf 548883)) (node (lf 319523) (lf 7379400274593406222360) (lf 319523) (lf 319523)) (node (lf 7084401006900703232156) (lf 9150593972437638709312) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010214945) (lf 9445426594857286320136) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 94568470126724) (lf 3547567) (lf 8781713125362212110384) (lf 94568470126724)) (node (lf 3288703013) (lf 9297915703657241051164) (lf 3288703013) (lf 3288703013)) (node (lf 15302557828) (lf 891811141637423112) (lf 15302557828) (lf 15302557828)) (node (lf 15369576617) (lf 8707529812508821061644) (lf 15369576617) (lf 15369576617))) (node (node (lf 14429708439) (lf 3359035) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849709) (lf 6862999535715749363752) (lf 132503030849709) (lf 132503030849709)) (node (lf 131956429430984) (lf 1112492472388780058) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788341934) (lf 9445723834631716569100) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 88521223397525) (lf 3162479) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639513) (lf 8265042159511796252716) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 1153024870713393212) (lf 16846135515) (lf 16846135515)) (node (lf 16980549861) (lf 7674584209669826576410) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483200005) (lf 1153061708850118846) (lf 8707655926492527198244) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 8855211858086892765208) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 9150666034429723279432) (lf 12953575583) (lf 12953575583)) (node (lf 1053968771944571042) (lf 8117306057544056471560) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 5436219425) (lf 3490065) (lf 1071960072789884988) (lf 5436219425)) (node (lf 33538124849165) (lf 8855274910680699322396) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933166964745) (lf 806229005090111500) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 7305631306099873546252) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094446217) (lf 3162439) (lf 101715094446217) (lf 101715094446217)) (node (lf 417827) (lf 9297996775047603634216) (lf 417827) (lf 417827)) (node (lf 121510330785941) (lf 1112492472791433248) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507192107217) (lf 8707583860102396117012) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 103914386137229) (lf 3375481) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341787) (lf 9371954890327439704108) (lf 4228341787) (lf 4228341787)) (node (lf 105181121517887267174711324) (lf 1112510068198965328) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 13872528070710259515448) (lf 7674737332057157451802) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 4765048839) (lf 70926621089889) (lf 8781587017975575740452) (lf 4765048839)) (node (lf 1384489) (lf 8265006119719660945432) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241696) (lf 9371972933313251541088) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2007269) (lf 8707709954294892953608) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 3391773) (lf 9445723866517553774662) (lf 7748434236364146507923)) (node (lf 1062946280693858444) (lf 9371954881531346681884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 876623) (lf 936847138179645452) (lf 876623) (lf 876623)) (node (lf 110016824868412175078228012) (lf 6936768482219049484300) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10404369013426501156891) (lf 3293521) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 134702859460773) (lf 8855446054063609479208) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348821) (lf 990890335318802468) (lf 53332287348821) (lf 53332287348821)) (node (lf 16174948529) (lf 846758099712180244) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805829783) (lf 954846689523949592) (lf 10805829783) (lf 10805829783)) (node (lf 33539064504349) (lf 9372026949020989390894) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523620443) (lf 6051162634893771505672) (lf 8523620443) (lf 8523620443)) (node (lf 16846250171) (lf 6493992592248802672672) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 92919001325703) (lf 141303956250817) (lf 8117459201921619902512) (lf 92919001325703)) (node (lf 11879653541) (lf 9150593950447406153752) (lf 11879653541) (lf 11879653541)) (node (lf 141300197695649) (lf 630578722608611336) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870067985174806694) (lf 1071931485487562760) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136348821) (lf 3260715) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719405) (lf 9298023791147809767454) (lf 3288719405) (lf 3288719405)) (node (lf 647239) (lf 1112492471986126868) (lf 647239) (lf 647239)) (node (lf 69826572574823) (lf 891789697939456012) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 33537051025429) (lf 3318163) (lf 33537051025429) (lf 33537051025429)) (node (lf 1466519) (lf 7896017206044386557996) (lf 1466519) (lf 1466519)) (node (lf 66526426767385) (lf 1112519961656279088) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056371) (lf 8707854076080038838292) (lf 2056371) (lf 2056371))) (node (node (lf 106113677910173) (lf 810742495423397932) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899919622172) (lf 9371954894725486215220) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510321697) (lf 7674512142180183867400) (lf 6510321697) (lf 6510321697)) (node (lf 141304224768221) (lf 7305757417884556427296) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 1204357) (lf 9445872510601273245884) (lf 1071944679627096096) (lf 1204357)) (node (lf 1351717) (lf 8855139800492854706200) (lf 1351717) (lf 1351717)) (node (lf 9298010295745849426076) (lf 9298239982621621616704) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345474209) (lf 7305631303900850290696) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1425542) (lf 3227913) (lf 891816086218522684) (lf 1425542)) (node (lf 4094009381) (lf 7895981168451274506268) (lf 4094009381) (lf 4094009381)) (node (lf 98530627489893313900199942) (lf 1112503466297262088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664420122824) (lf 6493947545257412608012) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 18143619751945) (lf 3178813) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766697) (lf 8412526037910170271784) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698586323) (lf 936833392875012122) (lf 14698586323) (lf 14698586323)) (node (lf 62129856946225) (lf 5903651739295679725588) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86322065875085) (lf 3285391) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 9371846803936382615596) (lf 16711622837) (lf 16711622837)) (node (lf 1126020867820241050) (lf 936857582130823238) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16443547829) (lf 792718202718519322) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1122437) (lf 70927023841393) (lf 7674692301558441803812) (lf 1122437)) (node (lf 8412526040113556504708) (lf 6862999526919656341528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 9150548947436481200212) (lf 17114325179) (lf 17114325179)) (node (lf 1603345246266892386) (lf 6936768480020026228744) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 1204243) (lf 3195157) (lf 9445723861019995635772) (lf 1204243)) (node (lf 103915728511141) (lf 8265006121918684200988) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512009) (lf 720652914179440652) (lf 13490512009) (lf 13490512009)) (node (lf 16846282987) (lf 8707583855704349605900) (lf 16846282987) (lf 16846282987))) (node (node (lf 828750302635278484) (lf 3293511) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466531) (lf 8265006128515753967656) (lf 1466531) (lf 1466531)) (node (lf 134705007206549) (lf 936847139521822752) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194289) (lf 8117306064141126238228) (lf 16175194289) (lf 16175194289))) (node (node (lf 6936696433977169445004) (lf 3506553) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138001528627387) (lf 9372026947921477763116) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053766869) (lf 1112518864292118608) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523849851) (lf 8781541976481743814682) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355786375) (lf 116061638501487749844697152) (lf 8707854084876131860516) (lf 13355786375)) (node (lf 10920724719606218145828) (lf 7896161310237346398232) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691421873) (lf 9372026976508780085344) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547813) (lf 891787498916200456) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190542357) (lf 3178789) (lf 1062963868517204048) (lf 46731190542357)) (node (lf 1433647) (lf 9298275991627431346204) (lf 1433647) (lf 1433647)) (node (lf 12175328519692063703106) (lf 135799081992204) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 139104127639725) (lf 8117360102938608271372) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 120407194837147) (lf 3277145) (lf 120407194837147) (lf 120407194837147)) (node (lf 9002839869819446395028) (lf 9150666016837537234984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 846775148047990832) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007715) (lf 9445579723841686962196) (lf 1007715) (lf 1007715))) (node (node (lf 855771900802187414) (lf 810733699330375708) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570860061) (lf 8855274923874838855732) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523620431) (lf 7674476113383164837896) (lf 8523620431) (lf 8523620431)) (node (lf 68727732019261) (lf 738678305724858400) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 900803497552822404) (lf 9482770506747171700928) (lf 936845485422542896) (lf 900803497552822404)) (node (lf 101716705222793) (lf 9298239960631389061144) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595545760) (lf 1112473779482869768) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504023721) (lf 9445723832432693313544) (lf 15504023721) (lf 15504023721))) (node (node (lf 7822230218758660702340) (lf 3440943) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362477615) (lf 6641602578033813061672) (lf 4362477615) (lf 4362477615)) (node (lf 6510223439) (lf 990890334245060628) (lf 6510223439) (lf 6510223439)) (node (lf 69826438324327) (lf 9445624755439914237964) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 51131384569883) (lf 3514795) (lf 51131384569883) (lf 51131384569883)) (node (lf 1368215) (lf 9371756731943835041836) (lf 1368215) (lf 1368215)) (node (lf 103972048137830297449857048) (lf 1112497972228702268) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9224480056518695862450) (lf 6493974574551758274586) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 106113677893785) (lf 1135001672419401772) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021045) (lf 9372026952319524274228) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838161) (lf 8781316786604770230280) (lf 8657838161) (lf 8657838161)) (node (lf 139105067049149) (lf 8707709967489032486944) (lf 139105067049149) (lf 139105067049149)))))) (node (node (node (node (node (lf 155653) (lf 141304224653501) (lf 8117459193125526880288) (lf 155653)) (node (lf 1008894837821505688) (lf 1080969471201927232) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557073053) (lf 9371954898024021098554) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332555800609) (lf 6936669400828223897608) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1946263557) (lf 3162371) (lf 990888681219489840) (lf 1946263557)) (node (lf 3959808045) (lf 6346436651858344083484) (lf 3959808045) (lf 3959808045)) (node (lf 680003) (lf 806234502379896840) (lf 680003) (lf 680003)) (node (lf 16711999657) (lf 5903624713299868942348) (lf 16711999657) (lf 16711999657))) (node (node (lf 10268893331) (lf 3391797) (lf 10268893331) (lf 10268893331)) (node (lf 7583703085) (lf 9150359772062875484200) (lf 7583703085) (lf 7583703085)) (node (lf 7584096337) (lf 720660610760835098) (lf 7584096337) (lf 7584096337)) (node (lf 132507192090799) (lf 9445669791436188024844) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 51129505521677) (lf 3539303) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543157) (lf 7379562415175108132908) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 103366106218556) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 8117288053041151606810) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 89070240841860) (lf 141304358985967) (lf 8781713116566119088160) (lf 89070240841860)) (node (lf 88253503491431971867082756) (lf 7084306412609045069848) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358271) (lf 8265105225299742343240) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214430625952) (lf 8781370829800298774536) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 5435924489) (lf 3195149) (lf 936852082492309564) (lf 5435924489)) (node (lf 7315234829) (lf 7084360458003596869660) (lf 7315234829) (lf 7315234829)) (node (lf 117661167575174) (lf 1062947927477813256) (lf 117661167575174) (lf 117661167575174)) (node (lf 1117024664285675688) (lf 8117261023746805940236) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 48932092846089) (lf 3350935) (lf 48932092846089) (lf 48932092846089)) (node (lf 1080961229026328744) (lf 7084387486198430908456) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 981902380739747986) (lf 1153019921233346586) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 70926084186161) (lf 8117261028144852451348) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 121508719730843) (lf 3441009) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622825) (lf 8265105209906579554348) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 114355115524147) (lf 68725987057749) (lf 68725987057749)) (node (lf 974935) (lf 7305757414586021543962) (lf 974935) (lf 974935)))) (node (node (node (lf 1220741) (lf 70927023743073) (lf 9445579732637779984420) (lf 1220741)) (node (lf 11745435815) (lf 8412526029114077249560) (lf 11745435815) (lf 11745435815)) (node (lf 70922862583841) (lf 8855446079352376918102) (lf 70922862583841) (lf 70922862583841)) (node (lf 15369789605) (lf 8707655911099364409352) (lf 15369789605) (lf 15369789605))) (node (node (lf 5570256915) (lf 3424537) (lf 8707800060372300988486) (lf 5570256915)) (node (lf 130304007577741) (lf 8265096193911231774748) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646729) (lf 846775145632071692) (lf 1646729) (lf 1646729)) (node (lf 68727060930661) (lf 7305649320498383061004) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 32437673631771) (lf 3260747) (lf 32437673631771) (lf 32437673631771)) (node (lf 64325524299813) (lf 8855337967672552390696) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973401671) (lf 1062947929088426016) (lf 5973401671) (lf 5973401671)) (node (lf 16175177937) (lf 792714904183635988) (lf 16175177937) (lf 16175177937))) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 9298023799943902789678) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218653) (lf 1062970470351863900) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114833147) (lf 8781587012478017601562) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13356032135) (lf 141304224751857) (lf 846773492874969136) (lf 13356032135)) (node (lf 92919941079177) (lf 8412679151501408124952) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557171377) (lf 9298276037806919712880) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400238163494748198) (lf 936823495189987336) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 83418980840616371656237074) (lf 3375401) (lf 9445723872015111913552) (lf 83418980840616371656237074)) (node (lf 11879702695) (lf 7084306415907579953182) (lf 11879702695) (lf 11879702695)) (node (lf 5436448781) (lf 1112519959240359948) (lf 5436448781) (lf 5436448781)) (node (lf 1080994218402152620) (lf 7674692288364302270476) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 981886983952621714) (lf 3293533) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515699) (lf 9372080988917983051816) (lf 1515699) (lf 1515699)) (node (lf 53332287332425) (lf 1112503468981616688) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007251) (lf 9445624759837960749076) (lf 2007251) (lf 2007251))) (node (node (lf 4362346527) (lf 774706001822973982) (lf 4362346527) (lf 4362346527)) (node (lf 68723839311917) (lf 9298023803242437673012) (lf 68723839311917) (lf 68723839311917)) (node (lf 12913153246644708950046) (lf 9445363544462503018504) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 68727329366109) (lf 7305703374689027883040) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 286727) (lf 139104664395965) (lf 936836689329520672) (lf 286727)) (node (lf 1008911880453062808) (lf 6346382606463792283672) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100905971885) (lf 8265105220901695832128) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010280529) (lf 8117261021547782684680) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 10470137988) (lf 3293443) (lf 8707854091473201627184) (lf 10470137988)) (node (lf 1342130966965354530) (lf 8264898035527627112476) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14228717700) (lf 846775145363636232) (lf 14228717700) (lf 14228717700)) (node (lf 16175112361) (lf 7674512144379207122956) (lf 16175112361) (lf 16175112361))) (node (node (lf 10671546515) (lf 3408183) (lf 10671546515) (lf 10671546515)) (node (lf 91882494649641645491191848) (lf 7084333443002902364200) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15034097864) (lf 1112485875318915098) (lf 15034097864) (lf 15034097864)) (node (lf 1144046262788374758) (lf 1152998479011446796) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 51131384569877) (lf 3260781) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362543129) (lf 9298023798844391161900) (lf 4362543129) (lf 4362543129)) (node (lf 6107586587) (lf 1062952878165819452) (lf 6107586587) (lf 6107586587)) (node (lf 16712114405) (lf 6493992588950267789338) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 2483101701) (lf 1153061709118619886) (lf 7674638258362913259556) (lf 2483101701)) (node (lf 125905692565667) (lf 7822194189957278826520) (lf 125905692565667) (lf 125905692565667)) (node (lf 96114251527134608856825886) (lf 8486511190180933402696) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 7305649318299359805448) (lf 15504023779) (lf 15504023779))) (node (node (lf 3288604681) (lf 3326221) (lf 9445669817824467091516) (lf 3288604681)) (node (lf 33538393350157) (lf 7084387479601361141788) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 1153019920025387016) (lf 1646665) (lf 1646665)) (node (lf 8255299691) (lf 6051252709085342334988) (lf 8255299691) (lf 8255299691))) (node (node (lf 88520954929289) (lf 3506497) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466419) (lf 8412553059507934543912) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 846764694902824992) (lf 64327672078421) (lf 64327672078421)) (node (lf 13577380161132188794928) (lf 7674566191972782178324) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 103914654638221) (lf 3391859) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228358203) (lf 9371909854331165917228) (lf 4228358203) (lf 4228358203)) (node (lf 105180088500219139439820828) (lf 990906273405468723) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023639) (lf 8707709964190497603610) (lf 2023639) (lf 2023639)))) (node (node (node (lf 2617319431) (lf 70926889590849) (lf 936838888352776228) (lf 2617319431)) (node (lf 11745419399) (lf 8412553050711841521688) (lf 11745419399) (lf 11745419399)) (node (lf 35737953509409) (lf 9150666042126304673878) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443613413) (lf 7674692286165279014920) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161191059) (lf 3277083) (lf 1153030364848652358) (lf 14161191059)) (node (lf 130304812884109) (lf 9371909845535072895004) (lf 130304812884109) (lf 130304812884109)) (node (lf 745549) (lf 891789700019830796) (lf 745549) (lf 745549)) (node (lf 110016824881924623630630956) (lf 8707601870102859120652) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 50031738707987) (lf 3211601) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447573) (lf 9150539916047970631720) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 891811143516471332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132507057660081) (lf 9445525680646158417940) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521357615255) (lf 3342721) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026781) (lf 9150593962542034059310) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520860) (lf 5460866824533992112136) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114816747) (lf 8707854079378573721626) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2751668233) (lf 141304224686273) (lf 9445579739234849751088) (lf 2751668233)) (node (lf 11342766217) (lf 9371909843336049639448) (lf 11342766217) (lf 11342766217)) (node (lf 141300197728417) (lf 98418102820912) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040911015) (lf 9445669789237164769288) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670547) (lf 3162411) (lf 1062970465587003480) (lf 117108525670547)) (node (lf 16040583343) (lf 9371720695450234617886) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 806232304161914900) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 8781496932788888633356) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477275) (lf 3244383) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023609) (lf 6862999537914772619308) (lf 2023609) (lf 2023609)) (node (lf 66526963769417) (lf 1062947930162167856) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023635) (lf 8781587009179482718228) (lf 2023635) (lf 2023635))) (node (node (lf 6510092321) (lf 1116985074618228776) (lf 6510092321) (lf 6510092321)) (node (lf 68723570810909) (lf 8855446060660679245876) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321753) (lf 6493920521460625080328) (lf 6510321753) (lf 6510321753)) (node (lf 114852675792889672658419772) (lf 8707655924293503942688) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 548899) (lf 9445872513900345000124) (lf 9445669802431304302624) (lf 548899)) (node (lf 11208532131) (lf 7822122132363240767512) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697964) (lf 9298167925027583557696) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 106390194929469984315408416) (lf 6051252706886319079432) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 11745353863) (lf 3383707) (lf 9445795912016963928112) (lf 11745353863)) (node (lf 4094042157) (lf 6641602571436743295004) (lf 4094042157) (lf 4094042157)) (node (lf 1630279) (lf 891787500996575240) (lf 1630279) (lf 1630279)) (node (lf 16712081609) (lf 8781316788803793485836) (lf 16712081609) (lf 16712081609))) (node (node (lf 14429642887) (lf 3391803) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783081) (lf 7084360464600666636328) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839151123) (lf 891811142845382682) (lf 5839151123) (lf 5839151123)) (node (lf 1974385) (lf 8781713105571002810380) (lf 1974385) (lf 1974385))) (node (node (lf 88521223397517) (lf 3211631) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 8412616112101741101100) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 1153057306910392380) (lf 14832853147) (lf 14832853147)) (node (lf 16980549845) (lf 6936768489915630878746) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 9463472261) (lf 1148555360443678910) (lf 8781442902787499622436) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 9150359763266782461976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 9298239987019668127816) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 8707601867903835865096) (lf 1876069) (lf 1876069))) (node (node (lf 1225005489071423496) (lf 3391763) (lf 1153024867290513468) (lf 1225005489071423496)) (node (lf 59927477723173) (lf 9150422815860589019164) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933703852041) (lf 1112473779751305228) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726115) (lf 7674566187574735667212) (lf 15906726115) (lf 15906726115))) (node (node (lf 101715631349897) (lf 3211591) (lf 101715631349897) (lf 101715631349897)) (node (lf 417811) (lf 9371783751342576058408) (lf 417811) (lf 417811)) (node (lf 14295916693) (lf 891811143248035872) (lf 14295916693) (lf 14295916693)) (node (lf 132507192107185) (lf 8781370836397368541204) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506572181645) (lf 3408249) (lf 121506572181645) (lf 121506572181645)) (node (lf 8254873627) (lf 8855473077860397006892) (lf 8254873627) (lf 8254873627)) (node (lf 105181121531399715324264476) (lf 1062963868517138483) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 13872528070710259286072) (lf 891797394520850458) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 1122439) (lf 70926621089857) (lf 9445669804630327558180) (lf 1122439)) (node (lf 22542605918217) (lf 8855301930079440338968) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788228421268288176160) (lf 9298194964217533874272) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876133) (lf 8781496930589865377800) (lf 1876133) (lf 1876133))) (node (node (lf 1220629) (lf 3178785) (lf 8781713137456840015942) (lf 1220629)) (node (lf 1062952877965025420) (lf 9150666010240467468316) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 745539) (lf 936825696293617676) (lf 745539) (lf 745539)) (node (lf 110016824881924623227781164) (lf 7305703363693911605260) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10404369013426366930962) (lf 3342673) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 6936804533563976614036) (lf 9150593959243499175976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882133) (lf 1062947929356861476) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303419117745) (lf 8117414150532183326740) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12819112095) (lf 1008889885857701912) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860085) (lf 7084387492795500675124) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510272591) (lf 6493884492663606050824) (lf 6510272591) (lf 6510272591)) (node (lf 16846119099) (lf 6936714450018637217824) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 92919001325701) (lf 141303956119745) (lf 8707755012281399296048) (lf 92919001325701)) (node (lf 101716168319113) (lf 9298167903037351002136) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197630113) (lf 1112466082901360648) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175128805) (lf 1152996279988191240) (lf 16175128805) (lf 16175128805))) (node (node (lf 6641530511650192507012) (lf 3309867) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 8855446048566051340318) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731143) (lf 891811142442729492) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897071) (lf 8117459182130410602508) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 51129237069845) (lf 3342687) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564839) (lf 8264952087519248678956) (lf 1564839) (lf 1564839)) (node (lf 103972048137830297584173128) (lf 1153019922709741616) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1859795) (lf 8781641052375011262484) (lf 1859795) (lf 1859795))) (node (node (lf 123705863954589) (lf 864785690951942188) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899516968988) (lf 8855473082258443518004) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510288977) (lf 666607517547266056) (lf 6510288977) (lf 6510288977)) (node (lf 141304224768189) (lf 7674692299359418548256) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 1153009474127724576) (lf 1335429)) (node (lf 29139809902627) (lf 9297861658262689251352) (lf 29139809902627) (lf 29139809902627)) (node (lf 9298023808193998979228) (lf 9372026958916594040896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345375905) (lf 7674566185375712411656) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1425566) (lf 3260681) (lf 8117459208518689669180) (lf 1425566)) (node (lf 3020201997) (lf 8264916049926136627228) (lf 3020201997) (lf 3020201997)) (node (lf 98531217785703672605851654) (lf 98415418212360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664420122792) (lf 6936669403027247153164) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 48930482233365) (lf 3244349) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030833321) (lf 8855247895680004816936) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916691) (lf 1112503467505221658) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202577) (lf 6493947549655459119124) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 103914386186389) (lf 3309935) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526441) (lf 7896161321232462676012) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 1112503470458011718) (lf 1810525) (lf 1810525)) (node (lf 16443416757) (lf 8117360110635189665818) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 10000375941) (lf 70927023841345) (lf 846766895805202468) (lf 10000375941)) (node (lf 8412526040113757855876) (lf 7084360455804573614104) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819226783) (lf 9150593983432754987092) (lf 12819226783) (lf 12819226783)) (node (lf 1603340847750594596) (lf 7305703361494888349704) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 1543675923) (lf 3227925) (lf 9445795918614033694780) (lf 1543675923)) (node (lf 97318390243469) (lf 8855301932278463594524) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399367) (lf 1112477078286237708) (lf 14027399367) (lf 14027399367)) (node (lf 1126030764565946594) (lf 8781370831999322030092) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 828746454143238280) (lf 3342663) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466515) (lf 9150449844055423057960) (lf 1466515) (lf 1466515)) (node (lf 16443416725) (lf 936836691409895456) (lf 16443416725) (lf 16443416725)) (node (lf 141303419363537) (lf 8781388850795878055956) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8117414157133615939732) (lf 3187075) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001394393243) (lf 9298276000423524368428) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733455517) (lf 1071971072536854608) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615707) (lf 9445624763136495632410) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1237127) (lf 141304359002353) (lf 8781641061171104284708) (lf 1237127)) (node (lf 10920688686960707141640) (lf 8265096191712208519192) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 106115691421857) (lf 9298276029010826690656) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 8117459179931387346952) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 3195173) (lf 1071971067906162768) (lf 46732801155093)) (node (lf 7449485359) (lf 9372062967922403770396) (lf 7449485359) (lf 7449485359)) (node (lf 1925339) (lf 990890333708189708) (lf 1925339) (lf 1925339)) (node (lf 132507057823917) (lf 8707655913298387664908) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 837756402579759250) (lf 3178845) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9002857884217955877012) (lf 9298239969427482083368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 1112492473865175088) (lf 53332287348761) (lf 53332287348761)) (node (lf 111830139851395718072385586) (lf 7674737328758622568468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 864776894858919964) (lf 1318945) (lf 1318945)) (node (lf 35738221977645) (lf 9297996781644673400884) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510207007) (lf 630578720528236552) (lf 6510207007) (lf 6510207007)) (node (lf 68727731888189) (lf 8117306070738196004896) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 900812293645844612) (lf 9482770506747171569856) (lf 8117504237917893689392) (lf 900812293645844612)) (node (lf 12416589993) (lf 9372026936926361485336) (lf 12416589993) (lf 12416589993)) (node (lf 9445602264933595480224) (lf 720650710592782344) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16712081639) (lf 8781713103371979554824) (lf 16712081639) (lf 16712081639))) (node (node (lf 7822230220957683957892) (lf 3522863) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 6862963506918730334248) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583965263) (lf 1062947928283119636) (lf 7583965263) (lf 7583965263)) (node (lf 69826438291503) (lf 936825694213242892) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143888187405) (lf 3391845) (lf 18143888187405) (lf 18143888187405)) (node (lf 2023591) (lf 7084387488397454164012) (lf 2023591) (lf 2023591)) (node (lf 1794139) (lf 936852081955274803) (lf 1794139) (lf 1794139)) (node (lf 8121131109) (lf 6936696432321592819738) (lf 8121131109) (lf 8121131109))) (node (node (lf 123705863938201) (lf 1144008871808360492) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021037) (lf 8265006138411358617658) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510223393) (lf 9445399573259522048008) (lf 6510223393) (lf 6510223393)) (node (lf 141304224719085) (lf 8781496943784004911136) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 286725) (lf 141304224522429) (lf 8707755003485306273824) (lf 286725)) (node (lf 8265006124671624773784) (lf 1144037459110920259) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472877) (lf 9372026955618059157562) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010313297) (lf 7305604282303086018568) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 3020136461) (lf 3195139) (lf 1062946276331159600) (lf 3020136461)) (node (lf 1342104577880981538) (lf 6641584557038233780252) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 811075) (lf 1112479277041090568) (lf 811075) (lf 811075)) (node (lf 15503794345) (lf 6493920523659648335884) (lf 15503794345) (lf 15503794345))) (node (node (lf 10671562903) (lf 3424565) (lf 10671562903) (lf 10671562903)) (node (lf 4362477609) (lf 9297933724652820332584) (lf 4362477609) (lf 4362477609)) (node (lf 101553901350691461298487368) (lf 1112477079225761818) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192058031) (lf 990868890010189836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51131384602653) (lf 3178861) (lf 51131384602653) (lf 51131384602653)) (node (lf 3825639465) (lf 8265006130714777223212) (lf 3825639465) (lf 3825639465)) (node (lf 745555) (lf 135802303217724) (lf 745555) (lf 745555)) (node (lf 7852564533) (lf 8707583863400931000346) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1089541) (lf 141304358985919) (lf 9445795903220870905888) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 7822176175558769311768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341807) (lf 8486466154184659615816) (lf 4228341807) (lf 4228341807)) (node (lf 140752589553824) (lf 9445453616455050592264) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 3288604685) (lf 3244301) (lf 8117504244514963456060) (lf 3288604685)) (node (lf 33538393350181) (lf 8855247889082935050268) (lf 33538393350181) (lf 33538393350181)) (node (lf 126457260597382) (lf 1112518859460280328) (lf 126457260597382) (lf 126457260597382)) (node (lf 1925227) (lf 8707556834106585333772) (lf 1925227) (lf 1925227))) (node (node (lf 84628054252200188107210760) (lf 3375425) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1080969475564880044) (lf 7822257249148155150376) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1744981) (lf 806234503990509600) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 6493974571253223391252) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88521223348365) (lf 3482023) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622809) (lf 8412679162496524402732) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 114361222496336) (lf 68725987057693) (lf 68725987057693)) (node (lf 2040055) (lf 7674692296060883664922) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1351813) (lf 70927023743041) (lf 7674737337554715590692) (lf 1351813)) (node (lf 15503532199) (lf 8486313005409049673752) (lf 15503532199) (lf 15503532199)) (node (lf 35738221944865) (lf 9150593984532266614870) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906676963) (lf 8781442887394336833544) (lf 15906676963) (lf 15906676963))) (node (node (lf 82814444134824463330082835) (lf 3162395) (lf 8781587036667273412678) (lf 82814444134824463330082835)) (node (lf 103915460010125) (lf 8855392004271011168284) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 1112492471449255948) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930637) (lf 7674584201973245181964) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 32437539397651) (lf 3293515) (lf 32437539397651) (lf 32437539397651)) (node (lf 93091568025198314593337380) (lf 9150485872852442087464) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1112518861070893088) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177905) (lf 8117360107336654782484) (lf 16175177905) (lf 16175177905))) (node (node (lf 34636831121435) (lf 3539325) (lf 34636831121435) (lf 34636831121435)) (node (lf 1548349) (lf 7896107279136445759534) (lf 1548349) (lf 1548349)) (node (lf 139103053717661) (lf 1071977669606621276) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599019) (lf 9445669799132769419290) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1122313) (lf 141304224751841) (lf 8117414165925346115632) (lf 1122313)) (node (lf 11342766245) (lf 8855401009271242670104) (lf 11342766245) (lf 11342766245)) (node (lf 106115557171361) (lf 9372063014101892137072) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911075) (lf 8117504215927661133832) (lf 16040911075) (lf 16040911075))) (node (node (lf 83418980840614172431630340) (lf 3408169) (lf 8781713142954398154832) (lf 83418980840614172431630340)) (node (lf 12819243183) (lf 9297915704756752678942) (lf 12819243183) (lf 12819243183)) (node (lf 7315628109) (lf 1153019920293822476) (lf 7315628109) (lf 7315628109)) (node (lf 1135039063399415980) (lf 846753701665669132) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1286173) (lf 3342685) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 7084333445201925619756) (lf 1564857) (lf 1564857)) (node (lf 66526963769429) (lf 98418102566960) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007219) (lf 936830092259754004) (lf 2007219) (lf 2007219))) (node (node (lf 6509830175) (lf 810740296400142376) (lf 6509830175) (lf 6509830175)) (node (lf 68723839311901) (lf 8855337974269622157364) (lf 68723839311901) (lf 68723839311901)) (node (lf 12913288357932333383710) (lf 5682263782215928414216) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 68727329366077) (lf 7674638256163890004000) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 548871) (lf 139104127525053) (lf 8117504229121800667168) (lf 548871)) (node (lf 1335331) (lf 6641530511643681980440) (lf 1335331) (lf 1335331)) (node (lf 139100905971869) (lf 8855401031261475225664) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332287299617) (lf 8707556831907562078216) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11543879812) (lf 3318163) (lf 8781641067768174051376) (lf 11543879812)) (node (lf 1342130966965370914) (lf 8855193845887406506012) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 15302459524) (lf 1112492471180820488) (lf 15302459524) (lf 15302459524)) (node (lf 16711983305) (lf 666609716570521612) (lf 16711983305) (lf 16711983305))) (node (node (lf 14429642899) (lf 3424567) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526761) (lf 9297942731852075089960) (lf 97318524526761) (lf 97318524526761)) (node (lf 16107839688) (lf 846761396367941658) (lf 16107839688) (lf 16107839688)) (node (lf 1080995317913796782) (lf 8707854071681992327180) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 51131384569869) (lf 3309933) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120705081) (lf 9371810775139363586092) (lf 8120705081) (lf 8120705081)) (node (lf 8255135771) (lf 1112518862949941308) (lf 8255135771) (lf 8255135771)) (node (lf 16712114389) (lf 6936714446720102334490) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1409392645) (lf 9445881521099734106302) (lf 792723700276658212) (lf 1409392645)) (node (lf 95119098552453) (lf 7895981166252251250712) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575611) (lf 8855446071655795523656) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 7674584199774221926408) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436088329) (lf 3408145) (lf 990895278289256508) (lf 5436088329)) (node (lf 59927477755949) (lf 7822257242551085383708) (lf 59927477755949) (lf 59927477755949)) (node (lf 48933703852103) (lf 1153057303420731400) (lf 48933703852103) (lf 48933703852103)) (node (lf 909419) (lf 6493974566855176880140) (lf 909419) (lf 909419))) (node (node (lf 88520954912905) (lf 3522881) (lf 88520954912905) (lf 88520954912905)) (node (lf 434227) (lf 8855274917277769089064) (lf 434227) (lf 434227)) (node (lf 51133264076821) (lf 846775146974248992) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194349) (lf 720657310145576980) (lf 16175194349) (lf 16175194349))) (node (node (lf 121506840682637) (lf 3539315) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094124059) (lf 8855446056262632734764) (lf 4094124059) (lf 4094124059)) (node (lf 105181121531399715726983196) (lf 990906279244038224) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2039929) (lf 8781496940485470027802) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764803079) (lf 70926889525345) (lf 8117504231320823922724) (lf 4764803079)) (node (lf 15503581351) (lf 7822284261949826400280) (lf 15503581351) (lf 15503581351)) (node (lf 70922862469153) (lf 9372026971011221946454) (lf 70922862469153) (lf 70922862469153)) (node (lf 1941733) (lf 846751502642413576) (lf 1941733) (lf 1941733))) (node (node (lf 10403111059) (lf 3293467) (lf 8707854103567829532742) (lf 10403111059)) (node (lf 846773498580074636) (lf 8855446047466539712540) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 876621) (lf 1112497969007476748) (lf 876621) (lf 876621)) (node (lf 110016382146554406048989228) (lf 8781388846397831544844) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10404224882845128286226) (lf 3244369) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716973625493) (lf 8265105207707556298792) (lf 101716973625493) (lf 101716973625493)) (node (lf 135254360244374) (lf 936847139790258212) (lf 135254360244374) (lf 135254360244374)) (node (lf 17248952529) (lf 7305757411287486660628) (lf 17248952529) (lf 17248952529))) (node (node (lf 10805829787) (lf 774702703288090648) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311931) (lf 9298167915131978907694) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763703452) (lf 5682227753418909384712) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114816731) (lf 8781641055673546145818) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4899282953) (lf 141304224555201) (lf 7674737344151785357360) (lf 4899282953)) (node (lf 101716705222821) (lf 8412724187497681911832) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115288670369) (lf 630578718045208584) (lf 106115288670369) (lf 106115288670369)) (node (lf 15503777959) (lf 990866690986934280) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525703317) (lf 3195179) (lf 1153042459476590680) (lf 117108525703317)) (node (lf 1071961176731410598) (lf 7084360459103108497438) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 663631) (lf 806241100255068180) (lf 663631) (lf 663631)) (node (lf 62129856929895) (lf 9445579719443640451084) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 51129505521691) (lf 3277151) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564851) (lf 7084360466799689891884) (lf 1564851) (lf 1564851)) (node (lf 53332287234073) (lf 1112518862144634928) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056419) (lf 9445669795834234535956) (lf 2056419) (lf 2056419))) (node (node (lf 87046201075363972919820312) (lf 1134999473396146216) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723570745373) (lf 9150593965840568942644) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321745) (lf 6936642379230459625480) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792889672658288700) (lf 8781442900588476366880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 9518817198302440767492) (lf 9445872513899808129212) (lf 990879885126467616) (lf 9518817198302440767492)) (node (lf 15235063971) (lf 7895909108658213191704) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697948) (lf 9371954901322555981888) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345474257) (lf 6493974564656153624584) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11678236806) (lf 3178761) (lf 9445804919216218685488) (lf 11678236806)) (node (lf 3288702989) (lf 6862963500321660567580) (lf 3288702989) (lf 3288702989)) (node (lf 56630687899719) (lf 1112497968739041288) (lf 56630687899719) (lf 56630687899719)) (node (lf 16174882985) (lf 9445399575458545303564) (lf 16174882985) (lf 16174882985))) (node (node (lf 1253401) (lf 3440955) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 7379508369780556333096) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107586579) (lf 936833390257528858) (lf 6107586579) (lf 6107586579)) (node (lf 70926084202605) (lf 9445795892225754628108) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 103914654638235) (lf 3244399) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622761) (lf 8855337969871575646252) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 936857579513495603) (lf 14698569883) (lf 14698569883)) (node (lf 16980549813) (lf 7305703371390492999706) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10000343173) (lf 2105473) (lf 9445525689442251440164) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 9371720692151699734552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 9372026963314640552008) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520101) (lf 8781388844198808289288) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1225023081257467912) (lf 3522835) (lf 8707854098070271393852) (lf 1225023081257467912)) (node (lf 59926403915789) (lf 9297996768450533867548) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399367) (lf 720652909616037900) (lf 14027399367) (lf 14027399367)) (node (lf 16846266603) (lf 720652912099065868) (lf 16846266603) (lf 16846266603))) (node (node (lf 6789122479188201341064) (lf 3227975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482931) (lf 7379562412976084877352) (lf 1482931) (lf 1482931)) (node (lf 16443482325) (lf 1112497970349654048) (lf 16443482325) (lf 16443482325)) (node (lf 17248952559) (lf 6936714443421567451156) (lf 17248952559) (lf 17248952559))) (node (node (lf 121508719730837) (lf 3424633) (lf 121508719730837) (lf 121508719730837)) (node (lf 94905178124558541550665754) (lf 9150666019036560490540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 1062963873282097232) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018041) (lf 8117459189826991996954) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 10134560903) (lf 70926620958785) (lf 990882084149723172) (lf 10134560903)) (node (lf 26940786647049) (lf 7896107267041817853976) (lf 26940786647049) (lf 26940786647049)) (node (lf 96718788228421268019740704) (lf 9150666047623862812768) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443613413) (lf 9445579717244617195528) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801122323) (lf 3211553) (lf 9445795924111591833670) (lf 46732801122323)) (node (lf 1062952877763625100) (lf 9298239962830412316700) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 876611) (lf 1112503466565697548) (lf 876611) (lf 876611)) (node (lf 139104127639781) (lf 7674638245168773726220) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 87421711769747) (lf 3178841) (lf 87421711769747) (lf 87421711769747)) (node (lf 9002857885867424759972) (lf 9298167911833444024360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603545) (lf 1071955128611618852) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445818464107209818288) (lf 8707709960891962720276) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671579287) (lf 756690503801831452) (lf 10671579287) (lf 10671579287)) (node (lf 33539064438813) (lf 7379535397975390371892) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523620439) (lf 6936606350433440595976) (lf 8523620439) (lf 8523620439)) (node (lf 2072701) (lf 7305649331493499338784) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110512261243017) (lf 141303419248833) (lf 8781541988576371720240) (lf 110512261243017)) (node (lf 12416524453) (lf 9371954879332323426328) (lf 12416524453) (lf 12416524453)) (node (lf 7121298999747529801888) (lf 806225706286743560) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16711999717) (lf 8707854069482969071624) (lf 16711999717) (lf 16711999717))) (node (node (lf 7822122132367603810436) (lf 3326251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 9298167906335885885470) (lf 3288719401) (lf 3288719401)) (node (lf 909391) (lf 936847138716516372) (lf 909391) (lf 909391)) (node (lf 69826572574767) (lf 8707754992490189996044) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 33537051025421) (lf 3440993) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564823) (lf 8855247897879028072492) (lf 1564823) (lf 1564823)) (node (lf 103971162662587912732344344) (lf 1153057306105086000) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1859763) (lf 8781713109969049321492) (lf 1859763) (lf 1859763))) (node (node (lf 123705863954585) (lf 1008900880973979692) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187757) (lf 9150666023434607001652) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838169) (lf 8117233999950018412552) (lf 8657838169) (lf 8657838169)) (node (lf 139105067180253) (lf 846764696781946912) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1204359) (lf 8658083951) (lf 8707854082677108604960) (lf 1204359)) (node (lf 55528894275619) (lf 9371648634557661675544) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362592315) (lf 9298276011418640646208) (lf 4362592315) (lf 4362592315)) (node (lf 140752589652176) (lf 720650713075810312) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 11678236806) (lf 3293449) (lf 8707755018878469062716) (lf 11678236806)) (node (lf 7315234853) (lf 8855211860285916020764) (lf 7315234853) (lf 7315234853)) (node (lf 98531217821735768159698950) (lf 135798813556744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080990369708572840) (lf 7305604284502109274124) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 48929945329673) (lf 3277117) (lf 48929945329673) (lf 48929945329673)) (node (lf 132504104607913) (lf 9150395800859894513704) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698602707) (lf 990890334647713818) (lf 14698602707) (lf 14698602707)) (node (lf 70926084202545) (lf 6936669407425293664276) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 121506572230805) (lf 3342703) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526425) (lf 8265096202707324796972) (lf 12953526425) (lf 12953526425)) (node (lf 53332555817045) (lf 990900781685899334) (lf 53332555817045) (lf 53332555817045)) (node (lf 991351) (lf 8707655920994969059354) (lf 991351) (lf 991351)))) (node (node (node (lf 11074117765) (lf 70927023808625) (lf 8117414159328276348964) (lf 11074117765)) (node (lf 3154452519) (lf 7379508360984463310872) (lf 3154452519) (lf 3154452519)) (node (lf 17114325167) (lf 9371954912317672259668) (lf 17114325167) (lf 17114325167)) (node (lf 1603345246266892324) (lf 7674638242969750470664) (lf 1603345246266892324) (lf 1603345246266892324))) (node (node (lf 1812111379) (lf 3277077) (lf 9445804925813288452156) (lf 1812111379)) (node (lf 130304007577765) (lf 9298023790048298139676) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 806234502648332300) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 9445453618654073847820) (lf 1941613) (lf 1941613))) (node (node (lf 828750302635278472) (lf 3162443) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482805) (lf 9298023796645367906344) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 1112503467907874848) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363505) (lf 6936768486617095995412) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8117414157133615939724) (lf 3219847) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 855787295844221082) (lf 9372062976718496792620) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053766813) (lf 1112519963803762768) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 936833390794637338) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1368199) (lf 141304358969537) (lf 8781713118765142343716) (lf 1368199)) (node (lf 10920724719606218145800) (lf 8855392002071987912728) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115691323553) (lf 9372063005305799114848) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365639) (lf 8707754990291166740488) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 46732801187861) (lf 3227941) (lf 1153035862406791248) (lf 46732801187861)) (node (lf 7449468967) (lf 9372080982320913285148) (lf 7449468967) (lf 7449468967)) (node (lf 1917146) (lf 1062947927746248716) (lf 1917146) (lf 1917146)) (node (lf 139104396091565) (lf 8781442889593360089100) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 981871590655615122) (lf 3195229) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516153) (lf 9372026945722454507560) (lf 516153) (lf 516153)) (node (lf 66526426882121) (lf 891811144321777712) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023669) (lf 8117459186528457113620) (lf 2023669) (lf 2023669))) (node (node (lf 2214846493) (lf 900805692213452828) (lf 2214846493) (lf 2214846493)) (node (lf 35738221977629) (lf 7822284277342989189172) (lf 35738221977629) (lf 35738221977629)) (node (lf 8523620383) (lf 8117197971152999383048) (lf 8523620383) (lf 8523620383)) (node (lf 70926889492573) (lf 8707601881097975398432) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 7379454317793297612932) (lf 9482770506746634698944) (lf 8707800048277673082928) (lf 7379454317793297612932)) (node (lf 11879653513) (lf 7895918118056491204636) (lf 11879653513) (lf 11879653513)) (node (lf 9445602264933327044768) (lf 806232303356608520) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16175128777) (lf 9445795890026731372552) (lf 16175128777) (lf 16175128777))) (node (node (lf 7822230220957885309060) (lf 3178801) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7583703087) (lf 7084324435803647606824) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 1153019920830693396) (lf 7583965261) (lf 7583965261)) (node (lf 110621361578709332567834702) (lf 8117504218126684389388) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 33537319477269) (lf 3424613) (lf 33537319477269) (lf 33537319477269)) (node (lf 2023575) (lf 7379535393577343860780) (lf 2023575) (lf 2023575)) (node (lf 761947) (lf 936852088599216188) (lf 761947) (lf 761947)) (node (lf 8121131061) (lf 7305631313796454940698) (lf 8121131061) (lf 8121131061))) (node (node (lf 123708011454621) (lf 837768491234181172) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100906021021) (lf 8855301948771138011194) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838113) (lf 5903651732698609958920) (lf 8657838113) (lf 8657838113)) (node (lf 141304224719069) (lf 9445579730438756728864) (lf 141304224719069) (lf 141304224719069)))))) (node (node (node (node (node (lf 548869) (lf 139104664527069) (lf 8781541979780278698016) (lf 548869)) (node (lf 1008911880453079196) (lf 1144046255204073539) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139101174472861) (lf 8265042170506912530496) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332555735073) (lf 7674539163777948139528) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 9887797121271134789636) (lf 3227907) (lf 1071953475720118320) (lf 9887797121271134789636)) (node (lf 1342130966160048162) (lf 6862945485923151052828) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15369674953) (lf 806241099449761800) (lf 15369674953) (lf 15369674953)) (node (lf 16712081637) (lf 6936642381429482881036) (lf 16712081637) (lf 16712081637))) (node (node (lf 10268893319) (lf 3473717) (lf 10268893319) (lf 10268893319)) (node (lf 7583703081) (lf 9371720700947792756776) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353737) (lf 806234503587856410) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735727) (lf 1062926485121859596) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 33537050976269) (lf 3195245) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639541) (lf 8855301941074556616748) (lf 8120639541) (lf 8120639541)) (node (lf 1007707) (lf 990895284127760444) (lf 1007707) (lf 1007707)) (node (lf 7852433461) (lf 8781370839695903424538) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 872488965) (lf 141304358887615) (lf 6936768495413189017636) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 6641602569237720039448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 8855401035659521736776) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214430625952) (lf 6493992579054663139336) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 5436088333) (lf 3260685) (lf 8707800054874742849596) (lf 5436088333)) (node (lf 26941055082509) (lf 9297969746852769595420) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789254) (lf 1071955126732570632) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449976939) (lf 8781343810401557757964) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520954929301) (lf 3408193) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080969475564880040) (lf 7896044225443127574568) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 51133264076883) (lf 806241101060374560) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926083956785) (lf 6936696429023057936404) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 103914654638229) (lf 3539313) (lf 103914654638229) (lf 103914654638229)) (node (lf 9150449853405299277976) (lf 8855401020266358947884) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718556701) (lf 114357195964496) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089207) (lf 846761398247063578) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1105927) (lf 70927023611969) (lf 8117459195324550135844) (lf 1105927)) (node (lf 11745419427) (lf 8855247886883911794712) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567473) (lf 9298167937122211463254) (lf 70922862567473) (lf 70922862567473)) (node (lf 130307497681061) (lf 9445525674049088651272) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10134659219) (lf 3195163) (lf 9445669823322025230406) (lf 10134659219)) (node (lf 130304812884133) (lf 8265105201110486532124) (lf 130304812884133) (lf 130304812884133)) (node (lf 647245) (lf 891789696731340812) (lf 647245) (lf 647245)) (node (lf 68726792429645) (lf 738667310608580620) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 50031738724379) (lf 3342667) (lf 50031738724379) (lf 50031738724379)) (node (lf 93091568025198314593337364) (lf 7896161319033439420456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135254360342726) (lf 806241101328810020) (lf 135254360342726) (lf 135254360342726)) (node (lf 141303419347153) (lf 8707655917696434176020) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2214846491) (lf 3359103) (lf 2214846491) (lf 2214846491)) (node (lf 35738222026805) (lf 8855401021365870575662) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520916) (lf 1153042462899437660) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599003) (lf 990876586591584282) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4899020807) (lf 141304224751809) (lf 8707709976285125509168) (lf 4899020807)) (node (lf 97318121824393) (lf 9150548914451132366872) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557105825) (lf 9372081028500401651824) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007367) (lf 8707800026287440527368) (lf 15504007367) (lf 15504007367))) (node (node (lf 83418980840616371454885892) (lf 3424553) (lf 9445795929609149972560) (lf 83418980840616371454885892)) (node (lf 16040468655) (lf 7895981169550786134046) (lf 16040468655) (lf 16040468655)) (node (lf 6241755149) (lf 1153057303689166860) (lf 6241755149) (lf 6241755149)) (node (lf 1135037413930598572) (lf 8117414146134136815628) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 18143888236565) (lf 3162463) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515687) (lf 8855220876281263800364) (lf 1515687) (lf 1515687)) (node (lf 53332287332377) (lf 990890336124108848) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056439) (lf 8117504222524730900500) (lf 2056439) (lf 2056439))) (node (node (lf 6509830173) (lf 837761894164414504) (lf 6509830173) (lf 6509830173)) (node (lf 33538661785629) (lf 8265105214304626065460) (lf 33538661785629) (lf 33538661785629)) (node (lf 12913288357932064948254) (lf 5903624711100845686792) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 68726792364093) (lf 792721501253402656) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 286739) (lf 9445872513900345131228) (lf 8707800039481580060704) (lf 286739)) (node (lf 303139) (lf 7084252369413516525592) (lf 303139) (lf 303139)) (node (lf 139100905906333) (lf 8855446067257749012544) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010280481) (lf 8781343808202534502408) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 11544002701) (lf 3326211) (lf 9445723854422925869104) (lf 11544002701)) (node (lf 1417261) (lf 9150341751067296202780) (lf 1417261) (lf 1417261)) (node (lf 125358554284164) (lf 891787497708085256) (lf 125358554284164) (lf 125358554284164)) (node (lf 16711983273) (lf 8117234002149041668108) (lf 16711983273) (lf 16711983273))) (node (node (lf 10671546503) (lf 3522871) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783085) (lf 9371729708147047514152) (lf 106114751783085) (lf 106114751783085)) (node (lf 16107962577) (lf 846775146571595802) (lf 16107962577) (lf 16107962577)) (node (lf 1144046262788374702) (lf 8781641047976964751372) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 85837127663781805736280076) (lf 3342701) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8120639529) (lf 7896107278036934131756) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 1071960077420576828) (lf 14832853203) (lf 14832853203)) (node (lf 16712114357) (lf 7305649328194964455450) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 2483134469) (lf 1153061709118619838) (lf 8117360116132747804708) (lf 2483134469)) (node (lf 125906229469349) (lf 8264916047727113371672) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 9371954905720602493000) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 738665111585325064) (lf 15772442787) (lf 15772442787))) (node (node (lf 5436219401) (lf 3440913) (lf 1062952873400926268) (lf 5436219401)) (node (lf 59926672416781) (lf 8264979100320919928860) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453641) (lf 806225706555179020) (lf 44535120453641) (lf 44535120453641)) (node (lf 876643) (lf 6936696424625011425292) (lf 876643) (lf 876643))) (node (node (lf 101715631349909) (lf 3547567) (lf 101715631349909) (lf 101715631349909)) (node (lf 483379) (lf 9150422822457658785832) (lf 483379) (lf 483379)) (node (lf 14832804051) (lf 846764698862321696) (lf 14832804051) (lf 14832804051)) (node (lf 141303419363565) (lf 8117288049742616723476) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 121508719763613) (lf 3252619) (lf 121508719763613) (lf 121508719763613)) (node (lf 8254890043) (lf 9150593961442522431532) (lf 8254890043) (lf 8254890043)) (node (lf 105181121531399715726917660) (lf 990906275217506384) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 13872528070710259515480) (lf 9445579727140221845530) (lf 13872528070710259515480) (lf 13872528070710259515480)))) (node (node (node (lf 4764917767) (lf 70926889525313) (lf 8707800041680603316260) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 7896071238244798824472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241712) (lf 8855464099248444571744) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676901) (lf 8117414143935113560072) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161240211) (lf 3326235) (lf 8781641079862801956934) (lf 14161240211)) (node (lf 1062952877965025444) (lf 9150593952646429409308) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 745551) (lf 936825693676134412) (lf 745551) (lf 745551)) (node (lf 110016824881924623630434348) (lf 9445471633052583362572) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10404368998033204142098) (lf 3260753) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996881045) (lf 9150548923247225389096) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 1112503468176310308) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248952497) (lf 7674692292762348781588) (lf 17248952497) (lf 17248952497))) (node (node (lf 105014166282395) (lf 837753098071392280) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504365) (lf 9371954891426951331886) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232471708) (lf 5903588682303826657288) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17114816699) (lf 8781713113267584204826) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 79791760605869319544422404) (lf 141303956250849) (lf 891809489148756016) (lf 79791760605869319544422404)) (node (lf 97318121808009) (lf 8855446045267516456984) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197695665) (lf 806221308240166920) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 1062924286098604040) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117110136316053) (lf 3244331) (lf 8781713149551467921500) (lf 117110136316053)) (node (lf 1450033) (lf 7084387480700872769566) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 846775146168942612) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574827) (lf 7674737324360576057356) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 15944730714125) (lf 3293535) (lf 15944730714125) (lf 15944730714125)) (node (lf 1466535) (lf 7379508371979579588652) (lf 1466535) (lf 1466535)) (node (lf 66526963769369) (lf 1071955129416925232) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056403) (lf 990873288056700948) (lf 2056403) (lf 2056403))) (node (node (lf 88521357631641) (lf 783720897659125804) (lf 88521357631641) (lf 88521357631641)) (node (lf 95507501207548606221221916) (lf 9298167918430513791028) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8657838173) (lf 7305577260705321746440) (lf 8657838173) (lf 8657838173)) (node (lf 141304224768237) (lf 9445525687243228184608) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1106053) (lf 9335178535360133824700) (lf 1062937480238137376) (lf 1106053)) (node (lf 1017911383462019235) (lf 8264843990133075312664) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808194401632412) (lf 9150666030031676768320) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123709890896033) (lf 6936696422425988169736) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1294470) (lf 3211529) (lf 7674737350748855124028) (lf 1294470)) (node (lf 7315267629) (lf 7084324429206577840156) (lf 7315267629) (lf 7315267629)) (node (lf 98531217821735768226848834) (lf 936847137911209992) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16711753897) (lf 5903651734897633214476) (lf 16711753897) (lf 16711753897))) (node (node (lf 48929945346057) (lf 3522875) (lf 48929945346057) (lf 48929945346057)) (node (lf 132504104607919) (lf 8264952085320225423400) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 936847139119169562) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 9445804899425009385484) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 121506840682651) (lf 3260783) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622745) (lf 9150485875051465343020) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 936857586157355078) (lf 16846119067) (lf 16846119067)) (node (lf 16443547861) (lf 7674638252865355120666) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11074084997) (lf 70927023841401) (lf 7305757420083579682852) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 8264925054926368129048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325087) (lf 8265105231896812109908) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918501) (lf 9445471630853560107016) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1225023082331373576) (lf 3178773) (lf 8781641074365243818044) (lf 1225023082331373576)) (node (lf 59927477723149) (lf 7822284264148849655836) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646791) (lf 806232303625043980) (lf 1646791) (lf 1646791)) (node (lf 16040943843) (lf 8117288045344570212364) (lf 16040943843) (lf 16040943843))) (node (node (lf 720660063086346376) (lf 3260743) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1532083) (lf 7822284270745919422504) (lf 1532083) (lf 1532083)) (node (lf 14832803989) (lf 936836688792412192) (lf 14832803989) (lf 14832803989)) (node (lf 16175194321) (lf 7674584206371291693076) (lf 16175194321) (lf 16175194321))) (node (node (lf 121508719730829) (lf 3449251) (lf 121508719730829) (lf 121508719730829)) (node (lf 105016045559963) (lf 9298239971626505338924) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218715) (lf 1062963869255565392) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315284664) (lf 8707755000186771390490) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 11208302727) (lf 70926084087873) (lf 1062939679261392932) (lf 11208302727)) (node (lf 31338833158153) (lf 8855337958876459368472) (lf 31338833158153) (lf 31338833158153)) (node (lf 96718788228420168508112928) (lf 9298240000213807661152) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15906676901) (lf 7674737322161552801800) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004497941) (lf 3326241) (lf 990906273405534288) (lf 29139004497941)) (node (lf 8707709976289488437388) (lf 9372026939125384740892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 876635) (lf 98415686647820) (lf 876635) (lf 876635)) (node (lf 130307900350637) (lf 792710506137124876) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 102815008792731) (lf 3227993) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759956) (lf 9371954888128416448552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 1153019921904435236) (lf 53332287348809) (lf 53332287348809)) (node (lf 958563) (lf 8781496937186935144468) (lf 958563) (lf 958563))) (node (node (lf 12819095707) (lf 774704902311346204) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860077) (lf 8264979113515059462196) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510272543) (lf 7305541231908302716936) (lf 6510272543) (lf 6510272543)) (node (lf 68727732019293) (lf 7674584212968361459744) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 756688309476966532) (lf 9482770506747171700960) (lf 9445624775231123537968) (lf 756688309476966532)) (node (lf 11342749833) (lf 9150666008041444212760) (lf 11342749833) (lf 11342749833)) (node (lf 9445602264933595545776) (lf 806229004821676040) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504023753) (lf 8781641045777941495816) (lf 15504023753) (lf 15504023753))) (node (node (lf 7822230220957885309074) (lf 3359023) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695688745) (lf 6420241649148895789096) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 1112503467102568468) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 8781541968785162420236) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 51129237069837) (lf 3490145) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023615) (lf 9297969755648862617644) (lf 2023615) (lf 2023615)) (node (lf 103972048137830297584173080) (lf 891816092325429308) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 1728691) (lf 6051252716781923729434) (lf 1728691) (lf 1728691))) (node (node (lf 123708011454623) (lf 1080958476085649452) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472891) (lf 9298239976024551850036) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510288929) (lf 8707529810309797806088) (lf 6510288929) (lf 6510288929)) (node (lf 139105067180221) (lf 8117414157129253093408) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1335431) (lf 8658083903) (lf 8781641058972081029152) (lf 1335431)) (node (lf 55528894308389) (lf 6641584554839210524696) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 9372062987713613070400) (lf 4362592303) (lf 4362592303)) (node (lf 123709823778976) (lf 8117288043145546956808) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 2214699017) (lf 3326217) (lf 8781541995173441486908) (lf 2214699017)) (node (lf 4094009357) (lf 9297933718055750565916) (lf 4094009357) (lf 4094009357)) (node (lf 127008023060679) (lf 990890333439754248) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117019166727536808) (lf 7674539165976971395084) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 48932092846101) (lf 3326269) (lf 48932092846101) (lf 48932092846101)) (node (lf 864788446912544936) (lf 9297969753449839362088) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134419) (lf 1062947928685772826) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 7305604288900155785236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 103914386186381) (lf 3375473) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711688377) (lf 8855392013067104190508) (lf 16711688377) (lf 16711688377)) (node (lf 53332555816989) (lf 1062958375723958342) (lf 53332555816989) (lf 53332555816989)) (node (lf 1040503) (lf 8781442897289941483546) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1155205) (lf 70927023808609) (lf 8707709969688055742500) (lf 1155205)) (node (lf 6912548903) (lf 7896017195049270280216) (lf 6912548903) (lf 6912548903)) (node (lf 17114325151) (lf 9372026969911710318676) (lf 17114325151) (lf 17114325151)) (node (lf 15906676963) (lf 792708307113869320) (lf 15906676963) (lf 15906676963))) (node (node (lf 5570207763) (lf 3293461) (lf 936857580050448454) (lf 5570207763)) (node (lf 103915728511117) (lf 7896107269240841109532) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712329) (lf 806241099718197260) (lf 1712329) (lf 1712329)) (node (lf 62129722712165) (lf 6493992581253686394892) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 828750302635262088) (lf 3195211) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 31339638464533) (lf 9371810772940340330536) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 990890335050367008) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 7305703368091958116372) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8117414155484147122316) (lf 3375485) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1126004373065261234) (lf 9372080991117006307372) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218709) (lf 1153035865829670992) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833403) (lf 8117504225823265783834) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1630343) (lf 141304358904033) (lf 7305757426680649449520) (lf 1630343)) (node (lf 10920724719606218129416) (lf 9150539907251877609496) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 141300197744817) (lf 9372081019704308629600) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 8781541966586139164680) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 83417800140907063963435012) (lf 3309861) (lf 8707854109065387671632) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 6641584558137745408030) (lf 7449600047) (lf 7449600047)) (node (lf 6241787981) (lf 1112518859728715788) (lf 6241787981) (lf 6241787981)) (node (lf 139104127590573) (lf 9445525676248111906828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 981886983952629915) (lf 3244381) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466983) (lf 9298275998224501112872) (lf 466983) (lf 466983)) (node (lf 48934106505241) (lf 1112497971423395888) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056437) (lf 8707754996888236507156) (lf 2056437) (lf 2056437))) (node (node (lf 2214846489) (lf 1008892084880957468) (lf 2214846489) (lf 2214846489)) (node (lf 68723839311925) (lf 8265006135112823734324) (lf 68723839311925) (lf 68723839311925)) (node (lf 8523538463) (lf 8707493781512778776584) (lf 8523538463) (lf 8523538463)) (node (lf 70926889492541) (lf 8781388857392947822624) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 900812294652502150) (lf 9482770504547611443392) (lf 8781587024572645507120) (lf 900812294652502150)) (node (lf 12416524425) (lf 8264852999531353325596) (lf 12416524425) (lf 12416524425)) (node (lf 9445602263833815416992) (lf 720650715156185096) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16175128745) (lf 9445804897225986129928) (lf 16175128745) (lf 16175128745))) (node (node (lf 2080579607) (lf 3211569) (lf 2080579607) (lf 2080579607)) (node (lf 3288703017) (lf 7379472340983537303592) (lf 3288703017) (lf 3288703017)) (node (lf 6510223433) (lf 720660606197432346) (lf 6510223433) (lf 6510223433)) (node (lf 110620845065368920025317422) (lf 8707800028486463782924) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 51129505521685) (lf 3457381) (lf 51129505521685) (lf 51129505521685)) (node (lf 9076653869361316282518) (lf 8855274919476792344620) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869907) (lf 936852084572684348) (lf 6241869907) (lf 6241869907)) (node (lf 8389566565) (lf 7674566195271317061658) (lf 8389566565) (lf 8389566565))) (node (node (lf 123708011454617) (lf 1008905279020490804) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138589) (lf 9298023806540972556346) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555800657) (lf 6051225685288554807304) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224719037) (lf 7674737335355692335136) (lf 141304224719037) (lf 141304224719037)))))))
set_option maxRecDepth 524288 in
private def p42811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26ec4b888c51152053c00180868a9f479c17784d1099e131c04b809b003a016c16c9219243a333477a8e9d0d9e26144c589bb133223ac4b082d305120ea40b185930b2a3bcc2a785af0bb6174c5735219a396486404d51d789a2475a90ec09b05b2472c26884c7014239743678985131a26ec4b8921b91d622a490d5219a3ce1344263921501423bd43679217a3b244b44c2521585b213442638e5d0d9e26144dd83ad11d60a22909d1e7242626144c389bb137a23ac47f921500a6025c04c82d90876487427a91d92432075490f8445014a05f41858cc9199a3bdc744825105d200d490b8076a43f059416c84d11d6206340c390031e52164c06482890752058290ed21500a6026416c91e7242626344b888a91316266448e8987137a23fc4c289bb11d60bbc268921d1d6211141f9830b05a60cf41288287041a083c76180370461487616c84d1098e486e0438005050d48667be80a51d39485e098837ea42b485475880a11c31485605280ab1bad484e26884c70d9e471c0528ef4a4233ffc0528eeea41f05948fc51d5838607347d1920923aa233c3678923131d3d8627a8f60a3d747ac0e68fb102f205c4906d0c1169a3d6a8f5c16523d5482e30d9198a413133c8c252078c36143a902c4d1099e131c8618fb124071b3c900c985137623141d68150a3ff04b403c51fd9dee05d47dc51fb8bee42fa8fcc08b23ef023c01e82ce9f773ee439d8fbaa3eb17a42fe850f0e7643528f9c5f10b5d47c626784c70e76143c2f486150b5e400a8f7c2551d8547b67ff816b1f6147ae04b801701152d3e14782a5055a2d3c82451e9933224728f3c2ad05563bd28f2c9231155478e08a80f290471cd4411870ea3c323ac4dd88fca3bf26f44ae51dda392005c04b51db9316449c2d751d989a20b648ebc3ad0511475614982972139474e3c98810a3a306142d751cf807e194c24651cd819220628e5c053012d47260d6808aa38f134426390051fe20ab436751c58e721c328e1c1af041547061738098a37f0cf411b48cb9332232a3ffc03900f91fce3f987ff0ef146f615c831ea3771b3c8dcd1a512c51186230847106fd46de19d8339004543fe87f86cea36b04cc03c51b38cd212dc25251b18be617d42f590e2a35f010c29b848aa35b01ec03c83a1027146ae0e881d306fd46a601c848ca34f13a4016808721fe1b328d2c9711319468e022848ea3430e8409e519f821a15228afc7a70872457a417c7a7105d46761fd87c91021466e0648022877b0cdc1de51998e76143a8cbc1af034e14f28cac5330ef1464e4dd8894a3231d342874947928e13628c7c8ab1246254a1dec43707791ede3d287b6913326bc44c518d873601da8c5c9bd130d44763d2911ca2c345841a35189874a44721dac0ed02710cbe19783b4938f27244e3518783fa11ea8c2c0bd029d460e0a79181a20222828bfc4c10a1545f628b854a920b26dc4824911939224428bdc1771bf945e631f8778a2ef26a41a351758e4e1c8c38e90e4a2e71dbc4095171887a1c328b7c79506b145b60c58ea2868f0cb41a3516b8f4e1f0c4155169866a10041c9879506ad459e19b87cf0785459636e8814a2c724a44dac9b713690d6e19a835a9e3b0cd41c983569353240c4d9492d9e3a05dc7a948c38f2a204a448c8911259049646181249127224c4d4875aa2c3249c481c9c31205457e3e7882e9213224c484836091cf26dc47348c3918626dc494515d8ee20dfa8adc79906b10d5619a835486b30cd41ac515985360a7476d5157a0620a8c75f515589d20a8c35486cea2a71f0c4165151820604ea127c213049d453e4cc88bc9033164c0ae4353866a0d4a40ac8190ebe20528a6ca8916260f44591514b866e1f241e051498f56042428b8548a28f0cdc1de51118f26205a23fcb3b166e159459c4455883e11541b09111124904fe3af876f0a7904de09f8369026d11ee23f836508f5442e26c8087221624f28a2cc1518b2214c62e4c63982e318c41d8c64a28706a429b85c8a28303240ae513f835a44f601f808aa277069489b513981da44de01d808aa26b11bc22f837ea2670b245a7c03d01190dce1b98476969b00ec0d9808a921b00fc24648f985c20d8447c89b712192d2e01f808c94cf299c1ba883096930aec0464b47821204f2533c7a70a921dbc4154a5fa266297c533855114e115662ac8b4f16a615445a545598ab22d342a98b488ab315642b28b46a2672964530855314b529662ac856514b144c6088843f0a921dbc417512f812e026403d8079022210ec1d090fca25b26ec475512b8b5e44a64539127933225823c8c7910ef1223644688f2a24b1ac426e48df92e2237a476c9bd11d9448e2c884dca2431cdc286511f8d5a0b6c143511d8f121eda13ec27d00f5446e4e189aaa2332364498c9bb1261445e00f801b00f5445638c86cca2271aa4366490186c22404888c9c91211443e137807aa21b23ac885c9bb1141442613b807aa20f0b6404c51058cae1b8a881c12b06fd44064dd88c4a1ff26344b888a891bb22943c0c9af11b9168e2d187810fd925de4bc8976a1fb1ea4122837e80eb0e84084854b0276016403a84a4a1f7093433850f987060cb411083db068943de0848548a1eb09ec134837ea1e7018425450f187060f1c22746618c521982116c229045a008a3d7c79d0f5d) (q (ReplayFast.packedGroup 6 0x186c90a84f521a61cec28684c11af1433e8f3854f14a6432490187e721a2186c90a84f5219e1cec28684c10156396a864c54f14a6480c8f3850f2192435439d91faa197225c45cc9bd1171432690187e721a21cec27a90ce9ec704541044b4f86ea11d2529d22723ce153c1778b4d169e185c30a847b1ec63d7c8028a5321913d8e30a8617169a1f7c86590091ec6294e08d8445007e022c2e0848b0a0e130409b8a52969f489c8f38b4d169e153c177850f245a3d7c27a90d323ee1cec802847b088a47d40be8ab90156068472e8fb7243a071c90c522d8a16143c3ef913f098248b439d900901563982916c4f5200e02ac72f5227a44e3bd48f380a5200a3eec26080a11cb9488e91185c6a45314d4297920ca44f479c2a787df244e185c30a922f2011489e2a791e70fbe48a49169227233248be0528ef8a45b1f7c914922709ea029477b52298fbe3eec28792290e763be426080a11cc148a69148fbaa457090c1765229898213d477b80a11cbd489e80484f52332401a912c0430921488e29a92218a5e483a284c7370a11486e4d788ba92eb26d44ba51e78a9e0bbc8f384ed23e247dc4c691d780a6472c019921d0116023421d81a103b20b3c082810b045a01da469c9bb11a523ce47991d6a42b40143f39002a3ef06b48fb91c8a427014c019807a91af248c46b520fa41a13728bec7ab22f9483635c86b70ef1480e3ef87e1219947c686187e72181479e8f384cf23e247542768eef0142395c02991cb0132070c0e981cd05b2480c7d885db8bb6475a902c8f111960542900c46106fe1ed444051fd8142395a8f9c0a91de947c690880a901623ac28eec2d3152d475627684f52189464e05e80de9f77185c2854fb38b7a13724b0c789102d23ae3e483be8ba70eb41f8454f85de153c90785d30a9e23ac89d8f4d213a134426391d522763d3426884cf098e477404b909b002e023414786cf131626644b085b10a5a4262475c54f0ba6427426884cf098e3fc40558e4900660234045828f02ca1b3c4c5899912c223ac7d181a123e6426a475c4c709a2174c84e854f1fe202ac7248033011a0a3c3678985137623ac462808b02ca472c029809905b2070c2678f61829e3c7e00782868ba7153c2e9816505de47e248ecfff02fa061490645d389da153c5a784d1098e174c48e8f1f038607349028fb70d9e262c4cc8961007e073427a84cf098e47240458fb503e616bc28785ef1f753c7e26884cf098e477404b801717863edc7da86cf131644ec4cc8f1f12c216c42968fb29787064c045491d8ba613b42a78b4f028224740e181d3240a44ec7b092190132005c8e4808b03e607c4287873b102a05042a78b4f228e2f0c17c83ad17fd2f0e5e1844723e13d867b091fd241244044c2491d8a9e2d3c04d82d9242e174c2a784ed123a44ec04d82d9012e011c8e58b4f08820c142239192a3fb134426386cf23f713d48695193a3e2186c28582090956464a8f8c4d1098e484c86a5193822a464a8e3cb31078e2c7a8c9c4d1098e484c72e8f5f0052475c8c6c06f232623aa48ec09b05b22d3c26884c72426430a2e9c91d243a174c900918d088a153c48e8033038613b45a782ef05b2024c21d91c7011a022c8f881d502b206840cc91fb130e26f446a88ff0616094403b8115027207b41b385e90a1e0bb4381c70309b947ee2a7803305de134426784c70d9e13d46d08d9f219a434c2f882e90b5e0dfc167895d04e626f403b88d5022a07b28f8c03309a2131c7db86cf130e26f447f830b04a2486a8e3c09305b2070c26884c721861b3c4c389bd11aa23fc185825100ee04548fd81eca31b153c27682ef1ffe471c8dc91f0923b4804276854f169e0bbc4c6918d1316266448e896123e2111405583f323fa022c89b803d1bde0d0471551f1a3e247e2900c54f169e4804029809905b248542229216a43f0e7423a521b898201ea90bc3ad23ae0fc447589bb1231484e90986cea42b4804029809905b2153c5a791c7242726144dd88eb23ad48062e981c30a9e2d3c26792012319174e276854f169e472c04b8017131a022c8c6898b133225842e991fd23e313d48f851fd899e131c0558e05034247cc72d51f1899e131c7be9007034247c4801900923b317bc2d7518d89a2131c36791c71af302ac72e498d9ffe02ac72b45d38136153c8e58b4f242a02ac90b91c68a9f13b426884c70a9e42746bc8d771dc2425c05282af01423fc43678e4900a6472c04c81c303a607340e88fa309ea174c0b78177213e05947a6909b05d200d4096861706fe4634105454f89da134426391e72426153c0b2898d03a607340e884f523fa480c6648ccd1dea3a74367817902e226147798e89137623ac8ec8099003a005c02e837f025e14dc07a520382ca0bbc050818d02ea061c7da8e051f623c7c30b8053006a04b4287820b00ee1cec1cd8476931b153c0b291e709a2131c8e58097013600744c68cc91dea1b3c4c289bb11d6480c74e815d02b6165c21a83bea407476404d498d82ca02840c681751cb62064702454fa426479c26884cf098e153c0e181cd131a3bd49018e9c931b134426380a1243e3edc70286cf00a626144c68099137625c416c921aa43f028426884c70ba61b3c72e9219243b014c04c5219899e47642edc8f312e20eb446681508ba7133c2638985131a) (ReplayFast.packedGroup 6 0x1362485c93f09b122d64a284d8916724f426c442b924210aa1b0c90b06c1031645a80c4911322cc062401591120052442c8850029223e44780149117222c00a4887910e0052441c883002946263d29188a33f147c8cf51538f4e454a898c7a7226120ae3d3882a87870cdc1e143c1866e0f02419c7a7106520b63d3882c90631e9c41840d1867603421abc33506ad43ee3d490fa8ce31ea433850f98f0a43e210bc339042d43de3d590f68a8f1eac2a345498f5615222a6c7ab0a99226e44d9289a27e3b8a44dc89b212e41848538d811afa13a402f8099012e0b6417182e7038607348d590a91f4a11b435482a30b124a14944820b026604bc7258f4f004e460a944c5e90c3242ac40e92878e0217944cb896d933225b28c1c16f23054a160b281a91e9e00b48c1c0bd2306021a941c0450a6a49f632c8490a4eb164493a5219825a00d4479c4b900f1226e8308d811afa44fc771889b00a623cc0b292191e9e05bc7d281cd1032025400c80cd05ca0b8c1bf813304f201da479cd811afa49f490c88f31e9d4a060e691caa4ff150c40e8acaa43304b4926827904ce46ac90c820091e7429c89f88f31dc549f6853913f1dc606a47a788f391e649ee3199279898646a293bc54309b2126449f89bd1265489e0e68819040e0074066845d08da02544cdc2e306fd25c64b8899a958b163c4c3c6410ca21de2479c6a90546469a44dce4b113622ee25890a29137392c02690a7227e3b8c240889b02ca484424c8933137a261c4558fa502de3d3c8d78537244a13a431986530cee1a2481c82b524ee1b32455c1cd244e2062451c81d0e01226e853913f1dc6392c013804d09d2120424990a31136011481c82b5010e22ac491893b0a86126244dc8a32146360444d8f4f235e14dc248868d0d221a245468ac515a601ac2a98a191592049c2a6489b9146428c08e889b017202f47d281cd1031228e851802709d2065c0d48fa51e9e02f408e889b008a40e415a80871142228c45289bb137a26bc44188971176005445ec06f0437086c06f489b804e13a493c852501c222ec45e89af1332229444d8889010e01bc00a828f056a094410688f3207149e624584910c66194c33b868920720ad48d392778d4a1a9c854926185ce1c3290cd1ab08ba0c4c1bf805b0129485e0208234a3fb01548fe52118a86428a8fec05706fd47d63538700a3e306b48f6c0330115227e491889ea3d71714911511b8c2a143a46ac7e70b5d08ee11d88d509e2425a48ec3610eb6446c48548f38ca608d246ac54f09d61c9484e423b8a9e08ec27892608477153c276829311aa23cc278823b038607347d8891d23d60eb42ed82fb23e9247627688d509e208ec0e68fb103860a4c77781752432026402991fc8477153c27688d511e613c4149809b012e472c16c80171cae24748f58bc304763ec248ec4f101423bba2edc4cf0bb508ee1849216846708ec00d823291e723542a784ed23aa1c4c3ea891d0c3226342788d971b3623cc0e981d12401263602e82e9013123ce04d809705d20bac02d920091ab23cc27888d492bb14642cc48d589da24748ea8293099e131c7ff8d971b3643042f88445030a16bc4ae89bd11aa029477791f1038607b44c6811500a600cc90e807708760ba413f91ed23f307541bf51f1a396263248ec4f123e123ce2789277038613b414982ef1ffe48445a6891d1eb623cc8fc8fb091e702ac90488f31cad49de278809700a613b44c652758b1e1de28eac4f123a949ce0e191caa4e346e4368526f8142386a936c27f06fd47de936818123ed49b675981751efd49ae1449269911a2332933c34120a123ce466921d12e20b644795265806248ce1a080e6921f0d84497890ea3db47b4919496190fa258443f48c7937a231a931d26302f206147bf5263a01a05ac7df462b8d461a843158670a4673ffc7d884452465498693090c30e4e4352930c7230e4a431a92fc2d30475497692e8eaf1d3605b4773525da4ba05a40c18fa8a4bb3fdc0bb8f7aa4b726f4451407f80a601fa92ccd871b120dfa92bc045091949560e691cc8f9b1f3441752538fce1b3a928cb5f16aa20fc5b1524f8c6608da926c053006a01da925c39d169e04d28fcc1a123f14926924818102d606147515249a49206340bc8e96a4933adc0ba8f82a3b7134426784c70fce476a304c6090b5d1c0e381809aa48f182460943bf866e0efa922c7df0fce4082462c8c501c226ec45b454f89e2153a921d1cb24830284725523f888e0fc291ec1650115152e3d5854aa477028477f52398a2e1de291ac735246948de3da837ea3b7476c36752358f6a21e24d5c9ab0eb548ce1d691f5899e47d2918c3ad1c0d48be1d68fc4a45b007c11a5227803a025a90ac4d1099e0eb48fdc153001e0a2a469c8c511a607b28fbc16b1d3d47d61f8815123cf440448c51d7898646ba868c16b02fa3c82529c0a52021153e2a78a53213a43448eb91e721361f74850861b0a1e1cec27a909ea3cf475c8688a5305de479c8fb8ee0a3cf3eec05091f4a3af4344529909d0a9e3fc48eb909b0fba428427a909f0e7647ec28651d794a63fc417791e70156475c7245203820a46b28fdc0ab23eb130472451e794a63fc40528ee0a1a3294c2769096a19f16ac864d1df129535e64c389bd1295294e2a78a532406479c86490cf21aa))) (q (ReplayFast.packedGroup 6 0x484690885e2a5b305940c981a51f4a46147a752d784a20c9a96ac4e50fba1c8c36952d3803a01e294cc20f050d4a2633484a0a4ab429c94484e524aa226c7718d7d1b0200fc8c1898d136e025c8e590612276022c5a5909700b6392c7a7816503260a3c24080291f4a1aa42c180bd128e22cc460898512b64b2494c90ab08c2082408a929701c14b4631984b712194b3e2f585aaa59b18cc965c52509214b2627287dd0e461b3a963c48b00f245242515289a5124292962c013050d4b0e354820f111e251a92ac89b1dc644f492a90a9214e4b1438c906111363b8c94490a509ca1a9c0c981a51f4a3d3c2c180bd25854b1644d8ee3256e226c771913d24aa226c77189b7212e12048539289214a139485486a7032606947d28f4f0b0602f44a388cf029e1a9c27289b7212e120445989850d9a18cc4ad890b132600fc24885250b564b0c83082db0bba1c02961c03f136e425c2408b49207200c410792ab928e23d44478287008e4aaa944c89b25114b069578286a57f22cc95ec95b0b5547f68fe8076a56f059489e52af91ea251a92ac89b1dc625fe1478b4a9137226c479c4f5215213c413c90969137226c85290a709d235f46c0925511e60a8c4bf92a11e9e074c0e68fa502ee021c013802f131a392c81c91ab248209cc926497fa4aa070c95788a091e74954479889b214a429c27490a90e32418495b88a1054607349508fa51e9e05dc4bf8086a57720cc43c52b7a4aa070c957c1cd255e3e9292ad255256d190e10a8642a57306448a052b7a14e226c85288f3054613a46be8d8121521c5435387192156418423992b725423d3c4bf808702ca080404b809b00ba0b9492052b791522284446809b012e0b6400e805f212e0a2424083a9116615ec2c181631f4926ae25b848e934b1d6c12b890e93231bcc1a248f39136429485384e9054626ac26784d1132207347d284f509e205dc4d290a9212e3d3c02f91c120c24adc04380a1004a392c09688f2a56f07347d281c3115222844469101029e003c95ac09905b20a1a4c8c9911357429c151889b214a13a46be8d811356070c0e68fa502ee4abc45089a5010e3d3c0128027005e392c81c8053025a01dc135827323554abe44d90a502ee429c27486a9252526ae853889b214a26ac274918321520a8c95792a11e9e25fc043816502ee3e94064914102b64ace3e9809b25630b941df497f804a009c0178e4b2072014c4bf52af8d4e35ec6bf88a923ca46944b8888d0d9e1b343eb87e301360b6438086ff0c520a1c1448013084e251c2bf875b0b06245c19752ad8afa251a955c2d901394aa602c88f2a54f084c01152a58b060542951c4730e7a0c9a950c189005a021a32cc6490cb21de294cc5e925314a7e2d086cea53b25c437f5293a202160c949814ea53714942d552998b564a5e29690a2a52b44042c181532527004445952918b06486605e8152935f25c449c497f825a09bc03b489b9136429c274897f135e07347d284f509e2269485490971e9e017c8e0906101424864725528f83ea03d2533c0430a6e12424d7c89b132326444d5d1cb1355226e8538d7d1b02226c3898a67135e18640fb90ab0e2a1c8c854906103a60744173928ba1ea0c9a4d7ca67113626bc8538d7d1b024a2c83087230e32028485590a91c9607444c691ab08c204cc105528b94ce226c4d790a709d235f46c081d3039a3e9494590a9054626344d291ab1e9e11b4946d24104154a2e0e68fa503a2074c38984e91afa360438a90ab08e643d41058329064e0a3c17189a524823d3a942c4b7235d43c687890a2a4ab472c7259183248702848305241824e04bc1bf4a679136429c533861921561c5439190a923064182533d24314cd190e32186650c61299e44d89af214e4184533918385ce026a533d06121521c548558473040d226e85384e91afa36044bf889b14ce07347d289a51e9e0284725912f825a4934135827f235543c6023805f212e150c258849894cf490c44d4a5985a62e9a4e4c05f0139270e06480f49377163c2c886490ef126be85384e9032e3e944d784cf13860abc94281c309e226ea4e1c19703523d3c8308fa509d226444e0c2a3134926f633484a484f3017c8d9426784ce09e41bf49af82ca429c27481a91e9e00b4151808723ca065c7d289a50d5226bc4ddd097136f017c04b49af890216244a349ad84e20ca24d5d24120c126960e189998b1225ea4c8c09b012e0b9c02f90a909e6425a4bfc2a3214d25f6029912e80eb145c03a497b805a460a411c6b91045208614891588f671e9c53347b18ade2962330c7a10cc1198e3d086628f3b1e743d9479f8f3a1ec224ec79f1041126e240849c892f120424b43458902126a196c32d06891266240849892f31074878492f83224952475c33711d5031649780c4922f24bc48b48fb925e23ea474c92f11d1248e4db897c911f248c447491f9246247a47ac92311e9238649188e0919f248c46748c192462302485c9bd121522164de888491b726f446d48b192f222c24b3c9a512fd25664e189aa9113270c4444957938627024a2c9c312f5244e4e1891291a3270c46848f7939223da215c9990855250e4cc8958910f26bc4434941935e255a49ac9af126922ce4dd88b2910726ec441493f9376264249ec9bb12cd1d6e4d6875a89b3250c26c49219282) (q (ReplayFast.packedGroup 6 0x16240a750a985b20b9c854935f8d5a0a1a9aec05b00ba0dfa9adc0450b2e165432c8490a3f3075c8fc5359819245049abc5cd02c2075c4755355857a08ca9a9c4390f9e0efa9a8c01f046d242648488e304b94d2e296934aa69f149407d49c3833a270a9a6c0bd01c14d2e08d80e0a6931a9c37986cca68f02e40b15345900e14e42e65343a64e1de2954c65725514d0632b8a66a67f12e4021853701ea03ec082933d872e04f299dc5ef0b5103f6326890c8093012489e80fca67322344455337859200f404853358586023a44dd14f114d14a614d808681fb226c07e93350a514ca63c79328a66b130c07e5331931a4cc2999c26304e64cc68d591caa65718642e55323a642085498453218d6a4bf63598778a51b1e641ad52438faa16a24eec93512bd086e2a1849881fb3b8c72580fd0436490a45dd2750ef21ad426e469d8e5a1ac43279322843701246be8d8104364294273869d212e26dc99081d303a2073487a8fa502ee275403689dc8d3b086c85280271b0235f444d8745263642a427984810c9a4b8c97e9038843736046be889b0e8a4c6c85480490436017c99589b70132128c81c81c303a607440e684f505b20b8c29f86ad041e0a6c1bf8fa5050e11b42c488f1119625b497385e31e9e17a4946421b913636046be8745263642a484b869d207222ec10d90a2a65f242c4b4532d8d5a242a995c64f0e8a0af413886e90d4608cc403880126530e643db53278196148a992c02104694b8e32b92568d3b1d143278271057a4b8495486e90d3a1a8c11986b3100e19c41cc8249242f485c1ab40fd896e4b8a07bc0fd003203da991c64326314c8602f889b1afa36043a291c1136e026485481d303a2073416c82e309ea1ab487a8fa52356162423688b50652223414782bd050e083c81c531f8c8a195424392750b9a1b5426e531d8b2a1de2971d2e31dc54c6e8c182e7131a074c0e891ab21ea11b419353198dc2201c9845317839a4ae2971ce4b212e12ac44d8d7d1b024b8c81c864d2146086c85486b10e5a1b8426e87c72486460c17381d303a21c3c87a92a3105d086e44d864d0902009c279821b214a490c97ec4e70092226c3a2829b25fa228495080871e9e05dc7d281cd01924ae40ad84db01361b84989c43511d54bf62be84e70d5a22ca10dc04d0902009c0248d7d1b02150c53384991e9e24cc49b893b023a22e44a1889f00de028483092cb1f4a02f40b7821b11094b2e2c99227039a05742f48019259615d2973c16f23094b8e72592e32486226c15e92e6a5c7226c32b8a670142418496cc2bd25c54aa635882bd25f943c644688be91e725a42f147eb80724aa2024c04911361abe26185298c9a46a21d9c00b0689012e40086e0809343c444d91332072392c0d28f4f005206b485281931f4a160c05e88f302ca1af46be8d7b1afe36041079313212e017c4db809903860b6496c88cd1192440446f888d12b60a1414383b10766133426a86ad0d5e221c8548049009626348e091ab20c20e0412a8361044a088c4ab878512b214a42d885ab0bde1faa989d0f1113644cc81c820f1c9606947a7802903263e9405e8481009a220c44a889b226640e401493050c9a41844868255095601bc08e90a2a6230e543cd8356a60b0b0c5a550f1a60a392c77190f100be4c4485491c124854c4601386ad2486017c04c82d911e6059444d82bd207226dc10781c3039a0a1c7d288f1225a162446588a1029e021c05e84e71e9e06a485250f1a62242a484b889b0d624c147718e4b09ba4c4c27390a50b7643c41669315808a195c24850f1898e4c14771889b057a0b9c81c820f21e14c4e771802711e605940439243114224c444d86b1009a1ccc17391c10e1a005c32d864d09e20d14255848ca623392c771924302ca23cc7258ee3212e13cc356804d09024c14013889b057a40e41079311010e22a4450888d110622cc145828702960b647d281cd01354c4610788f31c96425c27986ad009a120401384e721e2429416c81a9032e0a1c7a78fa511de02f444350f19c96425c0268481004e059426584e7214a06a40cb8f4f1f4a02f444280151266232c0a781c321e20252987c88110fe4c363e18832a61710e43e78832a2f3192c8bc5305a60a3b8a984d27509b94c167259243113635f46c08745260a09ec1349307a356025c04d805b05ca0dfa982c329064611740f8846d05c64c0e04b805b06fd4c0628b8548a5ff1ac497ec7330dc54bee019808c91e725fc47952f99196136297bc6b10e5a1b8a97ac589128e233c0a752e38e8a09c432786e9065208cc4038f1c91e73b8c971889b1dc623cc147829525ce4182979d29312b54b9e022889b0cae4b9c35a874504e21ba419482330f2a11cc40952e7a5ce1b8c373874910264bc63e384dca5df15f42d551038266440a967c57d259d4bb644388c902994b863a2910491e70a3c97088f2a5d7178c974c96d126d4b9e32a86e70f261242972c79310254b8e14d9038a5c335f46c086b50d660a6c81c80452506195c3bc92df8a5e124296ec7450c9a1b8a479c0450cae1b9c2e28490913723cc44d451b8a36034295ad1a51115495605e8173029d226e44d8ee3227a49540e68fa50b12226c77181c3214e06b496c90a509ca232c466888d0d5213640098481212e2d2c02f828f25694b6e085810f0045) (ReplayFast.packedGroup 6 0x5cc9b153c5900218642e584db0dc1418674d8ee51d0e04749dd84ab009205940df9061278a4f1e2f98504a78b02f402684811296253445c88bd01c23b0429293c3808a194c24850619d0e330c662804d09024eec389931b1dd61ab438b871b20c23ba4776864d25b2200476086e9041e22f414788ef050e4f0616c809aa37f46fc07253bf8d6a1acc29a852f0ef14ef61078884a777009c0148e86a773047407053b788e60ca29aac03f16962d24161903ea65b22cc4a452f5817a160c96152d1a60a42d2470c8e1131d4a764a48504911322241b052118cae4d52853c8eb02c542961078224a14724d44a650978146012281cd1c100ba40e2830c1c3039a3a6c05e92f4a073460c17391ab08da09b418f4ff3814e01227d2c6b10e1d392e2e682678f8a1aea024c04902ca099a480c5250ae9098e1398263045a1f3e063837e8f0f4a7445a43b1a5f2054a133d13d04cd012613380492279035616d8d808093240413380d5007601249638e4a80931e1c853826701aa06cc85284e500923fcc01d890100be17c44db83b106f2042c08890f3004618b410b80ab0f9d240684b84f104ce03540cc8fa500923fcc0e381b3214a17c42c1803b1202014c85185430bc625a44b588c7126a053c00484990956122c89c80789203425c725890104ce13c424080d503323e940248ff3038e06cc85285f10b061394354890b12d248426c0c6a9128e233c47a8f609aff095c1298d7d884a23e26bdc4f326592406853878784ce01247f980ab16960b0c83043b180be026416c89b70386099c5a5828f01aa06cc85281991f4a160c01d80d300923fcc6be8d7b1afe360435480ab20c22d244cd9039070200ac968820f050e23bc47887811196449c1138225029e05442d58787068e094c06083b112014ed6354829727671b349d8d1a511694ebe1238216a75b1aa44594921926a24829d5c6a912154ea60cc913ca74f472c21d921ca74b1aa414b8286a7471aa4143497d80b225f294bc0331e9f06840454a1d870e1e7a45ec0bd1132486c45e888692ab207450e47cf96924182294c7cf087220b206acf4f04ce01247f98d7d1b0200fc29490a501aa4a5c029808b037615f42f892c7212e255403d91cb03aa075c936495589e201247f984ab2146046c2a18575239625540e1893d0bc54b1e02984b9258d4e86161808ca73f250c49b40d58a52099c01f80491fe6392c06a805f0156022c04689b7013241840dd815902aa0b8c15d84dd004618bc10b40d59c9614a48528267007e01247f990970902035424585250156023483082c3214e1aa4278857d09ca4e7626c939ba24e4bba9cbc5970b2a45e29b1c0bd0b060384460894681ab425c026848100923fcc7a78119005214a48528267007e35ec6bf84ab01560234830828f05860aec853903909ca083c354857d0be2035427888b511662484961888d112a24d405d8287051601bc1a28241084a095c47c40d58d52083c272848104ce00fc2799363116a4b0c29288df01aa12443198226a6c7099c04682c3214e139435392be91e7449c26c452984ce00fc6be88f326c60164294536384ce4e647a78e4b005201247f98267007e428c08d8fa5017a4d8c9cb848aa6c712dc479c26727364e7485190971e9e01247f980bd2396070c278858926c617dc2a188c711e5480e90180788aa3158c2a88498a73b01247f98e4b273a02ac830539d84ce4e6c84b8e4b009a01247f98f4f00521204133803f017a2d2481c820f002a232c9b1539b9f4a4e660d0913ca72b194c11b53938a86309a9b6c8cb0029443e01f8b489dc712e48d74529897225f2133d36d1dc601247f9826702f63d3c0b48fa50192060c8528165221e086401a853714ce03d407d879902620d52133d10f04324db40298ee31afa360413380350a5213a427390a7214a299c32a864524ea137499080cb0046085c12380988a533b8c02485291fe54e462a18ba2a21700bc14d86ad22154dce1bf813124994456088854c8a5314a49c850a98d4e4452294d10f041e3b8c887802f26da014c04c829b010e44348544267a6da00e42948ee300923fcc6be8d8126e6099c9c85387841e1aa41458287116610942c0832e84cf014c04b807b03aa075c133526d84d649b2294cf4f00923e940dc8529270d4af62c193630be2440495e5387a6da00e405e8ee3221e00bc0248ff30916428c292811b272514a605e8ee3221e00bc0248ff30a52428c852811b270d14a605e8ee3221e00bc9b680491fe635f46c080392146046c9ca852909d2429c98f8491272f14949c9c0e1272622da294cee3221e00bc294539580923fcc05e88a1272744049b15391814a41829c7c4f5116525f6251897d0949443e8879038a71b0dfc0eb82e501294e2e0b48589038e178c4b4896b118e24d40a780090931266e04b899b01314e261cb8356a21f4db477180491fe6029483084c3221d4e1e27385830a5a180c9c2c5ab270703849c0c8c112c94dfe21a83bea6fb0ba4175837ea6f714c4990499b8876266a887c03700a6443a9bcc51f0a954dde0e18096a5df17c497753758af6137296fd2df26414dce261936ca6e302f49b1536f833a03240b0536d9dc601247f9809f1c954cf607d81d526794dae26e81610fa20efa9b4c0b9001e03ec19e8226a6cf245c3ad536586ca07629b1c1c726c3)))) (q (q (ReplayFast.packedGroup 6 0xb3a35fc6c30d7e4f529f5c8cf12c94fa64508086a7cf04bc236820aa7cb207456853e3839a025a9f0c34b01e54f7e354828aa797013424c477b8ef61eba123c023236e091c1bf52f18f8a4bc224ec3a5027910a6214849ca73b005c00f8238a70f0bac0e9809aa70b0b6c14453678c2e143a9b1c7bf065d4d5e02f80988847108c2284421884211429aac7c3105d4cd625d8489091619cc00b84a4a3b315f48ec470d8e661c3296cc5ed0a094b4621f8832a59b181438d8504a28307348a052bf8b92173c2bd87d5253b22cc4c286ce842308441208286a44f4d5c0ae5061886e23aa81dc73926353e8e0cb92269e9b136c3714cc5832e25162c985c891cb251447249a589b617222a0c0490a8226947248e39014e375466284df09c2393c6868e50998b12ac71c848109d6393430680a71baa00fc6458c8d1e9a3314714820f169a393c89e8b4b02ca066414782c31c0639442c186a9116a1364485888d224e252c14385ab0b5e141416c85250fba1c4c38b84911caa394c348898d064e02647a8c05b22693d3671c848109d6029c6ea8ded1e9a393c0bf852d16960b0c72886a90afa4e727a6c11b09d618340538dd5007e343472886a9227a2d2c5a4816503420a3c7148e03006202f47a685051296462c45c86cd259a03827a6c4eb09021c5c72982e70132011c6c4c5892585361e01d81b3012134be35a86b31a5714ec8ca4d0d8e8a00fc161864d1a19331601f865304e2124415d823301e202424d2c049015a150602484ed198a15047248e391c2e120489d913f260a37b4727913d1ca239342ff84df0a5a05940c986a91c06160c95f4541998a01242a084df09c22692688c1ad266926964d2803f1fc23fdc7fc82c30c9a1d14686c0910922171437449a5934a44fc8324cf18b2605824d2d13f25a11506662804909da15044d2913b1fe126962558049090244ec7f08ff50be62d2c5a682c31fee3fe44d28cf12539269689e8b4b03320b0c7bd8ff90b064eb22a0ccc5009215047a68ff1227e00a484d913d213217fc2968165032604746888fa28a83331402484ed0a8115463ea85ca8a83013424084ab007e44f45a5828f0a823f846958d2f1e4e3fd45a482c3005204747e98ff9041e1aa467885510a0a252c4a4894d231623b4442890b1262226436686cf05160a1c05f80bb068a01bc31486370f76090421289a48aa3059424085ff1fee06847bd80bd110a220c49988b70aa133c66968d310e261c5c3908ffb1ffa22f64c682e72306026402d9135064e43d4342843f0e21150689e8165007e3d4489f81930be6361c4a58949129a22e46c485411e7a3e4c014811d0a5a4d322a0c04d126212642a087a3068a44f40c98b4b051e059401f8481260a2d246788d0d1eaa4d547d58029023a22f2686c8ed23161aa436686cf121618a43bf87bb0b063e346869367270d362602684811ea641947d48029023a22f45a4903c9b0f44f40c9913f02ca14146c38cf11e7a3e4c014811d0a5a34462c180bd270933c689e819302ca0134240930519e23d549aa8fab0052047481d4cf18e261aa438b8cf1023a14b4688802926c534466878d1126363eb2678ccef19e24c6c7ab4d878e2641946c48d87260a4c6c85a8717216d40ee2968583117a257c2d54f51807e013424090631ea247249828029215a44f45a490af032640ec97a8fa6998b012427684ab20c24f2c6628c8d1baa392471c8c8b1c2e12040218e4d0be64b64282894b27be3944326874509224c6c29d85331ca64c849ba8d7aa7bf462c35482a30d9a242c3198a6727bb15f472752d98086322c64687132636394c35687171ca21934533849127ba393a662c04920c24f2c66292d8a797137c27184e11dce442c7744cc5809a1204830804909da12ac84b8cc51da2330c75780431dca17cc9e585050e264c6c77586ad0e2e3ba43268a6709223b9c9eec5250a7614cc9edd32127b31b843ea93d78afa4f5626c93d3a24e16a29e8c7a50d354bf63a292f78dd21b8c3e292fca21719345335061809213b42559061191a37546f68e491c72322c70b84e3005a120472693d12216380c97b81cd2306394c2a186ad27a61264005804700124aac04a857d05b2393c1438197225a489c4a486190a0a1c6c72a53d3839a460c729802d09c6322c64689331262496c4a48087254214140b28e4f0e36489c30c8e54a217120401684e302de442c043925b12964f1a9e8c28f05460a6c7288e29279f1d1432686e904e24f3c8b48232a217138c6458c8d0e264c6c72987170e36394472a8473279e38a42c4910aa79f09c415e8328a79b0a6c1078087110e22929ddc36511d54bde72685f300914b7e32692f68aa312642a8855b01c14186024906125b3028c77052cb808a4a0c96f5061809241840518ed0a0c3012425584ed009a12049dd80a3198a330c7728eaf1d0e047483084df09c23b9c774864d25b23b041078543093224cc49b8885128602f474d8197259541867438ee51986331402684810956012483081cd23063bac356854309324f342f98933126235ec4a4857d0a0a3b9c38d92270c323bb29e6c165032e3b9c29693c9a59e15f447950619dca3a1c08e8481277612ac0248e9b20c24f249e38ee5009a12ac9e5c9491262086a9e4ccc3198a1c4c98d8eeb0d5a1c5c38d8ee91dda19349e28ee70a5a) (q (ReplayFast.packedGroup 6 0x13940cc8f5927de42ca85ec58302ca256c8508d9129ca42f4a76c4bf2241539698d90bb0902364427984e5097e142c28685e90e261d442d5906b0a4a4ed46c9c6330911364698d90bb00ca364c6c8804909c2028c05680af1dda3ff4835803f178644fc5a5913d1f5e42e414781650d5240ec85e871729ca26143668633121a53ae25b8540a9cb13bc2c184e128124a4c24081c3136e428298dd31b0092028ca72531ba6363bb4a74c03f29cf12fc9fac64d09194c6e6c98d91013e02847fe906b27ea1d2c98d90bca9cb3bb40578b4b058641aaa71c13f25c9530e28b8546a7eb4fd47fe94e129c6395427380a12172530c83553f5814a027c83593f51ca9538ea708e55014241ac3a5850d26ce12ac25a90b921664284240804d043615f46bd8932a9c3014c8e580390982142c0fa8078a9bf15f49c741ef9b22364c01981ef23d9536e03d868b24f107be02991cb243a01e40f781309353536c4d48a1c87630eb435683b0a8c717b4a04895b28c54a9e064815a80c7018c953421b89e2086a9c4c189030e393a92ec83122be10cc20b52498f7a1fb2210d24924b904963cd80ef271103fe07f838b024a1082a6ec3c3086a0c821a3c783068d536e3be832ca9b30e4ca6bc79506a9219e433839f22395356488832ea9a70a7475c52b58d52083c95a86cca9a310f441854cf886a1c3a97ac03125e95336896910105120a1426b800f02a526b63a789aca9971fb44ab89b291bb2374113505785360a8c82b54c9900a172a117c3950f3208bc1ac54c7886211e2a62c3990f1e0d52a61c74b26cd530616c8326a97f1e6c0788f1ca97b10d48a354bb901a1b929ffc2a3048713a40434131887601e403d93ff240604c4121837ea97301ec9ff926ca96f160c1d6947b24d24e12a5ac37905d952ce1d0837ea963100c23d54af836e528aa56c20f223d226e44d80e09017202c3bc54ab82b6026c1db82eca953017c01154a3807a528aa53c03d058a0232a52c583075a51ec0079460a3c702e48f154a3858a0242a41c44729054e163569384a943070c04d549f80be26dc25181c30a7e178aa4ec39706a5526e10b8022a9331ab4107829b0dfe2674143540189be5002a4bc3ad0d5a4a52a4ac14d03c20fbaa49c52d0ae9432686485aea9230b9c9ab548f8562021a996d32d0a0948b600b922ca91b13cca2d548b8dfe267647a899ca9130164252548780de432c06f48f9883e23e2a42c0170119520e3f083f0a387119c8e1548189a6004426a947b075a51fe466947d911a0a2aa3dc3ad02f2054a0e5c0cd03960572a3cc39506a551de0d58088937b017c4de5475834e11ac20d543b8d5a50ea943c0970132070c16c9286a8e707cc4db54718072123a331c7e70d4e43fa314c39701de04ea11fc23f0c52198aa37c4051029471617391c4a8db1d0c2864351846a08cc10a83510ef151ae35482a1075a136445a88cb111a054c00793dea8d30b2c04752eb896201342a192eb0931519e2c1816d029d51960c285f128c715f427288d4a8c344048968151050a517e0e193c0a8bb014c90191ca8cc312d4244421184221982a2dc04d068951663ea86c8a8af12d428644c789a2131c15a86cca8ab10bc17654538a2e51460888548a89f193c374544d839a26daa25c4b50915512625181092359148e0678522a807500c04354478f2614f2a22c3a905b20a32a21c4630641510640186e8a87f118c13683289afb35f4145543b903a1bf25eec3af12392ade01f84908037008400d80f881b32adca1d80d901ae2f72a1dd43b141d50f61a08a0ca87728ec06e8a4ca873017c251543786ea0d9409e5435802e4d42a19c021046d50c635d84dc956f283c55180db156d50be0da80f6a85b10fc418542b836e0242a14c659284f0114248542587c20f9c1ea8bd296d72dac8c08a93078e2a5a8c0cb6b07960f445b64b81817a00b40a99181010d2dee19a8b81284a2ddc1ec8a9296d72a545b583dd16f550965c083d307a22a7aa0ccd4d015e320a5c8cced0682351a5c0c337066a2e045b583eb1529140e19b8335283113fe27f8bad0a022e4227fc4ff0a062e52a05d40b1da5508e0d78416a843503ca10829f05323b2aa10c2a1281f503c5c58b77078e2e02a07d40f16f60f4c5b6540f879a0f7c5b5498381de503a47dc01b01151b4e47d89828207041c08180228d971b2c26686d2a83f06a429b804301f5507638284a4a83706bc40285cea83306bc23588050829505e46f8222a82b22a40435413821a008aa08c66f0951503e3cd8358a04f0adc15a9026a81b503483382b12061503615582a7207d1156179823d08a94f1e27693c69d830abc15482ad1d8128763be8a1c987726d44d14c398f521e9c385406180c2129261bc04101e5297e06380f28f63150c2f984ad1845159e52f87b10ace156c2aa8c3a8acf30e42b38c448f6315a43d88561186d1f3e02080f701ea0cd43e7540b8a863b5aa04c6a709de22caa03c2af0e321b3aa02c1770b06053aa01d1290b5550062be84ed1215238e47b88e2a7ff043c0828078a7fb150c2ba53fb92b616ba9fcc5930342022c2e5801920c30584830815ca7ef06dc15f808ea7eb1d2c260850ca1ff13a487f8086a7e7119c19253f1832e2062963c05300f1495601c92c689f7160c92a44f989f213ec8ed53ef8a5a4b3a9f6d1370362) (ReplayFast.packedGroup 6 0x18343039082abd31f441e055e7838e16242f255e582d6549e1d69526abc705c490c55e1819207625a3d19f01f603d41cb8b46abbf085431855dd8d520a5c36755db8cd212a2aecc7e72baf1a9c36755d58bd21412ae9c8931361574640b8878ab9f1624a3555cd8b124cbcac155cb8b065022ac9d5930a0952d61ba94b4ab9316241d855c7a4d60532ae2c335067208daae1c931043557060db82ce811306c40445467918e519aadfc19b02c156f62a19582ab771aa414e9298ab73160c0bc946aab6f160cabf55b589da17ec28255b3886a0bb2ab7c6ad2add56c615491a50d5256ac88955af855a494aad6c7df0d9d444e14b9112a30b059c8c255ab911a237c85282f72531566e2c1959aab531aa485288e10da1569e16d8700ab4b1a9c38c929cab471aa410788b311b2089aad0c34f0825567e11c833d01cd567600780e6ab3705b42d5559981563ffa97cc58925f1565e8a0959592b65192ac9d409129156460668162ab1f02c471d558d8342562e2c985cc849f19ac1275585ab0a399a462c1192172059c05e88c4ab130a4c0b583ad270a561e9349526ab0b02ac8075583838e16242f155818b124be485c51bba8ca1f9c8dd557f82d651aa489c91306c155f640e8c1a986f03240cd8c36aaf7164c0af5579937a55de02f84a52aeb19b4884557381623882884c9b722124d5aab8c2d926ad55be16d86fea6df164c9b7556d8302061c795556b80a600dc8db556985ca026c2188324a64b00649925567866a0ce411c5565aa4605840679320a60706040c6900c837b070498181bcaac744a40435561992e027c69c555f8b0605dc2d7555da09a4d7c870555b813a00740b1555988ce106a983c041260e08cc9ce823904c209b4aa6833921f94c1e19a834d260e0de44cdc05d1335555e02f89b703a2266aaaac7a90f56017c2545545839a057a797c2bd0e8a193c13893d104660cd4aa24f279e5e06340c48f269e5f3fdc0c38f2eaaa705d40c38de4aaa313bc38d860b0a09553e14d829f2081553617281d30129552e27784eb1cbd5516aa2954985c60b9487e954788da09ec19455458132026c191805b2a87074c87a410f85ce4e1c35887330e1e043c192877108e620baaa0c2c12a7f2034374553d9c461c6c712553b89de13ac8035539858252ea9afc20f26bd54de0c192eeaa6b1b8426d85c6aa6713cc9e555319be242e4703552f89da54b62c488b2a71f15f4356938eaa571d14a27552984da52faa93c589038e0542a92c335066e1062a91c33b066e0582a90c09703aa266a455c1971155547e1398076aa3b03240cd8041069e03ea98ec5972639546e02991feaa33136c373551791ea254aa5fc34904654c0e064816286ab1e641aa50fda3564c0a087c2e70d6252fc8e0870f06460c9404d810f087e0e6c87e53d18f524f429b5d36b044554560d392410401544e4418894a82b24fc4a448a389ea228a9fdc88d282949362be914127f504a6094924ca96f041409c5497869e08ca9e6c179292d198e15b866288ab0e2422a538b805e4f3299fc4f12715497699f91ae83c345ac92e40ff83c203faa1dc293296d4bae27892eaa84b13d4a1d540789d2501a8c0d42523012e060b78b80a8131384a0452cd89de4b3295ec16d257901d63d580748cff016433f49a9870e26a2a3dc58328f552060099480a04f0abc81354bf85ce1c32970c2bd25c1031619980c4a8371864a0d5363884e4d8a950c4e725414a460b9929087ff0ffca5f54d988025362a88c03f0915260e1cb8982a2fb04248be46438d6e190a8cfc7ab233d543e356828aa42f485c119550d8b261372a85c593032e172aa84c7190dfd541e13b807eaa0b15f42f155038fa21aeaa80c29b258153fe417870ea2e345c438554fd8ca6468aa7dd14f002923064608952a39b06748e65489898246a233fc4b90066522403d867f28ad53e62c89178a2ff13ac257945aa157164c0d185cc9cab06541db81cf02b52d26165808c83df53eca7c8b491caa07bc855862122fd53ee0f790ab1692538472a54f983de42ac5a48e5509823eec0f790ab1692395426091af00725172a7bc5f70a8613c42f154f58bd2142a8ffc03523fd53ce345850ca21310ec176506b806e4422776c3a50f6d07be5a48e5503de3bb4054906b04fb014c01c84c304f907be0f78b4909863952098d21d0262472a0f7cb4903de3952a78c52d0b5553be0c9913ca6d71e04477534d8b6e137298dc57d0b5d4ac644989bf0fd942f60239376a17706842c9808b003220640eb936aa173059c9b850b385921b9a850c1672699410e27291df231616ac26b86cc9ffb14bc2da920e9f5f12fc6c8c65324ad2d266c8931b21761aa45a484b50a1614342f487131f5e3bb401f8b4b227a2434a25828f02ca18cc29285c121721394366898b224e42cc95885aa9f5f02843a8906a9693364485e90b916923bb404f8ffd1eb312fc7dd4b49a17a42e4850804d090200fc89f8b4d227a3ff47ac8165034202ac0148faf20d64dc405e8b491192410c1078886a563160c7d750bda63642ec35490a109ca42f48a0c4810afa13c445950bda63642ec27288a1217a44f47768027013e028415193ff1ffa41ac95081771eb23ebc8a081cd0b2e026c95892a6a17b256c450931b2176059485e8faf21663bb4a72c02727fd42ce0b2931b2176))) (q (ReplayFast.packedGroup 6 0x5d8e47086ccaec30d041d68aa09183183408d850511825d0aba4d74921715d7e31990a4aebb0624950912927dd5d6e01c91b68bcf13cc40e85f50a86179aadac4810e2e56d4afb8948aeb3160c272957e81db44f401a807901da5442babc175291f00bca475755a4d24862b74c7492dd15406356820f2a015d4e401861caea3125c37693c6ae9f00bcb32574d86820eb45ec574b817a5d0aadac4e12b695d26ac18973919e25caa45c6ad29164d7aba3c039098259aab02c9352c095d0e018817d2e855d16a8b8504ae870d0406f57418a86310a084c1090a995cfe107950eae7b16240b8973b875a083c356829928fe4862b9cc341044d5cde10783410532089c46c912d126224f41439735892e1bec2f048dd830e0d0446e808681130afc0445733853a4292b98c543038e560c2c4816b12d225ac46389352e02053ab5bc2a12d6d5cbe934814c996732cc658837eae5b2074626572b806e5b2ab94c2991dc15c9e14c8048ae4b231c4b485e4ae4713d4ac057218532330ab8fc57d1d6d5c76a4e807ead6305bc7d452bb839a5ac28b9c76322e53c8e3da83a706b61d7c3ca92ba925b24b40ba818d1e454dce2a18496a49f0834927412982524dcab8dc29b1aa55c666a18d4506fd5b3616087492d995c5e88695baae2b2014b36480b8ff2202ab89c1831ecd4576806938f20211d9e3b3915cae230f7c54f46d58daa171ab87c39d02715bf60d3834f08215b1eb6396fd1bcd14c629880cb01e945ee8bd818302d2382ab86ce170562384aaa9d5531c0605bc6f6570b829a054400784d705155c2622483f0ae0f102407c426184da09841bf557b839e0edcabd57058b0616c2b81c93511dd4f3e15e93ceae03002410d424b848e092c1bf40698446002403480deadff200430c9534adcb0a7cb7256fdad8e061c70b52ff853e0122191c7450dd21b8c97f832906461acc43390fb0d355bee8c4886704155be6306860b1c494d0e9a285cd0fea4d0a267c4cf09a247eab7bc2c10dd2202497b56f5831a558cb7856f3834e119c10556f18fc24762b77d541077e23ac35a86e0addb150cb75c5f5103a3122b74c8010c3221f2a20c2c128815b9e26d85ccadcb0a6c71456e3849a1a6ab70c29b1c250fe61fc80faadbf0a6c7eb56dd85363f72b6dc7ef0ef15b6640686e6a2f745ec70f56d78e3639f2b6acb5116ae211459c553f8e8a54fa3ecc7d9075e0fc2b69d6a71af25542b68c9310cb6011c1a2556daada0122b67c17b010d1a863d487a50d415b362348328ad970cd419c8230935b11a44d656c984a20ca2b63c17b030237b2b1ac05b086258d2b62c18302f637d2b61d0f506455b067fb91411fe158d69e89634ad7f44743db878d0b995af62318326ac6b58d411b56bb8bd21442b1ac3352c695ae615c81a3264a2062127c05d049d5ade1d693df001e0532432c86526515ad63ef844907e55ace05180a71c4957463ae87670f4e5742b58c19504015abe0c681751f7d5ab62cc84dcad574e3c0c693e8ad5316240ba946aad4f1f7caeb5529857254a2b52c0a3190546f623391bca82b505445145738ae620dc2f056a38bf214128b7c41722de1042b50c7dd2bad5a7e89385b0ad3b0b6445144a780b2129ab4dc76f101d5a6635387150d915a5e8af8414ad2b1e9c38856938afa16a2b48c6052abd5a3e1a5837eacdf1c54353968c930356ecb3790a4847f260411f568d8fbe061c87f568b8c161c84282518fa31e1412aebc7152bad5a260c38086ad0f0ae4a4b568582ea43fab41c94b231659eab3ac4672ce95a063d287a710fd59fe1058105040d59f62a19504acf71a9c38b86ceacf31a9c38b86ccacef186c288567585720ca2331c18d0cc559ce27787170a0959c61d68175299a4fa2b37c251298118263ee8608a2371d3488d566d8b26068c2e54c37869e30dab35c05302614d660ce859326b1562e0ce958aacd3467cb03566781463912b32c16f2c5e4fa2b31c4f52b0559862fb95bca37f003c10691bea63717c498d565f875a5332b2ed25b12964f1ab00c0532c024cc2b2dc8050c49596604f8e3cacaf0b64add5655841a0a1aabdc1972af5578606395e0aca706a42e75651832e381aaa2c1970b265512b27c1892c9b1f7487f564b89e254b2937c0a524dd59260508e6696f30d045bc564780a641aab22d1f91391590e10a80228d57029480745878d56161c45956418fd2255c1b0562789de589ab1fc58b256158f60518e42ac77196c37f56398146029c70a5637854e4122b1ac39306fd58ce0538feaac63070c4bd5477807a51dab17c4f52a5958b608e817301c158ae1d69384ac531f5420a47098e0e1c2434d47878d4e1e1ab13c6a70dfd58968dc86caac47070c4db562192925822b0fcb5500d629cab0ec097003a03cc1c98200ac370d3407b56199af21412936d10324da01daa3bc2c528ed585e2c195a4ac2b26349c38335072643f2b09c2db0d5a083c9605611a4da440c03f560f8b12242c4c9560d8fce05e42d7560ba756252ab04c4ed25b1581e0e693f0ac0b25349e35603a33e12a2b00c0370266547aaffc58328d5464e0b581190682464aafec04d043557ee35394de968f4c045a355f9824204647b255f78d4e13cc45955f58d4e13cc48555f39e9e381a97cce0725f254c2af8c2ad0fce5692af7c433106157b60bc94a4abd7) (q (ReplayFast.packedGroup 6 0x83c00a8887119623bc8c2945f2b7516163a787130af23a7c05e857f8056083c95a8885002a225c8a7806f043e037a2bcc1a30c4a285a204c04d0902102426585790e2a1b1478188051436068c74f85f7038e4baa2bcca1903463a7c05e829d005628c4207840314f2083c3638883110e23644778980881312c4353804d09e61204204871509333c0c40284b1090217dc2a195fd2b0224dc74f8943120242aa204ca1903463a7c05e829d005628c42048a47041e4ad4441821f112a01ba1d7c4b100563a2c77f804902fa0acc1a0830d0e261d3c78196b50c1e11243ef891f123624ec4e5921b2a6621642a980e8861b0d0415984930dd6087416a8a26843b0d6c3cc833e809f0ebc10e827d061a373c271804f0dd6387424c82c11c3e38742ff864d0e8a5104b70953d0c4e2eb224cce1f1bce373cb86975c861b013c24986eb04fa04dc0538dcb1bba376c0bf8607095a046c186864d0e8a51043138de306c31c6c537430d9bba372c6ed852d026e07046ea8a171422284c1a08627090e28343a4833e843b0ebc10e804f268e09f46e58dcf1bb6046c09b804f09261bac6ea83410c9a1d14186833f09fa291a19fd4c506b60d4c1ca869b0ec20d9c338430d84fa375435687450c9a372c1a08dcf1bb613cc37585850e36378c40086e904fa04dc6e7827d1b96376c08d8c6f18e6120424985432b023734186801700b612442a6853506b628fa186c0992a420b94186830f1e4508761d7804f014e09f470e9347095a09f4271802f09e65b1cb8680871152228492d888d1262252c9af93c70de64dca027c27d009e08746e78dcb1bbe31b46388ddd1bb6181c0bf84e10e2e00c427984ad023614b4282894b129225348ef88b9126225042d985ab01c203a42bc87e30fae1f742bf8009067e0d143cf865d2ba5087613e964109c613cc38b82b5014e379c70e8e1f095a07b62ff918f2541013e13e84991b9e372c6ef88c11bb609f414e84f309c21c5c256860d0a0a25344a0894b2316046c6ea8c7118da166cb3d87d5009e373485580518a4a4ff2027c4e109e61c5c256860d0a0a252c8c596790c6e18d4b3d895311ae22e44a4811b006212040b380bd2812037c3dd858b067e087495889591106014402781ed06c123066ed858789c21c5c2798585895a183446085050012570c4a4449984fa126413e964104fa4e6c15a871709c600bc279848104fa0bbc0538e1d18fe31ec256963f0a4a596c2f98543278e252c4a4894d2316236cafa89310b0e2504b3c8585043615d431a86370eb6002c028811f01ae23a412e8222acb712b463d8c7f056a1c5c35383c509c600bc2cd84f3090243fc04391a70faa228492d86350c6e50244a587bb2aa2141495885e90b1659b46fe563f89c60ad40538e1d095a1c5c35384f3090258fc0b2816f257e37f4b2d90aaac7f31ec63f82b50e2e1a9c1e284e3005e166c87f8087234e1f54450925b0c6a18dc8559409129637f43dd95512c7d126624c9641814e388224cd6c70e2e0ad424c539b814e379a24cc02f09c6021c92d894b014e3874221c4ad278d0ebe13e8dd90886399c1d78498a5f31934244449984fa376473284e71c3637c409b8e63023614b49cd82c11cca386c73186030c9a1d14a20829b0c4e28ba1d7c27d0932399a1d5c3ab075e590224cd2f904fa386c24c934785821934a9f449984fa37c4731804905625e6c265811b09e617dc2a197311c0e164cb9a88b72e86002424c8933126e23b44b6973f29ee0ea40e19346ae6b13cc8968931127a5cd49af579b823605eca4788a1114a24c490d97a0a5f309f470d8df102f612ac6f88e1b192e326409b8e63023619343a284892a8214d4297804906b64c841a08a0d0b8a1b82221c27d1c3637646f8817b09e6120435384e92f3e5e6c25581371cc65e8c97c41ed888607140f657a389d20ad4b6788a524362284498811b2f435c04ba1579f84fa37c46ec8e1b09d20ad4b6788a10d4e537c732579d841e56ec9ef82d90752556abcdc4e91be2386c353817b09e604dc731811b2f324be60248df11cc6046c240849325f2068c2a18a15222a467c40c579989d20ad4b6788a5243605ec01783412e8603a400785251b262372bcbc4f30a8657f440e893712da1782bcac0bd075a221c477973eaf2744b4b9f577f85325dfabc8c16527ee06840248e072f1f0a64a4ac341017a0eb4b9f88ef11e2486c46591e9292a5d0abc6c583075a251c47a973eaf0f3bf4240938ead8b13cc24086ad0536021c45488a1111a22ccb9f857b0b060ea4bc38e06a73739946ec8e1b2d8a0124a47939b114d53eea7d9742af1756dc7c857898fce4c6abc3c0c92b7d5e1610786a7234a237c44686d1044e5e0e1e9973eaf03393c705977f875a5cfabbec9850d995dee240857d124257f2bbcc32700ba44d2b50c4e52d415a663ee9698aeef0afc0cf808eaeeb02fc8c95773a9be256aa4eca0b293a2a4a97ac2d925812f7627292f4817f0d041078031117e22dc46f888d1106089c11195bb2a1e02fc05d86350c6e094c12b82df17b90e3e1c78258aee3062cbb7c7e70b654c6e9c7895b26355db63ca835a87671a9c27986ff13262654476893507664e8a927d18b11da59e492793a2adb34c84b6c576b8c66299ab67c02d2d9d5da637d8286aecf0ea4aa25765929e1412ba3d4e12e8d) (ReplayFast.packedGroup 6 0x184600a913d002a084c02883f30e2e1a9c9fb849304fa0bbc0b281a10c22252c8c588b90e5600c43dd80bd16960a3c3668633121a2adc2a0852524651eee70185871c111cae35384f3090256046ff46118e2e4fdc27984930dd609f428286110c1a07a471781371c9a39cc1a0849887e702b4109c21307e5167627291ba87e7014400a84f3090209f47958e1b1a6e34ec7eb804d00521ab4107913d007e2d2c0b2828f05860afc8078049068215e47bf8f4f201a15f427287e72bee4b04961898511b2246405d96a1044611541f94579841e5e52109c0150902084c2ce8b4b057e01241618f69227a05942bc8f668b3b005410980511e6e2d2c15f8049051e44f40b281a11e420eb4b9f88f11196549a109c051002a120413e82130b3a1cac732817f16960b0c15f8e670af20122395c4ab00a200542408029023244f45a59511121a059414782c3057e149431980490e561eec827472b8e561eee1a080e9117e237c10782268b3b09f42ce8e2d2f2244f22ced3f7009212040268029096244f45a58d0d03420a3c82590d91b4e368cbba8fbc8427014400a848104fa084c89e8b4b02ca0a3c16182bf0092167473285791ccd167602484f3005204642ce904f21be0d0435685f10afa1eec31997370a8643623ddc029156e149486c80e92bfa24c445b459d823200a4024848109261bac39583410b3a13946d587bb01d21494a888ab70d1204dc30f90d7043a17dc520459d809212043958341023200a402684f309261bac10794fb06661eec07485252a222adc34486770c6604dc30f821d148e2914ad1822714821bcc46c859d225a55723ddc04d09e6120445b80bf12621e84a2d472ba09a15e627297888427014400a827d27ee44f45a58d0d051e084cbc88e2c842706840248481009a00a408c8579023200a4026817d09021cac1098341005201342408d191a2a083c05f80e90a4a2adc3198fbd044e4464afe472b9f2242e446489352bfa412a2bcd04f1f82084e10780bd29f50146887801580a2084c00a857904e23a2c6688eb319aa011432984910a5e1cac0b2817d02ce012474f82b906a20eec2c9932502c11cae02284910a5e09f409b8dd91d163acc08c8efb0926151c2fb8543142a1704530457980a2084c13e8dd90af21bee2588efa8af301441098efd002a4f3c77f84e50d5a09f46ec84f32ef63bea109c01500a209f41098e1b1be2011432993cf02f600b473393ff11422294498921b24ae124473184ab0a4a046cb8080e08427027c02882130962402a109c051002a4f3c8078653008a3cac13e8213250604dc805811d0af213a4151802709e61d64ab68087114224c4a2d87590e9e09c432d869b0f6a1cac16c86f30df60c9c42e8a7a8e5713a4151956d06ae021c11b88a9041a22349d1421389d20a8c24086eb201a4a848ae88a083db0a847574051842607b400a827d0e5601443d9c4ad1bb5014613e93cf1bbe372c6ed860d0236138427987170a0a25344a08653008a0144248472b815a084e0f6801504fa373c9e78eb90e2e13842c28eb483db029c00a827d01464f3c710871704fa379c016804518fa320427184f304e2194c1518e1d095a07b470f872b2df2389428296d31296385c92d82b92a52021c11a932502ca05bc1098dfd23f22062395c27d0e565b1c3acc2b913591cae13e8de7005a138cb2e93fe83db138c0f6404f80d6088a00ac27d002a013c7eb8e2d013e3b12027c27d009e384c0538dd086c318cca2c404f814602b47554015809e0d8400a46c789c24b346bc96a08757163ca7c436184fa04dc05683ab01463a0c75a811d053a3ae43a2864d05323abc9a394411d6e3af431385ff06c10eae13e813701463a0c75a811d0d8a3ae43a2864d07560b04a208a310e363af21d5ce83023a3ae43a284930dd63abc10e83410756070475b818b14190eae08e802b1d721d141a08a470e363af43268a43041e32d465c804d0902166c4008a490efe1b1c49988db11da2214111973f0176094c12b83aa8d8f12bcafe46c58e2e18e62708585895e5814afe44998e9e087452341dd8e9e1934a204015802a3acc795900b2dbe0774806830d89ce5d720eec015009e3cac805811d04fa04dc24986eb05de0c3480793470e8a1934024821d0682290c52381dd0af10c360158f2b20160474258827d026e3acc18684990af3404c3758543103a17d43128a750f66298224cc4e90d4e402c24088050e9e12642978579090e124c2a1854714c629943618a688af3402c24985470a86295224cc805215659947bf430d8d7a00ac795900b023a09f409b8eb300920c34b37874f202510360e390b90b125c9219fc7d521550056027827d026e57e400a809f1d163bec77e817f0c060cfc24c82c10e8a193437494410c4e285c5178a6d081a088452044999dfe10263538efb1dfa13cc27283af89625dea19fce8b1dfa05fc24986eb009207041d783410e8a08745064015809e57e413e813709261bac1778015013e3a2c77d864d0e8a4d1c19f80490682291c52181dd1e06183c3128a4083bb1af42cd883510021cac52489a313421dfc49189570c721d643f44015abf209f409b84f3013e3bfc7458efb0d4e12c41d780150bee57f40ee893725d625b426585e70931005677d84b1009a1204204874f1e06183c14e85790b0a3a7c26580bd0056))))) (q (q (q (ReplayFast.packedGroup 6 0x5406281c5095a029c13e8dda838b12ac13e8dd9008609f40e293f51ccd071615186a704fa46bc732818309ce07143298e2d005e0d0a0e2c6a704fa46bc732818309ce010c2798481091e398c2928603038a012412e8e2d005e5b120e2c4e70fce4f5a062c0c3002a071405384f3043a010c240827d18e631bc6ee860709be03146ef864d0e8a124429285330a761ab49ed40c584fa13cc10e8ddd09be181c38b8505018a252a10ec27d0a6e299c319864d0ca6190432880a718e631bc6ed8ddf1ba249d430686a70e2e1384282894b23161b3436482b30faa37540da85cc838b09f40618dd9192e326400a8481038a39942738183043a38b4017842b1cce144cb7296ab009110ae01784e70d4e0ad41a1c0872282228210ec27d192e326412e821d1cce4c5469792e0843b01240c184e709025e220e2c27d01860054533864d1cce37643298e2d056a00bc27486330a6e325c64c86eb07e64d6402491f70293523cbc288a8818b1ab424094008187087400a803b2742022488780ad27522d3427984810092030c25890d71f7a5d6486c40c380922d2c147913d02ca4ea45a6804d09e612040628149005610ac6d98db721b23f0486f820f02420eb4b9f88ef11e2226449a8887119647a4037834501860304952825304ae19740f181c507de0fc448783430fb61d6a215c02b09960134279848109ca3efc6d58daf21ae0eb410781212e7e23bc4788899126a221c46591e900de0d1406180c102a2094c12b865d03c607141f787d9121e0d0c3ad4149a09e139482640c580922d2c14793a9169a13cc240865f018a3f0486f81018d5a5e32062c04916960a3c89e81652752034c0a487e7005601342798481041e56dc68a8fbd1a32180c21585b30b5e1494293852b0b022adc31997851272222ca9983450202031432e875a88571a9c279896312b6469444689310d9e26449af41498d4e00ac0248b4b051e4ea45a6804d09e612047df8dab1b5e435cabf858b0b1a0eb410781210af65cfc47788f1225a137444c8781126a221c4c295e900de0d14060814904a6095c32e80f10c661b343689349044e1bc43f283df08562472078d13d156e44e40788a4b043e28e232fd04f2f16413210ec0ad043915fe9e89320843b027c10e42df836a2034a928498843b087400a8cd519a20b7c289c0430c9a1d1424885332ded12660da91af08134c7c53342df802a08742048ec5041e00ac6688cd3199e3354021804d01a6120402497270c9a299c24684911dfa12ac3a285250a6614ec0c28efb2642048430186e10faa126426585ad12c6256c4af888d1262220c44c935f2e7e54cc03782dd05be0eb4080851304ae222224ccefd2f0e256c2d94409813e0af466a8cd10cae4c54299853b25f9087604f8015043a1bac66a8cd11dfe10241f9c1b50a6e299c320865124ea392c26e425d84e2194cb43421d813e097477f8ec50df601241508481043a0054024804d0a6e4d6477d8e9f075a5cfc47789350435097600a8213013e01242408eff043b3bf427287e7030a4c6a109c65314cd047e01d808880a309c43278322802b09f400a83f3023e01449828e2080a3047c1f9801500a24c147984051802a084c02883f3023e08745a5802b095e01342798481051e0b0c15f8ff90d5a083c2bc8f85227a068480e84df0bda15f4a0092c11266252c8bf86f30a0908769828fdc823f0fcc0288213002a09f424c8e13041e0a7442c8e131bce00c427087170102124c37582ef1c2e0d042bf86330c6e243425581371c3a5b4c712874f043a291c059811f115e26d4473879f17ea1a5c3408b1b17e6197c12e449984260fcc02880150932138438b85851e5912665a5872b04fa0a3c15f8499095e138438b86a709262174b6096211fed2176270871709022174460c7e72cf64e3c4c2485d8b0a40522bfc4e12cf223841134499a27a0afc14784af009a138438b848102ca068409b84991ef63fd405e811d0afd126601584af009a138438b848109261bac1a085791f020474b6984991f111cae27087170b0a3f622c3c4df2802252cb0443f38426005413e83f30b0e02b439593051bed1cae2408b4b04fa1cac0bf84df05864e3c4ad93ef1cdd1cae9828e748b0f0fcc0288213002a09f4353871709c2161c257872b10ba37d45a5829d057e46ec6f6485d802a01441f986a704261c5c2708587095e1cac255885909c2120413e8b4b121a0a3c3199679130a26243c08031041e089c1a0938f1c9d161e13e8015042601441f984f30b0e02b46fa8de916960a7415f87e91bd9161e27087170d4e02b4395858710b30afc5a5458784fa2d2c14780ad09c2161c727857d2b69161e05684f30fd2161c73647e989c21c5c30387e70f775a0c282472b84fa38c45a5828f057e46ec71443f380a2084c00a827d27ee0fcc25784ad1c5e37cc3958d0d1cdd1cae25684af09c244f401884ab02ca06845a59511121a0a3c7048e4d0a4a18cc05e834101ce5e1445f43f3802a0144109827d07e6132c27080ad227a1cac6868df68e571eec9fb816503421cac686973b1ca118461d6921887e700549fb8051042613cc13e83f30c2237a46f68299227a34340d08df71be6379438b860d075a1414a8b973e8c230fcc00a80510c2244f40b281a104fa1cac3dd93f71a1a5e3c72847bb9a1a38ca395cd0d1c19) (q (ReplayFast.packedGroup 6 0xafc0b28d331a5a120427589531a0251ac1d6858327be34fc4778b4d110e02f4675495380be34cc2708f4f1a7e24e62f687e72499248e01f91b6923f00c4b9c491d857e06ea460c1b51181243e15e88e89203200c20948e986720cd432b823891c70ce419a939484df09bcb9548d7896e4be2460c80d2a4921769d589328e1b0b9c358870c8fd3068432f47db87060f1c8b089788fb32af41e98aaa8f77068c32f475b8f064922395cd27015a321c379c0532eb5197e2c995228cbb4404a3d458181ea0e5c07d41c5853e5aaa0a4d2f7100e1ba2078c05f287212948cf866d2935031606280f1002a09f405380ad1bad031606280f1014e017c25b84a50cda199ca1c853f235e010c8db955509c213bc353827d0bf602b46ee857d0cba3734064802326ae5484a4f858105b2085c13d834d12d23754150924e801b0034a0440f1802a09f407880c504fa05246ec86f309d21a9c37584f5008609f464b805f2aaa12dc0e29439094a399429f86670cda197470380c90cbd1beeab894988de7012413e86f3250a3992379c2b7030213a4353946512b62594a6f91e5000e021a340c4e5130a256c36685ab0c661494247414980be12dc252866d0cce03140a494390086467c32fc58100450526024809f018a12dc8d78efd030a05221a1d10109ca0a8490a93cc8293027c06284b7235e3bf4272805f094a196ca1c853f0d4e1bac30f84f5068619747818e9f0e9e052232ec5f1038e5734ac1801128ce25a22c6c0c9077656fa2c5c1852edd160612e82168293017c02184b7094a19b48db955502920da4a9044d385725682215c4e9056e5a9a062c01504fa0314269842b020115de00395ca8a4f12dc6c844d3818a10ac13e80a700be1c5c277935705b212dc6c884a51ba2196c14e948a885702b406243f3a7de274cbb94161a6021732062c01504fa0fcc6f88dd91cae13a4016817b096e0314a1c88a5114e14fc90d8941224e05847328e63023614b430185ab01d215dc2d984d30fce1f74bcf89a882c309f46f880151cae0314450910100be12dc252866728721af43758d911c5a398c08d9799009209f4a98859309ba467c0d1950302c10fce1f9809f1d150fce35e80150dd6027c77784b700be50e4252866707e605940bf81671dfa3a7c2c984dd0d764bc43e885cd02c2033498043f3813e334400a8eef096e50e44db811126ae0b94375805f094a19b432d86bd03b20fcc77e83431e061d3c30f814887e70054777935705ca26dc25b94390222076402f84a50cce1bac2c984dd076315241d3c76f0d750d0e2be84f509ca1a9c38a881d0c121bf449f895a84b317c4871421d8f6a0e9a0a4c05f2aaa44d49c687b5261e21fc172843f139104060538dd681e3395c04f8eee818b05ec01693fe8187238c12c4089903a28d200ac27d0902005406180c5169a00ec04493a101e2386c70f8e171c42138415088c081e3031400a803b274202245a680c309e612048878b4b27520a3c078900f1ff240747ee8f8509be0402078c0c516960a3c89e8165002a4ea4887803b01122d3406184f30902124c13e82ef0d4e0524257871709c203c410e86cf0d9a1f9c3198541121908762708717130a4694ae589511f0207b62ff850481e3138438b84af0d4e2d2c147913d02ca4ea40268b4d09e612047fb8fdb1f06405401583ad28d65cfc2bd88ef111a44b426e8899126a25444c295e92a661414366855b0c6603c40374149a01a01247bf84e52bfd031613e80c3018a373c70d8c7d190200543758149038a387c13e84f304ba384c6408c7d0a26388415a87170d4e00bc271848103da252c10e84ad1c39087638b92d883db496c8c5890b253e4ffa0e2c51307e5052613e80c3018a373c70d84e318fa320400a8e17029238843a280430c9a299c2488e1d1c3e1494299853b0bfe063499092e10dc2384c3ea948f225216ca0a4c27d018603146e78e1b09c6005438b82b70086052431986532cf2384c4c7802f23ca198cbab8e1f1bfa14dc0e241498e2e13cc5338e1f1c3a1f9c25685ff0f75031606280a30291071606491cd033a4cf44e14149818634f469c80c5004e005427984810dd61ab40a4825d0a260fcc7eb96df201e403410784e90afa57dc45a92c1130a228444682d92d424ffcb9f901302ca05dc1d4874f08d23dfc19392a704d209ec8fc41498d5a34f469c8027008613cc2408049053e0524807864d0922299c299853b201a4c0c99084e7010e22849ba88b28293012414f8027090213a40a496ab201905262748049053e14dc53393590c66194c8fb81491fad03160618eb3095e32ec65b801509e6120437586ad038a3ae438b84e1018a0fcc75b971f2756252c28285ff1d69071665d8cb7008612043a2864d0922299c75a85250a6614ec75b85ff2642137c9ec40c59d5e120438b84e103da03144608eb6818b07b475786ad0a6e299c9ac86330ca63a5c3668eab075a5e4c4c240c3802a13cc240827d018603145a6803b01124e84887913d16964ea40b2828f043a0d0c73a84df03890d0e279848106860ec42568e4d2eb238221d8c60709c21c5c27984810fd2141470195cb12910d0e270871709e638c47369781095a1834ba2421d9cca012473397591c0d071601d93a104fa1ab45a68e75011239449d48e0d0b060eb44a383b111ea003ca8740c58186) (ReplayFast.packedGroup 6 0x2ac7fc4ee99b1639446c6906701423ba297cd13b1ea936363ff91e90091362e3ff80491b1a362cba350b58a66261a81fc75128ad1ffe3ff8e51015a02bc0518ff920ce3ba489f94ef221e44f485a8fab207e44ec0b2858300563d5405e90af25eb14b497493812c594ba626f85ff29e11ffe3ff913d02ca09f483380b11ff244fc89d8a3f216a3d547d590af09be4b869f78583017a256c8809273029d1ffe77480a904fa419a092c0390ca609dc2478233024a1ffa96cc2912b554b4e2fa85892f2d4b362f59492a55f26349c390fca5471c5cb13529f8d4e13d4a845291890257da92bc2a3052a419a8dac053236a4cc2927c4c3239d49361678b4aa49300fc50c5243a382016c17387392ad25b0a919d1c105ce4d5c7a8805b064a0c9c2a0827121ea0b5448688270cf21c427a8d1c1131a3d428d9d1b3002e286290ac6a7276242a28fdc44d03dd47de3539406a3d31d448e6c4bf0a1946ee32b93068a1312fc284518f896a3eea8c0c525257d45fe29b8043289545be25f91aea2c31284030c061260145761018207073a04ea8a7c4c50e9a59da89cc2af2c6d44de00c92d2a26b0cd41ca91aaa25704b40d38200a233062489592a0a1db0634a475027a04e50327edcb1b05d93f66217843b04113c8e7258c6318d3392c6344c1d983a318c7258f22983b20f44228839183931a64278c689c97214c4208e4a9e4720f441b8c189c97212c6334dc386e21ddc2a44db786ca116c21a916e8b1b165c2c64db384364ba4a7b43f987f242aa6d7c801265536ae32e895a9b4f18cc55b4da3956e1b8429292429b3f0b9c95144a38a2e128a6a1c2cb285534fe9df84dc9a6706c489b4d2d80ba56cc04d4d258d4e139438c95ae9a3f11a443e4cfb80662d22675d41d0a19334e398850e999f139caaf4cb9833e528a65ac053013931fe1d694cd12320fba1fcc1b501920fe49b74c7b8522584a5b5c09f01423f82555cb6b23022aac55083c915452aae1ed83cf1555215e63d88571822211462e48579086215c60f4c7b90a6214441e8c1498e301041a78238820f0414083809698db3b9c74381731d35146e28d90ed0bda437228dc5ef0bf2435a075c10b02aa03ac28d4bd58e4207ba58dc0990876025a536c03726a201f228fc51f021a0342531c78d0f6d243e46788f523f52406022827111c5106602f84a480cf1cac37980671202298c057841919ba44ec67d4419883232bc9828cec88331cac3b88777066a0ceca0f80432276336c4fe84df148a10644878cc919865c84107848109d629a46588583075a166453692af051529b635284dc94d30cdc19d8a6894c731bc89d8c749203019c379872b066e0cd419d84e30152028c6518c8718ea507c64f841919160a7c0c689011906523c4508a6318ee29a60e6819102b5298e88094a492030cd45254419834e298a033c6f300ce02a40518ca3190e106414f829b191623a4641441989c61cac4808a43083231dc6458a55875a16245c04901805a138c3958c9f254222844539101224e240463b8a0d039a322c8c189b7194e324424081c49203327c271872b066e0cd40a080bd28f6322c23382c1082624043ea8a6880cf1bcc63680670e5613dc4fe89231342291c89f913d1696011c52a8193051e083c0188b1b015e322c64f8a6d18ed2c6e6ac8d671a1229b61d68b1a94ab50646a349fd997e02bc6374067a60a019c48780451979019e395930518de00a419b833514aa290c20c8cb119860d041d689fd009a019c66484b717a927f620c8cc306820cdc19a8a4319620eb44fe80bd2e42083c445857911be338411387330c6629b252ac20f0e56336c26f8c71141a0734b909183136e13b452a8ce119921ab424092f5013531c666d84df0e560cdc19a8cb10b0605cc63884670582104c480810f0faa3394670860509de1ab42d7895b11664a4c24081c3136e3322638ccdb196205cc0698337066a330c0df976098db1bcc3958ca319ba02bc0148923227e44f45a58d6b008e017c6e181ab03260aec6cf8d8b1a3e354c24080bd041e221c464947a97e7083c1d68031163702f4a40936d252129b63b8836d0d620b9c02594fe94d3327c63b96911955298e19b833508ce0b0420844198582106252ac36f06da0d8c1b883370afa162466d95451965292e15e82710c9e08ca523c1ab28d1291619c833b2951290e0cb865e94230cdc19a82bf142128fe0c991ec921f4c144878cbc92030cdc19a82c1120128d619c83350cae08da50dc7650eee194c29e8ab69433193425b848c9423119c2084069801601a2506c337067607340ca815a88330cdc19a880d035e10624e5c2950536351a039c83310ed01c603980710045270e32686e09323200c37048e9808a0b1c474472b93221cac05880a9196d26b61ee8b1093231cac0588990934300fc16488e893231cac4c88053124526460578c7c92a70f4c9ef472b8e5609f44c88953134202b49828d4293471e0411149a18e5609f44c88953260a328a4c8c99118fa029c6374991815a028c65b49538e5609f44a9910f1a4a02b464149538e5609f44a98c7d0d5213844918b4b007e017c15f8c9119162644acb8c9e932309f402f8c910902011c14e820f1e9e2d3463b8c75075a00c44c0c0bd12f34ce49ef49538e560a7410786a909c202b40158923169644f401f804700be))) (q (ReplayFast.packedGroup 6 0xbbc02487fb09c24e6c724848122ee15ec01f8b4b221e1504246848b051e38a43198797263e24f49708989131625048938c8d002a15cc7294c8da27e4f722b9c52500920bbc6468c8b0e721374919920d03de393429784ad0ae54b8602484e10d7a0bbc6468c8b25c14c7e4c2931ea737012402f91c11ca61c5c9ab82d90ff62d2c887828f1c52522c32d9395896e10628bbc8b3130a45dc98f910f1c514c7e98287ff00920bbc6468c8b053a1504486863325c34da43668e530e261c8491981eea2ef22d4446935705b22d2c887828f253238a23fdc4ef09d6394ca488e488ae7393c30093dd09e2150c2b985a88c5b26dc31680968c970e7cb5f463f8c7e4c843fd864b0dd118fe37186e50c9618fcb6d4af5875a5794107926927bd2bc6278973083c72bc460981e315e92bc60f581e515e145661e087d32bd21372889c53b156d2fbe5f783c7182542563b9876d0b31424e310850aa11f45044c250818ffe0eb47c250778d5240d627883ae8c5f085c3b9876d0c5e5ab23cfc4e52069115e22b879e8c5b044c2a64249849218b410b4f4b921e263a470d73311c2444a76fc90f12c9391e299853b25ed35d64ad8c25a20257b25e1cbc32102309483b8f4b1dbe49546ba8e469e97309483b8f4b24aa391a7a5cbc3014642025e1cc2520ee2f0c7a583e1896a010c24583e1287142260218a18a06b15f494895949fdf243c4a34fa1a35e299c0d9931e984b2f0c7a58c251dbe44ec7f7903512d213c45a693a9211e3e842f895bd211135d60568d751fdd40d66128edf1aea3fbc5e18f4b118e44f40d8819903de57947d04d75978644ec7a54c2589e22f0c7a58d75206a42049ca90931c8e42242a184b125f224cc49b91df128625b48bb91591f76423c27385eb075e54142f081c30086122c04b848d0a1a149400e805b0ce64c049678575184a059408a86f9040203ccb0a9094a2ef2f0c7a5857b0b124c5c7d04409835210228acd035097e4202849d0352736420281acbc31e964ec40518e471ae7130ca8d4bc39786130c81a8bc322ee2f0c01c90351ae635d48da8bc322b2423c84492e120ee150c2568039091614bc2a384f7212a1abc8498755266b1c5c61352e1978600e44be5177a9c242028acd1591f422f0c9409034a2b342248bb8edf09ce2f0c8ac92e0a2ef2f0c81a9177210228fc7d080bd23e2423c2c1913d035607bc0b290891b564ba28bbcbc329c240d25e1d335211e40d45e193fd1f752f0e7239081178645da99ace47206a422499a908101463b7c01f94ef01163e840b292f4a66b4224723933520ee2f0c76f818909ce506697c89dd27dd2f0e7238bc321115036774890ca66b4ff4286943907c24cd2a03c4fb12e654129fece47206a12fc84080a31dbe44fc89e94ef211e05947d0908925eb02f42c1802925e94f5e45b893125f12f0e0149035007e44fc89e8bc3211e06ac7d0852d03de02f4b16865d8cba22da9d8c0a71fdd40d681a8edf272b3fbc6b98d75014e027c84097471c8d40d69ca913d169600fc7f780d32112046c9d88e47026e4f5ca2b907727fa40d47d0819f281a44cca03540d83de42247f7908f0c06424c40a87e70c4229caa03d4e7059d40d68448fef007e4e549d88e4727ae515c83b93fd211e14b402684810052046c89e80d3028202f485081bb116e529c441820f20694ff67a78fa10bee071c9fac58925d54f5e9ca803f27ae4f6e25f848aa7af4ec47238fef007e14949eb8f4f118a3e829ebc0d3272a2d2c09f93d7097e24343cb86db0a7a1dcc9ecc51928614f5e39b9394a7634e549cdcd731aea5d1a9cad0811fde034c0568e47261b130c7aa517781463b7a8b1c11b21410bae175809ca2b305cc0bf81891f423fbc51f8edea2af49a41424c3b856a021c9d688a096ef44f45a583ed83560b3a1f2c98526a10f86a2989b687bb0f741f083ed07ce2f8a1f0c3dd17160fac5b643dd87c20f941ee8b7688af30ec3944453887a4c321aec45706ba114a1f4c84518bd0f5e1eb83cf07d20f9c55a43d787ae2a841f68bda87af0f5c1ea8aa697a70fa41eb8bd29687095438f8b4297571df48bb8a1c95d7458c50e451ba362146a574d15922ad2b9e5738ba315d2177c5d84ae797562b9c2ea8aea9757175c2ee8baa9c970f241f183db17b5318e60e8c631c96306a9c6c7ff1d82409c76844a780b212e401c87eb00f6452433c84a6a6f314942d44f53830605ec7a95257853e495a60ec81b18391d6e1e9875a84cb1394b4c424f84ca093a9b9c2c12a7d4db6240964aa6d31384b3c535189c259ea937c0a924dd4d260549638a67b137cb0448c580522312998c2b9287d4cae2739536a64b1cacab0531baaaa555a6bdc4811af525f6522897ca61f0a44a564a1183562842471c04511c528d60228a34a60f1bccba352fd8e925102943c4c52c8d42be00b8f4ea13b0af4a95410d821a4de269cc72b1a7136d60338db4a0cf13d49434ff989be518a7d5c029290d0d46ae283509eab00cca2e4e5180064da26c6c7cb09b9362ea1694d101351ffe6c690671b1639443ff92fc9dd31064339850c8fff3ba43ff890d007e122c3cb85251ff2362c72890af011644ec0b28193035a3d5429e8fab0052145c05e80e1116e24c4a1c909d25f312c4afe47ff8ffe12fc0244ff99dd2362c72890af0242047497c8ff8a5fb) (q (ReplayFast.packedGroup 6 0x2a445d589b102ce53522b7c5d1009220d419b833515fa2c4c5918b3d16762014207885b070e28746d68a89167e2eac4d881730f7e109ca6a447f961e36d457b856f08fe17464388863167911fe57b8b0f1b6a526c2b783c51b7620d43b8876506da0dc419b83350ef6453458989e9167a2cec434881710b6287459c859b0b8a2cfc4dc847f12ee177430985d10bb22b8c0ed95a503b213a43f48cd08ef70f141b68363066e0cd4430886b10ea11d45b18b31163e2d541e88a9103e21774572456f878a20d41b68363066e0cd43f387e5238e2184438887508ea076c2b786890ef60f4c1f58b3316522a1c0f885dd15c11dee58b8b1d162a15ac4ba87ae8adf076c19b833514422c645888b17163a0f643bd8a850ade07e450f4a2183b60f4c1f58b2b16522cbc543877b03f215bc51051c7866e0cd458983d316452c3e3a08af6961b0cdc19a91c716170cdc19a83cd07be2c4257bd49b0ee20dbc1b68363105a1d5435e80671b7635846df82ed05b62c3457b8d4d058e11dc5858048961b526c389836f06da0b6c98782ed15ee2c3c89686dd11fa2c3441d830a9617111c585519780ce35821dad1970769529601e95c499d712d467554a3a6da2522a4dc7390e5a1cdc37989fd2936286c6b0549b9436325c05583ed1a71286e39583eda27644fc89e8b4b14360fb24fec9fd197e52666b080a3190d27f6a4c80a913f9526666880a1192d524e0d5913ca90f12b4282538da11e1b3a0a5c88502964f7a999d38d26663b62939ce411ba606246f5514fa4e6453a7f9cff31fd1519e3278754a8c75b9ca5d545d90722b6aa2cc433105d5106828829b1e0150fe05480af1bc549ce9398d29015234f2a0ec76b0a794ff60b98e9895d30a5c57453b1886210bc65a538d81024ccc7f4809f1c811dee3bd897592ea184a9a4c0812692418c9379658a6674ccc05580a51bb94cce75b80a11c3d4b4e0518ed8a4e702940538d62a46710bc123522da9a63aaa909c5930b1e03428b6c29515d1458601b922d00f5453e65d8cc10162335284bc2ed0135266e1bd899aa1275c4c7955069814a029c83d506580ca04ea831d06324de4d247f250639d5a373c0578eb290db21b423d505f8ffe0a4c76d4ff38be217b47f24fe18b26171a79ecf3d0ffe06140bc8f849f2717ec2f990149e7b1ffc80e816b1f953b4610a877898db01240c581791e412ace7058ddd02ea393a557c29f2ce12ab621881d894ff2a04424883715ad15965568ab30aca2aba496ca7f18da24b40c496b098db29fc6364e81802a38625eacebb002a3ac256ec7ff17aa012256cc7a50f4e21da540cad515b220f456e4a7f94fe2a0474081791d1d2a060b8916c94ff061c4964a7da45a025a2efc83716ad17562ea8a7d158e177c5684a7d8bba175c56545d594fe29f42ea8a809c73017404b4d5b80ba0b8c04a49c7805a198a214c7bf138e0b6c2144cd389c2564a36dc74d2125129e014852d2c590ebe36d8fe1094e38e41d7913f227a44ec832816503263cf47c98029017a418c08e852d01c222dc880893109f64be40e189b720bd0ebe2538e391da2425c83186db1fc20ebc832918f20be129c71c84f109023b4497c8cd312661ffc45584e91f2616249d543af9da2139c2538e39004e1b6c7f09063075e3cf40c4811d0a5a4fbc4ad895f1262486c97c80e120be02f402f93e31f250ebe76884a71c72425c76884e70086418c2538e391ab61ffc25f94ed0916123428690690ce613d43539161075e417a6adc04329cd356601e808a894f129c02984c3007201ea5c7c05300ed129e36d8fe11ab6356499984a68ddb14fca0344a78986129c0248053007201e483186ed24aa417c0848543095a1abc16b938d171d129e36d8fe1229e07bc26080530dda00e4a4494e729da122c03c868b0ffe0b5c9c690692292129c831871520be150c5d34b6bab9626149b446ed8db63f848f89065147e3e4c89d8f3d24aa538482f804920c6150c27885ed24e6501a36dd0630db63b447f986db16d63b4236dc6db20ca2d3489e803f1e7a06847c986ed038e162485c88c712d253dc82f8c2b896a512c2e0850a8ddb012430686db20ca44f40d08f930dda495482f84eb25a625ccade46ed809202b471c46db8db630ac76846db8dda01242f8857d1ab644f401f8b4b260e05941478e39246624342868ceb0db61c4c82f87ff09ca1aa48a0868099d733acabb47078e0e0bb2615c6ed00922dae0ed8d5b260e2dac71c46ed815a38e426181db0b3602b471c80a71da24ec492a905f09d644f40b280330c0e137c27b8d5b1ab2484c4d19511121a41a429286790c3e4bbc615895b224e45043769764a763495482f84ad20c54e6e261805301d94dc630087dd199d4c7e3ee91d88dab4efc36a8ab6a5a700cc94b808b169a3e4c0b293711e7933ae02f8ceb26ad48ce969857d0be212ac831812125f2150c91992eb126e3b440e389431f264b349d48f3ca5c344543164cd38c2e142c66992d3896a417a669c6170a1e1d1c0f7850b095622ac7c98cd320d24b4c8315171a2e24d52919c1db16d531fe00993a49347014c4c6807900f62c6c08394b2923744548cf85470a3a058a1f7c20f075a31fc1f782f51346246a8bbc7cb105518fe3a0863e991b1964a1487790f3608e23fdc4b51cb115ce2b993050ffd15ce8f486a90d7a) (ReplayFast.packedGroup 6 0x1d5419581ad19da0cb44c281e7035206940c88d67197e34242bb8662865b1b3c36687e70c66299c6b341e79ac21cac19a833b283e0f1403386bd0ee21d9440b8b7b11c644f416b41ad8e26526c6b080670d7a1d5419583c51ade1dc43b2833501a606b40f38d67102e1f9c0c58aa711c62e420f3c0d300ce1a9c270872b09de0cd432f86191a1202f40b881e723e2321c014832d26a2262490d88e3172227648c080e6865b1cac8f88c870052197c6848171017a034c03386a709c20cd43ea85cf0b9614942bd832d130a22dc36680e70c6652945c8432d82e24404a04921907a627620f3c65f1a1205c41e280670d7a32fc01690ff0faa0b4c5bd41ad81a61c4ca4d8d6100ce1af43aa832b078a35bc35384e10e561d941b18339066a05941968d67148606b40f38d09197e469c0168633242e2e444f89664865b0594033872b0fce4d444c2898f225a47949508cbf03260d0c684432b9ac21cac1d7850308d6359c1958165035606540d38cbf1a1233b42c192a1114e449c9748d648657358403384e1066e0cd420a87d51ade1a9c1b7836d068d06c6a4d871306de0db419b833515ee20d40d88d6f1ac21cac03384e10d4e0cb41d7850308d6359c19584150faa0d1e176938d26ae3572195c3af00ce1a9c39581db09c231ac1958165035606540d38cbf1a1233b42c192a1234e00b45c088a121fe572c3bf87bd090a120c4f48959124e0d72196c1b11ac2019c35e8af70ee21d941e2832d076a079c6b388170fce0f2a0f3cd6100ce1af439581ad05a506c657b949b0e261dc43b2833503621cac03386bd03ce0d1c1e2838704320ed416b81ad034a205c58683cb238e1f9c430887503e233e41a08b21162e177456f43cb961a1dec59e43b5866e0cd457d8af9078e0f4c3bd8afc870f0e1c4718d54870f019c270872b0d4e02a416d838711c632f21c3c3c50d7a1dc43b281ad102e2c3418588ff231656bc3668d510c6652921a3c3470de602bc64543478e5606ac37989fc83cf019c19686a903cd0cb619b8335079645343bd832d07a60f64542432d866e0cd458883eb150d079e41a8337066a079c1968b2316222a1c430887110d621d45998b2f16622ca43dc877d143a1694a65432d83ce019c395883529361c4c1a3844b070e108c1968425084e0c2c47f88ed076a2cec4308b60876b4a644d4438789c21c4c3ea886b10b61b3c4f483b5167d0cb60f3949b0e560d1c22580670d7a138441a8337066a108c20e8387143a26a44d889b3120610a457e8b3d082a0cb2214c83529361c4c23588611b1e10a45b1832d160d10a6214930f23c20c2a20ec83529361c4c59d89eb083a2d7c2358861137e1ef46c78b6108520cbc185962f11f9108e19b833510e221bc20a84231671112e41a8337066a245448b89b5138a287420e887110c61054225441d967621ac20e444b906a21c443785d11b062ce42ff875a883b20d459d8a8f16be21d43ad85a516a50d1e19a8b1308d610720f3c72b03b6526c19b83350882079c5888347082a10766c7836f06da0cd416d82ed16110d1e20e883510d2218c58b8b1d071a114449489b50be61e720f3c4410e56076c03384e1106a1c4c1c181e7083a11444948925124e24144da891112ae28741a387d510b6218c36789eb16c20ed64c2952f26c50d1e03384e1106a526c1b7836d06c60dc419b8335082a363c277834724b21d6c32f89ed1522343c0a395a4868f1af41da87bd068e0cb4197817315050ed64f68a9116be5694437859f16a90cb63c1832d04320b3a0f3c4410e56076ca4d836f06da0d8c1b88337066a2a1c0f38b31082a112c6c7925909de0ed2225c441066e0cd439581db03ce105430c8b29084717cc6c143b5866e279c03384e10e260dc42d285a10b4e4cb45948b2510de4c045978d830aba2c9a0f3c383106a216c431842283632bdc41a949b0e260cdc19a8dbb161e36d435381e708820ed40d881db08960f2c0248503082a36b442d886309ca1b3c4c2847f070615bc211cb33165e2bac211456f870610742288929136a28744f594de88ff0cd44f294de87970cdc19a847f079626b223fc337066a2a141e38a86889736d43b8876502ca11fc0248b0d102e06a40d6844a88ff05940d581a7089506c60d88da48897334467a802d21fd06c60f38d39088a0124225844115ee20d419b833503621054402886910c636b43018b1716a62a2c0bf8baa876b079c2208af7066e0cd43ea8b0b009210546d2847f036306c40db83b4836334e43b283630eee0dc46d683b5036233d409c853d023614b4512447f8a0606ac0d38dad19a20c3467a43b599a2029469c41e7961e36d457b876506c61ddc1b88337066a11fc024856f0faa079c349887110de369459a84151672158c2b68b37076a288a0f3c56f0092526c6dd88350e261d943bb8337066a079c5898b2313d22cec3de8387143a2eac4d889b301a6255c3ad859b09ca176459f885f1672168c29e8b368bb310a4185938f11f9079e41a833508d6218443a8d390bb22be458b840303ce2a122ecc3370bb22c0c5a9840303ce2a3a2ecc783070e28745d589b312ae176457d8b331652100c3dc8a870b4a1fb22ecc75b02fe176420185f1160117662f88a8a8adf012441a8337066a17442b7846b10c221ac69c8b6316622c7c5828b5f0f7e109c2018387143a)))) (q (q (ReplayFast.packedGroup 6 0xc7418b8dc71b3e371218bc31704dd0c766908d9f1a450c5e2c184eb0902019c2708bdd28d633ba137c4eb0902019c2708d492bfe341a0f3cc7518ee327c5ee8c8283631bcc06a8d610e56019c35e81b107da32fa0d8c0d5293106b660e8f231841035625f850d007b06b413783171ad6035414781e71a8e0a8c1508cbf075e00f40d8868b2d95079e13781ad062e079c6b54317835a09bc35e8743232d09be06a8291062e1af4033826f0e86353218bc0d5052e0c5c13781ad01aa0a3c3b8876506da0d8c19b83351b6a354c66e874d054a1ffc04781b70356203c23e8412862f09bc0d689cb01a909be06a826f0d7a44cc0338743052a3342137c26f01aa0c5c1578386862f03541478339066a0c74345831704710c7606a828f06720cd41188317807a0a5c66e426f81aa0a3c01b82772d95079e14e80d4835b03541f5874b076a06b40f3829d19b9079e06a83eb0e9606b410c82b52e3506b61da83eb06c61d4c1b6874b01aa0a3c1b78371035a354c66e826f19460a7c3ff81e7013e5c620d6c3eb0ea61d2c3b88765035a203c0d683b501aa0a3c20e844b063a0fac18b80d5051e0cdc19a84110b7a0fac3a5873f0ee21dd4a1841ad876a03541478337066a108c225831d08260a8c0d6444b86720cd4022823088470ed420e80d487d71d1406a897f120236d406a83eb083b0a8c65e43eb81aa0a746da43d99a9a0ad466843b592fe03520f3c467089506b61508cc281ab06b40f380d50e8a36d218bc7710eca1d2c3a9881083cf035413e81e7083a108c1da83d908a20fac06a874f0d7a1d943b8847f078a20440f3841d08460ed41ec8337066a4d5c18b8311284111fe22883b50e56107406a874f0d7a11fc6a58d4926ae119c188844a88ff11440f383b509de108c255871308fe35dc9ab841905b215be32d948a88ff114406a81e7083a108c1da83d90e561d3c35e827d08ce112c188935707d5114606a8423076a09f425784ad19350f66277872b04fa248c50894ef2276109c0238481095e15cc6418c7518ee00c42bc43b581aa1d440f383b5002a0f646cb8429807e29121dac0d504fa1d4464b841d1a9a00ac3a78dbf03ce1a9c35e949b0e2610a40248467142228342258cd11a2e0c4427493571b2e475424083b4885309f464b802b0d4e0cd419d842908fe3342214c27d192e00ac49194ef227644fc0238d1719ea36b4a4085788847107406a81e70ea21d3c13e87130852108c64b8d971a9a01342408015005611446688a1129de44ec0248d170af233d2228c0d504fa1d4438981e70e9e10742148423192e35340158d97002a36fc353833506761144024847fad1a198c67a941f1b59114627480d504fa1d4438981e70e9e10742148423192e35340158d97002a13cc24086a70d7a119c5068d1708960ed6a96898511420ed2225c7710eca0cdc19a8413082206bc407442384fa1cac2778423084e0faa214c0d506da1dc4a4d874f105a0cdc19a84b726ae106418a8317062219ec3398aff16fa2dbc5c18b99172e2e4c10f83c7108226a2213c03f12462844a77913b227e29140238d771a2633cc6ce8d4b29022f72211c72b04fa12042118cab1aae0134051802b19ca2844a77913b03de348c2bc8cfc88471204395827d06de0db41b183710d8e108c6a88c9f005601340518cdb142253bc89d92591a3a15e467c442389de138439586a704fa0dbc1b6836306e20cd419d913f1486507c21180a3196616242fc8cd2884731bc6418c752e9e31da20ec90101a90fae1e58cc887b3031469c43cb814632421dac081066e0cd435e93ff22aa0b540b2962883cf526c0f386f3194d079ea4d81ad1b76079c0518ce0865b29149ab804505b256ec6aa41e7a93606b46dd806709c21cac06a87131422363c8878d5529de1aa4690820f075a4f7c3a7912d1b922614ad641ad8ea203560d6874303ce0cb406a8cdd0de60e1e0508ca281ab0db4a4d836f05da487419681e72212026c0e1838707960ed41ec80d50142327a06ac58302ee0db4a4d836f05da48740f383eb194e035464843eb8142079a1ecc3cb035a526c0f38ce11992336c27984810b0656943ee83d8879713a42728cda876b526c0f3832d06da0dbc176921d01360ed41e58c6f015632da1ecc74d19c90f2e05080a518f90ed61b7836d06c60dc40e68c77014232ca1c3c36d29360dbc17681ad01361dc43ba86bb09ba164c1b88f5903b10d1e9b688a0865b526c3ba877106de0db41b882ed0d76026404d84dd002e022c0ac832d23920762196c36d29360dbc176809b0132005c04581590ee21ddc2cc40d5890213cc06a41e7835a1d0ca4d81ad065a079c65f8d6b1ade44f40b2874d097e2f0ca88850b0a4a17a42e08d6709ca1f74b5091b90b650cb63568d6e83cf526c1b7836d03ce0bb490e41e783ce526c6b781ad0e261dc43b2836d190e1d343a1882d178635ac27486cd130a027c69384bf1f76203c6b3881d0fba2824a6f432b896a10620f3c1ad03ce1d0c6b541e78de606b43a68bc309d218cc3898c87004e12fc244848d0a4a010c676964f2d1a359c1d787bb1aca342408e80bd02de226c04341b1807a0b14ab341ad835a1a5434586f3121a27f20d6c6f3035a27f403386bd143506b60d681b103ce1bcc64b41e784aa238c6a641ada9361c4c6b78d610e56019c27086bd0d4e) (q (ReplayFast.packedGroup 6 0x3df48f684ab0432544448687970b3e13947c191af0a5e17040db8f1906b63e042a385111ef60d042a18be70ad61a1c5f4459f899a3a5c2a284ab121a18cc2d28f7f0b3e3e1c1da8f792152173e4c2912d261d169601984ab12fa3df42568f808b3f13148904545876a3de42cf8dfd0a8a168e0578f7e8a8b15147be859f1bfa0ed47bc8255099a3a5c01f84bf08a2122c319852529da2d2c89e8f8702ca1c64279850b0a1a17a42e0874d0d161a1c7c18f8929622cd45a2904305f221044c991f48b3f133474b857789864e6c7aa45458a8a49546fe4545899a3a5c25b890d04f23e1c1da8f791dd210647bf86790ce62d0a266c3b51ef213340508dfc899b0ed47bc84cd01523dfa266cd051a025d1a1dac3b5099904e6081813889f3130c6c843b589f23a5c88783b488f31aa41509252876b47a47bf83b509663e021dacf7709f23a5c8f48f7f076a11e42a287171a1a3e122a2c4f91d2e00fc2a293a11f09151627c8e97169647a47bf84e108f213e474b8065051e0afc7bd8f812da63e243a78015169a3df478c8137096e047452b4479a3d23dfc27c8e971f0611e47c286a70a8a0a3c15f8f7b0fce4d444c2912d25320b649ab80151ef9151627c8b4b1d2d11e627c8478876b3ddc7c384f91d2e00fc8f48f7f1a0a34045a582e7274244f415f93571f0a1aa47bd8f7d09c2120427583b50c662adc2928f810a2a3e0c0dd87e70bfe444c29993d5241a4dd228ac5c10b7647aa1dad1e91efe13e474b803f27423e147c382e726ae3df4275848109c22d2c15f8f7b041e1aa48e08047051e44f401582ef19fe340c28a8f83076a06cc78c811d123e236446f912d11062274add828b017635fc037451589023dec10786a9005633fc681859b0fce06ec36895a901a6261412982571f0244b44988883116656ec14593cb0a2a10942a288888adf44cc7bb44f9a3d2028c7bf44d19696247489e44cd84fa37f223fc5351ff911f63578dfc88f34c1474b4451897e1232225c2a32db9014615e8050849f0b9c127873904e2470404d8327002e007cb1a442988520c1c1828aba88532a341848a88884f2a0c0358a0a884710cc3e6441d88f2531c216815e88271e34776415782ae0ef21ccc78f07320d62089c11328250fb68bb916b0dc90fae3f3935087b30a4c9c243cba66e195c98a93bf0b8a42ca1dad3f71fea0acc5a68f2d068200c401f913d1e9e05947c0820f075a02f49ef88ef24361e04073822706db14946d343399696570489e4337836e51a2196c54309ae133426884ad0be60cb44b685e10dde1be49e390a3092d0cb62568543099a134449b894f2ea1015e196805700aa5842196c07900f609ac88143178bea0c5a18ec6ad09e6251a137c271046503560d8827d01aa09ba18bc4b12f2d09be0d8831d00ce04d4040890104de0ad420e426f836204d4480831d2d4a06c409a831d12020c5c395806709c20cdc1378339115222344b8836d0796017c9ab84b72382129416c832d070f1aa432d84ef0e2e1bfa19cc06709c21cac19a833b010e028c0bb8339283e327a1b6c8a10902019c27086a92a5d0cde19b833b039a056c04d816505b25c5c043431d9202353409a8c97004e020419a833b264a0db468b83b51b5a507c67a831d02de36d427483d9010e22a4450888d0d520e1cadd43b586da345c0bb84e7007a0a6c04388a911422234612804908ce0ed46dd82e726ae0c946cb82c126da1aa46da43b5a6be1ab41c3c2d926ae4db46cb436da89a29a40e68a431b2e33d48c18dad053612049508dbb09ce4e3c450433998ee05bc63a431d99ea24046a68c9706c60dc419b8335268e01246d2813b06820eb408e8a38862f009c0178c8284df028c63b4145854625ea09ac145026a334425f8145026a00f42868cd0826b47a401f87710eca0cdc19a8135260a284489f910f2276022c6da80491b5a205c6a68cf503261f9c1a08d17075a2f6a09ac4291b2e00fc69c827d1696005464b910f2742022c14782bf1b7635346da81650092460c107802b038604d468b83ad27be23bc478921b1196464c9528cf5169a36b209ac0491b6a325c69c87710eca0d8c1b883350fd24ea46d6881719ea04d43f38119068229220a2c14504de1cac01f808b02ca2d2c147910f227e28440338a45084e367427c8d7684df05140338cc9148a017c8e09357008a338427682d9197a1c5c0f3c4b7053a15bc20c4145828a00e401f8c6f002e019c27091c1062e33820a2c4eb0902019c395890104fa46dc02381e7197a31bc257826f19b6051465881cd230617b42be8ce10e2e334a0a2c27d18de00ac39584eb0902019c27083350676160c14e86a9041e2f749618947116632bc47a895b27be0eb40a28cc30bda069c9a785aa84df24040f38cbd236e011c395836f06da0d8c1b883350676507c5218caf196602f413743178e2e161466b426f84fa31bc01584eb0902019c2708d8883cf46dc023872b04fa13ac240806709c20dbc1b6836306e22d2ca7791c922762844045828f02ca079c19c831d04a209bc92c95cf1a3909be0b2872b142253bc137802b062e019c2708d0f19d20d04354820f2282236411143398ee21d9403386bd102e00f419a833904de0c5c6878ce906821f9c5fb4339807a0dbc1b6836306e20cdc19a8d5124b233e4ba68d1c863b019c39587170e42) (ReplayFast.packedGroup 6 0x2160428e0b031a380c044821d0582218210ec089010a382c0c68e0300ea37940b2864d18f231dc10e951909ba34bc912421da44a218440187f70faa119c087821d1bfe0d3c9ce96fd2a9a0f0a10ece0f0d5a384438d84ef08ce149430284e304320a6c107821d040250b42be93d5103a27ea10ec46718ee260c0978411263638241d48e05051612b4ba241618fee202498a86570a663b443c1408998f231dc70680a91c02022438b903b1c1d02260428e0b031a380c0548e0100ea3794706825d1bfe058470886050fba02247044161810a382c0c68e030152380403a8de502c238240428e0b031a380c0548e0100ea3794706825d1bfe17fc04485a118f231dc81d8e0f09de4c6c7028481095a334a0b0c467069604bc13d821c8113138c63c8c7722aa26148d2912d12a240ecadd8e0f05b259cc9ab8862810b021403a910b1bc902162718c7918ee01d46f28e0d01520214700903b1c1e382438b8a67235e18cc25593691af24f1a03ac16501a605ec0b7802d076a022425087c100ea554c7038861045e1f5440688051c2238343908c7918ee40ec0b0954b1c12182c434422f88ce138c63c8c77045e38342768e090be621ac20a9423067a0ae46ff83990d5221bc708872110e21ce470781611c0a12042568505265a25242bd893d0b9a179c4c181c3040121c6706886f1c221c8410782a30be631e463b8c6310e213b42718c7918ee14144a588db2076088ca6892d690d338342718c7918ee45548d288689097315462b884b181d21be30c874f110121ae233886b1c22186442f874f10fa164421c83c290d70ea470682a31c1217cc27684e318f231dc41a872122be21bc9949559057237fc107886b27bd21c625681611c0921be7068721054638242f984ed08ce138c63c8c7718c61ce4707881d0f3a0ae46ff973f10d72234434c95102c21414431c4ad1c0908be23382c10e8a5564117942290c302a4700485f8c32532242dc94b2316455203ac4a100ea05bc0c380491a36345c3e0817b076a059442d8fc50c3220b23f6cdaf0e821fb242dc835094201d40b78fbd04fa3e5c0c380491a36345c3e0817b076a059401c86af098649e4416848b1f8218cc29784e9055e1c8c42d8fc30eaa13d440e90a9130a014c92a893f00f23ec42a391f503fe150c17c8c0c90b7346c68b91b487730ee420a407584fa01d2416c039098649e424586410ca214bc93a880b0b9501d6357816f01a602a406a8f9d1a16014c01c92551f323e542568543098649e4245807900f6268c33c80750d164cd47cf47f98072130ca5c47ed87564f123e0c189094205bc7df80891c1602a413e8f9a89430624416816f02f60ed404494e11c150cbe1d586e0811305ec0b783b50fda0224197936701421d447cc432f8112028c0b78fbc863f49d42e442dd8f561ea4250426787565462044c7ed014605ec0b783b5030e059405080d510b6346c0248f9701123e4415c8271237a0b94171885f0ca646ac53e40899a3640ec7e1804908ce047413382dd1f62017c98d954d2a8e1fe414d874f072e3f140f0808885bb119c08e802d009a12c497c8933127623b444f806f04a24d1c18f96571f81099e68d903b1f8634640248d15023a00b414782c11f8213a410781611f62120402684b109e64be4499893b04ce227c12b806e84cf23b49d5888527be4e8c3e080bb084a0cbc16e891282c340ec98d84b7003e0da420c943909ba199c133816090bf119c15c83490ff31044aac87f90785216e3f6882d82f605bc7ac83b48fdb05bc0c487ed01423e6a3f6c16f0312028c8f48fbe8fd34efc4e1401f8b1e16444c384890a6a136c93a86670c62007c252422f858254e4aa086b5045e53723f2c0450f7f4a0c329864309221eee93a92208f73200c3a086e88f5f1ebc5c5883717111ebe420883b17751e765df8b8d10962ef23c7d70701e90fe6021853707f11e36354829d0d991e0e1638c708efb15f43ee933a8ef71e541ab4777a5e2474a1c7c23d05ee0e3a3b2d607039a007404a40918586024237cc27d1c5247a4024913d0eca059413e8e290dca47a402486f9207a44ec0c98f3525ea3e323b2c0ad1fa51d6e3a9921b12be4fba3a9c0bd094d1be637c913f1fa51be68f486f900911d2e02f89b71636076408884b528711cfe27287dd2c4a4c7a37cc27d015a15ca377c589017a4b0a372d1e9009219fc13e8e4c8d7714946c9467f8d7619fa363c2a9075d1aee35d90ad01463b9403284f71b0a360c057913d169644ec1d78193051e4c147d387ff29d640ec4869511216218cc3cb8b6b0a7a120428b943921311aee0518ee5007e02b48e48ff48d271454a88467f815a3fd233dd06326923b540568dd28897112c916465f852a25fc75c4613834633c22eed5551a6915be2b78adb108e2b3a2b7c84110aa2b4223ec4db268a4dea1dac47d076a3de414a829705223a5c2b78f848bb32c6c0ec45a589ca168e97c89dd259d167e26f90cf0a0911f61da8f7908fa3ddc2cf8dfd1f5e168a2cfc47d1eee493c23e8f771d2e0ed47bc80a9250e3dfa2a2c7930a3214f2266c4eb0a8617cc2f1447d899a3e1423e83b51ef215140508e968a8b13347c294e9076a168c7bc44cd876a3de42668e970a8a167c6fe85a50b4517469e9898a8b4b12aca068f7d09623e022cfc4cd1d2e15142d28f7f0cfe))) (q (ReplayFast.packedGroup 6 0x2b841ff8ae315be0aec1618fdc95c73f7c899902295c33fac8998fd08d271cac27b8d310a821a4a413c7a92d29208e17388230e562b7c15f91c100b61ce427b882695bf52148e04a93857e50aa4c0c3b5075a2602548c6b10e8a1c3461c866510c1273e8c18b4d27ee42ec0e18f310ffe0ed4840820f02e202f497645238b1e14bc291496189ee3fca48fc20f053a1aa46be95ba8bbb137c270901c88df177423748d5831a2352430c6b110c24c622eeca91123e17747ea802b1a6a01943958a93200a490c8c191c1051e0afc00b804700b6083c3548ff1227a05940ab9001096625845a68f4f1e5204dc1da811d017a0eb44e7897892c340047f882e7200a1ce469a872b09ee400c2ff89530e42402441188279ea20c9c87a88270c3e25824a9c7e709c21b3c8ed9618844f1b444a9822695272a4448f8d350e560b0c9214a91923e0ffc80345dd8bba247e0578fe290e7160c1da45dda21e11be0518eb087ff13dc00a8adf15262d2c88782c3057e3f548028ff1005611bc319890d09560ffa237c20f26d226144c4912d0f025cfc48f83ad1e52117e9d483b487ff13dc00a8b4b0586401438b84e1057e3fc48878fd5007e44f454884ef121a2adc80086a120121d3c1ff825106321a5c22f894b0a0a17a42ff88810b8a400a22fc20f2316236c47693512f06088a1ffc4f7002a1a84804874f0bba1cac193846f08be4d7427b80150d4240243a7832707fe1c5c2708fd5012a03ac01193c70be609244a5869b231623b443993512e7e0f4c5f54adf92fe2a4e37584f701462f52548cb4b09ee005435682e7151e54ec16c828f06220c3c0518bd505760b0c15f8fd5200a3fc49af84e10e2e44b44768985132644f49b496a726a211e4380863320121f54801881b156e170443e4a8f84fa3a047114a8d832e17321cac0c90086008a199c191254d0cc6198833311050d663cd839506b12a2e90d959c95131e6c78e467f8cfe3932543c79724712a162f590c081d317042df841a81c703a400180e295074d64406958a905f14bc2e447cd8f9a36344174a7d805a01d40434a69890215f493b438780be4d5c16c83870951292623588808d8f0acc3634a4386d22d3a51cc64f0ead113e931804885f70bec227465f855a197a1bdc37b05d90fde3e4842d07ee0efa512d54f05323b32511cfe9015a3902510c7171db9287e3d287a710f128767ed809891bb00c446e434382f20d0a4eec2b713b91c1e21e8706913b07ec44e49578e4e255a3abc6b50ead2686149962a90bf06bc42f477d89ca1df223cc4e508f10c76240831c879726841e5457384fa15ca3fdc4e5263d130626087fa87c70f8c5e949cb908a272a50dc17325e928462789660937700b44dd4a0d8a3a514205fc29d017d27ee14e92b480d300040344579853215e24f8c167292927b614e979c93d704bcb0e49e9805a59924f3c4f52b9127962be8ff891bb0ac446e4343a25a0d0a4eec02d2d19071627381c493b300b4b2746a189c25b4a315c6a10c550496261812493971c4c63449c589ce44624dfc17f2695162e272858a818b076c06249bb856e59ba4dcc7a52ba118262728608936b1394ad749b38056464a4d8c4812be926b626d956484bf290c7d1425b84be0d7c12d44398872459a1b9c36706e526a61d6970a848b0914338497d92fa09f45e180b101523af24bed6b31d7a02b46f143ef8f360d6a182c3ad041e0fbc18282f90446533446c454b814239aa02ac05900aa152a4bbc5fb0be2435a4bad39f0ae925ae74f8e8b02e63bf24abc7210e3642423ecc7d9078e0f7c55a43dd8f3a07bc1ee8a972e2252724a7c187291d24fe2c991249253160c0b992e8924f14b408e84b30bfe15d248ec5f715e11d1e3a39206922f4fac973490389da5a8a434c90310d206040c2817d1d1d2456050907a9227244c48a8bb1107a2eba48ac84310a22ef2489cbb5177220fc5d64905881e2412488c4e52a22243429286332c4a16c2484c4b725111f063e093fd1db124162e292e492073c9c4348e8303163ada480c0490bfe3fda47fc2a3201d21a647f8f5310d23b9a47fcf271d5d238e842827d1cdd22762e08626913710c4217809a911313bc66941f983f2487a43ac39b063211d2227c41f089d21c634786e890df1aa4996409da6ba0272435c7a9049a0dfa434c17f030a3a1a431c6a9115222844468c7f11650e2620f823d07122422385c6b10e5a1c2a3f7c04d023a01ba3abc7410fde1b8231dc63b0eae18f2410cae922da208476547af87a62a4a3cec7af0f390d162f6857d09da0b9c1a294a10bc90d16276896b126a0d1402391c090c30eac892432f8b9a5b9c1974809813e0ed2117c803069e0b1ca3a4085810a381c11791cc8f070b1c374422f810a381c3a1822e89434bc4407422f82ca01d46f2822f010a381c2508e0b1c1a0a8c389804309ce1e0c29288090c36141c708848d0fba1df43199624901301d46f28783010a381c0218451090e142a3c1c0751bca021470385a180864f6a250cc7918ee185c2508dff26ce1c4c29b917f0b423814706848109e213a415a86a9257d168630b8a670756450a250cc7718f2185c23eca6722864a0c4dd44118a6e594a117c0851c0e01d4117917a8113203404443c3858e5b62117d16f1bc908762c892f10b99021604280a707690226a5d847d28c5) (q (ReplayFast.packedGroup 6 0x2b7a547c3410a5a2a3a572c34101c52a3e08d80e28dcf00c48b145d3888a47ea15dc16b0ba504c637382bb1c3209f4098485b901a1b823fcc4e32d161f7c42d472b82e20ed2373c13104fa1b9c098845f0576320457284e302621b9c39c84eb090203b43958e1d095a490c4c691c105ce011c04d87f90d7a0b5434991f9076a086c2c4885c8ff30aec64081310dce1cac27b92431c3a12b47098ae509c613ac7108a9105821fe2373c131057613dc5474161858e0584373472f8f521e9434f413181da1cac27b872f229e014c01c813095e305dc1da4aeb898641aa572c2bb01da373c029803919761cac098c4c302612b8e21f87cc95bb07b46bc8478939f17b48104981858e513a49cd4792e392166396912507560b347a647f99c42385c70f818d151e523c39986b123824984b6888a08e5f13dc83144d58afa167a218c1a1019e489a183c01309aa5d8c112426385b600149d2414d895a07b2076c2bb09ee03b413e8a8f1c3247042408017008e4e84710814d1c3e2d349fb8f4f221e02346f38e17076a384c14783ad017a083c0188978829b0aec076827d09ee2a3c8e080172742388470c814d10b2385a0a6c6a909c21f9c2be85ed2282256c91e85ae81db1cac2188b4b227a0a3c0b28307239648740e182d901da2d3494b89cf036e0ed419c814d0d52098c1d78f250bbb0eb456e426389c20ed416c81c302ca0a3c27b823b04c61fe46c08ff1002600441d6972f27bd098e2c483b4829b4a0c1da81b702ca35148408f310a2a02f455b814d0c92233493a888d09ba1a9414440ed860e487416c91cb03864e9c029913d02ca2d2c147803f01da34cc5a494a7033e17741da82630b061cbc3fc8f291faa13ec93495ba8ff312042758d808e5f3cc427d90172202256c49442638e5635043fc40ed88620c1c5a580ed130221ca094c05304c604a2076c307227a014c0dd84c301d90c1e89e843105761cac64083070cca145419c8653156d0c1e15d8e1909d612045a5828f227a00fc70f84df060e2d24a538d33033e38847098de7076a1aa41078bdd0b06011c88392c0860f0aec70f84df086238642758e151c2e1cbc1838e210e4a1aa48478478860f4ea46f384df1696320489e8165051e00fc3959133224a384c2bd85950b2e083c018834122f217b42468491095614942cf85ab060e505c4b1472f8576385c70f84df1c3213ac24084311696385489e8165051e0ed42c183ad184a56e448c895b1c42520c712872f0d62387c26f864d1272368a56ec0bd2b8d273e94b93a7239607641be86649303472c892815923d924e62f68e1e8af315f42f685ae886315e449c843092c35204adc4939969624e4699930c92731af4439d24f059d21862558680886344f40b28b4b007e15e4270953b0576388c70c84810862387c5a68f4f036e379c1da8e17017a279a218ce150e4a138435e8861076a067c16791cf086212ac0f68e1c90c356e42c18e1718f60b147094579aa7621844399005204615e4480d24f067115e62408feb227a2d2c80e85dd249e15e2439c6af10c344f40b2803f2a760aec70a8e231c421c7c8998b491c26385c98788ef111a486c4a8864d091a124470e84ab0a4a07b470f8b4d1e9e379c1da80bd24c907b626f81ec904700c41a083048e1b264cab745799fba0b3c63d819f10e510c64a589492316572c23c83b51972385a1a2c74100950aee39584f700ca028c15d86bd068a418c65d8bd5131a0b9c8e0809b002e016c2bc92430e720b54349837f086210fc19387110e1719e4342848c8d2709ecb5e457989ee01941a290630146117c5ea446fa506123424586490f75117e329824e87ff257c90d80e2868b0aec27080af08de13ac2408065068a0ffc22f91c1002e2d2c89e82bf02ca15e47a786932b9e0ed2372c2e70e721a448e28711064e1ae47a894588af344f40b2834516960afc23782bb07fe117c27086a90af224e435e84f71a82208c39c90150c4e408440a92450e42182c62b4579857611bc1a283ff08be2d2c15f86bd015e12bc03284f71a62150441187390dca189c56e89011859117e0268481221e3f7c015829d041e00fc5a5913d057e05947fd845f203e2d347a789811e65117e35484e112710d1615d86bd015e11bc02684eb090201945a5913d068a3f4419c845e868b0aec05783450d5244f401f8d2909c211bc032872b0ca63f9c2488515206a288a22fca23059e34cc0cf8f2517ba0ed21a2c2bb015e11bc7f6871709c216147f342bb814611bc25780650e5613dc15d90631d722f543a28a910e1a0b9c75b865b1f4a206c1a242bb857600ac057846f009a13ac24080650af2117c56f91c123060b0c15f805b139e177480e87ff1a8a0b9c39c898d0e5613dc2f6870b03ae47e487a83271ea20e74812862328de1f84b0f470ba03a15f40e183b51e7a42040ec8151087e232c38786a509b1117e3958d291fd61cb489286b10af6199451184df007e193496f89611386368c5a48491051e256c1d785190f26309422f853c8ccb1ac4892872d10c20eac33286e1009645c43854579857611bc2bc83ff260a408a2bcc02b015e01342408feb1fda00fc5a48fe7075e2b8c7f48b4d1e9e15e47924ae39fda1ab426f90348af315e41da4ae18d5a160c1d6890f06390aee051806509ee0aec8318eab1d724aa45ea42bb815e) (ReplayFast.packedGroup 6 0x33546b180a11931166605780a918e515160518cc08617111c185452186d2148228ccdab1251108e1a0894f11ba2a2c45243059e8a2ca40188b2a849f530c2a3858f0b9903b635780ed2266193c182824f094d0c16076864322661abc39686b11e5e30e44fe869d05010aee48a8efc8503321c2a240ed81da056e173809b0e5a3e9421f82ef01aa209c8e0805b21ea0c9c7a886b108461372076c6af02b6129c07680f9807e2d22076c6af02b6129c39684930d621af407c806701da02c40568c89075e389c89286650af6288c26f8607030a0a0470093a919010a0614c8c2512b61f042d740f98d621abc0ad84a701f24ea439690bb1902449207cc0490d5e056c253872d09021ac407c81b1205638f47cb8d630cca44940268b271e8200ec3268c7d092214cc3ab859881f31cb4357815b094e012424086b1052626348928c390af60aec02680ab1a723f5c1da866504aa00ac10783ad164e113c806830528c23cac19e88d9123200ec85294830c66404c37087570faa452c1f883090b3231fc596851905020e8407c42bb8d5e056c892857b0e5a012414986b11c3638b4703816b041e0eb4a30891905761f063ea89c2894f4d24831867b015602c46ec415b82b644ec0ad86af0e5a1ac44fe9387131a216461c924121fa129c1a58465034e03dc95d89c309ba14cc3fb85988853139c2c181772805056e21494ef08521abc39686b113fa4e1c4c681cd127e30e404b90fd003a056c253819508ca0eec0ae82070b2a45e44c8861c894f0b3496f4163997e02bc0548dca82b7056c0b181950b2e165416691790dd23d3485344298e5a1ac435e8c390852449425380670cca3202253c72d0852449452386b1190201243578481161e329c6a68d1719ea013459344298e5a1abc3588c39131a4e1c24089fd0d3a43f42538429197e1f0465d8dd31d323b6450d8ed69977028c2718e011c4e390405e829b0b0632ec9c54cbf9bd6028c74244298e5a1ac405780a91ba2372c6e68ddd02e6208c6ea846525be270c20788030852378c1d1872715a62aec3e68cbd90822b5a411c2911045129e39686b10d5e30e44fe869d0902129c8158e3d1daa3e5c7a0907b009a01d405e84e72715129e39686af0d6230e44fe869d090232e465e8dd91d3e3b1477e804d005602f41078883116e129c77d4cbd814232c414a8e2d1c0e3994950820f017a139c2c188a1110632ee85e897a997337c40508e8a996f02c40984b278062083c1d68299163e02f45934b299f362ca45954cb3987240ea658c02f005a3cda657c1791d3d32ae1ad879b100e1732653cc99192e1992047c1a1011d328e46388ed1351327e03a81751e41326e211870e8d3b1a7442c411382261532648ccf719ea1de2646cda91b4a1de2641cc832449322e0e68332990f270c98a8c83a5e234aa4bbc5f712ed32063268ab70a3219344e19447156d151626e89c30a8a4c522acc1831fad14762ac85470a3a137263fc0cb01921662174d39709b904a697d921d274e34cc1748129059d31f655b86e10f2631de97888128a4318bc011852101a131ae39c8c6a98eb12ac6c84c719bda06346fa4c6b85de035402282710ca64f443df457fa5060bbc06a8657177e0af413887450afe4b72634c0c905de035402282b9069e2ae4b21864927391e0e32b8782956702140bb8ab2984305dc0424bf7849602725f4c4c30ca645825f3c7df247d2ae62c68d2b2a39058698a853b0a664c8432b81608adf15bc55c4783901a1e0a29cc53926f500862c980450572068cb5c881902be192401080cf077632325f0c4df0bda5a4a5edc597262d2f562c1960c97a706541dd815e977f14bc98a4bbd803250ca5ddc6b32bbd2ebe35695a69757530c621460982da160c3044b9984fa37825cbc27d1c692e4e13e8e709723099c2e64b8990aa2f825c1c4e109be3c325bec59320c216fc00c849096bf18645af4b7b85de035478b8ce720752dbe16093f2969f1ce45a74b6b84ce13725b1c53728352d862c9885e96bf19343a282ef01aa11ccb7f83452d024efa5a7c2e7104e40ea5a1c7412dfd2cfe16b8a9a967b12bc2568e3e9677074c65a4b398072130c59bc48b091a14d432087ba8ed700e426180532502472c37991b52a3607444c6807900f61da43b580d1042e01c259ac0cf27e12cce0c696f0966312b45ca4b2f8c9a390a1f5d18b07d50aee222829305752cae8459133205d2ca605e83ad041e2c7c593c88b09ae51f2592c6a513691e66303813085ef1e6455b4285841e00c405e83ad28f60d0446688df111a088c17b8284964700c49de4b2184fa37a258fc171017a083c1d688871192486258ec43500ad02460d9803b012232247d047ed90022b643f647cfa482586c3e74ae182f22b82092c6af05a6049258cc2c7292d2a4608d8a6090b700148df48598d621cb45489125187221641d5885a962f1c6c4514b158e821892589c27d1c5d2c4685791c0961f1ac43968c390cc9174e2e98bc308920eba586c0151ce12c2e1b3824a96134ec443a4a21933a228a485c7251441052e107829d0d5223b40a5890a960b1aa41508b02923f14cc2c6898686630cc448f4b038fce00fca88848d0a4a18cc938858a8d8f067c89e43eb8d8e0fac1d74b0185ce209a57fc7e723a12bf655b911323292bee16d93a495f300548774af78586)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1224191854107b607dc189809a91832304aa78eea90871934374883501da0fb435792e507ce204c46b84890f121504460861d12251cce0d683190e6607f21f4d17722d6270a180c30107d2304a399d3d1277d0e4e2fc883501da0b043998843163e20743128392963f210c16080ed16962c3e58780a7014609f47114b0f963e3aea421c46701da210c41a82c107da1934aa386e9223a1cb2399d34705822d2c38d80ed0e66029c58f473381da1ccc75d86af161d1cce41a80ed05820fb430e8467058217e433283290a021a5c39949a9853e26a2561c835159a18c45618413142d0f3e60183cf17e121c6af292692efd1106870871d20f50e4e41a839318b211048b594d10bbe21c41904b7585364fa259dc3ed17612cd623d85d3181d2c7e0568b9886a720d41f6835316e52c3e0518e2295b7083c14d93fb050d211e17782db108e534460d837315b52bde16d883e95b70bbc16d945517a12aee2be85891f7d2ac698d82c12a8d2a962a18c4c939708641668299177120c641894d1167526760578de090af4ec423b485596de0b94171933121f901a61a082990b122c7c1d681712432233403488c890a3028c76e484797a257bc5e0483f8d5a20fc987439398b257bc607435386a653141c98856908b065c2c98cab1551210e41a880d2a7206bc16084672ab245dc99481ac907f267438047c5805e0ac4b7a43e7a62a44143e292e487ab0f5454e8b7507a22dfa1eac83f07ce0f545ec483f95620f3c55247d990ae19943ec8855108e31923ecc66510ae306c41f8c1682bf06540af4733985a301c4228c2e886f201c40696ef22960ddc21b8b3511750f6e55585c31226215c3ec83db139518c6318885110862b6a396c51b0c3a1992358cad3197a2aea0fec5c703fa1732321c7ad15a50a066188c35106e30ca087c73309b903b6396810f0c861ac48d986bd01da2bdc61c8b0f05012f8eaaa9644907357a441c4bd5855a2f9a5ddc4db19352ace0408ab296674e246384aff89ca2bfa092d24f0249235627288d492c313944b04a2589ca56e2218c58f086123061e28a24811323040444301909e0c02546c27717d12a1e2738b3291d313945ea476b89f21daa0b0c8e902c11eae3d58a869337164c54647ef89621fba1b7c36f13352e0eab5960095d3138c5c143dd8c8e2eea1c4c41b07b90bce56c9200836b0bcc1c44089836a022253fc6bd15d1222638b88888dab136c36a49f1853227c200fc4b7003d1fbe01487ee93370de44cd47ad8f5a29fa57ac29d15e92f7e1868f5a97af4ca488e827504652e260518c7e8edb1d843b6881295ef019c6cb422982623ffa083c053012e2c6c01b836906fa041c96d822923f92b3e63e8eee954f12ac97148539d4205c47464199833217e4553425998aa214c62b4199833209648094aa78bfa17bc8064aa3839a0572550d5eb1fe5152ea1f854a9077316462b883b181d290e01b8475243e547a429c83718b1213601b8273072e01da420c8410091212e521970e90734d4ca6791468bbf212c2ef8c5b10a6304a3eccbf517122faa2efc84f109a212460843019072213460a42fd8fb22a8455383cd15450be692885df16a50bae0eb82ea85e30be4181830105e22f0217cc2fd16ce0be45c342fd86120bf45b249cf939e2fbc60049cf939e0f7c1e98bfa939f2f5c1e68bde93970f3c5fe43db87b60f245ec454b8a963c0a3d7c7af009110ee21f843b0e1d21064208efd03163a2a420c18d030e3d9a3d7d6af195e3bf21ebc3d7153e1ebc54a466590ae451462a8841181d18c6567883d15a10f8e318940f07c62f8c1e78bfe835b30740d68c631396212460f46318882392ca0741998bf6273a087c6310332012407691b3208a1abc72b810f15ee41b43328fb10156181c7ff913b1eb51996357819901da46cc0878af720da395ca7795988333321c3578c8101da32540cc86bd00ce1992643c10f15ee02bc0cc8c810d7a019c0768d5f0cc9320608781990d7a019c892858f0b22555401f9179227a145424847338fa60efa318c0f9021d066607681990d7a019c0878af7224a1abc382813129de42543184705815a563a318d1250d621cb4640864d18721cca290ce411c0238fc28c8dea8333043c89286bd00ce017c9ab89b7141a12a4382803f033218c4aaa805f224a44ec957898d0a4123ee5e186050c16420a034c8df243601a2337c5ed1f2518c602f898d136e176431792da83331ac461c91250b2a00fc17484910dc21e4c29e819918724c7433788fb0c6115e626f8578990710fc9aa410fa366043c0768eef0d5e395c0ad80a120d92166baf86e08e67320c370410f821e1af40338858821f09e408786af0e66028c0768c7f815238ea399c6b10e661af40338cb317c3029c098410f81da1abc6eb810f17c131f66eb8be1815e3b4a087c0ed021e3bca596c0ad0261043e2be85ed09da1ac439982e70e1e206c056809b0262070c0e6810f16de179474e828f1dc225a40bc8ca29653495409845d98bb2025a545c5ed280d297e01a919a9323046c2ba494f849212a249fd6cd0d1e21e248ac9151d860a7c81b491585365ca228cc0bd0a311fde1d687f6824f01041a781a7024e297a411c61d18591fde14981792906597c48c47c18afa062c2cf469d8dc21f545f0460782e2208a2ccc6070a8b16642a28c888c0f) (q (ReplayFast.packedGroup 6 0x1abc0618dbb1b7a39a486d8f6b0bea047410f880d100e01240d2822105924c5478085250b8a0e4a110c04906b60f3a0d2c0ed1b7a36ec37186d50349087e32689c3277e54d20fec8350a3607f403480ed106a0fa435780c3043e207462c871d088238f42be8221051e41e418b906d2492422476a830d1e8108862be86af018601a4076883507d2207462c871d1c7a28143268c5109ea1af459d863d20f21f6418b83f720da300c924852705063b5481584e72a01087e0fe806901da20d41f486af018641fc8708e69043e436c110804922e6111c3998547218a150c6248c43181620f44338c44844320d407682c7080a41443ec8255223a0e8cb6a421f81da193437186a521b62d2c40f41fd906a146c32686e9138601a4076883507d2030c0fe881d18b2317c220830110921f8462e8049073e100c5318ad10b4e30f20fec6a50c9a03b487090db103e49241658ab7218a0124a6185430fc2311a034c0ed106a0fa435780c303fa4d1c8858d0d009208843fa8807043e17f42fa90db1cc63bec8058f65103a009c14f8187061e0af41ad904b0682280442280691f790c3e7b280490cca0d6c5bc904a843f07f40618221100e4d1c024910b01da20d41f4864d0d5e1af41a982bd06b60f3c40e8c5918a22fc41e38c5d0fb20c641878b57179e087c1c788e50c750f1e433911d182a0d941e388eb18050f3e41a8e6921b63dac828811d068229045f88beb231220f45f6435383fa030c1108807268e0124686910b05de0354076883507d2193435e81a5103a314459d863d0fb20fdc8b483ce834b01240768dbd1ed63c040d283d12a9e499c1a9422185de035432689c30dd254d435a86b30a6a14bc9df8c8d0f4a4f442fa83190bbd07f641a851b018607f440e80ed106a0fa432686af0dbe3144502822105820af4161804907ce0c64a6c8b5717e2087c762904d1c5a009c0e243e7906a1f6460a8789298a204c5f887c9078e300a110c0c30c9a03b441a83e90dbe07f440e92dd16761ad41f38b4b0c9a314441a840711864bfc5f882211d89101e3268c5118b220d435e863d0fb2101c20084670c622fc41108ec50ab2413231ec867265230545f890f90f0a088448389670c790f9e326883514960f9c5eb84010fb107f607690e103fa4b7435290db260a207e07686af1cd23c042739035218a42242938f6b28820c3236fd09d0dd20b0402481fd103a31646288c5f060221243f0831918ba41345ab94c5043e2fc20fec2c301da43840fe8f008ccb2efc88286b319190f6e01781c483fb139c07682c1057a01243e29050834b195c5df92f6818720d407680c303fa19948b586af034a1b7c1ea881d07b6203488588070b8616fc0b18ad7262a30fc06e835b17f1069632686af01da20d4332916b03fa030c2fc8c59103a0f5401f9249169644f455b8b49120a171409f81a5166a04c23bdc01f0edb34fc46b4733a112511c46b46df8e661b7c5a54733807e12442df861c8ccb07f406186bd00ce20d407686af0c9a0fa44e187330c4a187489f8599277e4c5433247338c9a1abc2fc88351076096462c839f103a0f545318ab68ccb5b9c0d7845c89932e24567445d859a1ba21f6c6e1277e12421eac3d5015226721ead6671db90c1671c90fc83fb030c41a80ed0e4e1c6c357864d1c8a07f418280ad01463fb476e913b227e538c55b4393830e2b0a182c6af1c8a028c07c8edc83fb1abc722864d0dd20a3c0fe83af072641d4240804d01463b748438b2d0d7a53bc89d913f1f3e0c1450d8f488727492429382cc83fb0b2c42840c38bf220d407680c307d218941c98c59103a07f21e8cbad02922efc4604393818603b438d81fda60a2c3a061c39305de17e435e8067106a03b4061881d0e361abc32683e918b207f41ed910b100e170c2df8ad716fa4c5446b848922960d6c2a08c0507a22fe20fec0ed106a0fa432682ef213a270c37484db0c3a1ccc4e184db18ce193435787a5298a4efc5fc88d703fa122460d83df0a810c4e32b835481874c141c982ef106a03b418986af0c9a0fa479780c307da0f6c88588070b8616fc1ad8b7d11ae12248a5854107aa1b649a643ed81da230435788350c3a442c3b688ab0992138c7668eeb1bc23a4c7538385805601a2061d3051e5e230432685f90d7a019c41a8bad18b2313c40f845d0db2030c33283ed1f665bea061c2ef061e0c64a6c8bc916a22fac11e82e1070a087c06143ed906a0fb222ec25910761e94236845d064510de00b81f3012d0f6e41a861c86274c141c985f901da13f4357864d06260a3c15e83db22161db4403835b086e3b346f08eeb1d2600ac3bd85c30b7e2df446b8ea71dee1204034477b868200ac671825f13fe01a47534437814610dc654819716fa097a3b6d10b0d5e1af403389c3115610dc6718ecd1bc23bac7498ea7277e00ac03488d709023bda21bc0a31ca637e452a8e0e87b703b441a831307d20e4c30e930509fa20d4357828f057a1dec787857d1bc219342fc86bd00ce0f6c3b6843708da0c6498d8ef710ce1a6c3388d5b1e12070c975477b8146394c73b8e35031a2a1c0179562886f20d433283ed8f1231da1edc30108da117418c93d106470dbc87e431381da20d4982864d0d5e0e4c17786bd00ce0fb496e95470d6a1acc3748843221610dc88e93cf0ef6230448985bf11ae) (ReplayFast.packedGroup 6 0x138439286d5015202bc6e88ddb05521b7c5678481095a4f1c4a5918b0d7e135c2be85890d9e37746e687d50c32542a36fc5f3015e02a427689b726ae073416c8dcd0b1212dc13c8419293e0f5432d896f12e24a7a36ac08309c21c940228653015202bc6ed80610be62b3c24084ad0a864f1c4a586bf0afa377430c8bab09211afe27084ed27551aae2f985ed1cd91a661698bac81071a64355857701065614355c69906021a645bb80830d32149c89f90c31cce437c32991cf156e436425585250a8617ac97c8937128615d408e913b1ed11a660418eff0d56020c77f86bf209e0a9c8738db51b721b5486f869921861b7c733803921b2150c8eb84c324f23da424587970c8249d442f804905ae082e1a0820a8dbf020c91d46d59dfe413c153964909864364186951b1ed11afe0418eff09f2592234cd2552c923bfa2edc5db12c119964b191a508f10aee8cf82bb01f518f630c8805149118c601c92c68c233bf4745852d1df5057e0e783b702bd169e27484e51df907e69d881f881af035c5f245718aba29da1a9d14f2cd5020e04180f106a5147689f8423a2760c3a1e7c5c122790d4e0418353079e108c89f8653284e1494211851d0ae244f489d81650326169a2b8c653284e1494211851d28ee01242b892f91266477c46385a5227a44eca7781651ece2aec3088fbe8b4b15f427285eb0c6115c6278848128ee012486b913d032628947de451da8ee012472b851d1cc615f427285eb0fce15c42d444238ca6473c255803f08461694a578049055a02ac89e8f4f0452402c0b283b525f21aa41d685890c77243c49d45a58846169405582288b4b509c29280ab227a402c80681650b4918c63f385a88847509ca6185251cae398c70d848109e2150c21194af0426012409b8df102fa24742ab8e0703422852211ce631c3617dc30f8e65188615f42728422879f020c5bb83ce8b4f430485f8f5b1f6213943ad451da27e39921e7c0830a3a02ac1148fd720164be412a89331276477c44f87ef1e562d3469993a9201a01241da83cf11d114761a980831cae169c5a6851c8b4f2d2c89e81651cca4fb42728e631be24fbc2b8c56d12b515660be943c8a3b398c70d85f71cae150c278803f1be25d24af942cb8d5256c445a4061896e0b7432991a300c20b2ca1c408381060c7e25b957885774524079408386a6156418f80450ca627f42a58599010602847778efb090213c497c85431266158c15d8a67092204ec3df94c300923c04156871914b1020e0228dd91cae398c27482af0902150c0418e6514ce124409d87bf1972530c0248e69030e1c643538ac913d25942041c4f11bb20abc2748e63008a0c342b68cb912b615c40008083259e14948d186a9095629a218fc55906a6152c18f80a11d8a3bbc77d8255090213c497c89331276227c3f78e8b0ac60aec8d78a670a6e06a430c86910d1a269428e45638afa13949d5431f8b3227f41e88dd91cae38b40178563008615c47328a670a6e06a430c86410ca20c7a2b8c4e91cc615f42f5856d1142256c12188d502ca05dc0248e0701920c160e68e5513d60c122b6c6a92281158e7318e570a86376471683d119720c34732813b00920b5c1a08563041714d4a61835b16e104ee30c81af08d62014b3f820b11020e9409d45638c3237642748cc52836381c024858924622e02122c699048a1a8a2acc353094d155e08d95f91cc50d4e1a9924f16ee15dc1a944a5a08a150c82544238d7e31021a9c4c32c8e0d4a1f4c18708450d4e1f483530e323c0466a8cd10072118626189a287d30f441a983e90ed613a438c80390986414486d90e91b7a36ec0178441025a3dac18690e12352186424586330c821944292852f24ea1de442f87f10092542c64f8422888300e426192c687d30d4c01c84c308821bcc1f444418e32294a1f4d14f13450d4e261964706a50f1e6138a650ae2312a1a9c3d107d200e426186f324aa014c03c807b0256042413583c72352122c32086510d1e14bc2208557218e366c93a8352888343746d48c8d0c32015c2308440878f130ca8d876b24aa0f4425285590aae0f1a2acd0c10aaf150c1688ba6894b435c77d90bf21b63d942be84e5252211de45092a087d300e426183e90ca609dca3886a315d6541c88b9435074a03bc09c43e9898600e41f491d70de6014c8a789a3240646b4a5a8cb480fb260c1ac807c87d30fa480690691df91106412887e880f4a4434043e987a2187c1e783e785a22eb21e8c2a9055e3b121e7c9770bd6402a1e3ceef22722f7c85f43a38072016425c87eb1dc651221c9c2d117290e3e281885f08d65a0400f43538c32217c76082d7175a2e541a98563173d0d4e30c885f05ae3b045ca8bad0ada155c5189149174d018625b866900c22422187c03f096e291448695112872190409f87aa86032d2ca4988728597370c32991a30a2e15241b4837503a20886a5a809c81e312dc02f84a50cce149c01f80f081cf039c9c085b083fb01149788817222249f20d2c4e70f8901a6061883501da1abc1f4806903fa442c0d2881d0442203402482cb060217d483c871d088e211a180cc5914ea1c7471e9079023a3d02165c83523121f641ce847706ea04ea110c81d0c9a270ca9a86b50d6614d42978c8d0bea316438e80d51ac6087a0d2c1fd221603b441a83e90c9a))) (q (ReplayFast.packedGroup 6 0x7440e685e31d3214fc50d84a9070e058c4358edd034e0d2c097941101ee14cc29d8d2b0fe6483c2a2c7d3082907d6079820b01062f0c0fa838f8c320e3a0fac0f3080e016427084ed0416020c06a80a3136e39043558e3f038607342be8e0102ee07d40b184d5922e4fba0fac545136e069c02184d503e9151638b827907a907d60d38545159a27842cf81f51112149407b83d506964aba26ac9b709561404a1c8acd233e514c94740f3880e016427084ed0416020c06a8bc301e633046e98ed31dae502c2f992f90b0a24dc485894312da4abc3da863d1db2249ca8281630386069c02189ea81e7101c02c820b01062f0c26a8bc308d6138427680d50a8a028c2648e410d5638fc2408b3d0afa22241ea898d270e4abc079927302c64fbc296830d12b6167c360914081e715f40d38043248227ac1a592bb01e6070c70080b9099a25cca024407a4aa020c5e1820b00b2101c06a87ab039e3b623d5c05901062f0c105840700ca11ac0ed83c501aa3b5ca0580b3116224ac1ae87ab1d0a14b43d8876b12151ec660694c318111eae660912f2255101e06a8407039f11ac4028a1f039d101e92a80391ae6101c838908309861dac963908d02121c5c35f4407807215f42f684c30ed613e49638109080e1eac8148f3f056a0c323d5c5ed0afa12042a184ad184622240fd8f4903122afa203c4e120de3d0c816908703120ad43538717080d01860c492e880b3020c02c84a7098600e406a835280b3020c1058bc300b2018483d84d5a83614dc09d40619daa41e471e802709d241dc83689b700c209e40e181cd205641fc7cb82b509ea1a9c0bb92931142090a1f5c4810f8901660418ed51ac6082c06a8bc300b241ec0e7c619035e20b202cd079039e12e402c91ff1e820e8e151830c839f41e401c8bc308d613a46b180d520da13c42a184c300ae073c7a0830d051e0ad4546902a839f17ac2be812d034e44ac89b81c3039e03d42f18f970a4a25a40bb91df259d082e0418bc307d6082c26a83a3094d13fe7f38e3f02323d0a1d1c3af01aa453c1d18131014e3b5c76984ad09f2130c59c82d712161eac5ca44d584160fac1d784d50f621f0456782a10f92186427f8ed68f9309e448547c18f0a3a642c487c11ba51f1635484328f631e142a2861909c20ebc06a82a3014638040ba8699099226dc0e18e3f133217cc0b181a908fa2cfa34cc3af02ea162427084ed090251aa26ac3eb0c32082c1d782a109a913fe2f9869889ab13e426182d709fd082e1f584d5094e0ebc76a82a3007241e492a906d0a8613e426191d705ae40ac245820b1e81135676a82a3075e135471e80270f0a3e5c2c481750f62090c83688a1136e44040e192e7250a3d023c2c619125e065c0e687852c0d1ec6278848109d25aa41d747858406081c238915089ab3b541d7925520da120427884d489fb00b4b4444d589d24a0426a43eb87d613f43c284a71d5a0ebc76c946512b615f427084ed24aa3b4c24093ac8f0b129c0538b2889fb0ebc83d85a71fca15f4a3284a712b64954836848109e24eb21f5c4fd09da1e1476c857d0bda1ec46e987c5159e12dca4f827900c225a41ea83eb1d7d1f1676c857d0f83138427684811dae217497c47b1875e130c76b87ab09f21dac92a82d712162cc476947ab851e0acc5468ebe8f0b13f427083af05461e140518e410afa1f9c2f6818d11aa258c4ad8965234a24c48f28e3f26a2021c722800104f238ec59e821a8f0b0a8c27e83af01aa130c01c84f92a364b1c16b893909fe07fc0fd81f513722aac58e8cb48ef34eb44ad44fd875e41ec76a85a70afa1f9c0c682a309fa06342be84c320f217ac18688d51e82259409691e52a0e523c81544fd9c7a009c04388a7224e16bc2f5907889ab5aa47cb443985a210e420b443389e2248497c431f838653da181c12d1ec9044e440843310ed020e04181131b6a1de4181831f0e6632dc01c84f90986475c93c848b0c6619443208525298613540548f151e0e18643d844d59dea368486a90491ebe138c93a8784863f1de40418cb706060c0418180390ef2044c6da808309da2ba427c84c30152337c77a8f0d1d96268c240857d18f63c4a181c7790226020c1818733063d0c0e3bc81130106135465b8b77239e194c2558ab70a4a1f1465b87ab0f8251dc3ff80af09fa0c0c89e8e751bee39bca77816527de35d470647c1a94e1ffc3e284ed015e1f023e2d13b196d1de607887788f8339d43e08df68f5717cc2f690ea8f0b217c01783e90ffd15ae2b58bac80c7017c88495752c06018a3bcd25509ab020c089831f815202bc6ef411389aa020c65b811306020c7a3aec75d2839135692a831f8226020c18f84d50e6744fc65b44d5863e020c65b808302260c7c5bb84e10e4a13b48e7865309562adc29280b1015e44f4a5381310d5605940c984d50a951b564868ab70a4a12ac2cf454b9cb6382c72784812b9d044e0418113196e49542a541138a96020c36a80a924aa1b7c01c872505a2208439985f3175a1de42a18ba70a8e44540898773275e32d23bccef90c323bca399cf0b1e0a186426184fe8dbf15f4379803909c21c9427682d1104227dc36f84c30ed62e542568ec318f63bda36fc57d09c21c942768cd91d8e1aa463d85871e1212ac4d146d589f2152a35fc4ad2725152e253854b0106) (q (ReplayFast.packedGroup 6 0x20d447d872109c204b4817902d20520c0c4a591df26e24a047c5412d839e01f43908055106a23ec15a861d07cd01f692a8055039e0bc4261807d00aa3b54274902b005e0ad401c91af2352122c7a086330a4a0fa4024839314fa55ec096439380fa01548158ed5005e46a431991af1e8213a401c848b0a4a0fa402481af20f241b415a81cf106a22a445091a5127a131c36586cd0faa135c2af824f0bea150c2f08837189501f602a81cf00fa0bc638a876b20fd01f602a803900fa130c096cd630362015a03ec1cf20f641e4300883506ea41e4178906c80ab49540968055039e1c8c01c807d1d8e3b0c140c4c300ff122ca6186be80fb0e4c0968055039e1bcc2618723007220d48d791a9091618cc02992c700fa01ec2098251078e182c3b58831050212b46668ef700fe20744e58ee0850330b42df8280878f1384746803111c10e4e92a84c3025a01540e78723106a0e4c7798f05095a01e21c9c055025a1b7a181c4eb290d04b605480558986015206bc2d1176901561e881cf0e4601541c940798a36208a02ac0d7039e1c8c01c807919a2335477e8efb09160c0c02a898300ff06bc01c848b0a5e01fc8d440558072122c29791a900aa3bea03cc1cf0e4600e441a848b00f204b46a78d4d24aa46d48be905110621294b96412d8072073c09691a90c6600b4274872300a601ec12888e08773190c0d6807503fe542a03fc641105a261c02b880b03fe0ee203cc40f039e00e42458723088214bc8d4805580f201fc02a868f078d157e0d787a52652298c1b18465105a0b4407443c7878e157c2b8430387a21c8c02482d70606111c3ef8bb710ce2e1a220c039091646a439188351b4a36a492a8053258e46d485f917d00f6436c4188679103a318424a8c4c881f035c0e78723106a435c318812b24aa430428d82f18c3a1534ba0412d81ae073c391812d05e246bc67b8cf50072122c41a9255236a3d6ca618f6b10621a72181c04905ae1f7c5db8bb50b7e15aa178d51b1ecd04b686b91af1ec9035e26181cf0fba139409680d7022a0f44181859b01a6184477d86011d8a00c420787230d823354668803905e2015a207c0d30b3625ac74f85b3017a4e0a178c45b032a0b446db82f081af04b40e7872307a2166c36087dd081e130c52b8b9501ae30ca181c4e50e4617ec9508525115251c48d2863325a904b60e7812d08820c0c30084c30b36073c3918835104504b62cd81cf0e4620d4207812d0606180492a81091eb61874ba0440f895618c206bc40f0816035c56046c1906a01243ef863d85ae18f234ec5432e5918f640a8bb68bf706243ee92a113b2229c26b969e8ac72a745d3966900e914864b08f988a03119422d837e892f06541034487875a5d52238cd7b1295118605e943a88471494243869c81e717cc07941cf8d5e0162089c02f054e021a079c543095a0cb4240857d0b0e50044998969092e1bc42f04073822601ca02cc0590106073c07943018a865d220e7d07d039e3fac18080ad1c850c062bb81cfa27e41f484581cf007e390c045820ba276064c7a38f9d143642120e7d07d211644ec51f94931e8e3e748428519075d03ce041805920fa3b6cb19805901063b6c83e8bc304160c0483e90850be63b6c27184ed1ada035483984810a8658f40e783af25023e742c4817501e64244196894723ca13e4bab9030841701640418edb20fa422c105830181464954721420ba10a41f42f68edb09c635b483984810a8658f49408f9d02ee03cc848832d29be256c26189292a363d1a079cb8310420b448e59115174607cc54c40598106035402c80f3007e44f45a5820b06023d3c211805f2aaa26dc2ec811125b643ccaba82490a2a08ac55b4423a27a06dc1d7803f1e9e04c405689010e0a38fc700831f895a2472180c20b00b203cc0418aa101e21384276913d026202b42bb8a230e0a38fc24085430d525734acb8e01033e0eba105c059169644f401f80f301063f941058f4f169a06dc7cb8f41075e16240e39185017a2324463921b12d241e42bb8557142238f4ba1906d118a40ac02f89b70a4a176455b822b25b5082e079808300b241ec07890791fca15f483683011c7a082c8e58969063d0c0697c8933041713c4240856281e7016404180f30416147427084ed227e524ca779071075e44f47cd848102ca573a105c083178601642cd842301e617b42be859b09c203541059493227a2d2c1d78165051e1f9c2d7896312b64694498935105e641d497c908685e744ec89e949316ee4e1c4c68653156e1d7409f9111255e0da423887b504ea48d4179870903e6026a105c0f30b36524c89e913b075e064c180852083eb12ac280891081e703cc71e9079227e44f489d907b02ca064c7a084e527de3e5c4af81dfa4361d4a079d1f120f6524c51f9255075e3e5c836848109e2289202cc0831786082c02c80f303ea129c75685fb09c2035492a8ed31dae502c2568461278e077c4a4894d0c3e24f44a0880514223a641fc90ab1d0a14944c8446180723304230890a83bf310c084911514de077c57941f581e607d42534407824213fa1c7c2791c8907d607980590106035401c8be109720d4a079c05909c213b4105808301aa2f0c235840701e607d46608dd31dae17cc259805f071e1f2476c85050afa25444a48971127a26dc9ab8b1b0386) (ReplayFast.packedGroup 6 0xb8c4db931b289a18f4317860a8a2f1d8c28b86428c17182c783464389ba4c541ad86428d3b3a1c5458e9a8c872aac36c82fc8c7b017c58d89b703a20d36aaa9241094a006e021919f0a92008c3b98533042e0d3400d45718ae21292318c0ad1d710ba632a82e88c5f12dca1c81112602235a087c3bf0fa2043a2b8c043168d128e9c0959a88474c7495c44118e8a12dc46b8a19211219343ae801709465bda183c30701aa108c38b86a7090212bc2c34307965a035405184230ae22d2c147910f09de104401f808b02ca15f4015871709de137c2f683730c664da44c291a5275a2544183806d0a0915c638b84ef0ae213bc38b84f71de212cc0f6894b2316477c4a480c5026213bc26f938f0c5e104412e87591d123be4296877c8c5f120c242813108ce0f146658cc70e2e137c14e878d2d424d443bf8ef90fae1d3c1aec893140624941ae4423814613dc21180150c6218bc5a5930529de0a3c3ff84df0d5a2b8481a8fc88c5f18c427b80150c5e3cbc31e84df0d5a15f418e903511ea3b94763977f1d4118f60e684df0d5a15f418e903511ea3b9476382990bf518c627b80150dd6166c23394930c5e1d1432682c103ba1ba4ab4954722a64474191872d19cd18be24084df1e0e15f419684328c173a9450d8e908847028c596862f09de137c3058ef51dc23bc43a2864d1e5e3b0c48a84391d3a07342fd88f1224e15f42118e8903164ba2211c043244a4c5c24684db084518be59694931dea33343a28611858255245b7460ba21e4c14a7790490ffe10e47db45fb8d5a4f0494c45719de23b84247c4b315b910467618b4b29de524c147848f1f1d0ba699082e881d703ac2088571014602b475d82f1896e106402f803f221e5444045824905e226da2b8c0eb1659147e173882723064704268805b03b22ab421f843b064e1c4435c86b70cf22bf2208c2e701d64d5c59640eb8b3603542af80a30ae2104498d85fb26ae0b8ca2689b700be00fc887913b227a18bc011851f01d650e42548677156d17ee27689b7289a3a9c308840f1d263bac263c12f0696069c07b9453094b12dca1c441189da17ec5a59493221e44eca77913d051e05942638481009a1044252840f17ba3d5a208c57d09da137c7d693ad0fce1042263c4c71f7117ee77b857d09be120435484331e1115c60518571289a4c6c2fd910f04da3c4c75392110c220d3474945fba89a17ec5a59493260a44ec14787ff1f9e41747ba9481070917ee9ab82e305b2017caa6944d263655542cd84f71d9a3c4c753820f0c5e184474980430bf6008c77588c101720eb48ab947a8bf70b0492081a706965bccba995588ba31d145584571814615c488780511e2515c62e880a30bf60134240860b260a3b342b88ea68c23286c7844571a60a013424084df09ee1d1432680c316f64bf47758179164e3a4c2b892248c173f3c82e8f13292644ec3ff8b271ee917ee77b930521a5174605194ef1dee3c4c051804d095e0734a7784f70e8a19340618b7b0eae4bf404d82e5077e3c24645821b0a863a4c49b8943124d15c629285a31e1115ae27685ed2a09157e06a8b4e89f313dc06181ee8827104c57f44c792c2427a252c40f2081123e4b09036890f4c5432b8e4688b7566c9c090a087ff05fc1ff858a8883588c94944398b061ab4bbf8299111a520445a4413875a3b7a208c95b0af1103e150896087d30edc9204329857a4c6c236826d0e8a0ca20fcc7170cc501de0298b0903f201da1f3c2ab055a3bfa1ccc46b035e201430c950b08220e621e8d3ad078f22849ff439988720b4443d83990835015601c805500a6130ca6d439382e226842c4848686e717b42be86d485e303ac01142818fce17fc03e42598fbe1f848454225935e228a0e7c341030e037a096c4cb2ea904ae3f385d1136901fe14b925720bd01e640e8af680ab1abc02a40578b7e1f6202ad25500aa015c83e81cf20e6421401c84c30ed6255c03f4057a4aa01e48f8805700aa47cc03c91f1039e015c3938055007202a41408f0680f304ac927807882572ddc03cc1cf00ae1c9c02a883501523c1c77a84ad098601e202bc1cf00ae1dac8ba405789f2015409591f11b7236d401c81cf106a04b40d784c323ae20b402b9279091616fc1b2845b0abe06b48ad9696825b015409591f11dfe413c1538db91b6a00e40e788350ffe0b5c2238b8706e6014c42b93b106d249b2095c055039e20d486f812b227a524c3ff88150fc2111c60c918718ae180486c412b839e20d409580551dfe437c6dc8db50072073c41a904f054e04b4261805706ca116c1128a630f6e1e2ca38422580aa36d401c81cf106a46d4418872c825b20d43ff87e10c7904ae261812a80ab130c0e78055106a04ae13b865329fa1a8c994841314d901565bb805480fb13844a991db09ae43242824055839e015403e87210256495476b803905023b4a095d255039e01f43908055007204ac8168281205104ae09681cf00fa1c8401c8835056a00bc2fc80530986475c93c876b09164b1c03d8633106214bc095841304a209ac11287d5035a07fc12c422580a61b2c4c48781044a083401180d12a8a0734ad98cb4825b49540e7807d0e42138402a883511f604b476b8ed91da60c0c4a591df231629fc3ee872109c200e436586cf0c66135c2619379091d04b603e8055039e)))) (q (q (ReplayFast.packedGroup 6 0x137c27b8015028a460c01f808b02b2137435291c1008e2d2c15f8573260a565c27584df11c612b4534414596960afc2b993051cf61aa4acb40ff80c22d3ca7784eb16960afc2b9828f260a443c26f8145029a0f6a030c03f011605945a582bf0ae60a3c98284df192a3974354806102621e6458284ab12a61c4c38b87211cbe22f4730406196960afc2b9913b29de37bc70285191cb1014626f84f701aa018424084eb00a203b417391c10136007400b805b03862d3c0988799014e377c07f86a903e637342c1816d252613644ad88cb2b36182427d852512fa372c39e8469064a0c9c8d0878e83e7029c63982e7013626348fc87390d2503fe09880a71baa13dc0768ddf09be15f43bc946480a3018427b8051002a2c3a028c06103e607e407f81fb1c1e014473d8e0f02ee160c23384eb0902137c1c38b97275a1aa415188a112b6251c4878a7d0af20ea46fc87d509a50e1e0bb858309d6120426f802f187501461c38051172d0e1e0bb802f0582137c14d80871142450435292dc83f707ec27580f3090239bc70495cb02ee22844ad87fb1ce61d645898307805e0ad412141fb89d603cc24084df1c1201440bb8b13005e4e3c5ba41f989d6120426f859b09ee073407f81f9070e15f47388e7b095a0a8c3548a690016000400492aa83f307e40fd81cd08ce0654103859b09ee1d6430e41fb839a13ac26f857d01e60c7447a90570bf62c4a0fcc59b09ee0e1a0f9c06103e607e472984eb03f507e60fc84eb09be0c1c1ed84210546053638b8427029a12121edc5d11cf50c1e0fc859b1566137c02896e5060e38d4707802f291e17b40d28aaf115222844538e7f05b2237c8a0912708e61d243528ccf064e1f541288858860f13ac26f8307079237fa183c48107b507e627584df1bc237546e68307081e01446ef41f380c212042cd80ff03e60a8c1898b3303f2394c9ee8ded281211da189c1cd262e4acc64541f389d607cc72981fb81e619fa0f9c4eb03e601442f6818d039a137c06a81fb195238d4107948f034a15f445088a71cfe450489387490d4a16bc3ea86e10c66195432288dd084637e20fdc18d039a13ac26f80f306ba2c4a0fcc7e713ca37e42be85ed138907ce73d80f311c503fe6f084eb01e6376a030c0d51bae01845a78be080c3375c06a954b1cbe07e47028be101aa076c20883c508ce145c72e83131c56011415c80610bfe3962030c2a30d4e1c5c1e281770b0615c400389f313ae27d487f93ff034e07cc0fd87dd114e37bc4f189cd224e018407f45718d4e1c5c2c195cb10c22222189c2a30d4e1c5c0bb8c93191e00bc2b890ff27fe1f8c3ee87d711420c4cae54571805e0ad487f87dd0e9e398228bc41102ee160c64a86ad0a2e2a9c42a93150e261d242928e610c0a167a28bc17709be38ac017829b010e22a4446929905b21d145b7441189be39241e4c1770b06190a0fccdd709ee07e45f08c950b3607342338d5b1cb20e1c72e82a3061a37bc0648e552a290e1e0ca81cd08ce081c0ee861c83f3397c6eb8e49031a0e1c72e851703f10e1e6eb8e49031a397c26f80a7026207341ae80511c550d7614f948f221a17ea00dc2f10035051626f8e7b09de0d7200dd49101d6035400d83c90ae20e1c58784df09ee123c3378583014e26dc7108de7038605121c3c411070d15c606a85708cdf0ed40628e0c8ae30e1c00d8570891f377c0628dce884338342c1866e870f006c1c38421161d0c1e6e683071ba9108626f857d0d7e13bc317866e870f2c3c2cd842109ee42241c38717018a385c34e8dce8793035407583c901aa006c587801b091e104427b8387018a373c6f383a31c3910462cd8410891f017c24780968793006c587801b07921a8c35fc4f70e2e031470b8dcf138e379a351c01b070e18be31789b68793006c27b83c90e2e031470b8dcf031a1a763318517800e27921e4c01b21120e1eb208dde803726dc98d83c900350d3602f954d069a4c6a00dc9b70386513426f801b1bc2383c72984ed053e103c4cc8e7b211237e200dc05f2a9a51348a389b7038611b42be84df0b3613bc00d892d037e0e1c33787170bda145c6ea8e03028a37b228bc7e70cca16ba1c3c369094a14fc4db81c30bda0e1c70194071bd90e1e2a48a0d0a2d006e277836706d251342be805f09be04bc844866f00360e1a337c59b1bbe1ffc7068ab30c871ab414f83ad29023fba305cdf70a3239ba2e8c40f1c1d1216737867f12c23822213c94b23162524aec93cd1c190d763ff8e0d087238ca189c48509060d72183c4391ba10bf602192250b020c4c07d40eb81d60c1c17880eb060e035417e80d5060e109c2e88571026e13dc06287170d4e166c30f866f01463ad474184b3023a274c2c345d181aa0c1c213859b014602b42088eb88ae3017c4db848f0bb20444252448f833607542b844278dd64c6c4db83c986d212942a48a0d0ede1dcc2e89430869b0d9c1b4805f06990bf605180ad09de182c38b82fd1d5e123c75a42fd8e2e1af44db81c326ae0b8c02f8b1b2aaa13bc2cd931b289a07442369147070e14fc2a487630ede205c321892d037e1a743f382fd15aa2af455a9135072e0c441e484268c87490400d43878e2e0e1ca1c89710956254499e460b8b3613dc3058eb91d6a17fc8448869038204dc741811d0c7b187c50b460ba6ae) (q (ReplayFast.packedGroup 6 0x270470541dd9cee13dc062834d1c3d0036006841b01aa0772119c739007e0b9c413913d166e145455b86770dc90036006801b083613dc11984130845109e4d990f12efd108e9828b4b057e1ffc88790cd20b212040268af929de44ec7e58b271ee108ce209823285ef0d6c29a82f684672cb4270910f0466416c823842320a908ce887913b046653bc2708b4b057e13dc2138439213642dc7d485410902013438b80bd121a18cc4fd4439a9de44ec5a5828f227a05948878233084e13840278fb51f8e108c7e6404f8682083c05e83ad27be23bc90d8781009e037a213c4e11eba3dcc7b784238e2e161220dc2f10019104e89f8b2c846700ac0148f3883cf00ac0148f3a801b003406a949103bb2d3c596414b8682289a072d543040d02263a28467058206bc9b9880d2a8e106c044915a804b4434bbf400d8036079c05181dd001a2cb401284810afe2d7c88593470e8a13e445584f701863b3c74a83851d51009627b8b5f0e8a030c77c400d965a07740068f131dee138424080251d9a084c3298271284e1aa4784823f1d4e1624219402583ba00ac77b804d09d6120478984e11e124be42c289330e422dec3c2814b1d4d003606a800d008a084c32982711b22509c2558525047e03941198e911e0e009408e92f90a8625d2072cef509c21a9c38b80e4847f164c0cb9607039a072cb5c8bbd0c522a24100423389021a9c27084ab09de13dc3628e8d1d42162405e89b11112251c49985e9119e4f2c13785d70a82214c0a740e59de23a249e38029023a252c45c88ed10b6039474e9545288a1d92072c0bd01c203940b8833d1dc20ae4119400d801a3b2c0158ef5009a120478392f9126623b410788850172581c75285892efe02f418b87ff1d222d8c78a400d8e2e1a9c27084ef001a12bc20983610846138438b8413095e13bc11f825f0eca17a416c8505129623b4add423f8056013424084e10c723a343778ea0801b1c5c35384e109de33346638ccb1d863bc4015829d09664f1c1078361129625444a4894d1d12462c4768971113204749b486cf050e5cfc31a86370f7a0b643b28e9d0b1258bcbbf800d09064ac40378959047e5092211c5851d8d104e2c28cd886c3138453383610c8219448d2927512a257548a1436194ce06a4320865124ea0a020eec0a306c21d1427b8ef31e1e00547978ec901863c440ee8ee7082623bc49a92f91e09104e14c977f1d460ec60e685fa86c32ba41b080a31e190d860518ef31e1e1c5c2c28f0483cf006c0f3836101aa0ec21f2c2c1101a06bc5c843b1814655543bd82f30c610d860f380d50d7a0bcc25b852701462c3c20c865b0d7a13dc27780c50e2e3aac225957129150bce25b84190cce555400f84dd28724c6c1b483b083cf079c051862f1e19079e06a80a309ee3c3c0628eb726364d5c16c81e71d920da425b9439260253f20f3c71709de079a137c1af0572470c233967f0c5209ba16ec7d50e9e082a140c53714ce0d842e6420b88e6186443e8881261653144e741f3a6160784401841682bb235c25b89c305ba4efa079c0bd02e20d047d540258be63c1a00dc01b02ba03cc01284f701da390c26f806109da15f413c8e3b09022d2c89e828f02ca0dcc35493ad0c665df20aad3ad258222840a6c0050485009600d815d1ba603cc0a68e0102ee160c27b80ed1c86137c03084ed0bda055471d848105461aa49d6932d114212ac12180250d01055613c80f2829b13dc0768e43094e07344db8e3b09021aa40308b3d0b0d03ce00d815d1c8a05340798e0109be13bc01f81551c861c5c353913d02ca2d2c14785ed06e615c4319848126d238ec220898482ab2d240f983ae81e744f401f8e4519120354079805f136e4d5c8848b1b03aa055458541f3a26610e4713414d8036057472284ef01aa07cc700814d01e713bc079414d8bda13dc25389b7038605340b186ed094907ce27b84a709de07344db80f39c7603cc71f415d803605740f983e5082613ac25780ad0262082c89e81ab075e064c0b28b4b051e13dc076859b01aa148414087130e420bcc5e1420ba27a13dc076820a8827104c59643e587ca028c27b80ed1db6137c210c0610823161476b43e589ee13220f9c15d003610440568b4b227a04c41478165035644eca7783af08261204257842103e6108c7cc90850fce572c1f2442388463e7450d8f4688471c5c1404421a27a06ac1d794ef227605945a5828f03e6137c210864d156e14942d1442195c23e62209d4ef22763cfc7ca8a1b20dd104627b84c901460f5476b84eb01e5101e0b685830542104a0aec01b02b90d4632c835087b74fb45a5415d84f205721c3d411069603dc299853b1a56483c978854486ab06140bc83b48497101c27f811d1e49057606a815d03f700fc02f81f9a6ae2c6c07fd4b500be555407f415d82ba13dc253415d81aa057401f814482bb51340ae41f3a10e3d2450d8f9e82bb057405181631dae286c74c415d81aa0536021814580be55549ab89b71636074407fd1092aea0d9c254919f049503ae8cf85490b2a0572030c4f70e261c8402c4051a9260eba00dc4df09ee0354075801b00a22d2c15f857300c213ac07f8015026205140a691c100b62d2c15f803f0116460c0ab879902ca443c2cd84f70afa147c0ec8aad0e261cf48b283650daa188c1aa89ce829b) (ReplayFast.packedGroup 6 0x28e00680a7014609e427b80ed1da63b6c270842081d3132c18b40b3aaaa017c941804526824c545df93bf11761374b21921306d20dd40858220814f029c00680b301d2028c1ea8edb09ee003426484af0146129c053910b0c9a3b5c0b1811d281617cc97c8937126a250c4a685750a4a2d0c5e1831709965542074c0b301aa5554051877b1db5030e20491ae81671384051890b0166104476940b381460f5427b84a711563a642c489b703864d5c16c84ef096e1064a1c865b0a7e4a8c4cb896d0bc617cc76b40a7801a006c969400d801a006c06a81dd028e029c119913f026200fc54984f7221e15cc5a68f4f01660054586831f1c1d02ce72f8e2b1bde27c470240a7803600340ee814701aa02cc5a78131014e0b9c39c882718d62d3c09884f701da375c4c691c10136490c00b804703860b5459b8693095647e46ed8dcd0b1236ca059c00d03ba13dc0598131161e005408040b3801a077400d8147016603a473d84f716be1d140618e7e81d3006c00681dd0166051caa580e90286138c27b81570afe442c5af93470e8a13e40618dfb1c6e061c01283231c21055e27184810d5a055c6fb81b50eca1e1447182d91cfa12b438d94152aa106d635684e3090201d47068589017a27a418e8d7b13ce0a6c46789930ffe38cc90c875905062c5c73e4157994a03548d78a67125e12ac320865111c6383493a85f30b12450c99686192dad050e6ef84f716be1d140618de281d3375c72e84e30afe38ac88593471bde0d7472440b3828e552c06a84e10166378472f86a90546055c0a180e91bf1055e35484e12a8a1d943c28b9307520b6473f84ad05121c84a8b89028287383c086c34714f903a66548a6702ae1904328872124ea39fc30c914281671c5c06a81472a9606d4059810d041609bc0cb95452c0e07343b2878526160064067814308ce0eec95d820722a20e941cb836b04f6261c0108491164238dc2df80e906220ee20a1c1cd1ab6581c06687850eca551435e82a32626050c4cd865304e208fa137c0d504161204353871709c20e2423381af05ba0114329827118ea0ae48de9427046a0b64137820d0bd216fc282841712960ea4476828c85bb1a9c27082a305b90e2627b80d504161204353871709c20a8caa982dd1b2231d42a083891bca3824b2e8a7c87131384ae7431b8e9e530216ecdff13d22c82105c6a70e2e084c6428156821b1c5c27086bd04320ad4086892f032e5514b0381cd0eca1e149858019019e03346ad814308ce0eec95d820722a217a41b58987091a12ac282894b11da17ea0a1c435032e0b541df93130ebe1d9c1ad846d040204547768388821b00bc10c871709c2082c233810d028602149ff925b1296110c7044143856a00bc24086a709c227a49b68589114235ec18e808712d223d4b9f8143099a37ca086c1af056a1204353871709c246bc29b8a6702ae506c95f86890d1a1e9c64e8c79195a17a4358820f084502ce06a81472a9606d4353871709c2076c63980b302ae22b46e588d1021a3744329827118ea376ca13823f278e528c6e6410d83b6552c16e83c5035e0c6c6e6818f2a8a581c3c28ddb2616043493f8de2863700c414e820f09021a9c27080bd0b1235ec9558969038613346ed42dd8432376c25682dc836b1a9c38b84e1192a375c0ab82a31bde06d47158d910ca609c472c84ab284e4f1c11f894b24b629f20dac2a30d4e0d747248467035e06d40e687650f0a17ec16c8a211cc106d61518c93191e1a9c702807514fa26644f488a90392275c4ed89e1111a0c6cadd81b513a90d7601281871c0a0c8e0e6835c84170ad401786a70e2e0c8c0428e0321fe1f543ef8e110e9e082c2f98e0886470ad4353848109c24db44f4898511424da4bab863314ce37b20abd1af09560d820a3c0d5028e0ecc72d84eb09ee03b473a84e116960afc89e8165064604c48c181571cda183421c93a91236187c6fa81370a862a4221cce5b0e7213ac27b80ed1cea13845a582bf227a0594191851e876703546ee80a7169e387a0a3ce5b09d613dc73b8147169644f498282bf02ca39d42708015064753bc2a541479cee03546ee84e3014e387c0a38e7519423cbc3a28e310c22393c0128e0b039a0c4c599835c804b0094bab41479cee377415186a70e2e396c0538e1f09c613ac06a8e6d095a051c022865304e20c8c3fc95511c9e252c15c91bd11da08d416c96548647387c72d8ca11cf211cc3a7832705b20b941d9865b0d361ed419141479cda377415186a70e2e029c70f84e3090238c40a38df5087207342fd86ab111a2544181443993d2382a0a3c0a71c3e00bc73684ad05461c5c27184810d560c0c444894b0af623b492d93172e7e021c0a38e0a884712b4151871709c6120418188891296051c476950e85e70a7415086f883bb0bc4a4880d5003600340ee82f3082755543bd42f388260bccb2082f308262c3c25b84190cb6149c27b84ef0e2e031437d8e1288370adc27e44138826377c639877a8827378427b86bd05e6123a1a6c8d70e8a16fc0ae42dd9bc21c5c27093c71296462c2f98dd11baa0acc350935105ba378a194c64505fa49d48cf934283bb52446ee84e303ba39d41a68df5014e26dc70f81c3039a382c4cc829b065238c21a6c1dd211239d20eece771bba138c27b81dd1bea031470f944d136e))) (q (ReplayFast.packedGroup 6 0x347c84421801a345a20bc00d1f7d10460068fc4881300347034407801a3ec2202c00d1f2d0ffe00690c487d300347ad43d5801a395a1ddc00d20890ee60068eee8767003486043a5801a42fa1ccc00d20d90e5e0068d9a871f00348634389801a412a1b9c00d1cc90d860068e6a86bb003470d4355801a398a1a3c00d1c790d16006902a865b00348294323801a38b218fc00d1fad0c0e006904c85bb003479b428d801a3b12142c00d20a10a0e0068d4c816f003405b40b5801a02d2137c00d1da909660068cd4849700fc615913c847f003489d8efc81e70474079404f8052013a119c02d155d08861d78259178507d62c981f4841714b4bb840e78682160c05e80e683eb06842e541938a5a0d0408d83fe826306dc89e407d80fa1892058c4c32cd502be2618352801b13dc006827d00aa15dc0068039098613dc13e80550de60d4a054c0a30c3901f641a805880cf44b4340400d801a02a4057800d041602c4098807d1bae064c6ee88ab1b9a16246ed85f309d61204033800d0e4a1384b058302832702bc03e820b0afa17b46eb84eb090202bc033800d0e4a138435487b3265901f6105800d015e1ccc3558067001a1c9435e820b016204c4a49854f227a064c0b28733015e13842a5820b001a02c40989493227a01f424080670e4a1af42a7816509c215f436a8633276901f6105800d016204c489e819302ca2d2c14794930e6602bc03387251cb6392470287e70b0607d403e421f875a05c4487420b84f202bc0788de1015e03c44db84f7001a0bbc25381cd1b9a162427681d126ae0b640e180670e4a138425b9439083214fc32d92a30f0e264c4cb8011118e25b49b0856b0bc605946ee85e903f71524506882e83db0ed41aa92a483bb0eb44874157827e4f6429e41478e6a01620a1c40505a5019e0578067001a07ec05881310152377ca778e0d29261ffc3998e752276182a07ec2ef16ed019e07e81fb001a1ccc03340fd83f60034058813100ce291c89d913309ee03b4057913d169619340c9828f028e03f4006871f1c6a37e472982851c1d03f603381fb227a059405784f701da552c1b9406783f6003407e80a9015e13dc076954b00ce0bbc0ab85990e3e077432b931525c612ac0a18ddd277e376c1a282db0d5a150ca1f881d03da228a0a1c0fd03ba07ec05784f701da055caa5857d09be003405492e309561c7c0a18dda83bb02bc00680a905de13dc0fd80b1026203b40ee8dd102ae1c7c2cc954b00ce0b6c41f881d287e20043a08619043d07b62f9899712e225b44a885e109964f1a0eec0af001a03f40548dd103f613dc07681570902552c6ee84df0afa31ea07ec1dd226602bc0fd8e2b015e07ec0ee800d01fa1ccc72d40fd815e07ec0ee8e5901fa12ac00684f701da397c38f954b03da252c476930e83bb02bc0fd81dd1bad07ee29381fb015e082c00682ef16ee55ca0fdc20b00ce13dc076800d05de07ea105c0af001a082c0548dde841713dc076800d05de12dcabb41dd815200320dac53703521f3a0b1c04500c5055e1ea82ef0019051e7058e4f1c62181c6fa414388e207b2042c169010902be057800c82772f6c9bf8c8a81671ce494540ad87d20cca051c2c103e6200c3a4893f25f90246aa98dcd02e2372a030c3ad0542133a023c6a9080d006e02f89b70bb204444a792da801b0034023801b014639040308091007e035464487be812300340518047007e006c72080911c763d3c03091331c863914353913f1c2a2d346f584ef09021384ac08e008123149c030c047001a028c00d8e4109ee018472280ed0671018600680a31c4e006c7208047227e385401f80d500c2390c0488d431bd60ebc7a789f11c010186006801b0146390402386bd0671011e00680a30036390464480d5008e1f9400680a30036390427b84a7008e03b472188ab1c02374c0568e3b0d320e645e185f909021624276806109c62cf443740ad8146003402386eb071d011e00680a31912006c72080d51c8a02b409d8e430cae4c5405993bf1c760d145e1871b008d04ee00680a31c8a1c5c09d80471c7504ee29380ad801a028c72280ad028638ec00680a30036390427b84a71c862cbc88580470e261c6c5e1880102761172023c0a3001a38fc2f9832d167a120427784f7094e374c271801b1c824f1c9968951129216244b889311c02086c3c281cd008e2f0cb4e809482870034051801b1c8202b47218c8901aa1dea056c00d0146006c7208dd31c8a389c15a84e309ee129c0568e3b09021a9c38b86bd09de322406a8e3f167a150c2f9888906c216240b18e010f0a065c3aa82d10ac502b671382b5136e22ac0e18e0113324a146f540a7803203fa051c0a3007e029c05691c904f22cb2056c0a709ee03b4051800d0036422c27080ad028641c424084eb144644f4a5394ef02ca0ebcae78f9a8287003427b80a701da006c84580a3015a1aa45118b4b227a4d5c4db94a7227653bc147816505b2070c1d78f450bba3e6a056c00d09ee029c076801b01462ddc51140a7814600fc00680a7239202b45a6913d026206dc7f384b30a4e04dc12583af1e4a3f4417b8341096e28f2053c0a3001a006c8468a23227a44eca4994ef02ca3d141d78f9b017a029c10c8b2b09c20404838848113cd040601f8062814f40bca778f9b29260ebc89d973d1e89) (q (ReplayFast.packedGroup 6 0x114151827d06aa009c2f1931b289a09b41a4860b04620834420483f89ce09f41aa80270d5a06349ff88a10686182ca26883e908f1d5c41d8f2f071120ee3ab84b310764c142908845002a0bc41d2484589ee1e2ca77860b108713d4207483b8eae09f41aa802b09ee12cc30684e71076148435380c5056a11c410788410c1651340e683a50bf6120427988f52559210627381770b064ffc45488a1111a4a449d19571074920ee3ab827d06aa20ec41ec09f08e120ee27b84e70eae12cc356820f053620ec024883d09924a8445488a1111a0a1c16c9357107f45041d2483d8bc615e4289483b8536139c38480251152182c44683b08eaf146441e883b0c1a1d5c89f8901107d1d5e41d860d09ee2104927851909ee1d5c41fc83f08e11d5e420883d0a4220ec3068519096653bca3b81010ead210641e852109ca20ec306851909660e241548b7708e24c3c8968985215218cc93c883e8eaf0e9411d860b009212042c18756907b20ec3069133107a20ec306851909660e24421847101560d545a68cfb252e2102421ca4729de44ec420c0490c165cf4264483d896620ec306883d0aee20ec30684b3107a11c428c883f81560d5241ec4f70a32291ca77913b0092182c23084c89077146441d80a508e120ee28c805501420d52418c38908e22d3426481370aae0682417c6a9276520b6354929c904703b4290481f83062bc22e9c81508f62f0c2e9924680c30184207472b82fa1caa1f2cf4f07690ca629d853714ce06a41f283288f0f164c3c3481789d229f2409cb4b29260a3c5f980488ff3443c28b40e78a5a039a3f9c52d0b491fc6389872300b1051e41a81468fdb1f7c3f384ee8fd722dc9e185250ef116ce0c4852d0b664a823ebc7632d351f4e02a83468fa319a419547cf92c64694aee43c7a5260f1a3e4d2292a19151e89488d48a73069c9f04531a9da03b211bc59309ba14e4541407f85de01fc8ee421585de11143f38185152e2a7c4368a9a833b151c084853080e303240218ab9069e30dc324821500e208da07dc0430a6e067406483f92b16084c07d858129ad1ecea2b84b50f6510c62c984dd0d6e1d64218920c8f8b190c142804915ea10e23e0c11b0242372a304c98b224e18220c9c1930d520dc23dfc0470871064e30183e903260eea3dec043097e114485a848a8f77011c20447b38a161cec31047b1841a466a13bc16902f63c6a077c4c30ca653f413b906b2a0e03bca1a47af82da060c2cf47ab8b36139c2d386108f4f44cc1a2479b89ca42a23c7c5250f1d1e669718faf09f90df62da84dc86d731a461b837d06d604f2243c2bd090d1e562a78047080d1996332820a8f1f1f5426540838e2645d4041478d83161de23c5d493009102fe05f80e28f0f072c8ae477f85ba1d4c2114077880601da095c4e5025510ce24084328ef300a49dc476b83162a3a105c4e504150f2627383c88ecf13c4b3e475f82ea26a2399c6190e65020e177808280ff0bbc03f436f86ce0dba398c73101d90cc689683308eb314d43dd475789ca57c2399c7410fd911be022846e86e31394acb410786e2041a11cc6ad206908d611a931104711cb6bb584e28e53149c1ea42618746138a010c15f039609840104725a7de256c4af8725271d165e2cb8bd28e4f13943f3818b0b62256c4af88b30e4b486c00880e08cab186c8c8453b8caa14ec912445390fe114c4404721a522256a38fc6a720691c6e2a1893712864b3238bd70508111c2627390ec8b6744a426545ad80920ac418644cb8b66132c2d647058dca2b9402446998faa575a0e7c02f039d106e274841a8ab30adc12141a1834201242ac835b0f2a1e6cac645578d32155c271414b8236052a1e9caef07a62bb237dc4bf28d90d3630a9714826b04d41a646f9917223b442d82868de3095418f43cf879e54421f3c3e725f11bbe4d0844287cf24ec44f87ee801b00341f345a7801a169a2abc00d0aad1bb600687ae8dcb003442046df801a327a36ac00d19611b3e00692308d8b003464846c1801a2a1235fc00d21a1113e006844e8d63003447f46ab801a25aa351c00d21251a860068c6c88af003422b469d801a4bfa34cc00d2bf11a4e006955c8d1b00349814681801a54c233fc00d245d19be0068d188cb3003468a4645801a325a321c00d21c918e60068c988c6f003468d4635801a36e2318c00d1b61012600680488c5f00346684629801a3c02308c00d1dfd18360068efa8c1700347de4607801a3662302c00d202117fe0068cf48bf300346dd45f3801a36522f6c00d1a6d178e0068da48baf003469d45d1801a37622d7c00d1d65167e0068e9e8b2b00347814587801a37022c2c00d1b7915e60068da88aeb003469e4571801a1ca22b5c00d1ccd158e006904e8a9f0034861454b801a439a2a2c00d201d15060068f688a7b003483e4521801a436228fc00d20fd146600690788a2f003483d4505801a358a27fc00d1df913f600690de89f300346d644f7801a435a277c00d21c513b60068f6a89d700347b344e3801a37c2270c00d1d15137e0068f6c89b3003467b44cf801a3caa266c00d1e8113260068f648967003486d44af801a39a2256c00d21c1123e00690e8890b00347f24483801a404a23bc00d201911c6006900a8897003486e4443801a3c82220c00d1f8110e60068fc28847) (ReplayFast.packedGroup 6 0x69c021930f0522083c4778781214a088c319833d091a12ac08090890771040644c8481009a221c8f1806e81c3015415584e70006008407081010fa6009c11a850502c1040616380550202195c98a80450a4a02842718189005a1ab416d8295254222a4452888d24360a1c007820d2b3d0406163822f0cae4b8c0b08b1906ee161c34a922b05b60a5438e8b6681c3139c001802101c20d143e9802f020208d626681e7823a14b40c4872482031f4c0d884e7008604042029317019215ec72a86ad08660e6407f935682030d1401784e70b0605dc356829b010e22a48f2888d063a4a64ab8839881c3015408080a10646138c15380e125410406273805501420c8c0808c21039a4c5c2bd930f11ea0c740b1c9b707a9040619180f3822603864548041911a4c3a001c05500420124001804101c213f4256851706e60ab407384ff29de44ec89e841709d6059405e82db2cbe1faa073c51700aa08d2070c04901c2039c28f86290c8653bc21c81010476103a073c04901c2015407380f304de1f4c266853d29de047429680290d4e10140808583073213cc39340f3809203cc27287e71a4a262c89381630ba2138ca77852d03161c5a0b1c0491a4a262c89389892436261489682ad02c653bc3f984e082c7058c221852d0f1a003c88f416382821d4c37740f38a821844a7784610881039e024913b0c2218bc12c826f0d4e1c64073859f262e15ec9ad85250bd604aa073d13b04de012469283431309038602a82ab009203843e9853d004e198c389871500b103860248055014215ac6928719130a198c89682628083012402a804101c2058c07984af050a18a432184ed03ce53bc27287e70316039c21c416396ee13fa079c04901e609bc1a287d3099a14f4a77802b031613943f380e7080903ce02a8b770092184414685d109c2349408e852d1312486c38240e180aa097407082850b5a13b2070c0810dca1b54813804909ce021c45491a501c234941a285ad099903862a085ad0ac50106024804122761844146862909fe09bc2e78d248083012402a90270556015412e8055008215ac19183470e3200bc331404189ce0634013808711524694050853d0cc610ac38980588007012402a802101e644cc001862909fe1744137804109c21b9408e852d00521ab416d829302c60ee4031893325f1018e45c88ed1e3e0382020d13304de096402a85d10c5e18a4971931509560b6c02083b900c6167c4d087f711de165449a8a3904e25232031c1cd05fa0cca020c04100c5000e02a800304b90bf61d492f92e060f62001c05500060aae25782318142147a001c04900aa000c118834709c60aac1864231a62a149401384e7031a0284266813b823a1c92001c4e70092063402a823100060f5424084f3262a149435693c8800701541a380490006102409d935680070b6c273943b00062aba118c231009109c632d83dd1a5508c601384e7031a4c54292829f010e229c89392ce81e7012402a802101e612bc28f84ad014218a4a77913b087213b40fcc0bd0cba1d4a079c049004208c413881f90092015417e84ff0a2e0dcc1d994ef22760954258804d082e03cc27542fd83f2012402a82fd061617441a384e329de1184204430b809200ac18594ef16961a84147831b080e110c20284b1009a047412a918d261d0c6e35683ad2efe160c48788ef1276486c3a992f907d10c2e13784e10772095408e852d0fde432c38242fd8092015489d862f0ba2096413782a504aa14ec32692250a664c84166930f05b618fc371912d0b2a1c4c47e830a856319343a092250f1e270a0fcc04903f209c6181828d068a53bc89d842308c20b720fcc04900aa07e42e894ef22761024b9e84e283f3017c024908904e2248c01f81f884e3083c14c802b04de138412a930f06824daa118c04900aa08c412e829f0e12139c4548025111a4c3c1d8840484630154118426d880e4c5c06481910af61b0494d82fc84bb145c11ac0a106e508c61a280a106450086259875704fa0d5411880890a42008423880c5221e4fdc5a68389009220c411a40218d4e178c2bc825d00924fdc0d7860d09d209c41c482a304da0e941098481099227a43058593039a0082138c25d00924fdc30684e904fa0d5401386a7056a09b41d28481009a083c13884c913d2182cb03954501720ea44bc427189ea24bc53385370c1618cca0d8589105e1c54225426da7ee18342f1931b289a26dc30581c3133213241a5812f0a6e50ba12ec27d06aa09741c4910f0c1a009c2748213099226ec22584730f0a182c55782710635097612e913f0c19097613e84e9004a182c4978785099226ec225408984621d5c259808904da09f4887860d04ba11c2136c26d06924fdc306426d871211c413e8355009209b43068831169a08d63058427099102263ab8f2f0111030e9918234811308c43ab8579071202243ab827d06aa08c4688860d004e178c2bc84b300920ac419483a50902013406184c9041e2c9c3059607039a02e499c85fa8653178c2bc944d0c165cf419484c8846320ec1c487570462443c30642318eae08c41a4c47104db09f412ec09f06a908c641d8389096608c43069133108a1482118c75710760e2427b827d06aa12cc01384e7108e148441f80490afa08c41d2848109e60f440c4825d099108c641f80490572))))) (q (q (q (ReplayFast.packedGroup 6 0xd4020caaf087100d627a85eb07921104012c5470ab1002629d800908ce069c02080350049010600482ef01aa096428940258582069c233827d014607cc01291b10c3a0d842578c2127c9009627382c1034e119c17780d5014607cc8d8861d2de64f9c98d87b7021200940bb84390472101a012c56f158e150c1c740098626012437680250b3e0eb42c186290d5a09f42e8825905de035484483b9062e4be42ca893b0e92243c2438008804b012413e84e7008212bc31c8409004a0c8c15e91ba8083009c27386ed00920a7c04388a10082309421c404189ce012414f808723ca15f418e86ad09ce012414f8087114e449c454888d09ea07141e4801304da55c41434035839a0036054820680130a7c14c828c8007000c004800d0aee11dc28b80ab06e5003623b8517014a13fa004c00300420024023800d090a14f43018035099a14b40bf811b008201c4202819f23da04dc31e407189ca019e05e92bc808312140bf852d09ca147c353867b24aa0e648ea80e0806b00246998043036202bc33d400d8042000c004804100e200340cf91ec801b008400180350082003403380210006011c01a8041001a03e43d586a7014a495427083b923aa14b40bf80e189024f22038c0410aee00d4020800d00ce011c01a8041001a03e43d58603014a4954270859f077214b42c187212b3500362678577001a16ba020c009094e1b1c023803500e208bc2728603008212bc27680e7087101060048047006a01c41178297026e155c253860301c20b1405584e308120c8c29680410dcd039e29684a30ea5038630f8a2e80e3002425380710d8e0ed2038c047006a18142a2835d099e00a408e852d09ca05cc39240358012039c699803500cf02943144035808e03840048d330f56039c30186f300a600d452f861f041a019c353829701de060c12c807105b613d42be82d113ea4b02077ca5f0192066c54d82d1045a01c411584c30e5d019e3d586350c2201c40c180f30ac500d669987ab0c0600d43d780f9014a03bc2cf8583052e1c643538231051a12e4033930e81ff029414640f9814a1842073c04701c21bcc00486050aea15142728d330b5e0a5416d80e702ee0ed4038831f05a2187c27a85eb0afa27d4a8040e79a6616bc07980ef063d03860048d33094d011e357800901f2129a006c29506190026070800d04de15dc004800d0a7a01242428603008e1334105895f243614b44ad851f0d4e13941a3878d0022537a023c0e1001a09bc00484850c06012429e8485008e4ea4202400d80120384024800d01ce180c07f85770092051411786031a4a262c893820b0156138a07fc6110c52138469291b90415039e2a280e7099e262c29691270b49003600480e1009203fc0068577024d08be055856a83db1efc321412781c2002407f8049024e051605584ae824f02ac2b582ad024d00363088629001a049e35387190b3903fe02180490b5e18142a2865f09ca1f9c07f9255275208ec11483b50902585a07fc04901ce2614498912d0c0a15141ae80ff00be0d0c57d87b1076903fe97c822880130384004826f0aee002424280ff099a03841378049068e0c3c1cc87a727ae1daa07fc0e1001209bc242851f009244cc9d4834510e21012004c6af01fe012400484a7015644cc27184af064601043b540ff80121abc0558049094e12bc9d495890811002607085af0c0a002489986af0092133c18f8341031614b41ae811d01c6010602088be801303842d78d390aea1814024803b0d5e0d7489993a9011a0c7c22783b5051e00ac12a82db13420eb4a1d94cd0fee23bc4788009112a23644ad8483126a232c85281ed0c66070c29d9225121a26dc29984ab04524c8403795330ab60ac2070c0e10102012407f851f090a14f425392550f3e0e6207fc4e70092029493792550c0a151407382290d4e423a073c6051a4a1512070c0e101ce1abc1a340e78d5e49ba070c0652691000e00180e101ce524c27f40e18006008407080ff0202049c0a28055292617420a2d4930c521a9c272822f289a0512117c4e109ca167c2c18753116e4404948822f09f5049e093805522761742093c127227618a2093c10109ca1a9c09381548463167c14683b90b0612042798c7a82ab44ec0a2d0350771049e0218a4502890406a49861081ff03840018055004203fc080856b068e138c157830c8203139c01380a1046a147a07fc055008603fc09381010c721914138805502020d1c25781a701fe0b6c2b582a30d5a0d3c02184e7184210242c1825d07aa12042798154820308c407f8127008602840d88505020209c60e68c3701920ccc1db812f17ed0406050853d0546009c080840484bb017c04182bb287212a433e8059106a180430e8acc81ff010c273808100aa09742b58323068e12bc32282af04e2073498b8333076e15ec27a82d118f60b6c24089ef01fe0f52138c4e7184203ca12ec231004e139c05083450a7a0ad43538101080a073498b89b70af610cc1cc41018d4e139c2c18177048622849488399136e070c27a929281c3000c02a8021148e038431485d102020b1c32b825d077215f418b87b90b2909760228a188203291c13780550ba218a414682550202138498788ef1132486c3f78753077251342cf422f838605864db83b88203291c02a85d104de0a3412a802b0c52) (q (ReplayFast.packedGroup 6 0x1bac09d8002828b141c614413b80a62c6c90e86eb260e0bbc1bd4127898a00e4a4494f300f5045613a94be8213133488782dc81f31dcc3b08647078503de11085d281eb256c4c282650d761df2077c71d2af9039e35380e6818f03d407b80c72d1d039e38a88a281c31e843d1849b0c0d03166c88562815b13a4151882e80e30154257400f8b1646e469240038042000c177827d001e12b41b98071015a0ecc2408015009a53bc3fc8417060644ec2758b270f1502b6178807184fa0dcc31884ad05de035427f802700e20ecc00a80c5039a02b427580e109fa13a435382a325f210cc499893b0af6496c476889f08364ffc2fd87ef0092059418182510b2e2a8c15c8045019e0d42070c3b3002a073413e837325f224cc4768f2f06060a6c2fd40ad839a356c189819108ce02b410040c5876609f41b984ff082e031427580e1017a09f41b983b3009a00542408f2f06062c9c5918049112e1d1423382c12d921fba062c417076609f41b984ff018a038627e84e90d4e028a062c63105de03543568513082e0ecc27f827d06e60124376829f017f0eb405cc5890c764be2051c589086501c6051807109fd028e05184eb09fe105c05c84fd09d227044db40b989fe028c20b84eb00ea02f413e8373136e4d5c0e182d926c22334464888d24361de4292931506060a6c34940a389fe028c038c27d06e6513403840a389fe09f41b98071082e13fc25682ef01aa028c4db935700921bb40e182d90b120eb4356829f24d60542038c09f08ed003e001802100024c14178800f00e253bc006910f2eee01240c980af8c8600542a740718042000c000800f00e2076c26840718042000c000800f05e24c1413e800d2926443c5a580490d420a3c03884e50fce02bc20484390cb219bc2218407084604742968481009a0d0405f40af8b0602bc29680bd1b5616c2057c4ed15c20fa2038c56b088215042a78563009a204a007c2f1260a4ea408f8049227600343018795002a07b2004c6430882158c2c183ad240a5dfa000c0030042000403880a9001e0022054c5af0c220314314400f8042000c03880a9000609f40108001001e04dc03887ab0c0a0d74267854503120474353861f0bd60fca007c071001e02a604f802584fa15ac06284ae801f017c03887ab000209f430285450086003c1ca802502ca1a34024836b049226dc25481d5168d009613e835d004e187c2f5857d09ea0094024819b13be0f42007c5450086207c1da8583015222a445088a7234a22348939371090602bc02489b708d244042c180430a8a1a9c13e835d004e017c0e19293254a053c1d480b9001e008c35893a30dee43fc3ea84d304924e52057c6a70fce0adc2d886d10a4a18cc4d540a9903e09f4a72835c80e3000405480708013002400940a9800209f484480a90b5e13843e086030a5a05fc070862904fa04dc30f8a5b027e26dc9688a75103a16543a488031a3d02a6844827d09ce02a40c18557015e138c257852d005a1c92070c27d026e070431e40af813e02a62739089000209f4302835d099e009c0f34071801a004c04f80478c5200541dc401384fa12bc00a83d4801b181400a82288013002404f82288013005404f8604800309f400080090f56004c233800d289a4aec08a80470c2218a42e8871f0771011e038804701520e8c32140a9831214b40138724801b1eac13e800d09c217442cf86ab0eb5003613e800d00e309842b5400d806a0034023852d27de168c4af81df080d011e27685410e3e0fa2006c027006a26dc0e1800d0a5a047418687250546190a006c03509da150422186a709ea0f1a004c01308ce00240e6819500190026000827d001213842e8859f0d56160c05e8753116e4404498814f038626dc97c83b8801300d413e8008806b06240bb84428013139c01a81c3136e475400484e3095e0f5429686ad01c10026273800909da50641ff40098d5a009c273903500120fa201ac4e7006a138c257840927de1ab427a92f2806b15f4273803509da135421c40358d5a009c27384f50012009c27384432526228445b895b010e4b3c14d8525262a1dfa009c00104fa01243728013289a00d427085d10772010608e84b10e364be201ac27d053e00d418684e2806b139ca268027010e228449892f9061a0fa2009c0010dca012413e801309c217440fc859e8027004c8ea829f006a0c342764035853e0f2418684428027139c13e935705b200d40138013008100d627182330811004e273802700e2110c004c52d0275000617780d504fa00243d5803508ce0004a2681cd06660edc6ad95150b0a18d431c871f072d000600480350f560bbc06a827d0146000430886290ba21a9c0aa4001834e119c06981db04fa475400084af0c8641dc1ff40018afa004c2b58c2107aa1a9c15185eb0a8612046bd831d07a224cc4b488f5000a000424d97690bc1004e05486a7002605dc023401381521a9c2be9035080e02a4353802705de17ac81a85f30c0e0a8c1e893ff0852004c4ed89df13ae22a4450852b0c3a0ae446f888d252a4a4c41a83bb050e1f6c0e48455044502a611c854e81474c6c26389b6806b0c4c37680490f5600d430886291086167a01ac04904fa00d4257840900e313d41e44035804e00d48ea80710c86103c21c40718d5a0f24023d035080d00d62be935705b2) (ReplayFast.packedGroup 6 0x30e055802481630094211844302320d040558299144e0b0c2024077804a231416e4025804a130c01280770102076c379803900fb09f41a94077804a076c2bb825900721bcc0584037852a0a8c29e402580260124030803700ee4fdc0129491018612ac1ea806103b600dc2b58077002601249fb85d106aa0a8c2fb8543267e10240d183f909c6155c09b817b00f9030e1ea806103b600dc2b58077002601249fb85d106aa0a8c27491af09c6155c09b817b2d9e228488086810a86068c03eca151416246c1fd824e80ef076c2538013009204c403040638d1201f201bc1db002601240308037066e129a01bc6390026012403081db05822034322826709ba4efc2e3862500c2004c024880d0582191431c826701da076c26e93bf0b8e17a48558409006e0c8c98285d10536126427184af0e92155c09b8681146213d4466840d111a1bd49af4037802601241608061101a18e43229315277e2daa009c02300260c8c31c864500c21f9400980230646011403092830c7219141e28037221e009498a8bbf2682195c15e80c2806f008c0308013064618e41a380370796058a01bc02300260c8c9e18023068e12bc2b582ad00260c8c02280610a4a14dc2ab84e302fa00dc03189691e9e1024011835500260c8c508872880c70b6c35388ed04c6018a01bc2490047004c011803700ed038eaaa839680ef014c13e83c5068a0a4c03b8b4d252e0b7421186bf25f60eb405e82cf01da0a1416d86ad26ee571a03bc27d0445008e0098023006e09f41a280ff04fa031c1ed403780a60f1413e81248047004c01180e3078a076c01b8185038209f41e280c705a6014c13e83c51636290c0fe810f152e2a7c1e68a94806f00dcab5805304fa08841e281db23da44cc0dd8b4b00ee000c09f875d0c3e48741759111077e041c9be884d12ee273a071c27d051e2d2c017c29f052609ba011c27d068a0f1400180ed014a49341464013878a076c10c801300c2000c110827d00a603b4011813f07de44441678b1b16960efc0c281c107ad008e10c800303b61bcc01c8053131a025c58d95e10046085c3b480b08027076c009822104fa00bc5a6929723da00cc2e085c5011a01dc1e2821904420fbc0ed80e3139e07ac0f4814b03020d0451d94b7020a4d920c0c5f70991052e4e781e503d60f4c0f140e3877a52f465a402f844214dc13e823b078a086411083ef059a052c01786af078a076c2a0853d01c61482017c181005d052e11d83c503b61384137860d01c70d040a5844510962db2017c02f0ab222a48d288df111a49ec274802f0391004e009856b0566083c35480e308121b3c0b5828b11de223490d88a9060e17445a685572e96138a071c0fb0b26004c2b582b306aa08641e281db0aae04dc27181a102fa0d0401885d105aa4ffc51388a9298a0d6c1f7888d044e1d8ca2889ec802718e432281db01da12bc12e8261002608dc2ab84e305320d040be935705b24d7c477921b01c6149446b426184ba076c1308b4d094d098610c83c503b6155c09b84e30342129a12ec0ed081205ac25786cf2b0e5dfa124c1db094d06160c0818509fd08ee14d82a504dd08e6032809f008e129a11ad0b9038e17f446942338d5211e42c18f4a84631af43f8407989ea1c7403c422f814a1812116c26f052e1842115c1890d45089e1138a2d175215a45cd4227844e28ac2b08ba0844f15542a98a32844703fc1a242218072130c245420b85a62b9a0fcc0a5090507ce40290ab03b1035e41080d682d305a42d78075099d05a60b4859f02ce13820b4c07502d2110a0f6c603023600c4296845a83cf207427a85fd0819077e375800283931aa41078226838b04ec25641ab8872005420341a7815613320cdc09f0a89064621a809a82c702942e841598386058a030c0610ad6031e076800280c3031c1b980610ba209841aa406189ca138c2be803f169644f4030804903560b140cf835d00361a0435483d5119e1204278894680c301843f9835480c344f40b284e512c6256c8d2888d22021aa4030914108120f5489e86bd136e0bc40ac83470fe22c9426e40c786e6000c1aa80ed0bd615ac06385d122760d7469993a90f760122063c00301da15ac1518373000606444db80c729224d22063c1c300be03b42b586390c8a07440e981cd081230849ab92af131a0b6406385db0091031e0978043034e14040639453070d06461aa83d50bd613c4076856b09ca12042be93ab12d21d9c0e193ad130a1aa48c18347052e4b240a38360829b2334465888d114e05349ef414f94f220dc53b413b8276053c0c885171ad24c1a0c8c27d029f04ec72091e906e504ee09d8373029e064431081938e9a47320c8c13b06e606449708e5b1cda150c375850f0e9a39e46c596ea832304ec1b9814f09761b6ca2b414f827639b40c88e5b00be4f8c705858909ea04ec9ab82d9029e39d438c86a706e612ec20c865b0dfe265c4b6949f0bd217d4288874d1cf10646279813b029e39d438c83731f5e195471880791cf105564b489930bce517c073414f82760dcc35e814f0e8e39e438e81551cb613cc35682db00f2228c7188993132a44cc47689351bba0a5488f800b1cda086c255879882ab04ec1b9814f0e8e39e402f93e31c16162440e813b00be1c7435690670bea39b20a7c13b06e60bbca7493328277))) (q (ReplayFast.packedGroup 6 0x162424084f101f212bc1519183038602b44bd872c81f313c4240858900a2174427480eb03ea1a9c40e9291136226144b4842b009206bc23380f90386081c2f481c90a860d5207cc5e706a903ae3a780e580a247a42e880250c8a13a40d980e50f0a18642398409169e12bc35380eb05c60b9422987b5004a06cc322863921f903ae02885d126ae0c9419383d5051e12044f484e3235e1a4453340e5a3d200940d98645169e47a40fa80510ba200940d984e9095e1a9c27a881d0e2a03941ea9357289a362c16c8409140e583c07340e5a3d207d425784f50d4e00940d980510ba213a43228639090203ac12f84090b1258bc45a898512e210ac073804905b206bc233967f01ca0c9a075c48123d207d42578715103a13d43538025036601442e884e90bd20d542a181c90af616242048197039a1d940e580eb29a23132033c06703661bec01240678326014407c86fb00c2174431c864501da12bc191804903761864400950b08120454033812d08fa138a0ddc6fb03ea1bec07684af103a13d407c804900a21744030829f022a019c38e8baf132623b44d093852ece102208ac6fb00c2064c2bf832281f31bec0c980610c721914191880d035e0b1c07c81151b5e506c93a87972a3104560308193064603b425781f5103a1e0c08a8f2f068d0456177819306460b1c0768061035e07840fa880d095e01442e89467022a5464b5f85cb05b60a545b4879d28aa07dc71c41938326019c37d8025036614c425786450c7201442e880612216138c0dd874100f207d20ddc64d221606ec40681af13864efc19741bb8432012422e8187068220048b5976d03ea01a440e85c31551064e37d8025036614c425780610e8a442c326934709c60124b9e84092a8a1d9421a96ee8323543429193bf05d2124207fd2f10f2103f61a3848119d638ea047c10f03ae0642033c6fb068d01460338051011e47a40098e42811f0144009856a811747a40304051832601848f481930376041c01f8061011605940338e450d4e15f404781b300a21f9c07f408f80ce06ec72286a70326041c272806116960a3c01f808b0be2023c700819f01fa12fc581408f832606ec08380670be2391427a86a709ca018401f808b02ca05040e3929312b6519497780fd0a4a34cca25808f1c7d06ee0c994ed00c1064e89f81ba81fb15cc1d740678026019c07e913f00c103f67d780fd00cf06cc012806703b206cc7d7802480cf06cc0128faf04ba06ec0d98193294e38cc7178e311bd21394296913d033e019c0b341bb8366009425f81ba83270bbc10c80130672064a0f5ce6f0ad612ec88d87371cba4b8473e8ae32dda39ea0ddd13f079e06cc28580248327018425f8193020e448403041938326093c0d9806105de12fc0dd850c8327093c0d982611a6644f40cf8167032613940f58dfb03da39ca0c9c19300c10986009821904bb0bbc926424f8026086407e424d849a30441c88a50849b0e2c1c68a70824b0494176424b849a1a7a124c34501420a3211dc0a10c2108de354964c845b1e2440740358d5601d401a84ea806f00dc11642338102139c2d384fc844f139c3ad422380ea4ffa0fac361004a015424141bb804a1d0c721850b014a377ca88890d079e19043cb87370e8606de7d7815783b2055a0b3c02503b61d2c0dd8e011c1238149708543036e382c0fa8b4d02cd06de0db8e111c023824307844d03b6166c05286211b9a302c5a594b1227906ee8f48024836f064c012416782ce004c70641679bca38240b381b71c02380c22280251c12379408d85f703b604dc89e81bb04964b84702854314c2293c30a847a836f076ca53913d007e06dc00d8e0b1c0a1aa4272852d0443120427893c882cf4adc042c0851b9a059c6e5408f811e380471d83011bd507d60528dcc81230244aa98dd4827f04fc4ae412d875a061c01682db134204b455741eb852e1aa430492c883d30abc92d918b048647dc0b2855083cb0de402d8a1c83c702940d9c1e31c460d740f2850d0e9a06cc71241e5897e0d720f1d4ed06b90766699803b23d20b3c04641c9a65e17820d9c7511c2a207427a87131f5e2bdc70941a78afa139494880f480ab09f402a41a1813e00920c2c3ad046502c671c809b28aa081a047c4f109ea41d203bc6f10909008e1b38a1c802753a40768003227e008c009808f0dba2c540fa4013a266058c1e294e901da000c89e81b305ee0684292913f260a06140098065026e02c403b81a703b207a20c2d4e901da000c89e81b3227e058c30284cf063e5cf41da4023a9d203b4001913f02c644f40d085c5030a019401186f303c906160b194e901da000c0c2913d03662d2c16481a10b8a44fc98281c903ca004c0f181e98156147a0f2c5750fd1078ea7480ed0006061489e81b3034217145a582c902c644fc0e481e3026e0f1417b85250162076403b41e389b21fa20ecc4270025072621082830bfe191469c84270bf106863268ab6830b53a4076939900050606aaa8d3e82c700fc5a4803f29ce01220a7c43d0f99052e9688833087a026a09dc13b00d6053c53d413b96ba2d6441b8b5a820b017c0824131943a016c0ec9096824b48acb714107827639da082d575095103fe5a5828f007e12fc22881052a2218cc38985252d7603fa082c4bf1221004627280112bf503fe27292710b51) (q (ReplayFast.packedGroup 6 0x4446688c7234a25c44b480a70cc212d4195863328723eec32d86750d9614fc0d986ff0dfa1f54b3181e705b2206c2f48de3139221ec0888aac814f01446eb8061036628446ed40619eb2001a008c0511b9a001c85c8192801f001c002808b0af616247078e0102ce47dc0d987d50c2e171a003c0510ba200442718007095e01840458067068e15ac15784e9004a06cc00286a9001e124400c82792c0e0f540868408801f0014030808b00ce00940d9800f0c3207d402885d10ad60044271834704621aa44ee8049035e087415786450c7218cc4c391a700ea033cb03401180c200940d98007095e191431c8005244a010c0d4821d130e032c2c092ae801f019c2b586a9000a01840458067004a06cc662840900a217441a3856b055e13a4118800f07aa1204278936d257e22840d4881709c5003e0038279095d001e030808b00ce01442e883470ad60abc2748025036600143538007198a102400784e313d226642408158801f001c03080250366191431c80052ca648948a187c71589001e27a86eb00c2022c03380510ba20d1c2b582af09d200940d98231000a18643aa81f5103a001c2048589001e138c9128633242a362c503400f800e102404580670dd6018401281b30c321d542b586a700a217441a382af09d208c44f4816f09022784a3983d4800f01840338025036618640fa881d01161bac3aa80510ba20d1c2b582af0462001407d85932a8a065c271930b0b9a26ec5dc83fb009100160458067016e03240028007001e124c2408011004a15ac257823106aa06cc27482af0d4e530c2a1853709c627a42049545039a4c2c05386190eaa5cb40fa40a7832e1e1a043c05d0131004625f800500223eec0d9400f800e03240f18087001e0f52043c007000a032405b808b00ce021c01286450ad612bc118835500be06cc27482af0d4e14dc271812b00b220d440e85f513ba362c62c8049140e16d404c89e90812581c0af80a68257001c002808b00ce14dc271802d016e12bc27a8025036615ac06482310c8a18e43aa84b7003e186420c81e90cb61c32043c011036612d47dd80048023001c05280c8800f01446ed8007036601442e8800f9eb20012003c0510bee076c05b8de109ea00142e88c6f011614dc2978dcb0f8204dc0038dd7096a50e429f85492e920da41bc8dcd296a2f8a003c00500a2174405b8de10926150ca618a610c2a378c6c5881d14d5001606480b70a4a019c0288061020e00146ef8c7318de37842728087036617c40078dd5000e372c008895b2b3604aa008c00500a201840038dcb016e3784292810700ce377c0648087036617c40078dd509ca31bc6398011257a04ae6e6858d0f79001e0288005016e3784292810700ce377c04381b30be215f4272817f0b56256c4af80112436001c4df8dda800f139400395fa810f014405b80051bc213d4083857d0192019c6ef87190d4e139403085250116376c2f5812b1baa04b46e581831b9a0654043418380a217ac2be80671bbe13940b985ab0442256c0dd8dd6825b01446ed8de100ce377c1f08dd71362055432a8de2800b02dc0838005030630840d98113011604b2089c107030606cc610816501162ccc043d3e3039a007402e94aa800b02dc08384e700c203242928067000a39bc967896523ca044c7d78e32800b0324157818d0d4e02dc08384e700c2149400280871142229c893857d22824b3c2d584c129e900160c680b7020e139c00280070d4e03242be84f5116a223457d418d816e041c27380610192149405281b3031a39c4967896523ca044c7d78e34831b01446f08107011606246108df9025b322c9f181cd1a59032605b85250116019c7218e450d4e13d409681070396022c0d880511ba632240e48165030649cc0c681b30192010c18283ae8393022c2be80511ba6019c72184e903920d1a0e5c08b0afa13d40338e430d4e01446e984e9068e30840e4ce3f0bd64b3c110895b1c7606ee49e84b5293d04b60458347025a064e7ac81b2825b022c29b8deb1c7e0d1c05b8e4500a2374c0ed811b02f604dc09686150b82362c4aa8bc2825b14dc0ed813700a2022c6e98deb02f638fc08d85f700ce390c05b8e450d4e13a450b89d30b8a5c8c0b3966d01f204561698a2e816f149404580b7022a06cc0968c89036238fc2fb81930a6e1f2428a847f026e09dc6f5811b142d064e04580671c8613a40d980251c824cac3d9895b0ada38ea096c1150366029405b4115816e03e403394ed00c218e4322856b11564abc274840906d211fc29b85150b12138cb18915c81f3022c03382a3052a390a072c0a51c8502de02880f91bba15f40338ddf09ca17440458dd318de31cc2928ddb0bd603946f1873b1f5e1f4432a8dd11bae530c0d982a9090213c42a182d10d522e9c110837127aa02dc0bf8dd50d8637346e5891f1749039602880671bbe03e46ee84e50116374c292877d0e46039207cc0510ba231bc639847f0a1103ae02891990ba103963ee87ce816f160c479959a815b0d9c1cd862a8117019c04591e90ad5022e04582ef00a2039407580ad05b20b9ca688311062a03e43a885d1004a07d4151881d01ce2c1c4c980b711da22bcadd88e704b503e605680e505ce1d4425740ad81ca02b40d98751004902b6072876526ae1d44072871300a2174420483d509d2) (ReplayFast.packedGroup 6 0x2902095c2ef23d20354001873905ce209c04e80ed001e0664311827d000a04b42418121027604ac1c0813d049904ee17780d50e720b9c413809d04fa29bca1b80b2825b177c3ec87d726aa1f0c2a49437101e1e4c2b3412ba3d2000c17380ed0dd6003c0cc862304fa001417784ef0906152c2b884e50afa04844cf88f70256115c3f1852b0b52256c49892f929220e3a095c27d05de29c46088bcb2342107c5a9823d05c1046e35c870e81f715c44cf89a711ee2244170835f05f5034e2fb85eb08ed01fe41e860c801f0bbc8f480d5001e000c39e82e7104e02748e091832ef2075c87a400fa3d201fc2c9811b05de035413e800501a64e6407d800f030208e207dd39923d209f4069811b00fe044c002400fa3d2004c03f811b001e18a400a88d70771003e13e800f01a747a407d807f0b26046c17780d50aea003430284cf05e216bc09582e5025a1db416c805f0a8a1ac406988a9111a4d7c9e1831e81a7106c02480d303e6025a096c0d326021292095c11b00fe47a49ab800c80ff046c17791e901aa09f4173873d1622209c04e812b292211c400280fb099e047407685930b5e1ac426e86b7026e1f242a687e5045201fc16a8543145904ae13e8005013e47a413e80fb0aae046c09b82ef01aa1cf41738827013a2c44a48859301da184430684dd0d6e1f242a687e5077201fc146854305aa0a74516411ba3d2073423991830006065c30c8206822b4fdc9fc4113813e02a204ec36906ea075404e411183aa5642086c48109e202da083d1f9013903f613e819b000903e6071801516021612079c0e3002a1612075c4e5099646e436440e5a5f215f442e40dd88a65a0491b40db8fc21f743ff40d9903a12c42a181452dd9034e02d81d5012d032e424813a8193208c01040b789d20f42058c0b10156028475a40b19fce027c76b40a784fa003a048ceb509623ac2045c3fd262502164db935703860b642ee4067a69a1b82030c5f727e901463e681ac80230a8c11b400f813e0012003c0a1000b04340078007000a53b4083400580220144274800f0116021408980051bd637e403080f31bd1001602880850d52003c008811309d2001c07c8005005a4a8445488a1114e449c9f791410982122c24480450c66469c0338051001e032c0084067a34a1e6c96c8e3480c33ebc0034051801e004407c80671cea03246fb400f801e01440088061016e06ca03fd0ab0346202c29180cf222a2062028d16f000d003e0428007002203e4045806700a201fc04881b30c2e3eec9b380a70162070c0f5801100ea00b407c84e9048622a445091a52202003c9738e0f09ea0b6c43140b1a6ce185c04d8e39016218b438381af0415029e00880f90116019c72186a91c8a03f470084e913d1024600880f90116019c0b381c7014a26642748e4280ff00440458067115606cc0728011000e22ac0d9817b01a604dc042802d01f20014045806700a213a412188a9234a024471f8e450bee046c03f8bc30856575c19f83ae80ff185403f4091814e0042042d4ed000d01fe1a681148023001c045806700a2377c6e98297021a372c03f80851bc602446ee8615069a03ac008409180a204346e58091036605fc0338ddf09ca02146f1807f0116374c14b8007000a376c09b852d0f824fbc4e88a2b1426256cafd84031bc2293439d830914b9024602880671bbe13940428de300fe04346e586a9000e186c23580911b9a05cc06d84fb038626dc6eb914101b1036e02880671bbe139488080d992b64fbc6ed4091839a125a042c051021a372c0338ddf0d52022c6e98297010a377427287dd259226144c59141224e375c8ec805f02fe05cc0d993e31b99021603f8051021a372c0338ddf0116374c14b80050122059406d81b3010a11348558ddb026e1f0406c8a291456100406e8a2681b3050c20580d881b70014003809102ca087402886170b92376c2c785f500a2376c003861700ce377c0458dd3052e31bc6398005231e50a46eb92e105a24e42048c00700fe01440338ddf0116374c14b8c6f18e600140488617035e08742e4858f1bb617d454d942905a1024603f8051021a372c0458dd3036611340488dcd046a1f046ed4091836601440338ddf0116374c14b80052156068c6ed81370f82282c0a18a0e80ff01440868dcb00ce377c0458dd3052e0b4c6ea80db1bc61f7c2238111012222ac0d9847b0bfa05f403f8b8b0b862e12048c0511baa372c0458dd300ce377c6e680910b1202f41d6815323ce2f52088c0511baa019c6ef8de30fbe022c6e98723052e377440a84e50afa062c2f789f923b620b206dc12b00a204446e68dd50116019c169810d1b96377c6e98297000e001430a88ab1fc206cc3fe844501b617dc6ed40db800a022c5ce8b8524963c7451780db16e504ae02881111b9a3754045806705a604346ef8dd3052e3774272857d0fce04ac0d981c10be20852095c05100ce377c0458dd3052e001c0e689b71bae120427895a524163782088c0511baa022c03382d3021a372c6ef8dd3052e001c0a08589017a0eb40b88153119a22344d08de10e7620e454a81bf26ce06e2086c007000a1682065c08b020e001c00293c3097e389c24582b5008637ac1868e3e81930c3473740b7811602946f540a79156078a008c0511b9a022c6e98007000a3784353871909ea)))) (q (q (ReplayFast.packedGroup 6 0x24c4441878101c25ccc12982570662030405d913b088502ce14e86cb0fbe1e2a054c00d001e09f4002859f015218a42c4874f0b2a02e405983b8817300343a7859500fe02a430886290d4e022c146871326ae0b6451095ba81531ce4006408ba21e02a404594910771022e03f910f01521844045800f0b3e0bbc06a804904b213c420787e509fd02a60458049001e01fc887859f0c2209f400286290d5213d420784ff01520ee405c821309c102e61d682a102e202e430640a980fe443c0458049001e167c12c80a90c2218a427a840f09fe0eb415085890d520bbc06a805f26ae0dbcaa682d9051223c446581b52bc61382045c00d221e096417780d5057203e481c808b07724c6ca9486730d121062045c00d221e18a4007859f0b1209f4002874f011503e603f800d221e1ce4054404785420612006c07f008e003417780d5007e47245a78002809f15f43f384e50d520eb4487898f12ca1b441b685b080370c0c02784ea802b003c13e80050882158c27e829929020e1489d8540801b003c00d910f01f20bbc06a800f001a02bc22085450ac6460c8e0898d041e03ec02d837f2ad210ec14782bf0d4a01241d6947f2bc900360078107001a2d2c15f80490f8a00540894115850a00541dd410781f20bbc06a800f05ce460c08391c0822708a42038af50775041e4c680fb00b60dfc556843f064e1c4433c86851219006e887803f0035027604e800d056609f4002820f075a4f7c477921b1366044c00a810709d9044e1f48107969a000a04ec00f03550026007827d000a02bc32184410a8a158c4db816b084e070c2a08009169a13f2030c3f11232440489693df2d6e083c2114047813a041c02382e70c1a09f400285af0772003c2cf809b03860182088c25104f609a403791ab1ec5041e04e83b90c1a09f400292f91266236c49d84f1001e167c2c4804d090201fc30893ab0b4e041c27080430a6e299c0d482130c660a34015820f053a3944447410780fe1844354809d0772183413e800525f224ec44f8933001e167c2c4804d090202f43f78b2304a20a34b3a80490542087a07dc36926c9027602f807f0c22003c2cf825905de0354a4889b726ae0dbc58d8629015207448d5846d0b12000c306809d019603742ca40cb8d4e017c40e87150bea419a04ec6a700be17a430c8595103a1c54833407f81da01fc001408b8166165203fc013013a0ee4007859f00fe1624076827d000a032c2ca84732dd2052c412808a819703b431480b3862e183204ec00f05de004c2cf807f0b1203b431480d500be4c6caa6846d0d5a022cb748595103a027483385f50c190276177801300fe035498d846d01da017caa6808b2dd21654389813500d1022e41987cb224501fe177801300fe1654076800310021d2402380d502b901fe07680130b5e003c2cf82590c5217f427a881d03ce579c2708969118e579402482c105be000a035c54109be1fec275400f85de47a406a800f169e000c455800f80d601fc045809d0e8a47a4006800f04fa001431281150225027603f808b013a47a4006806b001e09f40028625022a01a4089409d801e47a407d848e81171294035800f23d218940458745136e07542a493010ec61dbc0598811034607ea045d19f001e47a4312806b013a0b9406580b3011615243b1876f128a01ac00791e900fe03cc2c982ef01aa068c3b688108117164c0ea811101162062065d19f0b264c040ea81111032068c08740b3801e47a43128fe0813b467c00791e90c4a01fc079806b05de035404e89c90a924c040eb90f5272a19b45f180cb01663f82065c06b23d201fc079859305de03543b640b38ede1d8c007881128861dbc3b18811233a184a03fc00f05ce1ce403f805f0cd22724aed91310e2101fe17791e901aa0b9c39c8827013a01ac58880ed0b26003c13e80050166032c388866b020e046c9b7955b23f215343128117026e118c3bb856700fd046e083873905ce003c03585930166032c58891e904fa00141fb81178c4a046a083c73905ce003c03585930166032c38786b90e22209c8f480ed05de03543c48683241a204406781a30c26192c8ce83208197457c641955a81671ce4173800f00d647a441386250b260bbc06a922280d747a4001806b016647a400782ef01aa03b41738739104e02745dd81070e2219ac065800f05de03548fc837f08b210b40de841c820f0bbc8f480d505ce1ce441380ed001e516408380cb88c60b9c39c88272486117c16a406b8166003c17791e901aa09f40028013022e0b9c39c88272922460c56f898d113647e415f887528de0e741cf80490f9a0664311870f0d4a01ac2778483071e0dc42a5406b85f201ac53880cb14e5045e8f4800281f700541c740b3a3d203ec08b91e901f20bbc06a80b30005046e3ec8595013e120a059c2e70165041e3e582ef01aa4984414866b020d045e39c8020816702748c181d7016503ee8f4800f0332188c17780d504fa000c37580ed05ce1ce4413809d02564ca408d8117093a03ea08bc00f23d2000c07682e70e7204ac08d827d0c46066417780d5104e027499481230dd6001409081170bda175c23b84830a8a1f745e68c1311f208f41208b550d06314a07dca6f146e294452080fb14e5046e11687c3023503ee20f83df109e03ea091c0050702048c09e8a510706) (q (ReplayFast.packedGroup 6 0x3ebc32a850b0a1a3eec8198bc30bd21c4c84682b5034a1f742d9873f075e3d240bb85a1123e3e7a013c0090d7a005c31984bf0ca219542868fbb1786005433984a108324b8401380d920e1009e2748265130a008e3ee95fb103a2822006c009002e003424084bf0c9a02847f390850caa3eec27494ed1786420c84395fb01e900360048017097e143433984190019005e25f84890a1a1d342288017013253b40118009163648ac1258a1c804700240118a62803b00240098b76803700240f2401595c6053c04d400f80121ba422e8015080606b2006c0a120dd00268f48009001e00340ad8003004e2034024910b0dbe1d1400d869d003a022417780d504fa001426e836f0d4a1b64ab4954721fa038c05f8636804f007400d800d0e8a056c00182ef01aa009c32686e9008e4f441bb87a50b0e0c6402840478c9a270c9df832f0b8e10dc2484027803600340ad8b5f00050076006874509b6270c006874502b6000c26d95390092003c00d85910782022400488010b6e16e42de96fb00d2104433f81750ac9006e006874502b6000c17780d501e6007426d83ab00361b8200ec4dd001a056c079800305de035400d93bf0039006e006874502b6000c400862500d2006a00ec00d02b603cc3a2800305de0354197910b001a056c00180090102003c9a381b88037006c241400da3d2002413e8005003a20f413e8005004e0034004804709d2029a013c01d00be47a400d8228803b011c00482a3001a47a403f805f010a0fa405e801d004209f4002811d0012003c03a83ff0006162402384e9004e205c5c088a9114a0ea48d2921b0ef2037c292833d27860eec0e7804908ce06bca0d84150d320e3a042c04700be47a400e807f07fe1a9c0718003001a0bbc06a827d000a0024013804314ce084c0d485370c8219441dd819d24ea0ad48a185cd264e18643ea880b071e012438a968480ff47a400e80210152003200ec05f001a162417791e901aa002402384e904fa00148e09183003a005c0e186a90546022c4cc8049010a028c2bc807f0991021607183e900ff4abc097853880bf017c17791e901aa4c6c1b494910006007eaaa84b7003e50e420c84dd0a92199c1d3406ba50a000a02fc05f001a16248f48009008e0204007949100064d5c4db85d905b2070c085807f02ca49740b4400d84fa0014004800f101247a40078085080e003430582ef01aa011c004949126364d5c001843905b2032c035841100ea186404e8442810b00348f4800f0c1600240578046801b003c8f48047001209f4002860b09d2009c26b857b00c2021420392f9013e24cc1da925b2316003421c80b708460ad4121881702ca110c8a182810c321c5420840b7801e47a4023800904fa001401382130446110a042c00f23d2011c004806109ae13a49ab82d90a4e4a14211844300ea021203fc6a900fd02ce40e80d9154902be274827d07d60012054c009008e13a413e8005014f1aa40514047814e40fc0538009001e032422080a90006190c4db858909ea070c023854b0bea20742f28969250a231c9738540808f0bbc06a80a7008e4c6c05480030c3202bc04e8540815f02a432180a7008e1ab44db81c300be026416c800f0882162400180c9001209f40028075017a4b9c464921b0ef21494a0d87ff0d3a1772054d491014f029c8f480c8814f029c2c4800904fa001417780a923d2035431a854f25f2027c4998545118e23b49c39183131a070c97392eb0ebe15042f4804924825bca054c0a923d2190a054c0a70b1209f400291e90a9e4be418b89331276152c476889f0e9e000c057861908e609f4002854f0962013431a82ef01aa02a49db8327051e0b6417282e301ba1ab49af828703a2158c1068209008a040a054c27d000a00240138110814f003c8f48440813b06a49f3408b82ea0eb40a68150810b09f40028009004e2b6a03fc27d000a002401382a327fe22a4450888d22023d82035c6ad04fa00140048027001e110427a82a327fe02dc454888d258901862be8589082d011e07e80088037029c00440158f5a2a04a2e8ad2801b0bbc2af4009a3d201fc006808b015200540048061008e006c08f809d0091011e389800f08460c0c0238049023e1342030c009001e0bbc9fb8b4d009201ac18f842302121afc35482f300c2021408a4061801e108c1d6873d23060cb40e187df0892018204ec0b326ae1ce404e406b80121ce403540b386222d2a035d3f700920bc404e400980d64fdc0248739001101ae2b1820f0a8a003c22084fd02da160c00d811f0092002414c83ad0e7a51842a5891901b65c2200dc00f09a10056054808b00fe44fc00d80150202012200dc08b015244fc0068713001e006c2118303008e1e2a00dc0a9227e003400d806a808f05e4023406b8e26003c89e8b4b29260594147831100924d5c1d98185080d006e054913f03be0034054829d04fa0014045871300d602cc89e9493227e44ec0b28049008e006a059c00f08721cf4208406b89e20034054827d000a0134240871300fe003c41a80b30c6602e405d895b227a44fc03581650ff6105a035d13d292644fc89d816500922c9c03540bb853a083c354827d000a0bbc896893125324f7c212945b0482084436982e0817312ac48640b389e2083c13e8005009a1204249802b001e0bbc05989851312) (ReplayFast.packedGroup 6 0x274055403792fe003401b406f80de0efc1f140af804a16ba040c36706ca0202056c00d0c190016963800480ab015400240ab971e001204fc133000902761398004813709fc002409984d60012048c4c30009023e25e8004807300e4002403380660012029c0530009001e0038000811b506c0f9408b873e02b2042c0ab0001020e047915880ff166c115407d80761b1203dc013016d01ae07680dc80cb020c0004035807600d2031c0a100010156029807a809f03ac0004015802a02ba021c03b0a8100a601d84ec803f00ec27040198076137a00bc03b099d0056032802500aa34e2000c0d5001a02440318085008601fc00a809f00020264b038019233e0642000c00d00c60214021807f29de00a42cd8000802b0034027800d00c60214021807f29de00540e68029013a00ec04595452c0e065c985919f002e01244dd8187015218642ea4017801a018c042804300fe026cb03919f019a00a4aa2930b0d7a027406a8b610152022400f8715103a31342a1801680870034021804f8052000a021c00d0b12013c04f8029001a018c042809101aa193404d877b002e010c399874110022d0c2dd8046809f00340318085227e005415184e9001a00a404e86a70d7a050427a803b011627a44cc88170902070c454801712e2272416c80e700b212dc389963b083100a60068063010a024406a8029013201ac027807e80d7581c0cb85930f92543400c80cf0922173435b80fe809f0034076809f0d52018c0428029013244fc00a84e901f200ec0458141102e22849b68279002d00a6006803b0116018c04280db005201fc0b9804f002a089c04d404f801a00ec045802900fe05cc076809f00c6021401f9493011a0124147804e8053003403180850afa03b404f803b0116036c01494ef002a0624035810d002d01ae0068063289a0212031c06b001a018c04c8279002e00ec04580250082026a035c00d0006018e006802500ca076c05c800d0076022c012803f00c614944628f4f00fd018e006803b004a01940ed8137001a2adca88801300d60274344800d013e00ec04580250232076c02c87150bfa018c537406b801a004c04880d50fca02da033c4db0e860eac033850e807700ec035801700fa01ac01d80e50772001c00b40e5a27601ac07240e384aa038a035c27900d503d603280b881cb00ec03e801681bf005406185ae80fb030c114403b81ee039407a80150076004c03e80fb01be361c109802a81bf026431380de81f703d40728015002603ec06e800281f720d407280f5002a004c53391af0d12016207bc0e501ea34cc00a40f58076030c03e40e58076068403e403b80aa001401d80f7000603b4072823301ea03b402a8005014241dc04f40f981da00da072d13b007603dc00180ed00aa0014240823f0c221eac27880e481ef0154002809b2276028430640f58142026205fc055000a18a418b859480870154002809d062e02a201dc03b00aa124c05f80f7008606a40ce80f481ef0cec19a941e81eb299c32886410a6e06a493a85cd264e03fa05dc23b013d00ee01d91c8800f0154003407d817602e405d8d390086130c03e40bb8aea34e407a8005169a02ea07acb4d0026151423b84e50d5240d423840bb802602ec0014009801204c2079c009020903ae004823081d3002409240638012018a03bc00900ed038e004824881c3002492f402f801200ba01bc009006d035e00480d681bf002407b4071801201c206ec009028d036e00487d281b30024a2a40c18012117202cc00900b102fe00485988177002409440b98012129a05bc009067102ce0049068816300248a740af801227f2054c0091785029e004957681470024a5a409f801214f204ec0090a3d026e00485188133002428b409180121412045c009099902260048754810b0024242408180120bb203fc009080901be004847480bf002423d405180120b32015c009059d009e00482d680470024168401780120e6200ac00904dd0036004800d004e001404f80ab002a12fc00b850d0ce61064769874d17861c4ca768edd03b602c49708d8b0165005689e84bf002e142c328864d2a221704a768641036d0036015800d1f5e0072006d4ed0df600ac25f850b0c36005400b850d1f76009c002800d1f5e1944345867309421064970805100de017c0118ef480df0024389806f00fe09545e180b31db901fe76680d91d9d01be00491ef1da5008e02f8ef71de63be4272802301e9017e2588543168101467788f071e163c240d38f048057009c002800d00563ad401584bf0a1617a4286874d002e1c4ca76864d0c6654441e7913d0a4a059480b90192036405435387dd01d500ae25f850b29da005c32686510c823ebc0159511079e055a015c009097e005c286867308321a1c7d780270d1653b4002800d1d563ab47588ebb012200ac12a804d168a01444c2898912622264a99856100dd01460048027000a00347d78eab1d5a005c3268eb9055212fc286874d1d7a53b475d867308323ac431980e92151009e0298126801b0284a76800d004e00247f680170c6612fc7d7864d0a1a3f447f587130ce61d3415a84e90d4e10645e186cd1fc6462c0aa40278012005c0138051097e193432a850d1f762f0c339908b083215f418b907280a3002400b864d2121009e00481b1002e18cc0138d71097e))) (q (ReplayFast.packedGroup 6 0x140638005000e13e43188009001600e40e292af0122026c02a400b800a001c005800e80130014003800b09fe02cc23b4007800e010c0058611006e0c34064400780160004004801f014a001c00b400980021c8c005803b001202ac2d7802d00fe0042004c0050fba0004391800b0f5600dc2f7857d138a002435495dd006a26140e6914102c1003e03184fe80131eac00086110e461f3c8ec4005801a003c00280f50012002a007c00f0012003489f8045250600ec00980150036136c00e80810ca6364401080890d2a217c1ab80e0804302040048059106a534453180e9085e015c0d6401da786003a00dc00f008a006c8db8005001a44fc00e92830042124432493088043006c002800d227e005400e80130076003c022852f004217040cb8081014641940688fd9048d00861be852f00360014006913f002a0074009803b001e011404080a320ca008406882472466074c1024021839a080a00dc00d001e4f0c009809300ba016c00a803b000a03640409065041217041004015a27e00340078005002a00743f24013a6ae44fc006800f000a00049e194c30036005400e87e5002600340228005023a002403285250142184402683b90c52094403682ff05ea4be42a186a7178e24cc5e286890df1007600080a104b1006e00680210bc615e43f2400f800a000489f800f0039004e050801e801f003489f80050002038c009800f001244fc0068005000202840268419287226dc4559453137a167c24486290b1219cc0658058802744fc0068005000202841468255096e0132007c009227e003405d80058072014c8db800f005600240068001012200ec245848d1b220154002852f0c821a3c385868b06b243dc20c80130c6a0314064854f0c221d64153854300ca006a009c091001e14bc87b8d91000200340158009009e004a00dc009001e0164038881d004217d441a802b18862e9c626889d0b7e07fc01385290829004e20c82970046035c5ca8ba71766157424a83a4801f003401c803b012212346c88055000a19041d08099042e04e2004c00f0026018c004400f80721934048848c8013003c00487310e86006c1dc808f014d006e056800f00121d0c3a081f5015e1cc431484f5103a009400080530e26166c05f854309ae16242cf81972c0e0734aa2919f012a0ea498582d9159602d438088ad1326234447683d9031d003e00487310e8600840048743001e1d042ca87310c521c4c1dc8001009a0c5c97c82f509ae0892007c009007a104a004c00d00120f140b180010036003c06f81f900120f140b180ed001e037c000822f000200241e28163001e037c0528001001e00a403c831e80531e0c004400f801200bc23280ed003657bc1e28163101a260401880330052193429785351386298c37486b50d66003c1fa807d2a8a01d2019c0010b2a18a403c828c805f006c00483c502c600bc2ca8029803600a2017c031005e006c004880d035a14bc29a89c30f4a298c1b19320806300240d7880d2dce270a017c01b01da362a00dc009003606bc2818732803719340558009101a1b840178a1f01da00041e281630b5e34e4050801b00a62c6c04b93bf011900be00483c502c620342358015016203d401c864d07d900260098009005e4b8c32680c0805f004c0048031138619343d28697018228d4965402980c607d2004c009100200a40098069006500a62878009900216dc2e1800903de00a49b384dd00be1b640188865223a4eec55540298152004c01f40098b6e44942e18807100200a49b384dd00621e9488e836706ca043c4d680088053011c3fa88010b6e449441585c30b7e004c024802f262a01440148867006100a60008049088e012c5c68b65152e2e1c37a81870051011e2db91250b86200404096bf006300c4a3680ed00c22004033861915b201cc3b88591008d019e0308801009200ec076803113861ad435980a70296091443c864f251a1b5c045889b00dd0186009803100c2018c2ca806925c6193424485bf018101863268039091900c6018800d0122004c07680010c9a12dc010869b04a20284026c01f07ce0ee2018c00d006203b4026849f01e5013607690fb010e19c2025c0490002111c0778628806700fc00040318cee1ea43ba86b3009600c40008013006600fe2ca80a103e900ce35986770f521dcc3ba86e1029200c400980690b7e509c028403180ce1372015c0332391007605080ac8017003405b800b003a00fc030913d169601ec0b2802b08ee067c27283b50b0600c407882288063005c18f8031017a083c24080830c6612340488077009a11c4a8987ee8107120400b80bd0062083c00095b10596233444590bd2411002e01f80b7001a00040058003227e52bc00b860500920e4c1f2400b80c202dc0068037010644fc94194af0aea34e400b84710862012423786a9076a1cac2558589075a0774af1893b119a22349ef828900160b6410d93570451020e0068061009e02dc041801708e211dc0698665294e0122041c061001a524ca778d59010601240fe809d009e000401d851b0fda18746008c570cfe111c9e18c13027e07c4381409d801a01aa030c0b7001a00046da86350086151401f949329de44fc00e80610092110427e83ad017a578ca1d88c90c86486c95780c90ea6027c04e40b7801a02ae0618000813b) (q (ReplayFast.packedGroup 1 0xc003800100b2002439a80850905000600080a1000e0014005c1f500d6000a004c005000e000c03581f509de112c00c8595008214741c74007801a) (ReplayFast.packedGroup 0 0x68005018e001c002800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42811 : (runProg 6 (evenMask 217) (s42811,get4 s42811 0) p42811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h47 h71 h85 h98 h102 h103 h108 h111 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s42811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3198,(R Z7454 u108 108),(R u1 Z3 1)⟩,⟨(R Z824 u72 72),Z4467,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1539,Z5691,Z1539,Z1539⟩,⟨Z2447,Z6767,Z2447,Z2447⟩⟩,⟨⟨Z247,Z3316,Z7666,Z247⟩,⟨Z1036,Z5072,Z1036,Z1036⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5972,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2681 116),Z6901,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u27 Z528 27),Z3563,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u8 Z1215 8),Z5320,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2030 8),Z6234,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2830,Z7014,Z2830,Z2830⟩⟩,⟨⟨Z685,Z3786,Z685,Z685⟩,⟨Z1394,Z5452,Z1394,Z1394⟩,⟨(R u37 Z2284 37),Z6504,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2952 57),(R Z7300 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3233,Z7478,(R u65 Z31 65)⟩,⟨Z901,Z4940,Z901,Z901⟩,⟨(R u27 Z1559 27),Z5752,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2484 u108 108) u111 111),Z6790,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩⟩,⟨⟨(R u8 Z365 8),Z3372,Z7704,(R u8 Z365 8)⟩,⟨(R u21 Z1104 21),Z5115,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6008,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u116 Z2698 116),(R Z6925 u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z583,Z3610,Z583,Z583⟩,⟨Z1249,Z5351,Z1249,Z1249⟩,⟨(R u121 Z2109 121),Z6286,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2873,Z7180,Z2873,Z2873⟩⟩,⟨⟨Z706,Z3827,Z706,Z706⟩,⟨(R u91 Z1428 91),Z5478,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2339,Z6592,Z2339,Z2339⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7342,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3271,Z7520,(R u65 Z69 65)⟩,⟨(R u27 Z954 27),Z4984,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1606,Z5817,Z1606,Z1606⟩,⟨(R u116 (R u98 Z2570 98) 116),Z6823,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3420,Z7770,(R u1 Z417 1)⟩,⟨Z1136,Z5153,Z1136,Z1136⟩,⟨(R u98 Z1857 98),Z6056,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2757,Z6948,Z2757,Z2757⟩⟩,⟨⟨Z618,Z3665,Z618,Z618⟩,⟨Z1324,Z5374,Z1324,Z1324⟩,⟨Z2172,Z6328,Z2172,Z2172⟩,⟨(R u116 Z2896 116),Z7230,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z723,Z3874,Z723,Z723⟩,⟨(R Z1498 u85 85),Z5538,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2368,Z6628,Z2368,Z2368⟩,⟨(R u57 Z3124 57),Z7374,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3299,Z7635,(R u65 Z129 65)⟩,⟨Z1016,Z5029,Z1016,Z1016⟩,⟨Z1642,Z5865,Z1642,Z1642⟩,⟨(R Z2616 u52 52),Z6855,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z481,Z3496,Z7806,Z481⟩,⟨(R Z1173 u7 7),Z5196,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 Z1908 37),Z6094,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2800 u102 102),Z6983,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z669 u69 69),Z3746,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1377 27),Z5416,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2233,Z6462,Z2233,Z2233⟩,⟨(R u121 Z2932 121),Z7263,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z783,Z4175,Z783,Z783⟩,⟨Z1514,Z5604,Z1514,Z1514⟩,⟨(R u47 Z2403 47),Z6729,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3174,Z7423,Z3174,Z3174⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3202,Z7460,(R u1 Z9 1)⟩,⟨(R Z828 u72 72),Z4731,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1543,Z5721,Z1543,Z1543⟩,⟨Z2451,(R Z6772 u108 108),Z2451,Z2451⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3323,(R Z7672 u108 108),(R (R Z294 u69 69) u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5077,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5984,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u116 Z2685 116),Z6908,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3572,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u8 Z1221 8),Z5327,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2058 u102 102) u103 103),Z6246,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨Z2850,(R Z7020 u108 108),Z2850,Z2850⟩⟩,⟨⟨Z689,Z3813,Z689,Z689⟩,⟨(R u27 Z1399 27),Z5461,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6512,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨(R u121 Z2973 121),Z7306,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3252,Z7503,(R u1 Z37 1)⟩,⟨Z910,Z4955,Z910,Z910⟩,⟨(R u27 Z1571 27),Z5767,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),Z6795,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u8 Z369 8),Z3378,Z7710,(R u8 Z369 8)⟩,⟨Z1108,Z5126,Z1108,Z1108⟩,⟨(R (R Z1817 u97 97) u103 103),Z6024,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6931,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z593,Z3616,Z593,Z593⟩,⟨(R Z1253 u72 72),Z5356,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2124,Z6304,Z2124,Z2124⟩,⟨(R Z2884 u52 52),Z7193,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z710,Z3833,Z710,Z710⟩,⟨Z1447,Z5485,Z1447,Z1447⟩,⟨Z2350,(R Z6604 u108 108),Z2350,Z2350⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7347,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3275,Z7536,(R u1 Z90 1)⟩,⟨(R u91 Z977 91),Z4989,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1622,Z5822,Z1622,Z1622⟩,⟨(R u98 Z2577 98),Z6830,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u65 Z437 65),Z3445,(R Z7779 u108 108),(R u65 Z437 65)⟩,⟨Z1140,Z5168,Z1140,Z1140⟩,⟨(R u37 Z1874 37),Z6066,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2774,Z6953,Z2774,Z2774⟩⟩,⟨⟨Z631,Z3689,Z631,Z631⟩,⟨Z1344,Z5383,Z1344,Z1344⟩,⟨(R (R Z2219 u108 108) u111 111),Z6358,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨Z2900,Z7236,Z2900,Z2900⟩⟩,⟨⟨(R u47 Z737 47),Z3881,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1502,Z5568,Z1502,Z1502⟩,⟨(R Z2377 u102 102),Z6710,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3138 121),(R Z7380 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z149,Z3304,Z7641,Z149⟩,⟨(R u116 Z1022 116),Z5034,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1647,Z5872,Z1647,Z1647⟩,⟨(R u116 Z2626 116),Z6861,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z485,Z3515,Z7817,Z485⟩,⟨(R u71 Z1193 71),Z5215,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u37 Z1915 37),Z6170,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2805 u102 102),Z6989,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z673,Z3752,Z673,Z673⟩,⟨(R u91 Z1381 91),Z5430,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2239,Z6472,Z2239,Z2239⟩,⟨(R u121 Z2936 121),Z7269,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4271,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1518,Z5629,Z1518,Z1518⟩,⟨Z2435,Z6750,Z2435,Z2435⟩,⟨Z3179,Z7428,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3206,Z7466,(R u1 Z16 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4911,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1547,Z5735,Z1547,Z1547⟩,⟨Z2455,Z6778,Z2455,Z2455⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3339,Z7685,(R (R Z298 u69 69) u102 102)⟩,⟨(R u21 Z1096 21),Z5086,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5994,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u116 Z2689 116),Z6914,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3589,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1231,Z5340,Z1231,Z1231⟩,⟨(R (R Z2062 u72 72) u103 103),Z6252,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R Z2857 u103 103),Z7026,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z698,Z3818,Z698,Z698⟩,⟨(R u27 Z1404 27),Z5466,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2310 101),Z6530,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2977 121),Z7312,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3262 u111 111),Z7509,(R u1 Z43 1)⟩,⟨Z930,Z4962,Z930,Z930⟩,⟨(R u91 Z1585 91),Z5783,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2537 u97 97),Z6800,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u8 Z373 8),Z3397,(R Z7716 u108 108),(R u8 Z373 8)⟩,⟨Z1112,Z5134,Z1112,Z1112⟩,⟨Z1827,Z6038,Z1827,Z1827⟩,⟨(R u101 Z2729 101),Z6937,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z605,Z3642,Z605,Z605⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5361,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2150,Z6308,Z2150,Z2150⟩,⟨Z2888,Z7199,Z2888,Z2888⟩⟩,⟨⟨Z714,Z3858,Z714,Z714⟩,⟨(R u21 Z1461 21),Z5493,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2354,Z6608,Z2354,Z2354⟩,⟨(R Z3074 u52 52),Z7362,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3281,Z7544,(R u1 Z104 1)⟩,⟨Z989,Z5005,Z989,Z989⟩,⟨Z1629,Z5842,Z1629,Z1629⟩,⟨(R u116 (R u98 Z2581 98) 116),Z6836,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩⟩,⟨⟨Z455,Z3452,Z7786,Z455⟩,⟨(R Z1144 u85 85),Z5177,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1880 37),Z6070,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2778,Z6971,Z2778,Z2778⟩⟩,⟨⟨(R Z642 u5 5),Z3694,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1351,Z5399,Z1351,Z1351⟩,⟨Z2224,Z6378,Z2224,Z2224⟩,⟨(R u116 Z2904 116),(R Z7241 u108 108),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u71 Z755 71),Z4087,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1506,Z5583,Z1506,Z1506⟩,⟨(R u47 Z2385 47),Z6717,(R u47 Z2385 47),(R u47 Z2385 47)⟩,⟨(R u121 Z3149 121),Z7399,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨Z175,Z3308,Z7654,Z175⟩,⟨(R u116 Z1028 116),Z5039,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1651,Z5955,Z1651,Z1651⟩,⟨Z2646,(R Z6867 u108 108),Z2646,Z2646⟩⟩,⟨⟨Z504,Z3522,Z504,Z504⟩,⟨(R u8 Z1204 8),Z5266,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6192,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨Z2811,(R Z7002 u108 108),Z2811,Z2811⟩⟩,⟨⟨Z677,Z3756,Z677,Z677⟩,⟨(R u91 Z1385 91),Z5435,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2243,Z6488,Z2243,Z2243⟩,⟨(R u121 Z2941 121),Z7280,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z806,Z4319,Z806,Z806⟩,⟨Z1524,Z5637,Z1524,Z1524⟩,⟨(R u47 Z2439 47),Z6756,(R u47 Z2439 47),(R u47 Z2439 47)⟩,⟨Z3187,Z7435,Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3210,(R Z7472 u108 108),(R u65 Z21 65)⟩,⟨Z883,Z4917,Z883,Z883⟩,⟨Z1551,Z5748,Z1551,Z1551⟩,⟨Z2477,Z6784,Z2477,Z2477⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3353,(R Z7698 u108 108),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u21 Z1100 21),Z5094,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1787,Z6000,Z1787,Z1787⟩,⟨(R u116 Z2694 116),Z6920,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z576,Z3598,Z576,Z576⟩,⟨Z1238,Z5346,Z1238,Z1238⟩,⟨(R u121 Z2096 121),Z6263,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2863,Z7173,Z2863,Z2863⟩⟩,⟨⟨Z702,Z3823,Z702,Z702⟩,⟨(R u91 Z1424 91),Z5472,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2325 u111 111),Z6571,(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨(R u121 Z2981 121),(R Z7336 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3266,Z7514,(R u98 (R u65 Z65 65) 98)⟩,⟨Z934,Z4979,Z934,Z934⟩,⟨(R u91 Z1592 91),Z5793,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2562 u34 34) u52 52),Z6818,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩⟩,⟨⟨Z406,Z3413,Z7722,Z406⟩,⟨Z1132,Z5141,Z1132,Z1132⟩,⟨(R u98 Z1848 98),Z6043,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u101 Z2740 101),Z6943,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z614 u108 108),Z3649,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5366,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2162,Z6318,Z2162,Z2162⟩,⟨(R u116 Z2892 116),Z7209,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z718,Z3863,Z718,Z718⟩,⟨Z1477,Z5505,Z1477,Z1477⟩,⟨Z2361,Z6620,Z2361,Z2361⟩,⟨(R u57 Z3106 57),Z7368,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3290,Z7554,(R u65 Z118 65)⟩,⟨(R Z1011 u52 52),Z5021,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1634,Z5849,Z1634,Z1634⟩,⟨(R u98 Z2587 98),(R Z6849 u108 108),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z472,Z3488,(R Z7800 u108 108),Z472⟩,⟨Z1148,Z5190,Z1148,Z1148⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z6076 u108 108),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2788,Z6976,Z2788,Z2788⟩⟩,⟨⟨Z648,Z3729,Z648,Z648⟩,⟨Z1357,Z5412,Z1357,Z1357⟩,⟨Z2229,Z6450,Z2229,Z2229⟩,⟨(R u57 Z2923 57),Z7247,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z773 u111 111),Z4139,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1510,Z5594,Z1510,Z1510⟩,⟨(R u47 Z2390 47),Z6723,(R u47 Z2390 47),(R u47 Z2390 47)⟩,⟨Z3167,(R Z7404 u108 108),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3312,(R Z7660 u108 108),(R Z189 u72 72)⟩,⟨Z1032,Z5052,Z1032,Z1032⟩,⟨Z1655,Z5968,Z1655,Z1655⟩,⟨(R u116 Z2677 116),Z6873,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z509,Z3539,Z509,Z509⟩,⟨(R u8 Z1209 8),Z5314,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2020 8),Z6210,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2817,Z7008,Z2817,Z2817⟩⟩,⟨⟨Z681,Z3763,Z681,Z681⟩,⟨(R u91 Z1390 91),Z5442,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2249,Z6500,Z2249,Z2249⟩,⟨(R u121 Z2945 121),Z7295,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z815,Z4363,Z815,Z815⟩,⟨Z1533,Z5649,Z1533,Z1533⟩,⟨(R u47 Z2443 47),Z6762,(R u47 Z2443 47),(R u47 Z2443 47)⟩,⟨Z3194,Z7441,Z3194,Z3194⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3199,Z7455,(R u1 Z5 1)⟩,⟨(R Z825 u72 72),Z4539,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1540,Z5692,Z1540,Z1540⟩,⟨Z2448,Z6768,Z2448,Z2448⟩⟩,⟨⟨(R u8 Z258 8),Z3317,(R Z7667 u108 108),(R u8 Z258 8)⟩,⟨(R u21 Z1044 21),Z5073,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5974,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2682 116),Z6902,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3564,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u8 Z1217 8),Z5324,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2031 8),Z6235,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2836,Z7015,Z2836,Z2836⟩⟩,⟨⟨Z686,Z3792,Z686,Z686⟩,⟨(R u27 Z1395 27),Z5454,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),(R Z6506 u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),Z7301,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3239,Z7486,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z904,Z4941,Z904,Z904⟩,⟨(R u27 Z1560 27),Z5761,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2485 u111 111),Z6791,(R Z2485 u111 111),(R Z2485 u111 111)⟩⟩,⟨⟨(R u8 Z366 8),Z3373,(R Z7705 u108 108),(R u8 Z366 8)⟩,⟨(R u21 Z1105 21),Z5116,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6018,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u116 Z2699 116),Z6926,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z585,Z3613,Z585,Z585⟩,⟨(R Z1250 u72 72),Z5352,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2112 u97 97),Z6290,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2874,Z7182,Z2874,Z2874⟩⟩,⟨⟨Z707,Z3828,Z707,Z707⟩,⟨(R u91 Z1429 91),Z5481,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2341,(R Z6601 u108 108),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7344,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3272,Z7521,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z967 91),Z4985,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1616,Z5819,Z1616,Z1616⟩,⟨(R u116 Z2571 116),Z6826,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3434,Z7773,(R u1 Z424 1)⟩,⟨Z1137,Z5158,Z1137,Z1137⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6058,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z2764,Z6950,Z2764,Z2764⟩⟩,⟨⟨Z621,Z3666,Z621,Z621⟩,⟨Z1325,Z5378,Z1325,Z1325⟩,⟨(R u47 Z2175 47),Z6338,(R u47 Z2175 47),(R u47 Z2175 47)⟩,⟨(R u116 Z2897 116),(R Z7231 u108 108),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z724,Z3875,Z724,Z724⟩,⟨(R Z1499 u85 85),Z5540,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2371,Z6662,Z2371,Z2371⟩,⟨(R u121 Z3132 121),Z7375,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3301,(R Z7636 u108 108),(R u65 Z130 65)⟩,⟨Z1018,Z5030,Z1018,Z1018⟩,⟨Z1643,Z5869,Z1643,Z1643⟩,⟨(R Z2618 u52 52),(R Z6856 u108 108),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z482,Z3508,Z7807,Z482⟩,⟨(R u71 Z1180 71),Z5197,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z1909 37),Z6096,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2802 u102 102),Z6984,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z670 u69 69),Z3747,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1378 91),Z5417,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2234,Z6464,Z2234,Z2234⟩,⟨(R u121 Z2933 121),Z7264,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4195,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1515,Z5606,Z1515,Z1515⟩,⟨(R u47 Z2404 47),Z6730,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3175,Z7425,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3203,(R Z7461 u108 108),(R u1 Z10 1)⟩,⟨(R Z829 u72 72),Z4906,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1544,Z5725,Z1544,Z1544⟩,⟨Z2452,Z6773,Z2452,Z2452⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3325,Z7675,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5081,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5986,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u116 Z2686 116),Z6909,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3574,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1223,Z5329,Z1223,Z1223⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6248,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R Z2853 u103 103),(R Z7021 u108 108),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z690,Z3814,Z690,Z690⟩,⟨(R u27 Z1400 27),Z5462,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2294 37),Z6522,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2974 121),Z7308,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3258 u111 111),Z7504,(R u1 Z38 1)⟩,⟨Z916,Z4957,Z916,Z916⟩,⟨Z1577,Z5769,Z1577,Z1577⟩,⟨(R u121 Z2516 121),Z6797,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u8 Z370 8),Z3380,Z7711,(R u8 Z370 8)⟩,⟨Z1109,Z5127,Z1109,Z1109⟩,⟨Z1818,Z6026,Z1818,Z1818⟩,⟨(R u37 Z2714 37),Z6932,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z596,Z3618,Z596,Z596⟩,⟨Z1254,Z5357,Z1254,Z1254⟩,⟨Z2129,Z6305,Z2129,Z2129⟩,⟨(R Z2885 u52 52),Z7194,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z711,Z3835,Z711,Z711⟩,⟨(R u21 Z1449 21),Z5487,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2351,Z6605,Z2351,Z2351⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7350,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3277,(R Z7539 u108 108),(R u1 Z91 1)⟩,⟨(R u91 Z979 91),Z4996,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1623,Z5832,Z1623,Z1623⟩,⟨(R u116 Z2578 116),Z6831,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3446,(R Z7781 u108 108),(R u65 Z441 65)⟩,⟨Z1141,Z5171,Z1141,Z1141⟩,⟨(R u37 Z1875 37),Z6067,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2775,Z6956,Z2775,Z2775⟩⟩,⟨⟨Z637,Z3690,Z637,Z637⟩,⟨Z1345,Z5387,Z1345,Z1345⟩,⟨(R Z2220 u108 108),Z6366,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2901,Z7237,Z2901,Z2901⟩⟩,⟨⟨Z751,Z3892,Z751,Z751⟩,⟨Z1503,Z5569,Z1503,Z1503⟩,⟨(R Z2379 u102 102),Z6714,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3142 121),Z7385,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3305,Z7642,(R u8 Z158 8)⟩,⟨(R u116 Z1025 116),Z5035,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1648,Z5907,Z1648,Z1648⟩,⟨(R u116 Z2627 116),Z6862,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z492,Z3517,(R Z7820 u108 108),Z492⟩,⟨(R u71 Z1194 71),Z5221,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u37 Z1959 37),Z6174,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2806,Z6990,Z2806,Z2806⟩⟩,⟨⟨Z674,Z3753,Z674,Z674⟩,⟨(R u91 Z1382 91),Z5431,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2240,Z6482,Z2240,Z2240⟩,⟨(R u121 Z2937 121),Z7270,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4303,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1519,Z5634,Z1519,Z1519⟩,⟨(R u47 Z2436 47),Z6752,(R u47 Z2436 47),(R u47 Z2436 47)⟩,⟨Z3180,Z7431,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3207,Z7467,(R u1 Z17 1)⟩,⟨(R u65 Z859 65),Z4912,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1548,Z5736,Z1548,Z1548⟩,⟨Z2461,Z6779,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z343 71),Z3341,Z7686,(R u71 Z343 71)⟩,⟨(R u21 Z1097 21),Z5089,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1765,Z5995,Z1765,Z1765⟩,⟨(R u116 Z2690 116),Z6915,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3591,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1232,Z5341,Z1232,Z1232⟩,⟨(R u57 Z2080 57),Z6258,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2859,Z7034,Z2859,Z2859⟩⟩,⟨⟨Z699,Z3820,Z699,Z699⟩,⟨(R u91 Z1421 91),Z5467,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),Z6532,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2978 121),Z7332,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3263 u111 111),Z7510,(R u65 Z62 65)⟩,⟨Z931,Z4963,Z931,Z931⟩,⟨(R u91 Z1586 91),Z5784,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z6803,Z2541,Z2541⟩⟩,⟨⟨(R u8 (R Z374 u7 7) 8),Z3403,(R Z7717 u108 108),(R u8 (R Z374 u7 7) 8)⟩,⟨Z1113,Z5135,Z1113,Z1113⟩,⟨Z1836,Z6040,Z1836,Z1836⟩,⟨(R u101 Z2732 101),Z6938,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z608,Z3644,Z608,Z608⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5362,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u98 Z2152 98),Z6314,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2889,Z7200,Z2889,Z2889⟩⟩,⟨⟨Z715,Z3859,Z715,Z715⟩,⟨(R u21 Z1467 21),Z5499,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2355,Z6617,Z2355,Z2355⟩,⟨(R Z3077 u52 52),(R Z7363 u108 108),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3282,Z7545,(R u71 (R u65 Z115 65) 71)⟩,⟨Z992,Z5008,Z992,Z992⟩,⟨Z1630,Z5845,Z1630,Z1630⟩,⟨(R u116 (R u98 Z2583 98) 116),Z6837,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩⟩,⟨⟨Z459,Z3469,Z7794,Z459⟩,⟨(R Z1145 u85 85),Z5187,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1882 37),Z6071,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2779,Z6973,Z2779,Z2779⟩⟩,⟨⟨(R Z643 u5 5),Z3696,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1354,Z5400,Z1354,Z1354⟩,⟨Z2226,Z6390,Z2226,Z2226⟩,⟨Z2905,Z7242,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z758 71),Z4095,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1507,Z5587,Z1507,Z1507⟩,⟨(R u47 Z2387 47),Z6719,(R u47 Z2387 47),(R u47 Z2387 47)⟩,⟨(R u121 Z3150 121),Z7400,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z181,Z3309,Z7657,Z181⟩,⟨Z1029,Z5040,Z1029,Z1029⟩,⟨Z1652,Z5956,Z1652,Z1652⟩,⟨(R u116 Z2674 116),(R Z6868 u108 108),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z506,Z3524,Z506,Z506⟩,⟨Z1206,Z5294,Z1206,Z1206⟩,⟨(R u37 Z1970 37),Z6198,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2813,Z7003,Z2813,Z2813⟩⟩,⟨⟨Z678,Z3757,Z678,Z678⟩,⟨(R u91 Z1387 91),Z5436,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2244,Z6490,Z2244,Z2244⟩,⟨(R u121 Z2942 121),Z7281,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z807,Z4327,Z807,Z807⟩,⟨Z1526,Z5643,Z1526,Z1526⟩,⟨(R u47 Z2440 47),(R Z6757 u108 108),(R u47 Z2440 47),(R u47 Z2440 47)⟩,⟨Z3188,Z7436,Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R Z7473 u108 108),(R u65 Z22 65)⟩,⟨Z885,Z4919,Z885,Z885⟩,⟨Z1552,Z5749,Z1552,Z1552⟩,⟨Z2481,Z6785,Z2481,Z2481⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3355,Z7699,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u21 Z1101 21),Z5095,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1788,(R Z6002 u108 108),Z1788,Z1788⟩,⟨(R u116 Z2695 116),Z6921,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z578,Z3601,Z578,Z578⟩,⟨Z1240,Z5348,Z1240,Z1240⟩,⟨(R u121 Z2100 121),Z6264,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2867,Z7176,Z2867,Z2867⟩⟩,⟨⟨Z703,Z3824,Z703,Z703⟩,⟨(R u91 Z1425 91),Z5473,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,Z6572,Z2329,Z2329⟩,⟨(R u121 Z2982 121),Z7337,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3268,(R Z7515 u108 108),(R u65 Z66 65)⟩,⟨Z935,Z4980,Z935,Z935⟩,⟨(R u91 Z1596 91),Z5799,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2564 u34 34) u52 52),Z6820,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3415,Z7731,(R u1 Z408 1)⟩,⟨Z1133,Z5144,Z1133,Z1133⟩,⟨(R u116 Z1850 116),Z6044,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2748 u85 85),Z6944,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z615 u108 108),Z3651,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5370,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u98 Z2163 98),Z6319,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2893,Z7213,Z2893,Z2893⟩⟩,⟨⟨Z720,Z3866,Z720,Z720⟩,⟨Z1483,Z5506,Z1483,Z1483⟩,⟨Z2362,Z6622,Z2362,Z2362⟩,⟨(R u57 Z3111 57),Z7369,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3292,Z7555,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1012 u52 52),Z5022,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1635,Z5850,Z1635,Z1635⟩,⟨Z2594,Z6850,Z2594,Z2594⟩⟩,⟨⟨Z475,Z3489,(R Z7801 u108 108),Z475⟩,⟨(R u21 Z1152 21),Z5191,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1901 101),Z6078,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2792,Z6979,Z2792,Z2792⟩⟩,⟨⟨(R Z665 u69 69),Z3742,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1358,Z5413,Z1358,Z1358⟩,⟨Z2230,Z6452,Z2230,Z2230⟩,⟨(R u57 Z2929 57),Z7257,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z777,Z4147,Z777,Z777⟩,⟨Z1511,Z5596,Z1511,Z1511⟩,⟨(R u47 Z2391 47),(R Z6724 u108 108),(R u47 Z2391 47),(R u47 Z2391 47)⟩,⟨Z3168,Z7405,Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3313,Z7661,(R Z190 u72 72)⟩,⟨(R u116 Z1033 116),Z5053,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1656,Z5969,Z1656,Z1656⟩,⟨(R u116 Z2678 116),Z6881,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z510,Z3543,Z510,Z510⟩,⟨Z1210,Z5315,Z1210,Z1210⟩,⟨(R u8 Z2021 8),Z6222,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2824,(R Z7009 u108 108),Z2824,Z2824⟩⟩,⟨⟨Z682,Z3776,Z682,Z682⟩,⟨(R u91 Z1391 91),Z5443,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2276,Z6501,Z2276,Z2276⟩,⟨(R u57 Z2948 57),Z7296,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z816,Z4367,Z816,Z816⟩,⟨Z1535,Z5656,Z1535,Z1535⟩,⟨(R u47 Z2444 47),Z6763,(R u47 Z2444 47),(R u47 Z2444 47)⟩,⟨Z3195,Z7442,Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3200,Z7458,(R u1 Z6 1)⟩,⟨Z826,Z4671,Z826,Z826⟩,⟨Z1541,Z5704,Z1541,Z1541⟩,⟨Z2449,Z6770,Z2449,Z2449⟩⟩,⟨⟨(R u8 Z261 8),Z3319,(R Z7670 u108 108),(R u8 Z261 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5075,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5976,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2683 116),Z6905,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3566,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1218 8),Z5325,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2032,Z6236,Z2032,Z2032⟩,⟨Z2839,(R Z7016 u108 108),Z2839,Z2839⟩⟩,⟨⟨Z687,Z3810,Z687,Z687⟩,⟨(R u27 Z1396 27),Z5457,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u47 (R u37 Z2287 37) 47),(R Z6508 u108 108),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨(R u57 Z2955 57),Z7304,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨Z35,Z3241,Z7487,Z35⟩,⟨Z906,Z4943,Z906,Z906⟩,⟨(R u27 Z1564 27),Z5763,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2486 u108 108) u111 111),Z6792,(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩⟩,⟨⟨(R u8 Z367 8),Z3375,Z7706,(R u8 Z367 8)⟩,⟨Z1106,Z5123,Z1106,Z1106⟩,⟨(R (R Z1814 u97 97) u103 103),Z6020,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2700,Z6929,Z2700,Z2700⟩⟩,⟨⟨Z590,Z3614,Z590,Z590⟩,⟨(R Z1251 u72 72),Z5354,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2117,Z6294,Z2117,Z2117⟩,⟨Z2875,Z7190,Z2875,Z2875⟩⟩,⟨⟨Z708,Z3830,Z708,Z708⟩,⟨(R u91 Z1430 91),Z5482,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2345,(R Z6602 u108 108),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7345,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3273,Z7531,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z971 91),Z4986,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1620,Z5820,Z1620,Z1620⟩,⟨(R u98 Z2573 98),Z6827,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨Z429,Z3441,Z7774,Z429⟩,⟨Z1138,Z5161,Z1138,Z1138⟩,⟨(R u116 Z1863 116),Z6060,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2767,Z6951,Z2767,Z2767⟩⟩,⟨⟨Z624,Z3668,Z624,Z624⟩,⟨Z1329,Z5379,Z1329,Z1329⟩,⟨Z2179,Z6340,Z2179,Z2179⟩,⟨(R u116 Z2898 116),Z7232,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z727,Z3879,Z727,Z727⟩,⟨Z1500,Z5543,Z1500,Z1500⟩,⟨Z2374,Z6666,Z2374,Z2374⟩,⟨(R u121 Z3136 121),Z7376,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨Z141,Z3302,Z7637,Z141⟩,⟨(R u116 Z1019 116),Z5032,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1644,Z5870,Z1644,Z1644⟩,⟨(R u116 Z2621 116),Z6857,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z483,Z3509,Z7815,Z483⟩,⟨(R u71 Z1182 71),Z5206,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z1913 37),Z6098,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2803 u102 102),(R Z6985 u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z671,Z3749,Z671,Z671⟩,⟨(R u91 Z1379 91),Z5420,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2235,(R Z6466 u108 108),Z2235,Z2235⟩,⟨(R u121 Z2934 121),(R Z7265 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4263,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1516,Z5613,Z1516,Z1516⟩,⟨(R u47 Z2406 47),Z6748,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3176,Z7426,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3204,Z7462,(R u1 Z11 1)⟩,⟨Z830,Z4908,Z830,Z830⟩,⟨Z1545,Z5728,Z1545,Z1545⟩,⟨Z2453,Z6776,Z2453,Z2453⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3326,Z7676,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5084,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5988,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u116 Z2687 116),(R Z6910 u108 108),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3575,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1228,Z5338,Z1228,Z1228⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6249,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R Z2855 u103 103),Z7024,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z691,Z3816,Z691,Z691⟩,⟨(R u27 Z1401 27),Z5463,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2296 37),Z6524,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2975 121),Z7309,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3259,(R Z7505 u108 108),(R u1 Z40 1)⟩,⟨Z921,Z4958,Z921,Z921⟩,⟨(R u91 Z1580 91),Z5770,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),Z6798,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u8 Z371 8),Z3393,(R Z7712 u108 108),(R u8 Z371 8)⟩,⟨Z1110,Z5129,Z1110,Z1110⟩,⟨Z1823,Z6028,Z1823,Z1823⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6934,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z602,Z3619,Z602,Z602⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5359,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2130,Z6306,Z2130,Z2130⟩,⟨(R u116 Z2886 116),(R Z7195 u108 108),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z712,Z3841,Z712,Z712⟩,⟨(R u21 Z1455 21),Z5490,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2352,Z6606,Z2352,Z2352⟩,⟨Z3052,Z7351,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3278,Z7540,(R u1 Z92 1)⟩,⟨(R u91 Z980 91),Z5003,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1626,Z5834,Z1626,Z1626⟩,⟨(R u116 (R u98 Z2579 98) 116),(R Z6832 u108 108),(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3447,Z7784,(R u65 Z443 65)⟩,⟨(R Z1142 u85 85),Z5174,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1876 37),Z6068,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2776,Z6957,Z2776,Z2776⟩⟩,⟨⟨(R Z639 u5 5),Z3691,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1347,Z5390,Z1347,Z1347⟩,⟨(R (R Z2221 u108 108) u111 111),Z6370,(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨(R u116 Z2902 116),Z7239,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u71 Z752 71),Z4063,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1504,Z5570,Z1504,Z1504⟩,⟨(R Z2380 u102 102),Z6715,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3143 121),Z7386,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3306,Z7652,(R u8 Z160 8)⟩,⟨Z1026,Z5036,Z1026,Z1026⟩,⟨Z1649,Z5953,Z1649,Z1649⟩,⟨(R u116 Z2630 116),(R Z6863 u108 108),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z498,Z3519,(R Z7822 u108 108),Z498⟩,⟨(R Z1196 u85 85),Z5236,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6186,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨Z2807,Z6991,Z2807,Z2807⟩⟩,⟨⟨Z675,Z3754,Z675,Z675⟩,⟨(R u91 Z1383 91),Z5432,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2241,Z6484,Z2241,Z2241⟩,⟨(R u121 Z2939 121),Z7271,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z800,Z4307,Z800,Z800⟩,⟨Z1520,Z5635,Z1520,Z1520⟩,⟨(R u47 Z2437 47),Z6753,(R u47 Z2437 47),(R u47 Z2437 47)⟩,⟨Z3181,Z7432,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3208,(R Z7468 u108 108),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z866 65),Z4913,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1549,Z5737,Z1549,Z1549⟩,⟨Z2475,Z6781,Z2475,Z2475⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3351,Z7687,(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u21 Z1098 21),Z5090,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1773,Z5996,Z1773,Z1773⟩,⟨(R u116 Z2692 116),Z6916,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z565,Z3593,Z565,Z565⟩,⟨Z1234,Z5342,Z1234,Z1234⟩,⟨(R u57 Z2083 57),Z6261,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2861,Z7035,Z2861,Z2861⟩⟩,⟨⟨Z700,Z3821,Z700,Z700⟩,⟨(R u91 Z1422 91),Z5469,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),Z6569,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2979 121),Z7334,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3264,Z7511,(R u65 Z63 65)⟩,⟨Z932,Z4965,Z932,Z932⟩,⟨(R u91 Z1590 91),Z5785,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2548,Z6804,Z2548,Z2548⟩⟩,⟨⟨(R u8 (R Z375 u7 7) 8),Z3410,Z7720,(R u8 (R Z375 u7 7) 8)⟩,⟨Z1114,Z5136,Z1114,Z1114⟩,⟨(R u98 Z1845 98),Z6041,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u101 Z2734 101),(R Z6939 u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z612,Z3645,Z612,Z612⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5363,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u98 Z2160 98),Z6316,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u116 Z2890 116),Z7204,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z716,Z3860,Z716,Z716⟩,⟨Z1470,Z5503,Z1470,Z1470⟩,⟨Z2356,Z6618,Z2356,Z2356⟩,⟨(R u116 Z3096 116),Z7364,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3283,(R Z7546 u108 108),(R u65 Z116 65)⟩,⟨Z1001,Z5013,Z1001,Z1001⟩,⟨Z1631,Z5847,Z1631,Z1631⟩,⟨(R u98 Z2584 98),Z6838,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z469,Z3470,Z7795,Z469⟩,⟨(R Z1146 u85 85),Z5188,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1883 37),Z6072,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2784,Z6974,Z2784,Z2784⟩⟩,⟨⟨Z645,Z3725,Z645,Z645⟩,⟨Z1355,Z5401,Z1355,Z1355⟩,⟨Z2227,Z6394,Z2227,Z2227⟩,⟨Z2909,Z7245,Z2909,Z2909⟩⟩,⟨⟨(R u71 Z761 71),Z4127,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1508,Z5588,Z1508,Z1508⟩,⟨(R u47 Z2388 47),Z6720,(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨Z3158,Z7402,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z187,Z3310,Z7658,Z187⟩,⟨(R u116 Z1030 116),Z5041,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1653,Z5962,Z1653,Z1653⟩,⟨(R u116 Z2675 116),Z6871,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z507,Z3525,Z507,Z507⟩,⟨(R u8 Z1207 8),Z5296,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6202,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨Z2815,Z7006,Z2815,Z2815⟩⟩,⟨⟨Z679,Z3760,Z679,Z679⟩,⟨(R u91 Z1388 91),Z5439,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2245,Z6492,Z2245,Z2245⟩,⟨(R u121 Z2943 121),Z7290,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z810,Z4343,Z810,Z810⟩,⟨Z1528,Z5647,Z1528,Z1528⟩,⟨(R u47 Z2441 47),Z6758,(R u47 Z2441 47),(R u47 Z2441 47)⟩,⟨Z3192,(R Z7437 u108 108),Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u47 Z3219 47),Z7476,(R u65 Z25 65)⟩,⟨Z892,Z4920,Z892,Z892⟩,⟨(R u27 Z1554 27),Z5750,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2482 u108 108) u111 111),(R Z6786 u108 108),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3357,Z7702,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u21 Z1102 21),Z5098,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1791,(R Z6004 u108 108),Z1791,Z1791⟩,⟨(R u116 Z2696 116),Z6923,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z580,Z3602,Z580,Z580⟩,⟨Z1245,Z5349,Z1245,Z1245⟩,⟨(R u121 Z2102 121),Z6270,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2868,Z7177,Z2868,Z2868⟩⟩,⟨⟨Z704,Z3825,Z704,Z704⟩,⟨(R u91 Z1426 91),Z5474,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2330,Z6578,Z2330,Z2330⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7340,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3269,Z7516,(R u65 Z67 65)⟩,⟨(R u27 Z941 27),Z4981,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1597 91),Z5801,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2567 u34 34) u52 52),Z6821,(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3417,Z7732,(R u1 Z411 1)⟩,⟨Z1134,Z5146,Z1134,Z1134⟩,⟨(R u116 Z1854 116),Z6046,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2753,Z6945,Z2753,Z2753⟩⟩,⟨⟨(R Z616 u108 108),Z3661,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1307,Z5371,Z1307,Z1307⟩,⟨(R Z2166 u108 108),Z6320,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2894,Z7227,Z2894,Z2894⟩⟩,⟨⟨Z721,Z3868,Z721,Z721⟩,⟨(R Z1494 u85 85),Z5507,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2365,Z6624,Z2365,Z2365⟩,⟨(R u57 Z3112 57),(R Z7370 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3297,Z7564,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1014 u52 52),Z5025,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1640,Z5851,Z1640,Z1640⟩,⟨Z2606,Z6853,Z2606,Z2606⟩⟩,⟨⟨Z478,Z3491,(R Z7802 u108 108),Z478⟩,⟨(R u21 Z1161 21),Z5192,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6090,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2794,Z6980,Z2794,Z2794⟩⟩,⟨⟨(R Z666 u69 69),Z3743,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1363 27),Z5414,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2231,Z6458,Z2231,Z2231⟩,⟨(R u121 Z2930 121),Z7259,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4151,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1512,Z5599,Z1512,Z1512⟩,⟨(R u47 Z2392 47),Z6725,(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨Z3172,Z7408,Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z191,Z3314,Z7664,Z191⟩,⟨(R u116 Z1034 116),Z5065,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1657,Z5970,Z1657,Z1657⟩,⟨(R u116 Z2679 116),Z6882,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z511,Z3545,Z511,Z511⟩,⟨(R u8 Z1211 8),Z5316,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2027 8),Z6230,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2827,Z7010,Z2827,Z2827⟩⟩,⟨⟨Z683,Z3778,Z683,Z683⟩,⟨(R u91 Z1392 91),Z5444,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6502,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨(R u57 Z2950 57),Z7298,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z819,Z4423,Z819,Z819⟩,⟨Z1536,Z5659,Z1536,Z1536⟩,⟨(R u47 Z2445 47),Z6764,(R u47 Z2445 47),(R u47 Z2445 47)⟩,⟨Z3196,Z7443,Z3196,Z3196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3201,Z7459,(R u1 Z7 1)⟩,⟨(R Z827 u72 72),Z4719,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1542,Z5710,Z1542,Z1542⟩,⟨Z2450,Z6771,Z2450,Z2450⟩⟩,⟨⟨(R Z272 u5 5),Z3321,(R Z7671 u108 108),(R Z272 u5 5)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5076,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u98 Z1752 98),Z5982,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u116 Z2684 116),Z6906,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3568,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u8 Z1220 8),Z5326,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2054,Z6238,Z2054,Z2054⟩,⟨Z2841,(R Z7019 u108 108),Z2841,Z2841⟩⟩,⟨⟨Z688,Z3811,Z688,Z688⟩,⟨(R u27 Z1398 27),Z5460,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6510,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨(R u57 Z2956 57),Z7305,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3246,Z7501,(R u1 Z36 1)⟩,⟨Z908,Z4953,Z908,Z908⟩,⟨(R u27 Z1566 27),Z5764,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2487 u108 108),Z6794,(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R u8 Z368 8),Z3376,Z7709,(R u8 Z368 8)⟩,⟨Z1107,Z5125,Z1107,Z1107⟩,⟨(R Z1815 u97 97),Z6022,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u37 Z2703 37),Z6930,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z592,Z3615,Z592,Z592⟩,⟨(R Z1252 u72 72),Z5355,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2118,Z6302,Z2118,Z2118⟩,⟨Z2879,Z7191,Z2879,Z2879⟩⟩,⟨⟨Z709,Z3832,Z709,Z709⟩,⟨Z1446,Z5484,Z1446,Z1446⟩,⟨Z2348,(R Z6603 u108 108),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7346 u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3274,Z7533,Z88⟩,⟨(R u91 Z973 91),Z4987,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1621,Z5821,Z1621,Z1621⟩,⟨Z2574,Z6828,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z434 65),Z3443,Z7775,(R u65 Z434 65)⟩,⟨Z1139,Z5165,Z1139,Z1139⟩,⟨(R u37 Z1873 37),Z6065,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2770,(R Z6952 u108 108),Z2770,Z2770⟩⟩,⟨⟨Z628,Z3670,Z628,Z628⟩,⟨Z1330,Z5382,Z1330,Z1330⟩,⟨(R (R Z2217 u108 108) u111 111),Z6354,(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨Z2899,Z7235,Z2899,Z2899⟩⟩,⟨⟨(R u47 Z728 47),Z3880,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1501,Z5562,Z1501,Z1501⟩,⟨(R Z2376 u102 102),Z6670,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3137 121),(R Z7377 u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3303,Z7640,(R u8 Z148 8)⟩,⟨Z1021,Z5033,Z1021,Z1021⟩,⟨Z1646,Z5871,Z1646,Z1646⟩,⟨(R u116 Z2623 116),Z6860,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z484,Z3510,Z7816,Z484⟩,⟨(R u71 Z1184 71),Z5214,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z1914 37),Z6100,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2804 u102 102),Z6986,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z672,Z3750,Z672,Z672⟩,⟨(R u91 Z1380 91),Z5427,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2236,Z6470,Z2236,Z2236⟩,⟨(R u121 Z2935 121),Z7266,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4267,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1517,Z5625,Z1517,Z1517⟩,⟨(R u47 Z2407 47),Z6749,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3178,(R Z7427 u108 108),Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3205,Z7465,(R u1 Z15 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4910,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1546,Z5734,Z1546,Z1546⟩,⟨Z2454,Z6777,Z2454,Z2454⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3327,Z7677,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1095,Z5085,Z1095,Z1095⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5993,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u116 Z2688 116),Z6911,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3579,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1229,Z5339,Z1229,Z1229⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6250,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R Z2856 u103 103),Z7025,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z695,Z3817,Z695,Z695⟩,⟨(R u27 Z1403 27),Z5465,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2307 101),Z6526,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2976 121),Z7311,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3260 u111 111),Z7506,(R u1 Z41 1)⟩,⟨Z924,Z4959,Z924,Z924⟩,⟨(R u91 Z1584 91),Z5773,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),(R Z6799 u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u8 Z372 8),Z3394,(R Z7715 u108 108),(R u8 Z372 8)⟩,⟨Z1111,Z5131,Z1111,Z1111⟩,⟨Z1825,Z6034,Z1825,Z1825⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6935,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z603,Z3620,Z603,Z603⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5360,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u98 Z2148 98),Z6307,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2887,Z7196,Z2887,Z2887⟩⟩,⟨⟨Z713,Z3854,Z713,Z713⟩,⟨(R u21 Z1456 21),Z5491,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2353,Z6607,Z2353,Z2353⟩,⟨(R Z3073 u52 52),Z7352,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3279,Z7543,(R u1 Z103 1)⟩,⟨Z985,Z5004,Z985,Z985⟩,⟨Z1628,Z5839,Z1628,Z1628⟩,⟨(R u116 Z2580 116),Z6833,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3449,Z7785,(R u65 Z450 65)⟩,⟨(R Z1143 u85 85),Z5175,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1879 37),Z6069,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2777,Z6958,Z2777,Z2777⟩⟩,⟨⟨(R Z640 u5 5),Z3692,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1350,Z5394,Z1350,Z1350⟩,⟨(R Z2222 u111 111),Z6372,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨(R u116 Z2903 116),Z7240,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z753,Z4075,Z753,Z753⟩,⟨Z1505,Z5571,Z1505,Z1505⟩,⟨(R Z2381 u102 102),Z6716,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3144 121),Z7395,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨Z165,Z3307,(R Z7653 u108 108),Z165⟩,⟨Z1027,Z5038,Z1027,Z1027⟩,⟨Z1650,Z5954,Z1650,Z1650⟩,⟨Z2632,(R Z6866 u108 108),Z2632,Z2632⟩⟩,⟨⟨Z501,Z3521,Z7840,Z501⟩,⟨Z1201,Z5247,Z1201,Z1201⟩,⟨(R u37 Z1961 37),Z6190,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2808,Z7001,Z2808,Z2808⟩⟩,⟨⟨Z676,Z3755,Z676,Z676⟩,⟨(R u91 Z1384 91),Z5433,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2242,Z6486,Z2242,Z2242⟩,⟨(R u121 Z2940 121),(R Z7272 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z804,Z4315,Z804,Z804⟩,⟨Z1521,Z5636,Z1521,Z1521⟩,⟨(R u47 Z2438 47),Z6755,(R u47 Z2438 47),(R u47 Z2438 47)⟩,⟨Z3186,Z7433,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3209,(R Z7471 u108 108),(R u65 Z19 65)⟩,⟨(R Z878 u85 85),Z4914,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1550,Z5747,Z1550,Z1550⟩,⟨Z2476,Z6782,Z2476,Z2476⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3352,Z7697,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u21 Z1099 21),Z5091,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1786,Z5998,Z1786,Z1786⟩,⟨(R u116 Z2693 116),Z6917,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z574,Z3596,Z574,Z574⟩,⟨Z1236,Z5345,Z1236,Z1236⟩,⟨(R u121 Z2093 121),Z6262,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2862,Z7036,Z2862,Z2862⟩⟩,⟨⟨Z701,Z3822,Z701,Z701⟩,⟨(R u91 Z1423 91),Z5470,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),Z6570,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2980 121),Z7335,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3265,Z7513,(R u65 Z64 65)⟩,⟨Z933,Z4972,Z933,Z933⟩,⟨(R u91 Z1591 91),Z5789,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2559,Z6805,Z2559,Z2559⟩⟩,⟨⟨(R u8 (R Z378 u7 7) 8),Z3412,Z7721,(R u8 (R Z378 u7 7) 8)⟩,⟨Z1115,Z5139,Z1115,Z1115⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6042,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u101 Z2738 101),Z6940,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z613 u108 108),Z3647,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5364,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u98 Z2161 98),Z6317,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u116 Z2891 116),Z7207,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z717,Z3861,Z717,Z717⟩,⟨Z1476,Z5504,Z1476,Z1476⟩,⟨Z2358,Z6619,Z2358,Z2358⟩,⟨(R Z3101 u108 108),Z7367,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3284,(R Z7549 u108 108),(R u65 Z117 65)⟩,⟨Z1003,Z5017,Z1003,Z1003⟩,⟨Z1632,Z5848,Z1632,Z1632⟩,⟨(R u98 Z2586 98),Z6848,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z471,Z3475,(R Z7797 u108 108),Z471⟩,⟨Z1147,Z5189,Z1147,Z1147⟩,⟨(R u37 Z1885 37),(R Z6074 u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2786,(R Z6975 u108 108),Z2786,Z2786⟩⟩,⟨⟨Z647,Z3727,Z647,Z647⟩,⟨Z1356,Z5402,Z1356,Z1356⟩,⟨Z2228,Z6398,Z2228,Z2228⟩,⟨(R u57 Z2916 57),Z7246,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u71 Z764 71),Z4131,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1509,Z5591,Z1509,Z1509⟩,⟨(R u47 Z2389 47),Z6722,(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨Z3166,Z7403,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3311,Z7659,(R Z188 u72 72)⟩,⟨(R u116 Z1031 116),Z5051,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1654,Z5966,Z1654,Z1654⟩,⟨(R u116 Z2676 116),Z6872,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z508,Z3536,Z508,Z508⟩,⟨Z1208,Z5313,Z1208,Z1208⟩,⟨Z2011,Z6204,Z2011,Z2011⟩,⟨Z2816,Z7007,Z2816,Z2816⟩⟩,⟨⟨Z680,Z3762,Z680,Z680⟩,⟨(R u91 Z1389 91),Z5441,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2246,Z6498,Z2246,Z2246⟩,⟨(R u121 Z2944 121),Z7293,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z813,Z4355,Z813,Z813⟩,⟨Z1530,Z5648,Z1530,Z1530⟩,⟨(R u47 Z2442 47),Z6761,(R u47 Z2442 47),(R u47 Z2442 47)⟩,⟨Z3193,Z7438,Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u47 Z3221 47),Z7477,(R u65 Z26 65)⟩,⟨Z898,Z4939,Z898,Z898⟩,⟨(R u27 Z1558 27),Z5751,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2483 u108 108) u111 111),Z6787,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩⟩,⟨⟨(R u8 Z364 8),Z3359,Z7703,(R u8 Z364 8)⟩,⟨(R u21 Z1103 21),Z5100,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1799,Z6006,Z1799,Z1799⟩,⟨(R u116 Z2697 116),Z6924,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z581,Z3604,Z581,Z581⟩,⟨(R Z1248 u72 72),Z5350,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2106 121),Z6282,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2869,Z7179,Z2869,Z2869⟩⟩,⟨⟨Z705,Z3826,Z705,Z705⟩,⟨(R u91 Z1427 91),Z5477,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2333,Z6590,Z2333,Z2333⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7341,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3270,Z7519,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u27 Z945 27),Z4983,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1598 91),Z5813,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2568 116),(R Z6822 u108 108),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3418,(R Z7769 u108 108),(R u1 Z415 1)⟩,⟨Z1135,Z5149,Z1135,Z1135⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6054,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2754,Z6947,Z2754,Z2754⟩⟩,⟨⟨(R Z617 u108 108),Z3663,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1321,Z5372,Z1321,Z1321⟩,⟨Z2170,Z6326,Z2170,Z2170⟩,⟨Z2895,Z7229,Z2895,Z2895⟩⟩,⟨⟨Z722,Z3873,Z722,Z722⟩,⟨(R Z1495 u85 85),Z5508,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2367,Z6626,Z2367,Z2367⟩,⟨(R u57 Z3118 57),Z7371,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3298,Z7634,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1015 u52 52),Z5026,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1641,Z5852,Z1641,Z1641⟩,⟨Z2613,Z6854,Z2613,Z2613⟩⟩,⟨⟨Z480,Z3495,Z7805,Z480⟩,⟨(R u21 Z1163 21),Z5195,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1907 37),Z6092,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2797,Z6981,Z2797,Z2797⟩⟩,⟨⟨(R Z668 u69 69),Z3745,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1364 27),Z5415,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2232,Z6460,Z2232,Z2232⟩,⟨(R u121 Z2931 121),Z7262,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4163,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1513,Z5601,Z1513,Z1513⟩,⟨(R u47 Z2401 47),Z6728,(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨Z3173,Z7409,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3315,Z7665,(R Z192 u72 72)⟩,⟨(R u116 Z1035 116),Z5066,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1658,Z5971,Z1658,Z1658⟩,⟨(R u116 Z2680 116),Z6883,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3546,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1213 8),Z5317,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2029 8),Z6233,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2829,Z7013,Z2829,Z2829⟩⟩,⟨⟨Z684,Z3780,Z684,Z684⟩,⟨(R u91 Z1393 91),Z5450,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2281 37),Z6503,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2951 57),Z7299,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z822,Z4443,Z822,Z822⟩,⟨Z1538,Z5661,Z1538,Z1538⟩,⟨Z2446,Z6765,Z2446,Z2446⟩,⟨Z3197,Z7453,Z3197,Z3197⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42811 ok42811)
