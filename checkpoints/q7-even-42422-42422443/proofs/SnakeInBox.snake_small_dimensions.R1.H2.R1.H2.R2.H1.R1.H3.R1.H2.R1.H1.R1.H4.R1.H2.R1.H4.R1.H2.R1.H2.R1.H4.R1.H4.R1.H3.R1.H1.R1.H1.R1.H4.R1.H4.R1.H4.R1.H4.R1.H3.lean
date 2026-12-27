import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
private def s46594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 57349) (lf 57349)) (node (lf 122606218043535) (lf 1008913530995081268) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810909) (lf 8855337967672552390696) (lf 68723570810909) (lf 68723570810909)) (node (lf 12839492374438441861148) (lf 8117206978352254140424) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 94568470151309) (lf 3342663) (lf 94568470151309) (lf 94568470151309)) (node (lf 15503515783) (lf 1135033563021803622) (lf 15503515783) (lf 15503515783)) (node (lf 12953575601) (lf 9372081006510169096264) (lf 12953575601) (lf 12953575601)) (node (lf 1843361) (lf 8191291194421656813580) (lf 1843361) (lf 1843361))) (node (node (lf 12147990681) (lf 3506547) (lf 12147990681) (lf 12147990681)) (node (lf 26941189365801) (lf 1135030261064368224) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794243) (lf 936825696293617676) (lf 1794243) (lf 1794243)) (node (lf 1007733) (lf 8191345248612301635616) (lf 1007733) (lf 1007733))) (node (node (lf 1286173) (lf 878300893853155356) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 9297942725255005323292) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 846773490995847216) (lf 1761367) (lf 1761367)) (lf 8389566525))) (node (node (node (lf 2617319431) (lf 3391779) (lf 2617319431) (lf 2617319431)) (node (lf 53328528777241) (lf 1144021520219095098) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557073053) (lf 8855337969871575646252) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701911) (lf 7305703361494888349704) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 96217938911367) (lf 3342675) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416589993) (lf 864776900026302492) (lf 12416589993) (lf 12416589993)) (node (lf 6778691657) (lf 806232303356608520) (lf 6778691657) (lf 6778691657)) (node (lf 15504007335) (lf 7674638246268285353998) (lf 15504007335) (lf 15504007335))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 97318524526737) (lf 6641611576436974796824) (lf 97318524526737) (lf 97318524526737)) (node (lf 778319) (lf 806241099852414990) (lf 778319) (lf 778319)) (node (lf 9224480056518695862450) (lf 8191345264005464424508) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506840682651) (lf 900827138461597726) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825639449) (lf 9298059818845317169180) (lf 3825639449) (lf 3825639449)) (node (lf 15101255893) (lf 1112497972228702268) (lf 15101255893) (lf 15101255893)) (lf 17114816735))) (node (node (node (lf 22541666164743) (lf 3359031) (lf 22541666164743) (lf 22541666164743)) (node (lf 106113677893777) (lf 1026930679290298440) (lf 106113677893777) (lf 106113677893777)) (node (lf 8523358271) (lf 1080959576134516782) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194654) (lf 6493893502061884063756) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 114910844559503) (lf 3293533) (lf 114910844559503) (lf 114910844559503)) (node (lf 15704998062) (lf 1144001176435408926) (lf 15704998062) (lf 15704998062)) (node (lf 127008023044231) (lf 1112503466297262088) (lf 127008023044231) (lf 127008023044231)) (node (lf 131956832010408) (lf 7674566195271317061658) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 10268893321) (lf 107214464483380) (lf 10268893321) (lf 10268893321)) (node (lf 8855301943827497320616) (lf 6420178592157042720796) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1513271053890756680) (lf 1112511163281424398) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16443547829)) (node (node (lf 121508719730829) (lf 954870334661230632) (lf 121508719730829) (lf 121508719730829)) (node (lf 67624059232283) (lf 9298167905236374257692) (lf 67624059232283) (lf 67624059232283)) (node (lf 6376104027) (lf 990900781685899334) (lf 6376104027) (lf 6376104027)) (lf 139654889996480))) (node (node (node (lf 756688309946753158) (lf 3375425) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15369412777) (lf 117660831383638) (lf 15369412777) (lf 15369412777)) (node (lf 17114325151) (lf 7822320312737077985344) (lf 17114325151) (lf 17114325151)) (node (lf 15101321437) (lf 7674566187574735667212) (lf 15101321437) (lf 15101321437))) (node (node (lf 7674638256168252833928) (lf 3178861) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 864793392700719162) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 806232303625043980) (lf 13490512009) (lf 13490512009)) (node (lf 8523669551) (lf 8191291202118238208026) (lf 8523669551) (lf 8523669551))) (node (node (lf 50029859676187) (lf 139651064135806) (lf 50029859676187) (lf 50029859676187)) (node (lf 1387172460663054386) (lf 8855193845887406506012) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 5704933395) (lf 792721503333777440) (lf 5704933395) (lf 5704933395)) (lf 8389615707)) (node (node (lf 86441664369572614550765582) (lf 107213927415852) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026781) (lf 8264952079822667284510) (lf 35738222026781) (lf 35738222026781)) (node (lf 14967070875) (lf 1112511168515915868) (lf 14967070875) (lf 14967070875)) (lf 3178765)))) (node (node (node (node (lf 155655) (lf 3277083) (lf 155655) (lf 155655)) (node (lf 8191210140627843104918) (lf 107214464286772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899919622172) (lf 6641611587432091074604) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 121510330736797) (lf 6936669400828223897608) (lf 121510330736797) (lf 121510330736797))) (node (node (lf 112161730035853) (lf 3244363) (lf 112161730035853) (lf 112161730035853)) (node (lf 31339370061833) (lf 139651063988344) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953559225) (lf 630578718045208584) (lf 12953559225) (lf 12953559225)) (node (lf 1053968771944571074) (lf 6936669404126758780942) (lf 1053968771944571074) (lf 1053968771944571074))) (node (node (lf 98966516727954) (lf 3408249) (lf 98966516727954) (lf 98966516727954)) (node (lf 62125695688745) (lf 6198808653873847435288) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832771277) (lf 999876089398845452) (lf 14832771277) (lf 14832771277)) (node (lf 111830139851395718072385586) (lf 8191201142220318539824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537051025421) (lf 954870333855924252) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564851) (lf 8264979100320919928860) (lf 1564851) (lf 1564851)) (node (lf 12618104422856248672278) (lf 891811144321777712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980598973))) (node (node (node (lf 4764852231) (lf 3457321) (lf 4764852231) (lf 4764852231)) (node (lf 10625756950164884652056) (lf 1008911876090232843) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905971869) (lf 1080958476622889004) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825364451415) (lf 7305757404690416893960) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 927837190414786694) (lf 3490133) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1515689) (lf 1008892088102420508) (lf 1515689) (lf 1515689)) (node (lf 178127595175940) (lf 1112485874110955528) (lf 178127595175940) (lf 178127595175940)) (node (lf 16175128805) (lf 7674692289463813898254) (lf 16175128805) (lf 16175128805))) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783057) (lf 8264952076524132401176) (lf 106114751783057) (lf 106114751783057)) (node (lf 14966989007) (lf 846754803257671694) (lf 14966989007) (lf 14966989007)) (node (lf 8121131093) (lf 8191345275000580702288) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914386186381) (lf 1026927928028200990) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120705081) (lf 8855392004271011168284) (lf 8120705081) (lf 8120705081)) (node (lf 15101255833) (lf 1112503469786923068) (lf 15101255833) (lf 15101255833)) (lf 17114833137))) (node (node (node (lf 9740205143286557491204) (lf 3506487) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 123705863905425) (lf 109964249989192) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228243487) (lf 8412580087702768582708) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 8117206980551277395980) (lf 1843297) (lf 1843297))) (node (node (lf 97317584773261) (lf 3277151) (lf 97317584773261) (lf 97317584773261)) (node (lf 3288702989) (lf 1008900884195442732) (lf 3288702989) (lf 3288702989)) (node (lf 8486466154191170060422) (lf 1112510063367127048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533797) (lf 7305703371390492999706) (lf 8389533797) (lf 8389533797))) (node (node (lf 10805780617) (lf 109964250185800) (lf 10805780617) (lf 10805780617)) (node (lf 8855301943827363070096) (lf 7895918118056491204636) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132505178579089) (lf 1112477079225761818) (lf 132505178579089) (lf 132505178579089)) (lf 991351)) (node (node (lf 18144022454287) (lf 1135014319756378152) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819341499) (lf 9298185919634883772444) (lf 12819341499) (lf 12819341499)) (node (lf 6376087635) (lf 999907980940656710) (lf 6376087635) (lf 6376087635)) (lf 3162371))) (node (node (node (lf 900812294652559497) (lf 3522881) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 15302295720) (lf 1035951072684589152) (lf 15302295720) (lf 15302295720)) (node (lf 35738222010417) (lf 8855337980866691924032) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101321377) (lf 7305703363693911605260) (lf 15101321377) (lf 15101321377))) (node (node (lf 5570256915) (lf 3309933) (lf 5570256915) (lf 5570256915)) (node (lf 3154436111) (lf 1008911879311720512) (lf 3154436111) (lf 3154436111)) (node (lf 14027399305) (lf 806241099718197260) (lf 14027399305) (lf 14027399305)) (node (lf 1648386740366983214) (lf 7674638256163890004000) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 85232590957988797898440714) (lf 878300893584719896) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16443187381) (lf 6420241642551826022428) (lf 16443187381) (lf 16443187381)) (node (lf 14295916691) (lf 846764698862321696) (lf 14295916691) (lf 14295916691)) (lf 13946306041455445753914)) (node (node (lf 105014166282395) (lf 878307492130979886) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860085) (lf 9371846796239801221150) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817045) (lf 6493884492663606050824) (lf 53332555817045) (lf 53332555817045)) (lf 3293453)))) (node (node (node (node (lf 1597587) (lf 3359007) (lf 1597587) (lf 1597587)) (node (lf 1318945) (lf 900827140340645946) (lf 1318945) (lf 1318945)) (node (lf 106115557187757) (lf 8855220876281263800364) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298167940976811344028) (lf 8191047997842755108872) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 9961593097067773902854) (lf 3178833) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 10920724719606218145800) (lf 1080947483117223960) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115288670369) (lf 639585917299965960) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876195) (lf 6493974567954688507918) (lf 1876195) (lf 1876195))) (node (node (lf 116560313417880) (lf 3506553) (lf 116560313417880) (lf 116560313417880)) (node (lf 62126769446957) (lf 7379409281792660979736) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695823) (lf 693632411363393550) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 8117504237917893689392) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521677) (lf 1080971123422527516) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564823) (lf 9297996768450533867548) (lf 1564823) (lf 1564823)) (node (lf 14430134471) (lf 936845487502917680) (lf 14430134471) (lf 14430134471)) (lf 16980353213))) (node (node (node (lf 13355786375) (lf 3211569) (lf 13355786375) (lf 13355786375)) (node (lf 106113677910173) (lf 1080971125838446656) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401697948) (lf 7379562416274619760686) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105784551419033653416149022) (lf 7674737322161552801800) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 88520417992845) (lf 3473751) (lf 88520417992845) (lf 88520417992845)) (node (lf 11879653513) (lf 1144000076923781148) (lf 11879653513) (lf 11879653513)) (node (lf 56630687899719) (lf 1112492471180820488) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175112393) (lf 8117459183229922230286) (lf 16175112393) (lf 16175112393))) (node (node (lf 7895918115861830975622) (lf 107214463729675) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318390276241) (lf 8265042148516679974936) (lf 97318390276241) (lf 97318390276241)) (node (lf 14966972559) (lf 936847138313863182) (lf 14966972559) (lf 14966972559)) (lf 8389566517)) (node (node (lf 12684894365) (lf 1135014319085289502) (lf 12684894365) (lf 12684894365)) (node (lf 12953526453) (lf 8265105201110486532124) (lf 12953526453) (lf 12953526453)) (node (lf 14295834777) (lf 999902483382517820) (lf 14295834777) (lf 14295834777)) (lf 17114734785))) (node (node (node (lf 9740205152083657170948) (lf 3440955) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8264866511433774596240) (lf 1026937276360065108) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575599) (lf 8855446060660679245876) (lf 12953575599) (lf 12953575599)) (node (lf 53332555735073) (lf 6936669403027247153164) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 114909770817673) (lf 3440993) (lf 114909770817673) (lf 114909770817673)) (node (lf 11879686285) (lf 810743600102408238) (lf 11879686285) (lf 11879686285)) (node (lf 4899528713) (lf 1112511162878771208) (lf 4899528713) (lf 4899528713)) (node (lf 200119438671972) (lf 7305757414586021543962) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 1253513) (lf 125357412974692) (lf 1253513) (lf 1253513)) (node (lf 417827) (lf 711654511084814364) (lf 417827) (lf 417827)) (node (lf 8265082710607389065360) (lf 1112485875318915098) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2089207)) (node (node (lf 34636831121423) (lf 878307491996762156) (lf 34636831121423) (lf 34636831121423)) (node (lf 138001394393243) (lf 9298239962830412316700) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255135771) (lf 990906279244038224) (lf 8255135771) (lf 8255135771)) (lf 3326211))) (node (node (node (lf 1155085) (lf 3227973) (lf 1155085) (lf 1155085)) (node (lf 2751782947) (lf 1135030264486920288) (lf 2751782947) (lf 2751782947)) (node (lf 11806208975238779568176) (lf 9298167925027583557696) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305041) (lf 7305757406889440149516) (lf 15101305041) (lf 15101305041))) (node (node (lf 1728659) (lf 3285391) (lf 1728659) (lf 1728659)) (node (lf 12819243183) (lf 954873081829687368) (lf 12819243183) (lf 12819243183)) (node (lf 181425459019786) (lf 846775145632071692) (lf 181425459019786) (lf 181425459019786)) (node (lf 925777) (lf 7674692299359418548256) (lf 925777) (lf 925777))) (node (node (lf 102814874558611) (lf 1008913529116033048) (lf 102814874558611) (lf 102814874558611)) (node (lf 16443220149) (lf 6862972507520915324956) (lf 16443220149) (lf 16443220149)) (node (lf 7852499029) (lf 1112497970349654048) (lf 7852499029) (lf 7852499029)) (lf 17114816699)) (node (node (lf 105014166282383) (lf 1026927929101942830) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221977645) (lf 7084324435803647606824) (lf 35738221977645) (lf 35738221977645)) (node (lf 51133398294557) (lf 8117197971152999383048) (lf 51133398294557) (lf 51133398294557)) (lf 3244303)))) (node (node (node (node (lf 106501) (lf 3178785) (lf 106501) (lf 106501)) (node (lf 35736342749209) (lf 1026927929907249210) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399599773) (lf 8264979109117012951084) (lf 103916399599773) (lf 103916399599773)) (node (lf 1826911) (lf 7674566185375712411656) (lf 1826911) (lf 1826911))) (node (node (lf 87420906365063) (lf 3293521) (lf 87420906365063) (lf 87420906365063)) (node (lf 1384615) (lf 774704907478728732) (lf 1384615) (lf 1384615)) (node (lf 7121298999747529801888) (lf 693629112828510216) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 56631493189671) (lf 8117288046444081840142) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 2080563219) (lf 3277179) (lf 2080563219) (lf 2080563219)) (node (lf 11216124835161333678124) (lf 8264898033328603856920) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5436465167) (lf 806232303759261710) (lf 5436465167) (lf 5436465167)) (node (lf 2056403) (lf 8117459208518689669180) (lf 2056403) (lf 2056403))) (node (node (lf 10478164998020239958028) (lf 878297595452440606) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2023575) (lf 8855301932278463594524) (lf 2023575) (lf 2023575)) (node (lf 122609976631495) (lf 990888683031461936) (lf 122609976631495) (lf 122609976631495)) (lf 8523833439))) (node (node (node (lf 13355901063) (lf 3391797) (lf 13355901063) (lf 13355901063)) (node (lf 106113677910161) (lf 954873085252239432) (lf 106113677910161) (lf 106113677910161)) (node (lf 1564735) (lf 900815591039369262) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 8191291192222633558024) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 97316511015049) (lf 3178845) (lf 97316511015049) (lf 97316511015049)) (node (lf 12483674284) (lf 837756401773658142) (lf 12483674284) (lf 12483674284)) (node (lf 12027736550504451858438) (lf 1112497968739041288) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 131956832239816) (lf 8191345238716696985614) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 1261038684137005078) (lf 107212988088350) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 106114751733905) (lf 1008889887468552216) (lf 106114751733905) (lf 106114751733905)) (node (lf 12396716473473078771784) (lf 990890333842407438) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980549861)) (node (node (lf 121508719763613) (lf 878304193193394216) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526425) (lf 8412724189696705167388) (lf 12953526425) (lf 12953526425)) (node (lf 123159665344664) (lf 936857586157355078) (lf 123159665344664) (lf 123159665344664)) (lf 16980385985))) (node (node (node (lf 110511187370119) (lf 3277117) (lf 110511187370119) (lf 110511187370119)) (node (lf 8265006124671490523280) (lf 1144030866671910996) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12819325087) (lf 8855337977568157040698) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457250336) (lf 8191048000041778364428) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 7674566190327676371080) (lf 3408231) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685025453) (lf 837768496401563700) (lf 12685025453) (lf 12685025453)) (node (lf 14027399367) (lf 1112467182681440268) (lf 14027399367) (lf 14027399367)) (node (lf 1639378441600794668) (lf 7674737332057157451802) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 12416458905) (lf 9664659467) (lf 12416458905) (lf 12416458905)) (node (lf 1466515) (lf 6862945485923151052828) (lf 1466515) (lf 1466515)) (node (lf 8855446076609772716176) (lf 1112503467505221658) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1693419988264583224)) (node (node (lf 52228882882575) (lf 1008913530458210348) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227824150620029082) (lf 9372080982320913285148) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846135515) (lf 999913478498795600) (lf 16846135515) (lf 16846135515)) (lf 3178761))) (node (node (node (lf 9887652997285959254020) (lf 3162439) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745435815) (lf 125357412778084) (lf 11745435815) (lf 11745435815)) (node (lf 11806208974138999439392) (lf 9371972920119112007752) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 123709890896033) (lf 7674737324360576057356) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10537345171) (lf 3359091) (lf 10537345171) (lf 10537345171)) (node (lf 11745419407) (lf 1135017066924834888) (lf 11745419407) (lf 11745419407)) (node (lf 1925325) (lf 891789700019830796) (lf 1925325) (lf 1925325)) (node (lf 1974481) (lf 8117459193125526880288) (lf 1974481) (lf 1974481))) (node (node (lf 981871590655615122) (lf 1135014318682636312) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516135) (lf 8264925057125391384604) (lf 516135) (lf 516135)) (node (lf 14832804051) (lf 1112503467907874848) (lf 14832804051) (lf 14832804051)) (lf 2072701)) (node (node (lf 122606218076311) (lf 878304193998700596) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723839311917) (lf 8855220874082240544808) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057693) (lf 6493893499862860808200) (lf 68725987057693) (lf 68725987057693)) (lf 3358995))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 90117) (lf 90117)) (node (lf 122608365592719) (lf 1026927929504596020) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570745373) (lf 9371846801737359360040) (lf 68723570745373) (lf 68723570745373)) (node (lf 12839492372788973043740) (lf 8190993954647226564616) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 112160656195725) (lf 3457353) (lf 112160656195725) (lf 112160656195725)) (node (lf 1035923583082487942) (lf 131954482544752) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12953575585) (lf 1080987063925211232) (lf 12953575585) (lf 12953575585)) (node (lf 15101206689) (lf 8191345237617185357836) (lf 15101206689) (lf 15101206689))) (node (node (lf 14295474329) (lf 3539315) (lf 14295474329) (lf 14295474329)) (node (lf 35737416622125) (lf 131951059992688) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925315) (lf 1112503466565697548) (lf 1925315) (lf 1925315)) (node (lf 958547) (lf 7305757426680649449520) (lf 958547) (lf 958547))) (node (node (lf 18143888236557) (lf 878304192388087836) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515687) (lf 9371729701549977747484) (lf 1515687) (lf 1515687)) (node (lf 52232641470535) (lf 846775148047990832) (lf 52232641470535) (lf 52232641470535)) (lf 8389369917))) (node (node (node (lf 4764803079) (lf 3457315) (lf 4764803079) (lf 4764803079)) (node (lf 53330676293661) (lf 900827140743299136) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472877) (lf 9298059827641410191404) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690001951) (lf 7674638242969750470664) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 113810124955783) (lf 3375445) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879653513) (lf 900805697045331996) (lf 11879653513) (lf 11879653513)) (node (lf 6778691589) (lf 720650715156185096) (lf 6778691589) (lf 6778691589)) (node (lf 15503777959) (lf 8117360104038119899150) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268893319) (lf 3539325) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783081) (lf 7379481339386699038744) (lf 106114751783081) (lf 106114751783081)) (node (lf 6375989263) (lf 1112485874513608718) (lf 6375989263) (lf 6375989263)) (node (lf 2007157) (lf 8117504250012521594950) (lf 2007157) (lf 2007157))) (node (node (lf 10537361549) (lf 954870333990141982) (lf 10537361549) (lf 10537361549)) (node (lf 8120639541) (lf 9371846795140289593372) (lf 8120639541) (lf 8120639541)) (node (lf 14430150857) (lf 936852081955274803) (lf 14430150857) (lf 14430150857)) (lf 17114816703))) (node (node (node (lf 40134925950983) (lf 3408183) (lf 40134925950983) (lf 40134925950983)) (node (lf 123705863938193) (lf 1035937878545055816) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228341807) (lf 8264979113515059462196) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161129118) (lf 6936615359831718608908) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 88520417976457) (lf 3342685) (lf 88520417976457) (lf 88520417976457)) (node (lf 1417261) (lf 1008898685172187176) (lf 1417261) (lf 1417261)) (node (lf 8486466157489772093634) (lf 990866690986631176) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131956697792680) (lf 8117288053041151606810) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 1253527) (lf 107214867136570) (lf 1253527) (lf 1253527)) (node (lf 8855234388183685070992) (lf 6862900449926877265948) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858284177) (lf 720660606197432346) (lf 114912858284177) (lf 114912858284177)) (lf 16443416757)) (node (node (lf 8117414157133615939724) (lf 1026927928699289640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11585104751533025091634) (lf 9371954881531346681884) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869907) (lf 990900777659367494) (lf 6241869907) (lf 6241869907)) (lf 1144052859925168320))) (node (node (node (lf 900803498022609030) (lf 3408193) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15369412781) (lf 1135024766928781398) (lf 15369412781) (lf 15369412781)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 123710025212065) (lf 8117288045344570212364) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1204243) (lf 3195245) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 1008908580776837178) (lf 3288719399) (lf 3288719399)) (node (lf 13490512009) (lf 720652914179440652) (lf 13490512009) (lf 13490512009)) (node (lf 1648386740367179854) (lf 8191345245313766752282) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 85231410240267290920763402) (lf 878287699444989976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685090997) (lf 756690507358601244) (lf 12685090997) (lf 12685090997)) (node (lf 6107619411) (lf 1112485875721568288) (lf 6107619411) (lf 6107619411)) (lf 8389615675)) (node (node (lf 86441664369572064459407374) (lf 1135014320024813612) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723839311931) (lf 7379562407478526738462) (lf 68723839311931) (lf 68723839311931)) (node (lf 14698569883) (lf 5239505895649074839560) (lf 14698569883) (lf 14698569883)) (lf 3195149)))) (node (node (node (node (lf 9518673074317735018500) (lf 3326235) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8191210140627843104910) (lf 1135014320561684532) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714816837451367415836) (lf 7084333445201925619756) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139103053717661) (lf 7305604282303086018568) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 1171471) (lf 3260747) (lf 1171471) (lf 1171471)) (node (lf 1333096279248805926) (lf 756688309945958424) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 106115557105825) (lf 806221308240166920) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 7305604285601620901902) (lf 1876069) (lf 1876069))) (node (node (lf 116558702772370) (lf 3424633) (lf 116558702772370) (lf 116558702772370)) (node (lf 62126769446959) (lf 9297861658262689251352) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432077) (lf 999897532962947084) (lf 14027432077) (lf 14027432077)) (node (lf 2023669) (lf 7674737344151785357360) (lf 2023669) (lf 2023669))) (node (node (lf 51129237069837) (lf 1008913529384468508) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466535) (lf 8412553052910864777244) (lf 1466535) (lf 1466535)) (node (lf 12618104419007622332438) (lf 1112497971423395888) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139105067049149))) (node (node (node (lf 9597689991) (lf 3506473) (lf 9597689991) (lf 9597689991)) (node (lf 10625756967207516225564) (lf 1008913531800387648) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905906333) (lf 7379508373079091216430) (lf 139100905906333) (lf 139100905906333)) (node (lf 52232909938719) (lf 7674692286165279014920) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 927837191354318991) (lf 3359063) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1384585) (lf 1080949682140479516) (lf 1384585) (lf 1384585)) (node (lf 1459221260487163908) (lf 846751500763291656) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 15504023721) (lf 8117414147233648443406) (lf 15504023721) (lf 15504023721))) (node (node (lf 10671546503) (lf 3441023) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607919) (lf 8855247886883911794712) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027448463) (lf 1112492471583473678) (lf 14027448463) (lf 14027448463)) (lf 8121131061)) (node (node (lf 121506572230797) (lf 1035935127282958366) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825541145) (lf 954848890963263516) (lf 3825541145) (lf 3825541145)) (node (lf 14430052505) (lf 990895284127760444) (lf 14430052505) (lf 14430052505)) (lf 17114833121))) (node (node (node (lf 9740205152082650513412) (lf 3522871) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 123708011454617) (lf 1135017070347386952) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341871) (lf 8855337974269622157364) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051153) (lf 8190993956846249820172) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 114909770817677) (lf 3318163) (lf 114909770817677) (lf 114909770817677)) (node (lf 4094009357) (lf 1080958478233501740) (lf 4094009357) (lf 4094009357)) (node (lf 8486466157489704943750) (lf 999873890375589896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584129069) (lf 7674638252865355120666) (lf 7584129069) (lf 7584129069))) (node (node (lf 12416458905) (lf 116561319952468) (lf 12416458905) (lf 12416458905)) (node (lf 1466419) (lf 8264852999531353325596) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 792718200235491354) (lf 123709085524113) (lf 123709085524113)) (lf 1040503)) (node (node (lf 52229017165851) (lf 1144021519011135528) (lf 52229017165851) (lf 52229017165851)) (node (lf 105016045559963) (lf 9371972895929856196636) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255168603) (lf 999907976914124870) (lf 8255168603) (lf 8255168603)) (lf 3195139))) (node (node (node (lf 106507) (lf 3547567) (lf 106507) (lf 106507)) (node (lf 15302295724) (lf 1080987063388209163) (lf 15302295724) (lf 15302295724)) (node (lf 35738222010401) (lf 900825486644019264) (lf 35738222010401) (lf 35738222010401)) (node (lf 15101321425) (lf 7674638245168773726220) (lf 15101321425) (lf 15101321425))) (node (node (lf 10109185075051814371347) (lf 3342701) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 4228243471) (lf 105562780926016) (lf 4228243471) (lf 4228243471)) (node (lf 1646729) (lf 792710508217499660) (lf 1646729) (lf 1646729)) (node (lf 13503584177087937364014) (lf 8117360113933724549152) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 85232590957989897410068490) (lf 878307490654584856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16443187381) (lf 8855211860285916020764) (lf 16443187381) (lf 16443187381)) (node (lf 8043744303020015894674) (lf 1112492472791433248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114833147)) (node (node (lf 122606352326811) (lf 900827139535339566) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064438813) (lf 8855446048566051340318) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057755) (lf 6936606350433440595976) (lf 68725987057755) (lf 68725987057755)) (lf 3326221)))) (node (node (node (node (lf 13020315782) (lf 3440927) (lf 13020315782) (lf 13020315782)) (node (lf 18144022470681) (lf 954870335869190202) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187741) (lf 783720901215895596) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976811278492) (lf 6493974564656153624584) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 9961593105863866925062) (lf 3211601) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1333096279248805896) (lf 83572548370456) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 12953526449) (lf 806222407751811080) (lf 12953526449) (lf 12953526449)) (node (lf 2007269) (lf 6936696425724523053070) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 8855148807692109463576) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436465223) (lf 806229005224329230) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 8191291214212866113584) (lf 2056439) (lf 2056439))) (node (node (lf 51131384602653) (lf 107212853674012) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023615) (lf 9371783744745506291740) (lf 2023615) (lf 2023615)) (node (lf 14967038151) (lf 1112503468981616688) (lf 14967038151) (lf 14967038151)) (lf 139104664395965))) (node (node (node (lf 10134610055) (lf 3244337) (lf 10134610055) (lf 10134610055)) (node (lf 123705863954589) (lf 107215269593152) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401632412) (lf 8265042160611307880494) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 105785658228184424664121374) (lf 8117459179931387346952) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 97316511015053) (lf 3490135) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416524425) (lf 756691608480841758) (lf 12416524425) (lf 12416524425)) (node (lf 12027736550504854519879) (lf 891787497708085256) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16175112361) (lf 8191246159524894654478) (lf 16175112361) (lf 16175112361))) (node (node (lf 1253401) (lf 109964249595915) (lf 1253401) (lf 1253401)) (node (lf 106114751766673) (lf 8855337958876459368472) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 936826795805245454) (lf 1712209) (lf 1712209)) (lf 7852564565)) (node (node (lf 14832378013) (lf 1144021518340046878) (lf 14832378013) (lf 14832378013)) (node (lf 12416622761) (lf 963856090218020892) (lf 12416622761) (lf 12416622761)) (node (lf 15101141145) (lf 999902479355985980) (lf 15101141145) (lf 15101141145)) (lf 17114603713))) (node (node (node (lf 84122371432583) (lf 3506491) (lf 84122371432583) (lf 84122371432583)) (node (lf 8265006124671624773784) (lf 1035944475614822484) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575583) (lf 9298167918430513791028) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 7305604284502109274124) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 114910844559497) (lf 3490145) (lf 114910844559497) (lf 114910844559497)) (node (lf 1548461) (lf 837765197866680366) (lf 1548461) (lf 1548461)) (node (lf 44535120453641) (lf 639588116323221516) (lf 44535120453641) (lf 44535120453641)) (node (lf 200118633267244) (lf 7674692296060883664922) (lf 200118633267244) (lf 200118633267244))) (node (node (lf 1515673) (lf 126456924602470) (lf 1515673) (lf 1515673)) (node (lf 417811) (lf 9297870667660967264284) (lf 417811) (lf 417811)) (node (lf 8855378520966094717072) (lf 846775146571595802) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2023655)) (node (node (lf 52229017165839) (lf 900814488306286603) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325083) (lf 9372026939125384740892) (lf 12819325083) (lf 12819325083)) (node (lf 104576584825608357357961242) (lf 990906275217506384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3514795))) (node (node (node (lf 1206980094170578948) (lf 3260741) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3154452519) (lf 1144037463741677664) (lf 3154452519) (lf 3154452519)) (node (lf 11806208975238779568160) (lf 9371900862525073948744) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1843421) (lf 7674692288364302270476) (lf 1843421) (lf 1843421))) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (node (lf 11879702671) (lf 1008916277358231624) (lf 11879702671) (lf 11879702671)) (node (lf 1695949) (lf 1112492471449255948) (lf 1695949) (lf 1695949)) (node (lf 925745) (lf 8117414157129253093408) (lf 925745) (lf 925745))) (node (node (lf 102815008776339) (lf 1026927927625547800) (lf 102815008776339) (lf 102815008776339)) (node (lf 2007221) (lf 7084333436405832597532) (lf 2007221) (lf 2007221)) (node (lf 1531287651155091538) (lf 936836688792412192) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16846250171)) (node (node (lf 122606352326799) (lf 1080971124630487086) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221977629) (lf 8855211866882985787432) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718605853) (lf 8190984947447971807240) (lf 68725718605853) (lf 68725718605853)) (lf 3260687)))) (node (node (node (node (lf 1105927) (lf 3211553) (lf 1105927) (lf 1105927)) (node (lf 53328528793625) (lf 1080971125435793466) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021021) (lf 7379562415175108132908) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690034775) (lf 8117288043145546956808) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 96216999387271) (lf 3342673) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318121824393) (lf 783712106733486108) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 806229004821676040) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 8191075022739054264334) (lf 6912794663) (lf 6912794663))) (node (node (lf 2080563207) (lf 3375485) (lf 2080563207) (lf 2080563207)) (node (lf 11216124835161333678120) (lf 6420241640352802766872) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6375989319) (lf 720654013691068430) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 8191246184813662093372) (lf 2056371) (lf 2056371))) (node (node (lf 10805813403) (lf 878300893987373086) (lf 10805813403) (lf 10805813403)) (node (lf 9076653869361316282518) (lf 9298023790048298139676) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 122609976631447) (lf 999897535378866224) (lf 122609976631447) (lf 122609976631447)) (lf 8523833407))) (node (node (node (lf 13356032135) (lf 3424565) (lf 13356032135) (lf 13356032135)) (node (lf 123705863954577) (lf 963880284506996808) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592315) (lf 9371846805035894243374) (lf 4362592315) (lf 4362592315)) (node (lf 140202699579551) (lf 8191345235418162102280) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 114908697059465) (lf 3195229) (lf 114908697059465) (lf 114908697059465)) (node (lf 15704899756) (lf 864777999537930270) (lf 15704899756) (lf 15704899756)) (node (lf 12027736550504854511622) (lf 936823494652878856) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131956832239784) (lf 6493974574551758274586) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1261038683667218440) (lf 107213659177000) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 132503030800529) (lf 1080947481506611224) (lf 132503030800529) (lf 132503030800529)) (node (lf 1513262256791076936) (lf 1112510063769780238) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549845)) (node (node (lf 12684861581) (lf 878307491728326696) (lf 12684861581) (lf 12684861581)) (node (lf 12416524441) (lf 8486511165991677591580) (lf 12416524441) (lf 12416524441)) (node (lf 123159665246360) (lf 936857582130823238) (lf 123159665246360) (lf 123159665246360)) (lf 16175079617))) (node (node (node (lf 110512261111943) (lf 3309885) (lf 110512261111943) (lf 110512261111943)) (node (lf 1306097771362959395) (lf 1008923977362178134) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 17114325179) (lf 9298059835337991585850) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401323032608) (lf 6493974566855176880140) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 7674638247921714299016) (lf 3424615) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879686285) (lf 864790094165835828) (lf 11879686285) (lf 11879686285)) (node (lf 14027399367) (lf 693631311851765772) (lf 14027399367) (lf 14027399367)) (node (lf 8523751527) (lf 8117459189826991996954) (lf 8523751527) (lf 8523751527))) (node (node (lf 12416393353) (lf 13087408248) (lf 12416393353) (lf 12416393353)) (node (lf 1482805) (lf 7084306414808068325404) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 990890334647713818) (lf 1728595) (lf 1728595)) (lf 206716307161144)) (node (node (lf 86440483642843358226989070) (lf 1026927928967725100) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548349) (lf 7379454321087469649950) (lf 1548349) (lf 1548349)) (node (lf 14832853147) (lf 999913474472263760) (lf 14832853147) (lf 14832853147)) (lf 3211529))) (node (node (node (lf 95118293082253) (lf 3211591) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503532199) (lf 1135032463510175844) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421857) (lf 1080973869785677896) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101304993) (lf 8117459182130410602508) (lf 15101304993) (lf 15101304993))) (node (node (lf 12147957907) (lf 3391859) (lf 12147957907) (lf 12147957907)) (node (lf 12819226767) (lf 1144024266179592264) (lf 12819226767) (lf 12819226767)) (node (lf 1695939) (lf 1112497969007476748) (lf 1695939) (lf 1695939)) (node (lf 1974449) (lf 8191246169420499304480) (lf 1974449) (lf 1974449))) (node (node (lf 981886983952629915) (lf 878294296783290396) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 319511) (lf 8412499009715336232988) (lf 319511) (lf 319511)) (node (lf 16443482325) (lf 990890335050367008) (lf 16443482325) (lf 16443482325)) (lf 8389615709)) (node (node (lf 105014032031887) (lf 878307492533633076) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311901) (lf 8264952085320225423400) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556701) (lf 6936615357632695353352) (lf 68725718556701) (lf 68725718556701)) (lf 3375385))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 155653) (lf 155653)) (node (lf 7010483411371519295630) (lf 1035935128759353396) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95507501207548606221221916) (lf 8855446054063609479208) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12839492374438441811996) (lf 5903651732698609958920) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 112161729937549) (lf 3162443) (lf 112161729937549) (lf 112161729937549)) (node (lf 1384489) (lf 1135039060579942512) (lf 1384489) (lf 1384489)) (node (lf 106115557171377) (lf 135799081689100) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 5903651735997144842254) (lf 6913040483) (lf 6913040483))) (node (node (lf 14295670937) (lf 3252619) (lf 14295670937) (lf 14295670937)) (node (lf 62125695688749) (lf 138548129792120) (lf 62125695688749) (lf 62125695688749)) (node (lf 1925339) (lf 990890333708189708) (lf 1925339) (lf 1925339)) (node (lf 1007715) (lf 7674692308155511570480) (lf 1007715) (lf 1007715))) (node (node (lf 33537319477275) (lf 878307490923020316) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515671) (lf 8264952078723155656732) (lf 1515671) (lf 1515671)) (node (lf 47834326425623) (lf 846773494955343920) (lf 47834326425623) (lf 47834326425623)) (lf 14020088513050675216444))) (node (node (node (lf 1543626759) (lf 3375401) (lf 1543626759) (lf 1543626759)) (node (lf 53330676293657) (lf 954870336271843392) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472861) (lf 9371846803936382615596) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825498701903) (lf 8117360100739585015816) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 783713206245908614) (lf 3391829) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1450153) (lf 954848892573876252) (lf 1450153) (lf 1450153)) (node (lf 178127595274312) (lf 1112477078017802248) (lf 178127595274312) (lf 178127595274312)) (node (lf 127008828350631) (lf 8191147080333092323342) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 97318524493969) (lf 8855220865286147522584) (lf 97318524493969) (lf 97318524493969)) (node (lf 647183) (lf 846754799298174990) (lf 647183) (lf 647183)) (node (lf 8389599349) (lf 8191291226307494019142) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684861595) (lf 963877533244899358) (lf 12684861595) (lf 12684861595)) (node (lf 4362543145) (lf 8265096193911231774748) (lf 4362543145) (lf 4362543145)) (node (lf 14430150809) (lf 936852088599216188) (lf 14430150809) (lf 14430150809)) (lf 17114587327))) (node (node (node (lf 40134926082057) (lf 3424567) (lf 40134926082057) (lf 40134926082057)) (node (lf 123708011454621) (lf 1080973869248479243) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341791) (lf 7379562419573154644020) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918370892693662) (lf 7305550241306580729868) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 97316510998665) (lf 3162463) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538393350157) (lf 837764098355052588) (lf 33538393350157) (lf 33538393350157)) (node (lf 7896134315035445444742) (lf 990890333439754248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925347) (lf 8191075029336124031002) (lf 1925347) (lf 1925347))) (node (node (lf 88520954929289) (lf 107215269789760) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855301943827497320592) (lf 7379409283991684235292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 114912724066449) (lf 806232304564568090) (lf 114912724066449) (lf 114912724066449)) (lf 1135041811574325428)) (node (node (lf 1302559) (lf 1080971124227833896) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 8855464061865049227292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8255152219) (lf 1112510067527876678) (lf 8255152219) (lf 8255152219)) (lf 139654084690112))) (node (node (node (lf 900812294115631238) (lf 3440961) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12081004712) (lf 1144031966183538774) (lf 12081004712) (lf 12081004712)) (node (lf 35738356260913) (lf 8412616123096857378880) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101321425) (lf 8191075021639542636556) (lf 15101321425) (lf 15101321425))) (node (node (lf 1812127763) (lf 3244397) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 1080966174814896186) (lf 4228259887) (lf 4228259887)) (node (lf 1712329) (lf 1112477078286237708) (lf 1712329) (lf 1712329)) (node (lf 1648386740367179822) (lf 6936768493214165762080) (lf 1648386740367179822) (lf 1648386740367179822))) (node (node (lf 85232590831888008332066826) (lf 878288798956634136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685090997) (lf 9297915703657241051164) (lf 12685090997) (lf 12685090997)) (node (lf 12470404365078758055954) (lf 846764694902824992) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 8523833435)) (node (node (lf 88521357615255) (lf 878300895061114926) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504365) (lf 8265042151815214858270) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846119067) (lf 5682227753418909384712) (lf 16846119067) (lf 16846119067)) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843072142) (lf 1144021519816441908) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714830349899516968988) (lf 7379481350381815316524) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976811344076) (lf 7674539163777948139528) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 25840603750407) (lf 3293515) (lf 25840603750407) (lf 25840603750407)) (node (lf 1333091880732508168) (lf 810731505474502680) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12953559217) (lf 630578722608611336) (lf 12953559217) (lf 12953559217)) (node (lf 827491) (lf 7674539167076483022862) (lf 827491) (lf 827491))) (node (node (lf 116560313385106) (lf 3449251) (lf 116560313385106) (lf 116560313385106)) (node (lf 35737416605737) (lf 6198817661073102192664) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832738445) (lf 999876091076919308) (lf 14832738445) (lf 14832738445)) (node (lf 2056437) (lf 8117459201921619902512) (lf 2056437) (lf 2056437))) (node (node (lf 51131384569883) (lf 1026927927893983260) (lf 51131384569883) (lf 51131384569883)) (node (lf 1466519) (lf 8855274910680699322396) (lf 1466519) (lf 1466519)) (node (lf 12618104422856248573974) (lf 936845484885434416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980549853))) (node (node (node (lf 10134560903) (lf 3408175) (lf 10134560903) (lf 10134560903)) (node (lf 10625756967207516209176) (lf 1026927930309902400) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7084401006900703232156) (lf 8264952088618760306734) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825364451359) (lf 8117414143935113560072) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 927837191354310790) (lf 3408215) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 101716705222793) (lf 85771571626012) (lf 101716705222793) (lf 101716705222793)) (node (lf 178127595274244) (lf 846775145363636232) (lf 178127595274244) (lf 178127595274244)) (node (lf 16175128777) (lf 8191201123528620867598) (lf 16175128777) (lf 16175128777))) (node (node (lf 14429708439) (lf 3506559) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849681) (lf 7379562404179991855128) (lf 132503030849681) (lf 132503030849681)) (node (lf 14966972615) (lf 891811142040076302) (lf 14966972615) (lf 14966972615)) (lf 8389566565)) (node (node (lf 121508719730843) (lf 1080971123556745246) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639529) (lf 9298113862040845713436) (lf 8120639529) (lf 8120639529)) (node (lf 15101239497) (lf 1112510066856788028) (lf 15101239497) (lf 15101239497)) (lf 17114833089))) (node (node (node (lf 79791760605869319544422404) (lf 3359035) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 123708011454609) (lf 1144024269602144328) (lf 123708011454609) (lf 123708011454609)) (node (lf 8523341855) (lf 9298059832039456702516) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051105) (lf 5903651734897633214476) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 114910844559501) (lf 3342687) (lf 114910844559501) (lf 114910844559501)) (node (lf 1450157) (lf 1135001673762045996) (lf 1450157) (lf 1450157)) (node (lf 1646665) (lf 999897532694511624) (lf 1646665) (lf 1646665)) (node (lf 8389533741) (lf 8117360110635189665818) (lf 8389533741) (lf 8389533741))) (node (node (lf 1319065) (lf 117660831580246) (lf 1319065) (lf 1319065)) (node (lf 434227) (lf 8412426952121298173980) (lf 434227) (lf 434227)) (node (lf 132505178546321) (lf 806241100657721370) (lf 132505178546321) (lf 132505178546321)) (lf 974951)) (node (node (lf 18144022421519) (lf 878300894926897196) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685107355) (lf 1035913684256079900) (lf 12685107355) (lf 12685107355)) (node (lf 6376087579) (lf 1112511167039520838) (lf 6376087579) (lf 6376087579)) (lf 3227907))) (node (node (node (lf 122891) (lf 3178821) (lf 122891) (lf 122891)) (node (lf 125356406571176) (lf 1080987068958376032) (lf 125356406571176) (lf 125356406571176)) (node (lf 35738221944865) (lf 9298059838636526469184) (lf 35738221944865) (lf 35738221944865)) (node (lf 123710025113761) (lf 8117360102938608271372) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1237139) (lf 3162479) (lf 1237139) (lf 1237139)) (node (lf 11142112670088899641358) (lf 1135012668878323776) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 745551) (lf 1112485874379390988) (lf 745551) (lf 745551)) (node (lf 1648386739695894574) (lf 8191147090228696973344) (lf 1648386739695894574) (lf 1648386739695894574))) (node (node (lf 87421711769747) (lf 900827138058944536) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548469) (lf 9297933718055750565916) (lf 1548469) (lf 1548469)) (node (lf 1744981) (lf 891800691847618592) (lf 1744981) (lf 1744981)) (lf 16980599019)) (node (node (lf 88521357582479) (lf 954870335063883822) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860077) (lf 1008893186003435550) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555816989) (lf 7305541231908302716936) (lf 53332555816989) (lf 53332555816989)) (lf 3162383)))) (node (node (node (node (lf 872488965) (lf 3490079) (lf 872488965) (lf 872488965)) (node (lf 35736342749213) (lf 963877535123947578) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399665309) (lf 8264952087519248678956) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298154428528259072156) (lf 6936696422425988169736) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 9961593105864873598986) (lf 3244369) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879653543) (lf 711654512695427100) (lf 11879653543) (lf 11879653543)) (node (lf 12953526433) (lf 639585921863368712) (lf 12953526433) (lf 12953526433)) (node (lf 1892455) (lf 7305631307199385174030) (lf 1892455) (lf 1892455))) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (node (lf 91882494649641645491191848) (lf 711652312061558808) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6376005711) (lf 1112473779885522958) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 8191345257408394657840) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569869) (lf 1135014318951071772) (lf 51131384569869) (lf 51131384569869)) (node (lf 1368215) (lf 7379562406379015110684) (lf 1368215) (lf 1368215)) (node (lf 14967038103) (lf 990888681219186736) (lf 14967038103) (lf 14967038103)) (lf 1139548161054572732))) (node (node (node (lf 11208351879) (lf 3309873) (lf 11208351879) (lf 11208351879)) (node (lf 88521357598865) (lf 1135014321366990912) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298010295745849426076) (lf 8412616113201252728878) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 105785658223678075989245982) (lf 8191246156226359771144) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 114908697059469) (lf 3539287) (lf 114908697059469) (lf 114908697059469)) (node (lf 12550791341) (lf 783713206245113886) (lf 12550791341) (lf 12550791341)) (node (lf 12027664488512367419398) (lf 891811141637423112) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15369576617) (lf 8117504219226196017166) (lf 15369576617) (lf 15369576617))) (node (node (lf 18143619768329) (lf 107212585435160) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 9371846792941266337816) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412361) (lf 1112503466699915278) (lf 53331750412361) (lf 53331750412361)) (lf 7852564533)) (node (node (lf 103914654638221) (lf 878297596123529256) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622745) (lf 9298122869240100470812) (lf 12416622745) (lf 12416622745)) (node (lf 123159665344712) (lf 1112511166368432188) (lf 123159665344712) (lf 123159665344712)) (lf 16980517089))) (node (node (node (lf 110510650499207) (lf 3522875) (lf 110510650499207) (lf 110510650499207)) (node (lf 8265006124671624773776) (lf 116561319755860) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 17114341567) (lf 7379562422871689527354) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348640) (lf 7674539165976971395084) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 114910844690577) (lf 3514795) (lf 114910844690577) (lf 114910844690577)) (node (lf 1417357) (lf 1080959577745129518) (lf 1417357) (lf 1417357)) (node (lf 5436416009) (lf 806222408020246540) (lf 5436416009) (lf 5436416009)) (node (lf 200119438671916) (lf 8117414153830718210074) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 101715631349897) (lf 131951059927051) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482931) (lf 9371657643955939688476) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966672) (lf 891811142845382682) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2023639)) (node (node (lf 52228882915351) (lf 900827139401121836) (lf 52228882915351) (lf 52228882915351)) (node (lf 16845889723) (lf 1134992876326813724) (lf 16845889723) (lf 16845889723)) (node (lf 14967087323) (lf 1112510068198965328) (lf 14967087323) (lf 14967087323)) (lf 3547567))) (node (node (node (lf 1206988890263601156) (lf 3293509) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 6912548903) (lf 1035953271707844708) (lf 6912548903) (lf 6912548903)) (node (lf 11806208975238779502624) (lf 8855446071655795523656) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15101304993) (lf 8117414146134136815628) (lf 15101304993) (lf 15101304993))) (node (node (lf 14161207443) (lf 3342703) (lf 14161207443) (lf 14161207443)) (node (lf 97318524477583) (lf 1080973871396290632) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679555) (lf 891789696731340812) (lf 1679555) (lf 1679555)) (node (lf 7583965233) (lf 8191201133424225517600) (lf 7583965233) (lf 7583965233))) (node (node (lf 120409073901723) (lf 1080971123154092056) (lf 120409073901723) (lf 120409073901723)) (node (lf 516153) (lf 7822203199355556839452) (lf 516153) (lf 516153)) (node (lf 14832804051) (lf 936847139521822752) (lf 14832804051) (lf 14832804051)) (lf 16846119099)) (node (node (lf 122608365609119) (lf 107214061633582) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311925) (lf 7379481348182792060968) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057749) (lf 5682236760618164142088) (lf 68725987057749) (lf 68725987057749)) (lf 3293455)))) (node (node (node (node (lf 1006706695) (lf 3277089) (lf 1006706695) (lf 1006706695)) (node (lf 53330676293663) (lf 107214866939962) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138605) (lf 8265006130714777223212) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825498701915) (lf 8191075019440519381000) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 96217938927759) (lf 3162451) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653543) (lf 810733704497758236) (lf 11879653543) (lf 11879653543)) (node (lf 1728707) (lf 1112473779482869768) (lf 1728707) (lf 1728707)) (node (lf 13208400238163494748198) (lf 6936768483318561112078) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (node (lf 11216124835161333661736) (lf 7084324427007554584600) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 647239) (lf 1112477078420455438) (lf 647239) (lf 647239)) (node (lf 1859795) (lf 8117504244514963456060) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397517) (lf 878304192522305566) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515577) (lf 8265042150715703230492) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1112511165563125808) (lf 122609976533143) (lf 122609976533143)) (lf 8523604031))) (node (node (node (lf 7305658333200028598407) (lf 3506485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123708011454623) (lf 1008916274136809483) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592303) (lf 8855446057362144362542) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161194702) (lf 5682236762817187397644) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 97317584773263) (lf 3244381) (lf 97317584773263) (lf 97317584773263)) (node (lf 128655344124076) (lf 1080950781652107294) (lf 128655344124076) (lf 128655344124076)) (node (lf 127008023060679) (lf 936847137911209992) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080990369708572840) (lf 6936696432321592819738) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10330428900450345598984) (lf 107213927612460) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607889) (lf 6198817663272125448220) (lf 132504104607889) (lf 132504104607889)) (node (lf 1513271052884099144) (lf 999877188910473230) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980549813)) (node (node (lf 14832345229) (lf 900812289282998283) (lf 14832345229) (lf 14832345229)) (node (lf 864792845361676440) (lf 8855446047466539712540) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123159531028632) (lf 1112503470458011718) (lf 123159531028632) (lf 123159531028632)) (lf 139654890127584))) (node (node (node (lf 92919001391241) (lf 3326269) (lf 92919001391241) (lf 92919001391241)) (node (lf 12148121769) (lf 1026938375871692886) (lf 12148121769) (lf 12148121769)) (node (lf 12819226783) (lf 9371846811632964010042) (lf 12819226783) (lf 12819226783)) (node (lf 15101321437) (lf 6936696424625011425292) (lf 15101321437) (lf 15101321437))) (node (node (lf 7674638256168252850316) (lf 3457383) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915728511117) (lf 1008905282241953844) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614601) (lf 806229005090111500) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584145455) (lf 8191246166121964421146) (lf 7584145455) (lf 7584145455))) (node (node (lf 1269787) (lf 138551552508028) (lf 1269787) (lf 1269787)) (node (lf 11363716799950966136882) (lf 7822176177757792567324) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5839167571) (lf 792721498770374688) (lf 5839167571) (lf 5839167571)) (lf 2056315)) (node (node (lf 86441664369572614550798358) (lf 1080958476085461003) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026805) (lf 8264898036627138740254) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967070931) (lf 1112511167710609488) (lf 14967070931) (lf 14967070931)) (lf 3227913))) (node (node (node (lf 112710479126669) (lf 3227975) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745419399) (lf 1144039662764933220) (lf 11745419399) (lf 11745419399)) (node (lf 12953575613) (lf 9298239987019668127816) (lf 12953575613) (lf 12953575613)) (node (lf 1843409) (lf 8191246158425383026700) (lf 1843409) (lf 1843409))) (node (node (lf 12147990675) (lf 3424627) (lf 12147990675) (lf 12147990675)) (node (lf 855780697969049742) (lf 1080987065535823968) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1794255) (lf 936825693676134412) (lf 1794255) (lf 1794255)) (node (lf 16174948529) (lf 8117504229121800667168) (lf 16174948529) (lf 16174948529))) (node (node (lf 981886983818403986) (lf 878296495806578716) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93696104730989123072213014) (lf 8855220867485170778140) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1810645) (lf 1112510064977739808) (lf 1810645) (lf 1810645)) (lf 8389615677)) (node (node (lf 122606218076303) (lf 900827139937992756) (lf 122606218076303) (lf 122606218076303)) (node (lf 33538661785629) (lf 7379562412976084877352) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492374438441861204) (lf 7305550239107557474312) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3408153))))) (node (node (node (node (node (lf 90119) (lf 3195163) (lf 90119) (lf 90119)) (node (lf 8191075032088930599054) (lf 1080971125033140276) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714830349899919687724) (lf 1008898683561574440) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 139103322218653) (lf 6493947543058389352456) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 918828892453732493) (lf 3195211) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26940786663433) (lf 138551552344184) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557171361) (lf 98418102820912) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 6493947546356924235790) (lf 15504023779) (lf 15504023779))) (node (node (lf 14295670941) (lf 3375481) (lf 14295670941) (lf 14295670941)) (node (lf 35737416622121) (lf 1144052853481914492) (lf 35737416622121) (lf 35737416622121)) (node (lf 1053962173398220994) (lf 1112510063635562508) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1007699) (lf 8117414165925346115632) (lf 1007699) (lf 1007699))) (node (node (lf 51129505521691) (lf 900827138327379996) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023609) (lf 8855247889082935050268) (lf 2023609) (lf 2023609)) (node (lf 52232641372183) (lf 1112492473865175088) (lf 52232641372183) (lf 52232641372183)) (lf 16980599005))) (node (node (node (lf 2617368583) (lf 3424553) (lf 2617368583) (lf 2617368583)) (node (lf 10625612834976808796184) (lf 963877535526600768) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103915996946589) (lf 8855446056262632734764) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825498701855) (lf 8191147077034557440008) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 927828394321764486) (lf 3473749) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416524425) (lf 963856091828633628) (lf 12416524425) (lf 12416524425)) (node (lf 178126521434116) (lf 806241099449761800) (lf 178126521434116) (lf 178126521434116)) (node (lf 1108012517094375590) (lf 7305757407988951777294) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849705) (lf 783709906099617816) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027448519) (lf 846775145766289422) (lf 14027448519) (lf 14027448519)) (node (lf 8121131109) (lf 8191345269503022563398) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832345243) (lf 1008913529518686238) (lf 14832345243) (lf 14832345243)) (node (lf 4362543129) (lf 8412670146501176623132) (lf 4362543129) (lf 4362543129)) (node (lf 15101255881) (lf 936852084572684348) (lf 15101255881) (lf 15101255881)) (lf 1148555360443547838))) (node (node (node (lf 9740061028098481635332) (lf 3473719) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106113677861009) (lf 1080973874818842696) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341883) (lf 8265006135112823734324) (lf 8523341883) (lf 8523341883)) (node (lf 9371950412022486253726) (lf 7674485122781442850828) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 114908697043081) (lf 3211615) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094042157) (lf 900814493138354220) (lf 4094042157) (lf 4094042157)) (node (lf 8486430125394151096454) (lf 990866692798906376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056427) (lf 6936768489915630878746) (lf 2056427) (lf 2056427))) (node (node (lf 10805780631) (lf 109960827043851) (lf 10805780631) (lf 10805780631)) (node (lf 8855301943827497287824) (lf 7822131141761518780444) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123709085556881) (lf 720660610760835098) (lf 123709085556881) (lf 123709085556881)) (lf 2023543)) (node (node (lf 18144022454295) (lf 107213658980392) (lf 18144022454295) (lf 18144022454295)) (node (lf 11585104751532957909018) (lf 1026906485001322524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869851) (lf 999907975236206643) (lf 6241869851) (lf 6241869851)) (lf 138554573062336))) (node (node (node (lf 900812294652502150) (lf 3506497) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15302230184) (lf 1026943873429831776) (lf 15302230184) (lf 15302230184)) (node (lf 35738356162593) (lf 8486403099391829803072) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843423) (lf 6936768482219049484300) (lf 1843423) (lf 1843423))) (node (node (lf 5570224147) (lf 3260781) (lf 5570224147) (lf 5570224147)) (node (lf 3288719375) (lf 1135009370343440442) (lf 3288719375) (lf 3288719375)) (node (lf 14027399305) (lf 792710503654096908) (lf 14027399305) (lf 14027399305)) (node (lf 1648379043114500142) (lf 7305703374689027883040) (lf 1648379043114500142) (lf 1648379043114500142))) (node (node (lf 85232590957989897477251082) (lf 878296495538143256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515701) (lf 9371702679952213475356) (lf 1515701) (lf 1515701)) (node (lf 14430150867) (lf 846775146974248992) (lf 14430150867) (lf 14430150867)) (lf 8523833403)) (node (node (lf 88521357615247) (lf 878304193596047406) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504349) (lf 8855337962174994251806) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 5903588682303826657288) (lf 1810525) (lf 1810525)) (lf 3260685)))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 878307492936286266) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187765) (lf 8264925065921484406828) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265136760400524181660) (lf 8117261021547782684680) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 9961448981879698046982) (lf 3342667) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1333096278779019272) (lf 864774701003046936) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 12953559201) (lf 1112466082901360648) (lf 12953559201) (lf 12953559201)) (node (lf 958565) (lf 8117261024846317568014) (lf 958565) (lf 958565))) (node (node (lf 116560313417874) (lf 3473785) (lf 116560313417874) (lf 116560313417874)) (node (lf 62125695672361) (lf 6641539518842936737816) (lf 62125695672361) (lf 62125695672361)) (node (lf 120960239378572) (lf 1112511163147206668) (lf 120960239378572) (lf 120960239378572)) (node (lf 2007267) (lf 8191246178216592326704) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477261) (lf 1035935127148740636) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564839) (lf 837755300651417628) (lf 1564839) (lf 1564839)) (node (lf 14967038163) (lf 936847140595564592) (lf 14967038163) (lf 14967038163)) (lf 16980549821))) (node (node (node (lf 11208302727) (lf 3178801) (lf 11208302727) (lf 11208302727)) (node (lf 88521357631633) (lf 1035935129564659776) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298023808194401697964) (lf 8855247898978539700270) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825364418591) (lf 8191201120230085984264) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 79724190736521) (lf 3424599) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416589993) (lf 1134992877669023772) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 846751504722788360) (lf 1630279) (lf 1630279)) (node (lf 16175128745) (lf 7674737325460087685134) (lf 16175128745) (lf 16175128745))) (node (node (lf 14429642887) (lf 3539327) (lf 14429642887) (lf 14429642887)) (node (lf 106114751766697) (lf 8265006119719660945432) (lf 106114751766697) (lf 106114751766697)) (node (lf 13893165199) (lf 936826793187762190) (lf 13893165199) (lf 13893165199)) (lf 8389566549)) (node (node (lf 10805813389) (lf 107212987891742) (lf 10805813389) (lf 10805813389)) (node (lf 8120639513) (lf 9371900838335818137628) (lf 8120639513) (lf 8120639513)) (node (lf 15101239449) (lf 999902477677985843) (lf 15101239449) (lf 15101239449)) (lf 17114734817))) (node (node (node (lf 9740205152083657170950) (lf 3391803) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7084274890716363292816) (lf 1008922877850550356) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575611) (lf 9371846808334429126708) (lf 12953575611) (lf 12953575611)) (node (lf 53332689952801) (lf 6493947545257412608012) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 97317584773257) (lf 3375457) (lf 97317584773257) (lf 97317584773257)) (node (lf 12685025453) (lf 1144008873016803372) (lf 12685025453) (lf 12685025453)) (node (lf 5436416071) (lf 999873892053663752) (lf 5436416071) (lf 5436416071)) (node (lf 8389435437) (lf 8191147086930162090010) (lf 8389435437) (lf 8389435437))) (node (node (lf 12416393353) (lf 123158389719136) (lf 12416393353) (lf 12416393353)) (node (lf 483379) (lf 8855148809891132719132) (lf 483379) (lf 483379)) (node (lf 8855446076609906966728) (lf 792718204798894106) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 974935)) (node (node (lf 52229017165847) (lf 878304193461829676) (lf 52229017165847) (lf 52229017165847)) (node (lf 16845873339) (lf 1080949680529866780) (lf 16845873339) (lf 16845873339)) (node (lf 6107586587) (lf 990906273405468723) (lf 6107586587) (lf 6107586587)) (lf 3252619))) (node (node (node (lf 221195) (lf 3195205) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 123158389522528) (lf 1368103) (lf 1368103)) (node (lf 35737953509409) (lf 9371846814931498893376) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101321377) (lf 8191147079233580695564) (lf 15101321377) (lf 15101321377))) (node (node (lf 1269907) (lf 3211631) (lf 1269907) (lf 1269907)) (node (lf 11879702695) (lf 1144019868133081152) (lf 11879702695) (lf 11879702695)) (node (lf 647179) (lf 846753699786547212) (lf 647179) (lf 647179)) (node (lf 1974385) (lf 7305757417884556427296) (lf 1974385) (lf 1974385))) (node (node (lf 102815008792731) (lf 954870333587488792) (lf 102815008792731) (lf 102815008792731)) (node (lf 16443220149) (lf 6641611578635998052380) (lf 16443220149) (lf 16443220149)) (node (lf 6241820755) (lf 891811143248035872) (lf 6241820755) (lf 6241820755)) (lf 16980598971)) (node (node (lf 122606352326807) (lf 1008913530592428078) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860061) (lf 6420241649148895789096) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605909) (lf 7674476113383164837896) (lf 68725718605909) (lf 68725718605909)) (lf 3211535)))) (node (node (node (node (lf 73733) (lf 3522847) (lf 73733) (lf 73733)) (node (lf 53328528793629) (lf 1008913531397734458) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021045) (lf 8855247897879028072492) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976408625308) (lf 7305631303900850290696) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 81605370723245044522893318) (lf 3260753) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11342766217) (lf 756690508969213980) (lf 11342766217) (lf 11342766217)) (node (lf 12953460897) (lf 1112467182413004808) (lf 12953460897) (lf 12953460897)) (node (lf 6913024071) (lf 7674566188674247294990) (lf 6913024071) (lf 6913024071))) (node (node (lf 5838675991) (lf 3219847) (lf 5838675991) (lf 5838675991)) (node (lf 11216124826914795126824) (lf 6346436649659320827928) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 663631) (lf 720654009127665678) (lf 663631) (lf 663631)) (node (lf 2056419) (lf 7674737350748855124028) (lf 2056419) (lf 2056419))) (node (node (lf 10478164998020239958042) (lf 878296495940796446) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2023591) (lf 8265006121918684200988) (lf 2023591) (lf 2023591)) (node (lf 14430036119) (lf 990890336124108848) (lf 14430036119) (lf 14430036119)) (lf 2089087))) (node (node (node (lf 13355835527) (lf 3326257) (lf 13355835527) (lf 13355835527)) (node (lf 106113677910169) (lf 1144021520621748288) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808193998979228) (lf 8855337970971087274030) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025162911) (lf 8117504215927661133832) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 88520417992841) (lf 3490139) (lf 88520417992841) (lf 88520417992841)) (node (lf 15772115117) (lf 810734804009386014) (lf 15772115117) (lf 15772115117)) (node (lf 12027736546106405347334) (lf 891787500996575240) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16174882985) (lf 8191291195521168441358) (lf 16174882985) (lf 16174882985))) (node (node (lf 31338296188937) (lf 107212853870620) (lf 31338296188937) (lf 31338296188937)) (node (lf 132503030833297) (lf 8855446045267516456984) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 990869989521514510) (lf 62128917192777) (lf 62128917192777)) (lf 7852433461)) (node (node (lf 121506840682637) (lf 878300894658461736) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526441) (lf 9371909845535072895004) (lf 12953526441) (lf 12953526441)) (node (lf 1008923978503880856) (lf 936857579513495603) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16980517057))) (node (node (node (lf 92919001325703) (lf 3195197) (lf 92919001325703) (lf 92919001325703)) (node (lf 8265006124671624741008) (lf 1135023667417153620) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819325103) (lf 8265006138411358617658) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738600452128) (lf 8117261023746805940236) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 6493974569610265067656) (lf 3359079) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12684992653) (lf 95667176276014) (lf 12684992653) (lf 12684992653)) (node (lf 1477224663142154248) (lf 639588120886624268) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 200119438573612) (lf 8191201130125690634266) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 10805780617) (lf 131954482741360) (lf 10805780617) (lf 10805780617)) (node (lf 1532083) (lf 6420223628153316507676) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906933904) (lf 936847139119169562) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 206716307161204)) (node (node (lf 52228882915343) (lf 954870334929666092) (lf 52228882915343) (lf 52228882915343)) (node (lf 16845856923) (lf 1144000075715772444) (lf 16845856923) (lf 16845856923)) (node (lf 14832853203) (lf 999913472794427443) (lf 14832853203) (lf 14832853203)) (lf 3383707))) (node (node (node (lf 1206988891270258698) (lf 3342661) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 6912598055) (lf 1080989267981631588) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238511067168) (lf 9371954905720602493000) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15101305041) (lf 8191201122429109239820) (lf 15101305041) (lf 15101305041))) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (node (lf 105015240155279) (lf 109960827437128) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794253) (lf 891811141905858572) (lf 1794253) (lf 1794253)) (node (lf 7583965233) (lf 7674737335355692335136) (lf 7583965233) (lf 7583965233))) (node (node (lf 837756402579759250) (lf 107212585238552) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 466983) (lf 7895990175650529263644) (lf 466983) (lf 466983)) (node (lf 1745107) (lf 936836691409895456) (lf 1745107) (lf 1745107)) (lf 9372081034554964132026)) (node (node (lf 87421577519247) (lf 1135014320159031342) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221912093) (lf 8264925063722461151272) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555767837) (lf 5903597689503081414664) (lf 53332555767837) (lf 53332555767837)) (lf 3326223)))) (node (node (node (node (lf 1543577607) (lf 3326241) (lf 1543577607) (lf 1543577607)) (node (lf 35736342732825) (lf 1135014320964337722) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138589) (lf 8855301941074556616748) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690034719) (lf 6936768480020026228744) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 113811198713999) (lf 3195219) (lf 113811198713999) (lf 113811198713999)) (node (lf 11342766217) (lf 837755302262030364) (lf 11342766217) (lf 11342766217)) (node (lf 1859779) (lf 720650710592782344) (lf 1859779) (lf 1859779)) (node (lf 15504007367) (lf 7305703364793423233038) (lf 15504007367) (lf 15504007367))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 106114751783085) (lf 8855211858086892765208) (lf 106114751783085) (lf 106114751783085)) (node (lf 5302181903) (lf 792711603165724686) (lf 5302181903) (lf 5302181903)) (node (lf 1859763) (lf 8191291220809935880252) (lf 1859763) (lf 1859763))) (node (node (lf 103914654638235) (lf 878307491057238046) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543157) (lf 8855337961075482624028) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 891816092325429308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544902398014))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (node (lf 88521223381137) (lf 1008916280780783688) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362592287) (lf 1008901982096457774) (lf 4362592287) (lf 4362592287)) (node (lf 8265145767599913156766) (lf 5903597691702104670220) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 114909770817679) (lf 3277149) (lf 114909770817679) (lf 114909770817679)) (node (lf 15704998060) (lf 1134993977180651550) (lf 15704998060) (lf 15704998060)) (node (lf 118210990497927) (lf 936823497270362120) (lf 118210990497927) (lf 118210990497927)) (node (lf 126459139653800) (lf 7305631313796454940698) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 10805780631) (lf 107214061830190) (lf 10805780631) (lf 10805780631)) (node (lf 7084346957107568115856) (lf 6346391615862070296604) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1513271053890756686) (lf 999897533097164814) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443547861)) (node (node (lf 14832607389) (lf 900827139132686376) (lf 14832607389) (lf 14832607389)) (node (lf 1531963) (lf 1008892086491807772) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 990900775847247923) (lf 1794139) (lf 1794139)) (lf 139654890127552))) (node (node (node (lf 110511187435657) (lf 3350935) (lf 110511187435657) (lf 110511187435657)) (node (lf 15369347241) (lf 1080981571400237142) (lf 15369347241) (lf 15369347241)) (node (lf 17114325167) (lf 9298167921729048674362) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212113) (lf 7305631306099873546252) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 7674638256168252850312) (lf 3539303) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12684992653) (lf 1135006071808557108) (lf 12684992653) (lf 12684992653)) (node (lf 1646791) (lf 720652909616037900) (lf 1646791) (lf 1646791)) (node (lf 8523751471) (lf 8117504225823265783834) (lf 8523751471) (lf 8523751471))) (node (node (lf 32437673631771) (lf 139647641436171) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363716799950966136882) (lf 8264898035527627112476) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6107603027) (lf 806241101060374560) (lf 6107603027) (lf 6107603027)) (lf 8523849851)) (node (node (lf 86441664369572614550798350) (lf 1080971124496269356) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 35738222026797) (lf 8855211861385427648542) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846151899) (lf 999920075568562268) (lf 16846151899) (lf 16846151899)) (lf 3326217))) (node (node (node (lf 112711552868493) (lf 3293511) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503581351) (lf 126456924405862) (lf 15503581351) (lf 15503581351)) (node (lf 106115691323553) (lf 1144024264971583560) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101206689) (lf 8117504218126684389388) (lf 15101206689) (lf 15101206689))) (node (node (lf 14295670931) (lf 3473779) (lf 14295670931) (lf 14295670931)) (node (lf 1450033) (lf 123154966970464) (lf 1450033) (lf 1450033)) (node (lf 1925327) (lf 936847138179645452) (lf 1925327) (lf 1925327)) (node (lf 16174948529) (lf 8191291205416773091360) (lf 16174948529) (lf 16174948529))) (node (node (lf 981886983952621714) (lf 878297595318222876) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515699) (lf 783712105122873372) (lf 1515699) (lf 1515699)) (node (lf 2007253) (lf 1112511164489383968) (lf 2007253) (lf 2007253)) (lf 8389566557)) (node (node (lf 122608365592731) (lf 954870335466537012) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810925) (lf 8265042157312772997160) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839366271999406669852) (lf 7674485120582419595272) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3473689))))))
set_option maxRecDepth 524288 in
private def p46594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427c81c85171e2e142c05a8511212542961ad907aa14702d4850c2d51e85417e28884ed1dee417c05a850b11ce23c445f8f7f1df218043249010a13f40e41639095213b11b484b509b816a3d0a84cc5e102fd425e36a88e311ce245c478883110b20c6420482e1077e0b5415c5095a072145c2888ef7016a142c849c6f90cd6155281cd0390302423c7778e71030606447688f1903fa41ba847d08f03fa421c75f81891cbd423e0c0908f1cbe41a4843508f8302063c0ca81891df241bc75f503989de40e473882c9207540e627784ed058e40e4236908f038a07f484a8e530daa238447188e7122a245c4788805103621640b28227081a038c1ad81332125425616384ef2075156601580bb0ab1424e084810d0afa070a847c2c7211d42464788858a11f14442779075122e20c481c846d06320b84056802b211e40ec6f6508f8a2241d448b883106320b84056800f001a0c74142906b19ee33ec36a88e511ce2414478887110b21034204835b077e09a434586910d260b0428286c7002e12b4390856d0b1e15aa81cc4ef20be40e472f508d90be1faa845c5d50a1a420e0de86612105422616a8088903b23c440e5087831e06147295085922e22ea841c57d0c1d420646d890d125541fe0d78254a0fb239c7b78600a0f70b5413250798baa190a83bc0ab015a00ac070507591c61b5282cc5d520b141ce01580af014d41c60c98600a0df03bc7c9506d805602dc053506b802a40fa834c0ef20cf17840bc5065a0ba3c6a831c50d016241860db8082a0bf3bbc82ec2c70da9416e00a8074a0b31974321505789ee13cc82ac7550ea218f2829c4f905f20aea828c20308be02b2827c4f509e613847c2504d8922095a825c015009541261e6817aa08f042c20f810c901323c44044f7d8afa06fc30841e182ce05a408c8f7d03c141162c9863ca0871e243c78720a08305642dd4ff191c223a448a88cb100a1fa47f8503fa05a01d281ec7830596065481dc6d520733d1403b50378daa40d632288c0a067120c24a839aa06313d4817c359002540b67a286d4a05705342de5029826608940339027850a0c72812c7790da9408e24987c6a043232c41a501f84f202b280ec1f30c7d3fa600c8fe8a03707b40f8839aa03319442a050179e8a1b4a322c8cb11d1190632284fd0c81405627f85050c7d404e3f689150fb1404637c8554a01f053412c500d9cb6062c775500b8cc6184a447c88f09e140267f68892a00f006403a853b200b1fac42f889aa00724143ee4fcb876e019a492cfcb1249400648b88e29f573eac1af4fff89aa38927fec1911d990f161a7815f07893fee0c38ff9869e0f127fbc385070208127fac92712493fce2e681d702c93f967f280749fe301cc00281649fdf1fbc7f6c91710dd3fae7a487e09fd301cc7f3c4a71fcb1fac42f88769fc70e54102486990d221ac491483b921a20ea426c92710993f860c58e049fbf05340854fb99f720d7a7eec4e50a9d3f6e0ab80629fb3164c31f4fd782ae094a7eac5750e410d763a483a306b93f4e0a681089fa305440864fc9820a183a455c7490e523cf43ac8fcb11553d66145837d1eb220927bec37d1efa204a41fc2731f911f563ea883e86bf0d341af4fcf923e22927e6ce5f099e3982420c37d0eb221047e5c927120d3f261d68fc18e923f027e3cfbf052120a647b88289f8b2194485c90d12153f0e3e989109f830a443ac8fbf905223dc4874fbd875a3eee3a4834d0e560d763ac835d1f7320e44844fb788c20812105c57d021d081e103839104153ed648b881a9f671f544344fb18ce2183a46ec8f711b93ebe48f87fc91f31fec09c47d78fae23e43844fad90721ff27d5c8631073247c41c4fa98fae21041be4827921a209a46bc92711ad3e9e09c837d1eb21fea7afcf5f1e793e9638d839a9f4713ac400c15700cd1f4e3e988009f430d5c3a887710e413e5e3a686851f2d3e7e0a880669f3b1d8c1e1c34f07853e6e49388aa9f3337bc2678dec9f2f12c434e4f958cea05340d982589f27176c0bc4f918e761e527c7c37d1eb221827aac4f100f23d544424f8d9c963ae40ca8eac9f1707ac7c4c0ef02f13e1e0d780828927124c240839a9f0b164c2624f8391ca3e0648288708b1b1d3c2c64f7f8a1a06f40414f7d921a2112263c49b098d3dee16d80849ef3141431e4f7780ea3dd618b86378fc6245c418423387763ce20b6c50b0a4e126c01b80b5098a004c2a880830ab2029c093816d08ba18dc11982089ee701d43e7c7e50f9e21c42544f718fce3dbe47888be9edb052408443cb879607a40bb4f6b85ce3d9a7b4c7830dad01d603580749ecb03347b24f6780da024a7b2c2d11e853d8e17980a89ec316247afc709115a3d7648f88fa90f3245443c4f5b8de61b4a7acc92710813d5e15180649eab24543f04f538052024a7a8c2ab00c93d3e3f08f4d922a1fb27a5c14507353d2648a88049e8f201c48b87ee9e8b23a446587e89e87142c04245598a5602a22abc55709e615627a0c5f50e5e1e12469c8d511a53cfe21d834f07be0f0a79ec55d0b113cee07c80129e731d4c13d839a9e6f116c3b883d89e6b10fc10e84769e671d44798c27f0d4d31261d183a918913cbe2cf81250b793cb61cf834d07e20d7214ec2af053a0e6a795c39f07ba11c2620c311060631023abc7490ead) (q (ReplayFast.packedGroup 6 0x11b418c50b38d8e1c82028c51d00a141a60c590691da5427e0a48250a1270b5415f48db921a236a41bc85f106d41f62b387209fbb41f436a48fb91f61c226cfc1a301de043a42cc68b0d2a1aea40ac8d5102920d60c28e5489df15e4864872083c31a2c369405190b2078441a805121661de484980bf0d06367c6d0851103e6029c01a80330df22012028c83503c2216484f8f1909de39c402890b28fd719ac3de40518cfa0142277c2ff059219f4777819109de01dc3f488cb11d21b4c3f5885f118613b47ee8f1b0df219342ff84a109ca31d27eeceef032213bc03b87e9119623a436987eb10be21dc3bc851100321be485d90b71fb942ee34584cd0f7a1f1c36187a50552126285bc4a70bea2bf42a28c74a13f078442c8779106a424c284865f0baa184c0de8e71059239c432f85090baa144485d90d2a11f4214449501183fa41a2471c8e3122e224a41ac1e10a2e3c5a0f0c85921a20784292909e83c3078433e81e1106a014628585112021013e0288001009d421e27285bc906b216486888350f0614847934dc189ca155a41ac1e10df207842888fdd10b243443c18dc51b8207843bc8511106a07cc05f80a7006a00cc402483590b243448438019058e13bc860908f08da01e43f488cb11d220d442d86d3063a0c64345828505c242da869c01909de184c30681810ada3f9c03c50d183c219c40f085090a22433e37c8fdca19b1f9c40e822ca197242c4685011816a4042457c90d115d432624f86c50a0d431e36390c2a18b00ac05d80a6a1871b1439050bb899a42e637c854e83c321643bc81e10a2e42e485d8faea1831e0c77c50bf805602bc054500b8baa402a85ec02b015e019240fc85f103d42ee2ea850d0cc206f430941e190b2078428b90b98f063c8a84fc7831d61421e3c18e7a9df711b411541e190b23bec0f087790cf606cc2be861683c307847d74805a0661f1a0f0cefb058e216428b8e79213e421c00c8db90cc6415c30c8511011607cc83680a7015638c401a803305c201d481987e90fc209544658915030220d440281e0a13f006403a87e90fc2232c48a8835100a421c331861909ee144404581f3016e190c718909f06320fec0f0509f9b7213e427b82e1015a00341608f37034205e20f0cdbb1b6e08442f384ef09da0c6418b846907c6119414381e11db2068484f50b789f209a41ad90b5880a0efc1604efb9df63eba835c3b109313bee42c8efb0ef2175433090298afa183277dc5251f5e3bec163851109de41ac28b8dbd1cf23bdc757807708da1fa446588e9106a1b4c18c831d0d160b8414280ab0152080c1008035205209a2835d08f1d2a063c722502986aa3fc61b3839a9df70b1c17f80dd01c23fc477d8e791dee063c8144efb858e145477d8e7d031e41aa7f8c2ff01ba13e4163908f1fe140a617f80dd01c200ac28884ef20d639e48148ef6a0d700ac28884ef0a2a3bec73e902988da01dc3f487e31196245c41a881b06320b8405681c520513ebe28b906a914b3ebc4525029844e08ac27590289fe30bfc06e80e10056144427784ed0a2e39e477b807708da1fa43f088cb122a20d4402831905c202b40e281fd1db20b041df816690b33fc442c90b38a4a3a9a858c1bd211121661638858a0c7142433c855090b3216483190b11f0f142c0658f86a1633fc428b9086a15f04cc08550ad8bc205ea84ac70f0e2e1e52831cff10a4a418a83fc4e90aad418e84a8e4490b30b1c831907f0326061423681811fe2149442c509d893e1c8242cce8b10b23ac2831c2c720c6427483f50ab80f60422854c2d50575425e48b9074a10f1494757507f9fe2149474a50639fe20b1c83f90ad031e418a83fc2c71fe213bc36a88e911961fa403b90638a4a391282fc19d20be020a42bc91710ad0ee61dc8498a0770d9c0865039a066095a7f8d03b20723fc4058851720fe3c5a81dd0391fe202c428b85112076418c83fc50b1f0d418e058906303ce3b640c68f7f1e45418e0c080b120c6029c791800d031a020c76c905f89ee05e281dd0391fe202c428b903b03e6417c835c5211e4940ee28b8ff1207202c481d905f8a161a0c2889010a077418c16380b109da425c79186d508c6239c47888bf0c02192483f4ff19fe239c416490949fe340e428b8ff1030240ec82f81e70a4239f40c48edca0bf40e428b82c71fe2060482f903b858e14440f9907520da245c418903b017e19b4055825505c241962318318a07739e48358e309fe340e481d9065038a079c2908ff0a0cb40ec81c82c720bd3fc627784ed20ca39f47f88edca0bf144483685211cfa41ac71a503ba072145c163903b017e14440f9866d20ea02ac48b82e110620c64231814d04ad40e681c9093210e40e428b82c720be0604857846d2152064c0c090ab10b23c8a857c5211df5417e82f846d210e425e1639096a0bf145c82f9087a072421c849c5211e35421e1639093030242b42369087031e064c73d88598daa03bc2ed88e702fa23c41df8859080e0d6c10550ad9cbe425600c903ea07713bc81d8e78a12740e416390930a424192849c4ef11d2232c3f480770a4239f281cc5172072424c0c0909521523c5a84ad093030240e428b909503fa42a4855cef7030a3b6284ad093030240e428b9095030a064c84f90a9816a429e2858082a13f3b648378f22a127) (ReplayFast.packedGroup 6 0x3c5c867c2e71ea5413e0eb88ed1fe700240484fe985ce1ba27c2c4df098d0ab6161834885370a6c156839a9e7b14bc01b80a69e5f1bbc16182c91e0a125c152834106920b8417980cf1d5201cc7158f2b803a1f847a68f66924f14b4486491f8062247624d80129233096c44449178a2202f4053803722292456288851f0a463c5c78f8663121b17547ec490585923c143ee85110a3a14842928f171e3e3aa40f9803705e602b2481c015226913be1ab84ee920301ac7f448ff80323dca47ec7551e5d23ee289912686bb1cac1ae48f7859a45e2478c67d219d23b60378ff291ab14b47c2469d8e9a1a721e3c34f078d16263a7858891971d3c79e475b8e921d6a3acc7490eb1162e3a7858a8f3f1d2c3cf416b80de05aa0b1c06f02c505a6037816882cf01bc0b3416580de059204ac06d01290d861a68360811f01b4047409780da025a048c06d0121231621d8f2a80e701ac039407780d601da03cc06b00f1222e0cd90e690d700c4827485590d6215240bc86b102d200e435880290bf24344454821921a20823e8c85f0fa1217642f885c9017217c40547f790be1fda442c9171109002e48b800a8ba723542e948b391aa22ca454c8d51151203e46a880e84b723dc12d488391ee220a45bc91f11f51f2e48f87ca9143247c48e484f923e213a406c91f101903ae49380ea9023249c408485b9196216a3b4c8f10ed11f3648287cc90fb241443e4849922a2122421c91510851f2648a87c8913f2454476489d922a23123b4c9190ed11c264818708911b2404384488b91fa1c22444c8ff0e11174e45b85d28acb22842b24885913e1592424c89d0ac913c644584f0908f22242784845911a13c2421c88509e10df6424837c9047211c1be4821908a0df23fcc84306f9096e411825a8f97208412d40eb8ff203aa005c7cb00151f463e8800a8f9b1f3400547c98f92002a7a9c51f00da3d4a265c49b0995130e24d84c28f4f1d443d3456b893a15aa798c7531e611a9e3a986a69e5b1cd479644c989361322262c49b09891a2624f86888b3f1d542cf50c58a5643128bcc0bd05e6079c05584ff05751f7678287dd227a39ca3f1c56d0c1d1f763f18f171e0a1f748bbc0bd22eb00dc2978f62919323c446447dd8fc63c5c78291210fb945ce16682baa2bb138403147dd9e0a1f8c78b8ea922ba060424d8da91b4a1f740778f9303d20794009803b22e30e6c0a5916f86ce04228b6cfed0fb545ae1668266a2d31a7c39051678df61f128b0c2a504cd1f767548f050fc63c5c8ae87dd1da544262ec91088fbb19d40a6857d1c56007403587dd099a16dc2c98f1f224b075c2e68887812221c63f787ed922e221c27847dd9c56005400e806b0fba01d43f0891509be1fb42db80910b2644923eece2b002a007403582c322c224143ee8871209645962549163850a45328b0c7f1111202440b084f0a2bb06cc890806b1c56007400a80730fc224543f68091038a45748378ed2a2bf36a46d282c304ca099c3a0869107ae1c828aec06b1c56007400a80730fc224543f68091038a075c8ae5121819e1384890515d9e3e175433191598a5a3f623f1cf05227a39cc3f191591d51456e27984fd0c1d456605e8da91b4a06cc24b867b0df6096412a81f103da0a740ac834705ea406a8abc2f5073523ce46588f2a2ab04cc2dc5151858645428a9c2cd22a30bcc15c82bb09fe1b1c1ec80aaa03b14c42ea866320391f8e78291490fc521be17086e68fc73c146d18da71c5600542688093054a245c3f1886f00ea12a48a7c2c3229b1a2c133408781921434043514b892244ea8a4c0cf09d64482049c02900da1f6c3f7887b0092012c0488093096a045c22482732269451e3b782bea28b01b43ed87ef0092024409981c504a144ee016913aa2871a2c8a0c285227f1a5435e513d819214340db808785a2021a830c0c320c144ee017839aa2731ac4133513789d638aa89ad04b00920eac7ac513389523e0c36950618a1a4182898c4d11c5544be2b6912ca253133c00c91290a791f7e42f87dea25b160409985b6a25706847c95129912643cc039512789a614f2892c1d71e3d23a646588e90da1448e17082baa243055c1588068a23f142433b8554a23b1e0c300511b8046412a88cc4e50b75445e23187c4a22b147478b4f5d86fa1c247ae8842a2270aa41cd5111899a16f2887c7390f2944360fb839aa2171e0c79451098bae1c827d7c51d1f5d441e40c822aa20b13ac031510385660e6a880c39b0566053c0304835a202063c41a51019cc20624760484b86fa21ac42550ff826616f2403c917100d43f636282c09f6b08b445dcfb5117508ce2de86c304661ae287dc6c30d821a1c35350f98de6014287bd0f71cba39440c38e74a1ef43dc0c181911da943de779818b1d7943d63ed90f3922e1f8a878c6770a9d43be6d58dad073543b6332854e9e6f0d5c79b48bf917e23c443950eb8baa183a874c00d014d439e0f3906ea1cb1e0c36a50e3817e43863418dc0a1bf1a2c13450dd85f60e6a86dc02b00c113be309860f0ede1cec27750bb88a642ec10643d986ae11641ec50d9a1b2063c0c281931cad436686c8195031a393286cce6303123b0a86bc0b51efd43560fe8f889fbb13b43c18fdca1a71de420450d190620c72860c35707b142ee1c28498a0eb245c3bc9074a16f))) (q (ReplayFast.packedGroup 6 0x118c14286450da61a2c24d8da51b520bec17c918904d2004c07e8252873b213c431431585363aa442487dd1e3a0c540f38ed303160e743f0807690930b248a88f04873b1f7478e806b23550c5614d8ea90fba3c7403591c11e0a0b241ce905b1c5641b401580b7029214c4052806300c23c7c17082850b8246a442288e1105e23cc36a83150dd21de423187970d6e1efa1cec7dd1e3a0a6c1ce48178b0212ea1cec7e90c8a1f8475491c11e0a0b2403582111b46369c36a86d30ef61dfc8d4906d1c5646ec40b82e1015a46ac1ce48178fd223cc81087e10dd21b9c18b83190d0a0a24143844108e6219446d885f10421a742b785c301ce1614424439d9da63aa403587e1235221e43f488f3042236946d18da71b52003400d8037006600d478b88430b7e170c2e085eb02f205fc78f8243121a190c342879708b61c2445b86e90736205c48482e5073a077c3ac8beca3771f843f488f3204242346d18da723760b8437486e7062e0c643428289088211cc42188650b86217a8d4c5312351470603580bd22a246f48df80790302062c7698f8909fa0bcc05551bf817a0054715802b235946f684682f3237702ac2988f1f2373170444751b78a5e00dc17080aca2a302f447b91508537149414d51b5a0b638ac0678149038a01ac6d28da900f200141518061001a04ac01791b51da607a40cd9170a36b171c0b291b3901213c289cc5c702cd3e3e0cd9178922b02547b383170632009c012843f074a3e3c23947c3892e095214dc7dd1e3a01ac3e181c522720a6c78282c905ce01dc04a87ef20021fb42f986d4853744e40e28da51b5224540c0818b1da607ac0f481e501de3c7c2e091af20b638ac0678149053601840179170a35f06040358da51b520b0c8b882ef0576140c009801b110d245689c806b234a445447089150da646663459195854645aa8a5c8f30dcd44e603587e1222b44548d58ed2a22b07ac8d44915819e36946d482c30546125c48a9199067d1f0e3ee8f1d00d6368c6d387c31e0a0b24173911500ea01dc00081811ece41a43f78f1f0b821fb288ac2e705921fa43f091150c8a40844798f4d0daa0c5c18c8fe90dce3d9c04a877b04ea10fc1d2879f004a208449547c38d021f0a84fcf890a0a01ac161909f1c560aec00e82e110e23d9a84fc0cf1b4a36a41518149049e11fc8ca491585860a8c1a4913900d11f0e3ee8f1d22963c5c48a87c3093636946d4909f234a062c76980ef02ee004c1e9803900760e6c8c4849104a51f0e3f487e10fca19144799003235e1b4c36a868b0ef2125c12a8253019e04cc7158015003a011c0248285099a1bec35e87c323631a543cb86e2a35f0b0c84f8e2b003a3d347b382e10576141427f806b1fb246a248ad14b1e2e060448a9121234946b60a482a300c124563ee87e11e3a01ac48a51ab8b8e210a8d4cf1f231b1704421514b8fba3c748a591a9231a01ac161909f234a062c8348ed31e3e03bc2e087ed02f21fbc2829123a2463d4a8d4d14b00d61f8442185bf234f171c8d0cf891da5452e6d28da9030246848d280cf02920a8c12b806108fe452a8d2ce2b2347005403951a180d61f8448ac8430b8e066c769490d8dc612ec3cb85810c811f7648689150fb9243648691a10de63c128d0c7dd122e46762928ea8921b1f744868915922a3aa48c8c1f3230d245629287dc921b1f7448a8ea9122e3c14028890d0cc6461a486c7dd0a2224348c3c5211e3d245648a87dca0eb0a741a347dd8cea46748c891870fba06cc83a8ea9017a07b40f886ef1b4a36a424b829d04b20d1c17a9188a33f416c8cdd1491c5541d68ce91870fba1bbc0d98da51b52125c8cd8497038a01ac6d28da91c56465c82d87ef05860a941a0845d05de41d476987ed04ca17341b38f1f03de0e6a83ac1eb03ca20143c39074a33b461c3ee81b30dde36946d486f31e0a125c8ce8ea9017a07c40f6829d05e60d1a8cec7e11e9a07146d28da9232e466e06782b104b20d1c8ccc12102aa1174177839aa32f38ac8c5c01d0121461e3ee81b3230e19ec8c55195819e093c8a58060a3270b2482d51919e0a463e1649134a31b416c84f8e2aa3171bbc6d28da90de63c1424b825504a6033c715905b05860a941a082f105de462609f814b0735461e33a87dd0de61f740d99186a13f033c84f51879e0a1f847a687e520061bbc24b825504a602f406781331d5238ac00a801d1ece011c1708285230b0b341a050758f4e1f12482c01d1ecd1f766d28da9120a41d475487dd230a416c71580b70292436c14b901b076e3e528c2c7dd20ea3aa40f38ed303e63c7c2e687e1201701ac42147dd8cea41d4754890503661f7482d8e2b016e427a3eed0751d521f7448281b30fd2191484685e700d6084436a86d30ef21cb48c182e120163e4c2ed800d0c2613cc056518391e6408418c83170dd211041d2875f08e621a64348784a0173b4c170900b1e3e46062e6888ea2ff14bc01b80aca0171754298864320163cdc8bec4f9058141d6482913520ea07143ee87e11e9a45ee1738094a2f303bc0855075920a1f7483a8f1f222a44d600c8074a0eb06cc48287dd0baa198c17390750c861e5c7f488ef11ea43cc3fb90e780ea00047b3507589e6439c80590750fdd449e1558066a22b1f847a687e911e601ac1738fe9012a18b442150e78a5a) (q (ReplayFast.packedGroup 6 0x6c46a8f1f03a6148c00e8e2b003201cc3f08f4d012a0b9c782924d85623e7a8bcc1a722f1492e031806705460372924c1410735482e00c849b028a3bc46d28da9241615f4039818103063b4c2ed80ef1f1205f4087810b002611641b38143248f00ec1cd520b828a3bc43f08f4d24863c7c296920b0cba164c31f81c5248b149404852438a46074c048523781de465e2be81510215457e2c7856aa26305147788e731b4a36a491b801924823b4c2ed91970fde43cc7f6807505860b240778f0502fa0f4c152915f04ca099c24e83670d16004c254913b2261465e91b80290a3e465a920c0290a3e07240c1923f812248f67a78072a46f39cc014851f028a3bc40c09236a47715e42b55137a26e39ca91bc01900e61f847a69237012144de89b923989be3c5a8d0c01d00911f3e3e78072a26f133428f8029226e465c3f790f31fda006425480750d160b0c16491611e09465e0a28ef1241602440e281c9234144de89b81810a3e0514778803f234a1f847a69197246f07240d38ed2a46b0aec15f827908ae0bf2919c6a3099148c6296922f9e3e0b9c914522da43e3d4a915c2ef057548a629181d70129489e0778012a44b04243a1810aa44707cc298906ca44315f4088521f8fde48768798074a437118c18e52198fda231a90bc5e507ae05f290ac5231209484e14e86c0a4230a14025520f8fc248367a6829aa41717542ed8f1f1da647c629191f0a4131a7c344520781e215aa902c5810969480e8eb8048a4030b0c03a51ff8bc61c828fec51d00d603bc76991fb8316171c8fcc07323ef210c3f051f583ce0c528f9c7df223547c60eb8090a3df15b42c085b6a3db3d3c7a951eb91da3b4a8f4c6810f8d479e34091e58f8e1f148f1c76b0f4d4786054822f0159477e22d87710f4d477624d806b09be235478f85212371476e46e8822a3b3029c019839a8537149414d51d7a2da129a8eac0e302d1474e2e381689e9717042ff415582aa3d2a8e8d08d00e5473e3f08072a39b21e443651cb8b2e04c28cec45721811f767158f2b23490ab68798072828b051473982ad0fba02c48ce4849899a41a2156c1451ce60ab44248ea8a3930aa41de51c7829a46be34085bca34f1dd41ec42ad855a07140a28e730fba030c715918b0fde01b48d391af0fd947161cd91c1824e46fe09580128fbb05143ee8e72a37b3d3404851bb90e2462a8dac8090fe602428d7c5c70b823b4c0f58f1ea34f05147398f1d233f14340db9088a3370034031519185c23d9a8c1c031002541a62c984c2a0bf45b4254490d89a2129a156c2ad1d520514739884981621f764248914855b0ab40a28e730de63c14064849710921a0412a4585917217fa156c2ad20d23c143ee85851219221689d80608b0b0b9c0a28e730422368c6d380c31c560a6c3f787f52002408447986d50da60c6418b86e70dd21dec3bf868508820e94239828710ca236c42f88210d3a15bc2e180e70b0a2212486c7dd20d20ab40a28e730422243476980ef20bd245616a8080921b3c14173806d1b46369c2e387ed0fde20c448a47dda0d23c14156806d028a39cc48680c31c560a6c3f781af0fba13dc8d387eca22b0b440405069828a39cc797c0c9092e1bec16d82a50691245e0d78080921b051473982c3010221260a281af1ce50ab60a28e7304223c74830850d036e38ac15682e705361fbc3fa90010fba1bcc36a86d30e5a460a3eec2c301110ab60a28e73036e3c14064867b0f850a6e00e8f6a828b051414d85210a4a3c7c0f98ea885370a6c0a286f30a4a3c1448b8ea8828b051414d87dd1e3a1bcc782890d0fc20ab4754884903ce3b4c0c591bf00f10ab648687e105361bcc7828497028a071437787dd1e3a0ab40c58ed303d607a40f280ef1e3e17048d7919e855b46948da80cf05620ab2486c1450fba3c740359114900b1a042dd44bf916e236218ac19b1f1105163ee8f1d05360c540358da51b521bcc7828497028a02f48de91bf00f206040c5824f1da63e2427e80a7015600d417b9188828b0a6c3798f05092e1f7478e8315028a416c71580cf0292093c0c08076828b1fa43228ea905361bcc78284970fba3c7418a86ef00d605148c888050dae1a2c25f8e2b00620ac44868f1705c2470225fc7e1211a1bbc03590691e2e223c2df85c11e3e19bc31f84bf09821ae2402c6f31e0a1de48cd87e1211a1bbc03590691e2e00ec01c888f1b4a36a42e08f1f0cde20120a2c7e90c8a3aa414d86f31e0a125c3ee8f1d062a1bbc0358da51b523cbc36b868b232246ec71580cf0562243417091c11e2e138c03484c702aa051435191c385e20e6a8e0c7e110f21fa44798029108616fc2e08f1f0cde190c31f87970b021bb425a8695099a1af28ddc7e1211a01ac8348f17111e16fc2e08f1f0cde3f628c8c29b0de63c148cd84ff05361f847a68ea90de63c148a8c905213f0b848b94f2f85361bcc3ee8f1d211a3c1424b86ef00d6223c3bc85c11e5e3c7a834cf4d120a1b7401f9197003a21e403584bb1086160431585bf0d0218fc78f4f2f8cde1f1a486c0cf05620d1a18ac6ef05860b244248f051d52125c1528349019e38ac00a8f2f0302062c8348ed31e3e170484f429b85363aa418a9191062a0a6c75489171e0a14448368e2b0a423c7c3378051006e02b4170884920b61fa481083170632) (ReplayFast.packedGroup 6 0x46ec918c525231546ee0a28ef1039246ec76950af8ada42ba917d08906d546ee1b581a3028a3bc40e281d31f12178478f4887a3760dac75488871da6420e0d19088910f01b44438f1f0a46173443881451de207244438f1f21063c7432685cd0a46490c00d80090052492c78b8807118e138493d86311e0a160491884c4a107221c78f836b037a420c3f7880711da038c8cb508386d63dfc0628f05245e221e9478f170a3e00a48418f1d0b8e051477881c900da221a94bc4a7095212d425b85710d0a3d82938c4eb00d146ee1b5814524e23aa40368e2b028a3bc400e91bb1e3e148c92187ef0b9a1fb28ddc36b028a46ec938ced3034649c28ddcea91c56051477881c921063c742e3806d0a4a46ea841d08306d54a562e387eca107175484152938a62080c83952918c62160426248bf917e129a947c0310936138446a4f6b8a4a3daa946c50d0356020a45fc8bf1e954a2e1d18758a513184c307873b0eda1c82943c037250b126c26f88d4a50715b4253528191a6223293fc45902f949c60419271011149ee1b580c524f6021293ecf6f09e149ee168836aa4f31b1c2835277838a025293ac6e724e723cc3fa527185a2037a937c1c9231549b61688088a4d703147bd52698a421b9a933c65d0c1949961019076a4c70a7c881524982b649222c2c5c7249619347a48584a4c314844215157814e455c05451dd9016492a2c5c4a114590dae8ee836b0b163aa491cc02b23fb0aac7cf51dd89d60daa86ec2f921b946a610082030735455e22e91569e9719347a55181834e39ce077817c9b471f6c87991a28b37166c2b5436b9c560dac2c58ea91b4600dc78b84d12351368e7398e2b002a0514778836b032201cc84691811b4603bc8ee891d1e2d47768d4836a9b470dac91c8e2b0b163aa46d180371e2e13448fe4da39ce600540a28ef1032201cc8468da3230313448ee8f169b47179c0a281c31da639cc00a8ef1032201cc3f3881d0fca3e043f08f49094e47f44c3856d1e2e235478f81451de219340e5924b0452038c857436ba47238ac2c58ea91ce605147788da51b523c746d18f170a5e00dc26284c70b2e16448c0818103063b4c2ed857d01de3e240fd869f0d460e6c0a9811106d6485c39051819e3a15f478e8e7300d6162c7548e2b2472368c78b80370a5e131424d88d51e3e0054039908d23023b4c2ed84c70d46165c6d28da9034e03bc7c4810f03f63fc292fc7970f894606290918090ab2154384524b839617340b24da389a2368a6d3c6730c19368e78e858b1d5239cc6d28da91b463b4c2ed8da7030215f40778f89021605f408781fb03ee054c1b9839b006a004c24e849f09ea1c843b786149b4f008c00a890100e615b43f29003009204cc8bc4da39ce6008c00a81451de201ac6d18da70306240403987e10fca423443c90031f02012425481350e66491434691a524aa146c4475239a49648e281dc1532075496625b84b90a361622925c4cd249646a67158e73002a0514778819100e61f948018023009204cc25789010ada1f8443c908d0b163aa40358da51b5249142c091fd01de04341b392591e3e14c40fe85e10c8e05fc8d4845b24bb00cc92dc0350735496628d91b8a35338ac7398015028a3bc40c880730fca400c02481330fc2162c754806b026205fc92c8f0501c243e48d480a6a4b3162c7548da51b521f7417a801309f602b28fece73028a3bc400a819100e61f948018023009204cc480856d0bce070c8fe810aa4af0f4c0bf510d83f64432925d24b247149562e785d124a715cc454888ca49738ac78e81451de239cc2c58ea91b4a36a4925818103063b4c2ed80ef1f1215f40fd81f70216054c2d9839b0c1e00d4928c4f50025492e7398023099a00540a28ef100d6368c6d380730fc21f94846887920063e040248135120212a4399868d248a15748d285730a36228c3eb85cb111d491628e84b4a34b15742c485731f9e22b2898c5930a5a178492847dd87a60e6a2c5ce73028a3bc48988f1d03221f7478b84df0116162c8d2803102a2492a2c5ce73028a3bc48988f1d03221f7478b84df0936368c6d387e10fce3d3444e881d1ede491401888d51e3e148c0e9864d0b82490c3188633012a08a411585ff004e009422583a70aba212c45a858aa48b1f849228f4d028a3bc43ee8f171c5600749218f1f0a5a17842c9852501220714928c6670c7d49167a48f4d1ce6051477891311e3a064476985c7039205940049244a36b171c0e491b502c92bc60a7913a8fbb39cc00c87dd0052147c73981451de244c478e8191248201cc76987e10fca3d347c080912486071478f85e115e203bc7c4817f24a215b408384ad0d160aac134525182a203bc086808b028a36946d4924b06ce0f4c89d4af1828a3bc473991311e3a00a40c880730fc23d34921851f012207440e68f530fca400c43c87dd0116368c6d38e2b01b21344578856d1201493e0a9814307352bc625a84b70092493c57847dd9ce6051477891311e3a064426680290a3e05147788da31b4e006448080730fc21f942758f4d10f2400c71587dd0122490c25a84b7009207340e8924f919609dc09b920b909622d289bc1c501211fce9218229103a1fca898ce7322623c5c905801d1c56051477891370302060c91b8ed2a26f39cc89b91311e2e0514778849b2416)))) (q (q (ReplayFast.packedGroup 6 0x97c15f48ed9e8e23b29a1d13b00cd4d062cf84bd897a16f299fc49b251e235401b80d6a67b145c421533b8dee14fa8dec01d237a1f8299cc2c90de61b5299bc1c50c7d4cd601b88d4a66706c42478252a663030c031532f9ee217fa996c5c10a2a1fb230bc029096d184630884f70c2d4cae0c182c900ed4ca62858552a64f006495553258a561542816d02d00f14c8e01484b4a6432174461531f8d02123c12c531da00a14fa98dc015003a2414048904b0092112408a830104e6240a98cc4cf22c14c5e0a7931586ca0422989c4f926230f3415f530f804612d2986c5c700de482a985d009094d4c260c59307803201ca15bc00d0bb606ac283817d056e0222982c0ef26070f340be413b86c23eb409d53018e4e1d5a97fc115043604f297ec235013a083297dc2e1003602b297cc4cf0a754bde28681b70c1d4bd63958758a5e7113c86052f1806e14bc05452ef8e5e0e9c976c3f506bd4bae01884c50b52018a7e1c72902723f0c3ac52e9888211ca973c43f08e54b9639492b8a5c705bc1ec52e1887e4b7e1d4875925bb3f1423952db8d0216e296cc6f711f54b5e28c853d245e3d9a892c06d22494b563258538a2a723dc8a952d39e3a23ea968c2cd0a0a176c2ec82bb057e0bc486052cf88c21e9a966c60f0c2e16fc3bc92cb9086238436a52c9826a4692963d003215d4a5e01185c1252d49fe93f8f88a58b008c00b87db10f6224c02484b50a7604d4327822100e624043f291a51f021ccc25452c3817a07cc12b52c18baa3c5a95fc1a1257b176c30752bb8a0a183a95cc7591f8a11c295bc1bd01114ad60c08600a5671784958c1a31f114abe956900522c14ab600a92ab832201ca954d0d50a754a9e8de87d89f17066c7c552a5817a079c12852a38f9a1f92950c53103e6029a94cc1eb04a94a4e8de8890a45f1fdc44d520b908622428ddc8911e9a462a8d9c1c901214586328853aa1ab1f7c44d4f1d90fa225278bc5310c7d3bc644c853c9da71b4c7a280749d53401403a4e2ba41616226d4cf4d105d0dae7a68b3e828b0034033408f8bc2083203fc36b011e38ac03f8181028a3bc484482d5122a13d427c850d05760afc78e8457030e3b4c077801300a646ea424c0c52229023e03f836b028a3bc486a84f50a1a3c740c38ed301de023c2688f171092369601b8012909301fc0c081451de20dac86a850d1e3a061c76980ef242e023c2688f17099a13dc7c4817d08b213cc6d28da91d5200ec01c839b041a054c424810b244a1a7c2bb87209d534a1426285970419023e03f8181028a3bc41b590d50a1a3c7427b81871da63e240e280ef09f213d401f82d5122a0aec00982e1013a006c75480df011e3fbc1b582db002e12a43459160a30f0b5448a82bb0026027413e812b0079452e7f684a6a1ab01fc0c0922e9e0b005c28f84d1231620267f784a880ff01fc7828037093620249138ed29e3f054c085480980de0dac03f8f0525323c7c27c80370936424c00983bf01c605a44049285230e13c2839d14b10893c16839807f06d64a4c78290f9253213d427b84f91e3e245416a909305760efc04e809b1f12004c76980e300de46cc0b44f1f86d6143478e84f720e601fc2e385c11da6435478f5299a0e648ba949d07300fe0dac85fc0b3222941ce0a28ef106d601fc85f852f037a3c740d18ed30b8e00dc8398f1f0396193403784df098a160429091dda43218c2883c151220944063b790c0a17f0dac16a836b00fe441c71580af00563c5c04284f506d606f478e90731e3e146c0d18ed30b8e01bc0a28ef10026223c07191dca0e70dac16a8da91b4a01fc94c836b252614c48398201217e02bc015808509ea440401582791e76436a94cc07f250e4a6294fc01301fa09aa8f5c0b305a247aa94dc7df009547368e684a8a533441c715527b8cce16e293cc201014d441e1b582d500fe0dac8838f05016647ae1798085237f13e415d51079e2e43e42688023002e0dac0de8f1d03463b4c2e3806f0fda210c3ed886d22ca012a443c5df24f121ae322884480ff0dac0a28ef11d52221c2868f1d24f601fc3f78807210a441c4358f1f1e9615b40a8810b01c603bc8f5486ba20e49ec44384f709ea21ac76980ef1f1205f422c8151237736946d4810906ce44ec009486b80fe1fbc93d8ea906d6221c2868f1d00da171c435510780fe1fbc93d8ea906d6221c2868f1d00da068c76985c7220e3c7c29187eca20f01b4435c86b1e2e147c3f6407f86d6221c27b84f5028a01fc76981a301de3e240be8459253246fc1064b3f80524a8203fd27b1d5246ec1b588870a1a3c740a28ef102ba4a7c94c8f1f040e1934921922925360024062807f11da3c1459f8f490606441a950c51f01214a7e754836b110e49ec03e9299253705147788f1f2486006c0148f1722bb05448ae5299a536221c93d8ea92376024428f9298a537221c93d8ea900524a664358f16a4f70dac44384f709e63aa40a28e2b003a49ec3f787f11fda400c94c8ed3034603bc7c4817d08b242bc26684d11e2e4a6c106812b253b165c262529b89ee03bc1b581a302fa3e2422c81f9253542be00b84a7215e012294dcda51b52164c94284df00760e6c0a986670b754a5e2e285c3002e134425a8049022e4a5a94cd27b0fde3aa41b588870a1a3c742e3806d0a4a1fb293dcea91c56) (q (ReplayFast.packedGroup 6 0x4d62a77c5932039535e28a94d69fe3530c7f854ed803a490aa75c67109dd53a62e08600923717243eb891b0f09427624e909c82db13640b654e78a1a42c2a72c1a329c703bc85754e183464042a6fc68b1eb5537628b94db8de214f2a6cc5c10a36210a7c5c5e11f154af62e08602a523148c94851bb8a3246ec8b051a78a1a4af20bac175234d535e327853aa9ab1bf4878532389a24c8a466c1d30a4619342e088cca9a703bc0bf54d18dfa035aa67c51922c153362918090a5374a6c43b54cb8a521552a64c67f0aad49862e092608fe7074c3f954438a52510a9f2c64b267a22e49f254c781de05daa62c67f04a1530e24d803b002553062ca863ea1ef1d8c3c247358e6a0d7a86cd0d921ed52fe31193baa97b1c9ca5dc3ad0eb152e61ff835ea96f0ebc9bd54b5875a1d6aa48c447292152ce22994b1825a083aa57c11702713e764268f9ca5731cac95c54ad808a0a42a55c861109a219441d835f0e020f0aa54c7250eb1529e398835ea94b1cac1af54a382420812a50c75f0f3d527e28c91bda37a468aa4ec8d30cb1526e3ac878529332284484543f8a4a50faa05d22f24514b7e39292de9fd7171ca058feb00ed525e2b684aca92b1e4430954938ece1e7a6d1c015003a368c02554918ece189c3cf548f804a009c410548d8556035aa45d0910fcd5226413828aa90f3fd44125485929e004a7a1c0c71e85520e2be85b68c6f0c7431b8076a90309fc17e547f8f4a07d432148cd919a18c28cbc145232d36a604a8da9063151f60c88076a8f70d8c1538264a8f319243215477862e0e9418c547583560222a39c0af220d018603186b700c151c614c86a305054c0e2ed9302a8df08d4a36c57d0b7951ae3c98720a8bf1754294945ea093176c0d69048a8d301141135467817e418a992c671264951961cd90dd07920ae20b2c3cd02ed0396072811502c94c160d29304a747007c9d15463803e011aa30c36305520992a2fc65f0c85517605f9324a8b7068c041545985360b9ca2a5457a41a22429c1c523270551566d48316a8a70704286944aa8a3142c0658082a89f194429f544d85be02128eac3bf23a9512e16f8088a8931de42318436a88f1e1c390541f8046134ca0f54458a5e00dc79e84c5038a160431854438cda1542a0fd41f11f5510616182baa0d314b4834543fa8563d9aa1ec593276550ee0188064a8730f4c15c5437877e424aa1ad08f0c0150ce2818012a863482c29c533589364cd2a17c025039a0242a16c15100d14a9e9538048a8571fd4a14c8f30dd1509e28e93d8a84b14947b354238a4e137401884c6919b23343fb8090a7b7149c9ed54218a32007429e941fa1aa012aa0ec4d311f6435488d4f759eea01daa0dc1b104b15066061891683cb03cc0f28178a82f0b5c0da8080a82b064c77d541386da0992a08c2d30575503e0d29010a81b0a5c132540b83160592a04cf7100ed501e15180cf06915016056823b0151500e0f98593015a132c32082e10d2a1e5c37554018c964ffe28a853ea58b144c96253fd87460d82816c78320594fee13a93f6a7f30db413453f78d0a1a729fac1d326f14fce0e8918aa7e3145c378853ea7df0f3415e53df8a3e4f7a896c7e520061f8443c80230a3a012489684b4a7db145c29e53eb92561e7a975c46d0639474627380c70a4e4bac8e853e98b8e061c0b253e7832619349f2c5c122394f8e00b84d5094d4f8600c84a6a523170444e8f4d0c9a490c0e9801b25214f7e43c8f4d00524c8c0488581266d43c628490f0a7bb149c33893db89b215429ecc023096d4f5e32f8550a7ab0b2403a47e383021f8a9e9c50911e14f460538257006600d481948e991d221d29e6c66509ca4f329e7c67d0aad4f3637c8556a79719f42de53c98cfa15428e8c50b09ba031c2a848c38c02474446153c781aa155a9e2c5e10b324f0e07b856aa78307cc79e53bf9fd601ca997c191265e01da9dec3a102714eee08e88caa77300549d55233807648ca923c039248d4af60d592bca76f413c3f053b585aa09aa8aac58122a94da63779368a7671754296863ca763135400e85190fc21f947a690031ece02440259375022a112413993af87563e9a9d6c189209d4eae00e851925534aa402453a989ce05442de53a791fa16d29d2c02309a201229d1c0211f514e86145939f9f7e1d629cec6fd0a9d4bd61b0883925e94e6e2ae8572a5eb242497a5201a1e648029ccc329057521061438840a72f007428c918b20264dd29cac183260d4e4e01b852f09894e4626a853aa71f137c361538d8a2e1bd429e538b9e3a14f29c4c581270f147c99153858a3214ea9c1c1d723154e0616a8084a6ff14ac053537d837e04429bdc7290eb14de600e92a70095082e1aa835904154dde3c687c6824706e4219411f8246047c009537589aa005c02453738a323d9a9b8c01d004634b29b7c1b926db1e44308536b90da129a827cf491e9a148c8275369a1e6224c29e53678eaa16e29b2c01d005237b23e7c0190f9d04a60948012a6c715f430853618af64422467cff5119d4d7e014851f012d4d7628c853ca5171cac945535b89d616ea9acc0191fca129a9abc5130a794d5628c8e9ea6a700a400e8e20a6a30074025534f831201da9a6c039098d4d2e00e92d6a69303b4084534780464b5a778c31900a2408477853458d72) (ReplayFast.packedGroup 6 0x22e440594e71c6e19340c393e72b2244e403f8779077e10d616f836d037610d2affcfaf1dee3c9476c806f039617343f68843111e206c45c880b29ce3c8c326818727ce564489c822b00fe1de41df846305be10be1b6842eabfb57ec2688e191c721bccafb92512bf238daafdcef71e4a1bccafb8f2324a257e603f82c7206d49460d182df2896020427b92b101324942afbc50d03564222afac1870bfd161608881090ada038c2c255f39c4613447855361a6c219cc3c3878d1faa469a928c0ef24a13e4e09080f31f2557c66f784d11cf157be169807eabdb22e49f350bd855642f2af1d1fd09aa133caf192391f32568c71086f729c2382c28b95e92bd7422c71955e980de171ca2795e7a67a2242af2c2df2825444e14c9112a8f3224c47793f10dd21e5ca3c55e3899e13548fe92391f32568c7108e350dee4ffc44895e32bb6382aaf1c6f727fe22648108893200206a416a8e29058e4bac8b18f5aabc3176c30a5239899a48e2aedc06f2b31574e1e682d3057147f601b95d323fa559494295daab7b15f4ade55bbab76183aaefc6450dad576603795d8abbb072c2e68630ab8302b417095c0abb714bc26680372b8f571c2625313abb60c7281bd3e70f0640da0d4c2d703524c4c04455dba00220c2aecc5cd20e5575e07781a30215575607781a5021147762e0864d23b94d8628681ab0ce64d82ab2c52f099a00dc263869f0d2a13140708e611cd63cf497886f3025a0b8417d90dd250a164474082090a421b9c47788f5200220dc154956505860b1c03f954d06c61b1cae5826caacb1b5418c877908c611b403f82d306c65592932c39b21ba4992acbc06f2b2d534e2f094d2aba714bc2668037098e1a5426284d523fa56fcae8d2852b8f165cae355cf8ce6469aae3c2d52b8e437415495cd86ce0992ae3c03709360b54ae38012ab971a4c39055c988b20822adfc03701c237a46f392f10de6145c94282e12b7e37ca8fec4cd006e47f2ae3d17f0572571622c81730411570e0d194c69df7064c32693e711763beaae0c3190dce227c41755bf8dce55849ff55bda6c2183c3c99108ab774d843c69108a6c3184c9b08610a303176c8c055b9805640baadbc35504d556d6150836704d9484600d921104cd56ce0c781951df956c6a6981c2ab5f00640c595af1ee201e293cc03324f156be2e3818b0c01455e01a9156ab5b1d4c3aa8037099556ae0f3817a9fcf3f9c03c55a98b8e170470850db8292436aad3c0192b4b3aa429e55a389aa133c70b55a1806608042ca80ed028604c2acfc753099556760c88f4aab3714749875543aa86535aaccc5152b2f1734421559582660a140275593aafa3832ac8c6012b1f171c2e08ee0ab1b17340e58166ab170d641ab817cab13049c0908108ab0f133c29e5585899e4d5aac1c4fd23e9545e6b9951700fd402637a9008aa2f0064a8b548b80f2522c20250e98342079c8748f92a8bb133433f945cab031994321557f8bb64c12abec0ef034a0db4087557b8bca47faabccf81112a4e328cec2bf233a0aeaabbc36721b955d60fe906ea7ff193c9ff50098a2e14fa2a0c4a7201215020b2c1b103ce0592ab9c8932801545e1629517291601d2ab8c36d04d555be0f494c322e155b698e8072aad714c40f980aaaad300d405451d9a0364762ab3c755025a0e6aab2c42f02de10daab1c7530d75558644f8890aabf0064267954326ad5576254955ba01253caaacc36d04d9555e9939005289d52ae1f294aaa05b0b2c816413b874204ea892c52322494b961d492e4a36b061c8da555580de46aa873c51921cd3fae0c58feaa7eb148c9fa42b78a1a0ada98cc51326313f0e1d78fc2a5c31c949704585830e16127f4c6f31fd140f6035903caaa713a47ab551985965462991c51f264552e639694b8a8ff19bca3f55518e4e1d629a7c2cb269d454e05e9152a5fb117497e40eb86a603aa12dc35104b51f2e1a887ca86bb0d341ae54a587465292aa7c4412941185e28f8616a927111ca4953fd8e564ff2aa6c2d326214dbe33d936ea2bf17748af50518a62414295bc50d256d552e36286889e8f3d1c0b55549834a531aaa3d5430a79551601884dd1ead550e80484a8aa8313ac3615237834e48daa9fc4592a7b0484106551f8062547aa9dc45105f954e637986e6aa6f0aac03455358b8218c2a99c6cb0dcd54c636f8632aa5f00c4913552da60a0f341678505057d54ae33f814d01aa0942a94c54f0cfe035aa91c18b2a454c560a99314aa2f0b14a8b5527833607a4a63844f04a5235624d88d4aa4b05247c7552386a60d3c8e952a386a60d4400c92a3260d54860f4847f04a9489e24d922682cb03bc0b2551f89c23e7a3f1d3e10fc64c1aa8ec1b30c21546e28c806d06a60d4400e84d5002e14f43e8889aa0df069c8375519869e0d340ca87830815545e1a7834d031e11b4202551580464dd2a89c51309a64f62992c5092649499e2ea92668797067c1e55511859e0f2417882b8aa1f0f2415e44ef8a1214a432f84ee9eaf034c7ab53dd8a124f7292bc5e124ad543629490f0aa1702eca84c02b220d541e9248066a32f05448cb55058592540ea27900528f9540601594ff816e3f6aa7ec5270989429e06390a6a9f721b443b8f4d0fbe4c6aa7cc4e528b953de00e9144a9eb03ec00954f38a2a192c29d54f18ada))) (q (q (ReplayFast.packedGroup 6 0x1ba41b382e1235241da4afc5170a7a22644798ceb19ce02a417086e70dd21a543cd8f851cd11e6e00b85170a7a224c7f684a927c61ccc44a9003112221e4a0f930f2a2a1a6c2ae8117026e0a2c4128fa90f361f5a051c6f72c2e038426480a319be379c67180170a2e4e34449889911223fb4479887927c612a4399868d12be0b8437386e91ca255dc29785311cbe58747324e518146145c26496171bce4e3444c88f30dee03844af82e10dd21b9c4498fed002e12a434680371ca2397aabbc0a30992585c6f3938d113223cc37b851701c2257c17086e70d2a1ba44498fed002e12a43468e511f0a397a728c017271a224c7f684a927c61ccc2b688952006224443c851719c6337ca0f930f2a2a1a6c14485810aba04cc08b85b90cce39943cc879d1eb9257e37b8517271a224444990011fda4f8c00b84a90e661a343458895200621e49788e5f283e4f6498795150d360a242ae811712be0aec90884ff0151257e6718cdf05860b4c36a8e5d0efa22dc48487f90eb20b9456b40a38dee13244af801701460b8428b938d112622647f6902111e612a485b86e70dd21a34728852f2c753946264895f01460b849c6889520061bdc44c9021216e224c7f6801709521a2cabb851711e61b9c34a8f851ca155de00b801b0066484402582d3050a33c4abb8268ac771d3400b938d11263fb4254868b27c61ccc44888790a2e14c4ac88e7119de39dcb0ed41f261e1a6c3cc879d0b0e0a242ae8f5c9ca313244af80172c2e038405182e105f24e344498fed09521a2c37b8899204242dc44880a72c3a39c4678941f1ca20a141b38268ac3b13244af938d002e224c7f695dd89522b0634595908147257c00b961701c21324978938d1126226444888951136215c7f6902110f2400c40f93e309521a2c0519077014a13f427f800d003600cc01a92110582012c16182d3077e0a14134835b158239c4857846d03021012560c3570a2e15b49ec930f0d2a16041b383732a9615acb0e40a3802e12a434592f1038a2b04006801b006600d4051921100960b4c142826906aa577473890af06ce11b40c092650456193c73e55dd802e12a4345804b050a09a41aa82d30a2e21e437b93d9215e0d9c1cd963b1ca2118423690b70dc22bba560d5dd0151257e37b961701c213246458517271a2264448902112be0b8485b8deb05f60be416996431582029c019946121b92b06b0b80e128c22b02b21c4ff0a625534b224ac199160e6c88692791bca576c6f9495fa71a224443c88992042224c28b86f701c24bc46f69643003612d425b964720ee13fc29882bb058237cc16991df1bd6257c37090b692bf257c560862b0fd9591e01a8033271a224c80088910a2e322cb23839b222658341b38deb04d20b1ca6f5647840607ecb22cdf32b2e3792b21c0a9014a577627d84ff0a620b04ae28012a43355342829304a2df01bc90c414f829e45ba90cc5cd24325772b20c1a7021558fe2759126ac7b171c99e563b88a6108424c53e58b824f92b1cc4f51e7558de1fa835c81e703cc009563586aa09a2b19c2df2c5558c61ac8355021958be3288f14ac5b00149f4562b83760202b14cfbf0eb5589e40393e8ac4b160400084b4ac4713ac35f56218d1a12fa8d4cce9221a393cacb91a91cdd587e0d2817cac3b0e6c1ea87209ca34434728806f2b3239dc1009264ac3704841cd56198056584a85bc2c7216d541e2759506ac2f00acb0ac2ab2c2713ac7cf5611802603b486e560f828203b409855c5824e5712b06c2d3282558260df860eac071e5c37455ffa21a41baafac56d0949573628a864f0a7121be437917eab5b18ec3e042a7854e57328dbc1c5236d56461699570a6fb0db49be4ff1834e41bc077810f03ee07ec7f85565a0a245fc22984610f81414622f84510f81132682884c923fa51ce91c8cc109a236f291cc4d5099e32e28fec52f2b59132682884cd00561324b018d0289931d543a984cd00561324267947319f54146ac892392c12559491c959120a221cc7b7886d10ea47f4af986452bea46ac26882d50de657fc76c908b00de3c8c2e3884321f25184ad0941305325192affc1a92bee01fc8728f22a35738c4379851d2bfe3834845806f235638daaffc1a92bee01fc71b90e5858e4392afacfaf2bea134470c8e392b2e38340d4807f27ce57eeafb8e36abeb57ecaff55eb8942180aae8c5c10c9a17f2ab2d2392b2257c467f9564ab2341447c0889509aa48e4ac88f9909aa133c71095a30dee4ffc71a8517289e57aaadfc5c72be9564691c959109aa133401b852f098a56fc01b95d0ab7f14bc01b84c70d2a56fa85ec6f127fd4146828959119fe42f4b04ccbd09a2578c6dc50bd899a42f2b01c0af1ea1564626684d5099e564465a95e3893600dc8175591ab2242f467b5591893656e2828d1fd2bc648e4af895f32b22580c268908b1e46538476c806f0b8e581c29896090ada56840dd836d2896044408784f7001a579488990510406582e32385a90c85582616f8017095a1a2cab848bb845a22ec3025603ab2257cca708e0d00de422c71b85c72c06581e03f90f92c0b0b1c3c192cb8de64b2ab01c2df2b4206eca2590532bca0aa4a32485d881a1b5442e88eaac0303b4078859eabfb06a403f5591abe63ebcafe95ff09a2386471c8e0d00de072c2e68843111e) (ReplayFast.packedGroup 6 0x147471c92871c611e6e70c879b000600149608e3905aa4adc3798e3710ba1704930826b111e2384345880b21ca1294368807f0ada17ec9259592a5830014001908b29c238dc70685c7030e0b543798843111e2174470880b04d605a434583bf1eb61b441638779086a01fa3cdce1909521a2c37992c11c721e6ca738e368f371e6cafc52c1a9c23834845806f1c6e171c3cd960500fd002e051800b0a42147474092871cf146a603f8841850a5832005c0a30992585c6f780171a0633fc73091a91d02002c436887310ee565c7b787df1caa2104003802324c239e473f89598afa3fc2420c0ef0092012c09982852c1a01fc9f38e7f0afa5902005c0a32c2e03847308e6b1bde46a474084c90de6005c25484a70d161a3c346800b1cfe1704326885d108255a43ed90852b224f9c03f4841800e008c3f68e79118e101e26f9444801715b47408e6b1cc219cc420800b0fb61f6442b95971caa069cabe80ef2302184403f810f077e1de4163846d06b6101a420cd0319fe006c0118e790a5e4bc479e84df1fe2117426285bd024a0822005c6730ada1a2c73586f319fa3404024804b2ad204cc09b8135050e0db4b1d85bd00fe160426f82c71cf2566c43d887f2002408436a90b70efa0b9442088231096256412d87090ac2002a8d4c0a3099239ac37996171bde005c960887510da21dc32288790fbe57349438049009639e409982852b361604b06807f058e1b543c191a91cfd4b0605184c91cd61bccb0b8def1cc2005c07084a9094e1a2c347868d2b9a4a1c73c92c11cfe2174ab487db20025644872807eaad3012c142826890bb0d6c1b6807f058e11b43c1819310b94b0667e8d010bce1974ab487db0fb221e4acd85810aba4e6c96088a303fa1f5c72a85d12bef01bc3f655698bce14c493c86191cd61bcc7308d0319fe01240258133026a0a14a6d8269234a01fc1b3959b10fe408485b82e12ad24992ae6c01b00464a1473c55c78aee5872a6dc57d26f94c86ac890f89ce7583403f413ba6421032051d6170992028c28b813b2b8e57347398eed0de2536c775864b0a72224c44888951fda4cb4acb9003000e539475d54db8a7a224c44890011fda565c9f18ebb0ada57da739c13b2b9a571c00b94db1126224444a94e7210a3fb480193e3095215b4345963d01de068c08581331ce558f63cd963d190a3b3c9f38ec6ac7b3c54acb8eccabef14340d585db01124bac30a55cda116571ca6d801711263fb4254868b250e1bc4448801729c2257c142941f1e1a321476455c79c261bc428b95c71c4e573444895971c0e573444990852bee38949f392511c3d571eae3908b1c49571e28b86f10ca214e44488c8529c2381a8d4c57d2c7536862c081332c7504ee09d8da1235200dc24d902f23fa14bc94284df2b8d46a69c686f7002e224c8008fed09521a2ca7391a91df21e6c8728eeea353005c254868b0dee46a2b1dc6730b715876078915ea37f12a402590198d162bba6d0c13b237e47f437b94e71b424b6480c8dc49b431bdc8fe8017112640047f684a90d165874872879b23523682b0ec01711263fb4254868b0dee46a46e255bb81da5192975c2c3204946fe09d94e7271a005c4498899112222547f69021200612a434591bf25d556de84490dd2af313e48545577800e4982975c517002e12a434586f70f360b544af95b704d60a141d9941f0096001c99e85bf25d63c64af482991da2443495852eb8dee0b1c9755449834603bc94fc023215d46fe24d8037205e0b544af826b00264a7c1d980ed011243748df5415a61e4554a8a51a995de507a739caef009d32762be86732b7504ee09d91fd194a32e437b85130a7a224c80094e71992439465895e90352327209dc13b29ce386cabc938d1942224c4488c851c0a068c07790111c3a4cb400184a7095215b4345908912be042c27c82a9028643748544c8580de58f23a3c35d185107863258e1c82774e3428b94e711324084449813b000646a437b90010fda16fc0f0932d0b8e32141638e2f0e8e3822642c6d50da61e0c3458e7283c31bdc7168c85058e07828d4c8931132408480086f70376512c27c836d05be5644b0690a90d160a1417086d128920c6a83bcac10da504ee449889929ce226c40f90211fda215c37b84a709521ccc3458e51190a194473982c708da04ea739ccad2bd20b544af8e0904d60ecc14c81a3221a422427b92b0990b1bdc6428e2c9ca312a4345879a99d71a2c4af4c85858e4bac577c28512bf0b54133413b8f0650540c9822d081a045409d48978d1612923cdc2df2ae11d1e0fe92b0870f068c73940a3ac2e132407080a3070e0e4c3a3875123fa323c6728ced190a33ec00b86f725b2144ca0f88931132224444a828505123fb4810887920064f8c254930f2a2a1ccc345811704d20db4679849908da42dc5778aeb089621023b4cf810a832254a6e40a3ac2e028c6f480171cb633ac67384c912be144429785311cd239bc32794d72a861bc42a088991122225444b868f0d1a507cacb856d11e621e48018e4f27b24c3ca8a82750f36157408b81370dd20a2cabe88251cce3ea43eb84430efa172c3b4495fac2e028c6f480171cb633ac67380e109921bc428b853d1126226444888951fda23cc43c900309521a2c346895f003600d401b804b1cd20a149ec879b04d2)) (q (ReplayFast.packedGroup 6 0x12c9ba856d051204cc45a916d1cf6192c2e092d502161e0c95a516d8016494c0b448b58dee14f48c386f70a7a224c7f693e3112a400c448887904224c3c45a916c90df145c43752d59ce243460a681b106da0442437c169001622b437b853d1126226444890011fda23cc9f1856d21a2494cacb886f0c96498487292d509be1a0451e52d59ca655f4738486f9cf6395c7c281e70d2a21ba300c783031a1802929c6f724a314f44498fed27c615b444a9003112221e49879515244f16048dfc13325b5434600b86f70a7a224c7f684a90d162264479900121a2461c8df8e8321ca564473b51bf8a5e19a4a015187912239ec73e8c851f16394a868c53d11263fb49f188952006224443c80170422507c987951522da0a2445ac117100722d44018138915b05a400588ad0a2e005c00d86f70a7a225480188931fda12a4345800d203200dc33a921121a21bdc8df50d185861bdc29e88931fda4f8c2b6889911e6400480c867521a239f429881f30baa190c36a87970ef20b4c374860d1e6e0b848be50d18dee14f444a900326ea04cc4498fed27c615b444888790cea4342456c5170dee19d400b853d112622647f688f309521a2c456918705c21b9c34a8f85237e06842ed958b03ca56ac22b82b504ce0a14889941f19f546fe29e88912b2e46fc7295187915a186437b853d11263fb49f1856d112219d48d59597237e394c29784df25e245fc26284c7046a07b48c351bf8a7a22444498fed27c615b444a900310f250528d5c1e70342456c05650d1a61e34362c085b8915b1bdc29e88931fda4f8c448889911e6434468688ad0abe4cf4445806f1cb134366858d0f0a7a226447982e105f60be437391890d2a343473e8f858a5e3e12686c53d11263fb49f1856d112221e498785812c7522b600b853d11263fb4254868d27c61ccc2b68895200640044488675115a02b427984fd09fe183497582ba915b3424686856d10f207b40f38e5900de4cf42e888b7115a45b473e852f09be4bc426284c7046a461e2c89340a2db4c3ca8a81171195434633a853103e61754056864305c2580a728c58125b505a60b4800b1ca237c437b90d11be653cc4498891200232148728de502ca37aa868cf8b1bca145c29e901f990a224280dc51525a939460b4800b0cea222c0d9814d29b615f46f2915b0c2237ac0378779058e406c6f985151ca1406e0f985d50c861eb4129501983ce44aa728c5cd2595367e16392ca93a707b486e48bf8ada137c2de4437886e0ad4218479b8f221f1a264cd0f1a16406a0b4c00b014702dc01581572209002e2649617014605a4005458583523b2a0b4c1691b26363c774879b002e274c78994e71e22161476580ef034606a403f8193117e15b46cf458580de161403f881ba7ce498445c45858396193400b81bb1ca20db42c2887702661f7c40d49d382d21e6c8458f1129c23b2c2e3806f13a61f6c94395931e15274ea708ecb0b8e01bc00b92871e165734011886d237d215e80c84a882d31e6c42b816913a53696076801293a73bfc00b94e71dfa17046d2807f058e1e0c16a86f30a4244cc965868b13ba274c35b895e9b4b005c728916d2aee21b245ec7790c2121760e590d0886b071483741698f36215c00b816900fe21743ed9085100e3fb425384a90ada1a3c34694e7086a4f9c6ea8dd31b9e374445e8edf01de068c6cfcd9f02160d9c0a195b6917b0614925958d078203a49294435858e10d242ec79b10ae05a403f846d058e005ca73885d203e46ac0998da527ce064c3c188c1117a216c7c0840d09520d6c34593b49b4b37546e88edf01de068c6d292172112489484e84f709f2461c7c44da581de126c6d251ab88da012400d80231f6a3b7c9138f229f6b19349f381931f69407e03f846d058e005c37985212266565c345882f204e257a42ec2c7002e10d679482d50de62174899816b8d1609aa0b4c017037639448b6944b10da21cc43b801b001213e47a48f6f0fbe05a40b59251258215b40dd944b206213cc16f836d28a6356476f95d10ef210d421b844f091246ac09981092bca03b4ae2901f073546ae420804e82d7072c2e6943702d505a6a298f2924a23b840c381689037061c02482290012589c40d485790ae1e6c8458efd29c23b042e3806f250e3bdc011960722db005c728916d2356012a868c185044d05a62e38168a14b33ac2544857a1a21e6c84594e11dbe4a1c00b8ed90046215c43a887710b61f7c02582852bca01fc163846d0f06064c577d0a50819215e76c80171ca212a403f868b058e11b43c1819315de1f6c42b840d06b64ed2577c023002e2bbab0ec879252e210aafdd5930fb543463cd90d12bf621b443b87df250e3d242e3818700de005c0b490f9108505a60dd960d28960a1427c804b212600241df8168abf74a1c00b8e5100fe1e0c16385c700de43e496550d18f36422c00b90d110ea21dc32287df250e3c8c011804b050a579403f82c72bf3537c4af50d19b9e374c0378017094e3944254807f0d161a3c3469287058e11b492a8f2312be0a14379959321a1573628e8842ab2714743f64aef95de012a7b0c5710ade3d82960c36d03760444099804f23570a14af2479ba5821e6c43a886d1c46386437991ab1c72565c70681a900fe0b1c81b95faa357191494391aa8f37388c3cd92c18a42) (ReplayFast.packedGroup 6 0x48e43f486450592133428b853f289e3d6c3248e330daa12843bc857d0c2216f44a581531e7600d49324d9fa67a187437148bf82a251b20b2c6f102c9160e2de95950d85059628b800b0b0622fc0b28ea91b3e006429e889311323fb447993e1095215b429780371f0a137c34a953305c245fc97894051efb08d42de4d9f85960b0c00c806b0a2e14f44498891112a43cc7f688792006468c9f084a90d161a3c3f685f10abe2394ab88f0282cb002cb0b8583117e367c28b8ea90596387c0b28e0700d614f444892872b32389a754c5172b4d367eb0b8583001638846cf82cb1c3e2b04aaf4d9f8032245e7549356917f1bc428b800b2c2e160c03880e1117e14f444c88f325e20b8401b8f850d2a1b9a45fc01900d622fc28b853d2b4e224c4488895059643cc7f68879200601cc9f084a90d161a3c3f6855f0be22394ac88f0291cb5074a899515075609d41458573115220aa45fc06b0a2e384c7109129031e060c0c88e1f1c0e55fc71248a58d8e0aea445c289022e04e4452939a90ff0ec41cd479da9e216f23ccc68b0d85160e00582fb80321bdc9ea823ba1e6224c9f641698baa3df204fc0192abe4d5c34588932402099a005c00b122e027c0b4800b1cd608ec72a81e70de6340c67f84cd2a0257c401b852f250e3e148bf8e810d2a1a8c17085210dce23bc80082fb2312494403f82c721ca570473f84630cea0684129423b8de6340c67f84cd2a0257c401b852f250e3e142628e810d46165c44582e1015a02a40f89567047208d4889906c83db1484acb409f8016245c04f40a58a6207cc056409f82d2340c67f8e6b0016028c6f7809f0476029417081ed1caa079c2c18033006a1c260a690388b0705a40058e6b014637bc04f823b014a0b840f68e5503ce560c05341ed8a421bcc00b8cfd1a0201bc2e695971116211c3f690730fb221b473c887d11de1a6c34b84a70952008cacd86e90ada1a3c2c085830b0e1e743cc870925b6212c09982890099029600581691cd6028c6f7809f0476005c0f680ab014a13f400692b50a421bcc03785cd2b2e238443684a70ada21fc73f90e500fe06c47ef487f89fa13cc33a915b0c1a06e43bc8d9f00fd07b60b48e6b0016028c6f78017013e08ec29092f11cf2340c67f81f103da079c8898e5500de1734acb959310da21ec253959b27b215b42c0869510fe00d4141487f83e2462496d423b8de63a0429881f30cd24f04ab58e7905c2147443f8e7f1f16395403785c710860534470825121ca489a04fc1691cd61bcc00580a31bde005c6818cff013e00dc11d82e1013a4a1c74085211116395426f8f850d2a09fc37388ef20023fb4253856d05f649448c4807f21ca16f433d8e7e9117148401b806f0b9a41cc34a8f84847714bc01b801722fe50140f981e7046a3a0472a85212b2e21b445f84a6813f05a473586f30016028c6f78e79004608ec170809d013e44ac8b68e55111639fc928807f21ca23940cd80ef25d54946aa683cd2353067c282817a9117222c005512b82d239ac379800b014637bc740866910fe39fc8958f8b1ca944ae0b4851d001639ac0518def00461bcc00b806f0b8e564c42187db11c2012c87291a890ff147480e85d50b02190cacd8797285221fa11dc1691cd6002c0518def1cf2008c379823b25aa00349288e55225639fcae9807f21ca23940cd92eba0063e0485752518a3a028c6f780230de6005c67e8d0100de45b474092511cfe40742c0959b10f63fb4ac984a709521a3c3469254a4a301bc2e39250a5ab05a400580a31bde39e405684fd0a623a048b692b5a3ea39528b6c51d0046005c03785cd2b2e564c3ec886d10f60124253916d2b3508ee28e801703e6079c11d82351d02395403785cd2b2e564c436887b094e566c686c56d1a19494e2bf8373021949463f688430fb6238443690e5215e489e0d8807ea44715b49f151ab8b020714a9a424f814e003408483b1049d40e6340903882d3002c48b8168a0db0d9c1de491781620b5448b501b8b8e4b2a45ac7550ea21902304c2c70f061b62219c7790ada1842159c365077905a60058169099a135426782b30a2a10cc6768ce91bd222d473444c9a4c60554034443389aa133c26682b3099200dc29784c5098e165c2c886090d3e1a8c80d8df1191647f437b9401112622448008c8521ca37946f590332086067c1e682d30865406e01b94fe8c1314bc01b84c70d2a1bdc4e9860925e243a417095d91bc91826645852f006e131c351869f0cea13142c8859723fa126c80d917f05f646242de857b0e424424363850720661824129501b8cea51ba4e9c1572c7d132626695011f310ace26689d3006e14bc26388d51be602dc0ab906d0d4601a415984c893a73e649118e7c916b02dc0ab80691e7a4bc415989d2915b5584374416982d2002c45688b51cda145c37880172356192c2e0901b112642147f693e3095215b4345814d1f1e564472786011ccd46ae737853d112232148c3cf8b1c9d22d68c386f11169461e28985151cd253bc73748b5a4a239a401b88b51cde19d429e8893113222447f688f32b2e3e149f18e4f0d2a15b437382e1235545b62b69226916b40742c085931cd24e2c98748ad82d2002c0518de890df06cc08541698a2e21bc01b801b001a05a400588ad0dee005c29e8893112a42147f6900327c6))))) (q (q (q (ReplayFast.packedGroup 6 0x22b69b182cb058619ec9a086fb092e0a941a082e10f8a1f1c3cb879100fe537428b86f111594d8e33d8497003201d43f48645277e4d8a9e0c63b259d4efe26686fb0f8e1de436b93b58d160a9436144bd838a094a25cc285026600743f0887925b61aec2c08695097212f4879889329ba4e2e00e87e520061f847a68db71b76149404889051207045422482e912054d8e15286fb092e4d8c8c2536da84e3aba9b1c8ff0d160a94990832104cd4c8637d849726414d0637d868301aa3702990c2a525a94bae27d84f50aa94b561668348a56b1a4c34887209fab15ec7ea5269806e1312932c0190c1a184c2b681811fcd492e37c93cea3c31d2c3a686e2a393176c0d68612a2571be4361422d8ef217d43e38463045943e61b695d4a17311f485ac7a50f8942ce37c867d0b0540a61b9857f0e8940762848671205140662848677217137168fe8dc49fd70b0487e90b29da71bc476949598de2252628b95a491970b2c73946e5a7f6553c37248a78556138c48f80fb00cd1ff68378ed88d371934a7444058cc641e214cc1a70c2102960df8610814706fc9b6400b814600dc052800b05320b0c16588cb00fd0a6605284050146002c6c98d8f003201ac03a87e1250e3c4c0f692611d96256478840ed8b8e4952051c0ed014a10146c98d8f0016028c16182cb2391028e005801900ea1f947c09003014a101478587e101da01ac05195f31c4623fc9ac802324021a3c3468049075621e46c68d910a3a5734a13959b2c3a157c34d85811e220a2c80e88251e26172c3eb40ed814a10146c98d8f001601c43fe82c3059601fcab8960d28c21ad415582992be60384a32894901da00cc00947fd814a1014785851d1dd2002c00c806b00ea1f84ae687fd003201d43f28f8120063c2c03587e12b9a21e428e8d8d1b225854af98e2311fe509cacd93592236008c94b868f0d364e6c02488a7026e20a414547fd803201d43f28f8120061f8443c8f0b1b26363c6c68d91001a00d401595f31c4623fc9ac92970d1e1a342b68f1124aa40ecaff8eca880b101401b800b00321ff416493d50fd2191481088f30de64ce43bc8f850d2a3fac17083190dca118c85a4feb880a14bc01b84df098a165c7c286950d464a1c005801927aa1fa432293390ef20b2437988f30fc21ff48fe849b014a45fc978940523c207140f881e70472103480c902f03da45c479480e31fd542d63cb86810f81406677085210dc61e5c3e0491b8d021f12465d57128261aac7c247fd880a585c052800b003201c407092f105c20b249ea87e9204223cc3798317050a1ff485b8e728ffb00dc7c292870d2a49a477f44438afa19cc9a0440d8cea4d8a202c00b0592029400c806b27aa1fa43f08645080a110c7ad93390d161de42069321108510362df91f51db207b42e38f25081a3c8a221c443080a0844005801927aa1f9480187e1059201ac2688023240223fc9ac804905121a3c28e8879261e157408b81390ff61ff47cd8fcf119649842b9491986a22462221c405001600649ea87e90c8a1f84b0b80a500d638c4ae693390b7e1de48fa8e0d03da171c71c8e37081b19a42be951c880b585c005801927aa1fa442d90210c8a1f8405282c900d6246c2028ef70de63d6c99c868b0ef2564403f90f9031e11b487290b710860c7479182e10b7e4062202c01927aa1f9480187e110f21fa442d902105921344011920111fe4d640248289050e1a2c347868d2b2255a403f90f92a2e0d6c9ec930f0e9a157408b912b031e11b485a840d080a1df42218f5ca2571fa432287e100d604e4ae693390ff61d843eb50b58592063c236912b216d246e00c93d50fc21fa442d90210c8a0b240358e19197e32ec71886f32b9a3d6c99c85bf0d161de448d82e12b2201fc23690e5031e0c7471b9019850a15f433982690c1a0d6c27c90b492370b2400c93d50fd219147ad868d0d1e4ce43f0806b2b9a1d843799021203242dc930891a90df05342be886ea4731b5c913c68b0d714806268911aa39301fc0a681b106da5834a308109053256ea8b6d10d22fd05960c193bf02c944ae364840ca03300649ea87e911e6408432282c90de61474374933928ee0c6437383172a9e1a6ca43828e8b97172c4214ea98bb605fa0b2c18324950296005801902ca133426a84cf014a585c71080370a5e131426388d50d46165c34a8e270a2e3aa480c906d8de201ac03a87e90fc243cc479933d11261b8c30e853ea033329c65482c30596387ca328363090e05648e44ea98de201c40708e1325e24ffc170889911e63f7a052c6f50149367e2b3859e814b002c0b284cd003201ac7548211014a00dc29784c70d2a0b249ea87e90fc243cc32288f31126145c29f90190a5e00dc26386951b3d406699e8fdf0daa1b8c3b082e50bd6233e3cf88cf0ca902960058165099a133c754950109aa00649ea90f311261fa447986450fc20b2465b8cb300d6145c29f933d1eb6192436a87610d1e1a342f58e33014a38d430e85c90dd21b8c45b82e311b24fda052c5bf196e32cc29881f328f2190c17082e30f2e0294371800d27ee406446c8e0b0b9e22da754c00b02ca133400c807127aa1fa4479961701c23aa401b852f098e4bc434a82e11fbf145c3734ea9ac2e059426a84cf001600649ea90f31126568c9ff8e350a6201c40709279196a) (q (ReplayFast.packedGroup 6 0x23949c59414a71f3fd43cf538b854a0b2c16182672c1a1a2c71486f12abd2396075880911ca00644ac82a505960b0c00c82670d161f3caa1818305e658348bf8e2f03fa3822472c0eb097200644ac88a385960a94b068e1481d703aca0a482d8d1605ca176c6fb0d8505ce152916a81d720240b982ed01160bfc07542ed854a0b2c16182f309720bfc00c95ab29ba16fc44990f31fda468c25484a703021a2c2b685f104da0bb477795771df10bb6a6e889321e6468cad580191fda129c2f8855f09521a3c44a9003112221e437888e482e72024179917f006e126c16195bb22e61b1c15c83d902e6004a075c0190a2e1bc4ad594dd255e224c44888951fda21e480184a9094e1a3c2af88e501d509c6246834081d7006403585172b56537495788931132224444a90f31fda23cc80191a30952129c0c1868f0abe03ac01082ed1f9e15ca075c04b009204d42b988a31f9e03ac17682710f910bb6378851711b220b49fb8fdf0dc6112c1764809897201c406c8809054a1becab75363a48e4a12655c5191126224444a90f31e9a400c8d1918b042646821a2c6fb091a0d12404c0710972036400c82e1271e20246558dff1c62147c0148f670fde43cc15288cb00e932ae17082ff003232acb2594e920b61f847a68f53271532ae00c82a5119623fc03a868b0fc221e437d93630d7520269c780710972036400c88092c9232ac4ac56499bfa0a94b244809a71e01c425c80d900322564170880905860b2c1529643091a3a9cb24c6f1013d4e3e03884b901b2592437d82a5271e592e16182cb2c86123403f538f91fe1a2c9c74cab85c20b0c1659643091a32aab24c0710972036437d93a189be1bc457a4809803214644048f2b00e912e625c93a10df61a0424b87c50f8e1dac05e956b23be4b3c05584ff0581591e1ab82c0ac8b06540c48edeac870a9437d8348a2e3066c8b853a185e612e2248c0bd2ad60bdc33481f3116a4a8401a853109214b0e1d693a0892346248ec8491258559067ef88f311325372b1ec2f3068558ee2f884a6ac4f0bcc8b95607817a0bccab55603871e1a9aaf9c0bd22a6122c179833eabe307ac8ac55e785b20d02769c0191da5576627895d59ede180aae8c6912b831a7caa555bb854a5832adbc29505de0cfa8d6c0cf235956be33f900e881b06cc20652a7803a4a9a2fec5c10bf956ae0359595abce5372ac1d1890b754c6e44888951e9a400c98d557785760ae427c84170c2923a647484a8aadf0b341a15561859a2b2a8b8c0ef22e1556616682bea7bf17549ef551789be2bd2a80c0ef10dd53fe1b39246a9df4b5425454e9a0b643d48d054878bb60794a4354e185b25562a43c1b30bb60c54077956ea8f315b47c74f738d163dcaa37c7510f8950ee28c95a4a15b07ac0cf83cd2159240e292801d0fc21f947a6900301223d9c4818048a80f501c12c5437a48e2352a03c12104a940ae37f902aa6db423489a502b81aa53227aac779195f1bc436a48ad8de21b4a25cc6fb092e22b437d8caf099a3d5433d93c7092e4ddc15284b926da330465e87c50f8e1b0c3b586910e4215d4815536d8cf61bec24b84cd054a133c9b682c305960d043e287c70d821d443b5845f0f2209fc3d38cad1c52164c8c48804a6db0a9437d801900ea1fa432287c70d861de434586f10db13d5637d8497115a3d52990c7832b5d417eabd817e9eab32bc15286fb092e417c16182cb069203547aa8e730df6125c152834105e20b8426686f10d021f143e386c30d821e5c3b586911e6650fc3d3801b11a9417e25c801900d63d5499080d500ea1f8482f8e370a4a210c93085c71c723e2c706505f803201d487988930fd2191437d84970de24fc436a86490ef21f1a7aaccaf099a0a9425c86fb0032324c64b8e011eaa125c1a482d91bf640b437894c91bfd3d5606a8dff099e417c6fe4caf854a12e437d849726da3d54a0182c30596501c1a4834101aa0b846578cab00fd32be33d879a9957146400c806b195e32ac378853d25ae224c44c802700523fb43f688f3094e12a42af8fdf0dd21a3c346869d097f1d9425f54298de215b4985d30b0a79500e15288ff25ab1a2c8b54f55854a1bec24b940326da0a9425c86fb092e4b5437d8497115a3d52a0ec4e328753d5600c806b282a38dc9ac85250ada05347c78e0d0316171c7aa5415803225629b6c2a50df6125c9b692d581aa4b529b6c2a509721bec24b936d097200648a489591bfd4db616182cb280e58346fd502d832a40b2456c2cd280d12e6456936d097150162f78842a6db133437d8497054a4db416183410d021f1436186c10ea21a1c13f86a720be4efe1aa8264a6db125c82d87e90c8a1a049df505f8df6125c34087c70f8a1dac15286c30d821a1c34986a30e421e542c882d9100a0d0422f918889730a949a086fb092e4db425c82cb20be39ca25cd36d003a4d0437d82ff0032416c47f93590fca1a2c2b690030092012c34084b8a6db0a9445686fb092e4db4a01c2c30d021f143e3876b276a58343ca53b58d261cf4136536d8032256415293410df6006403a88ff0fc21a2c43c93b50d76137c9b1c69526d922b69a086fb092e19ec9b182cb115a1354a01505f803a0b0c00c880905c20d04142942100961b2c82f54038f3601fa404c01d0032146496b89050d9620228a5c56d2295) (ReplayFast.packedGroup 6 0x2e48b5868b04763e640c782cb202e01da11dc2cd054a0bcc8b986c70a064efc8b586930d22147405c823b0596323c96887210b0203c4009801b096a21f42a0423b854a0b349df916b0d161bc428e86d304762384647887925a25894899423b8de2063c11d8076ac7315ac05c8def003203ac26696392d9f56ec03f56398afa0a9403580b9198212bc0c782cb00f21fa43f086452b9a16fc37d867305da43ec2de868b006a1b5c3bc860d2c721842869c46321a55b363c186d0a5a30b34152917325a2099436386c506e61c842bc9206ad971a2c7b4511ba2365b2614294128ad747acadd87dd0ad55b1e7f694ef905a12a23eec01709a21bc4a6e941f11260a14a77456b802e134428e80b90256340c67f856b05e60b3415c91732d8e140c36386c5054a099c132868b0d260d9c254872110da03c4aaa80131caa00d401987dc8ad7005c2688d0319fe0bcc166917325a21b1c36282a504ce1a2c34984a90e4221b42bc80f10ad55b1e0958e7ead8b0a949df56c39126537291dc0f724755b061df91df08125afe3bc87bcad3f5a7c3f256bd854a0bb278bc5e103fa3c5a8afc0f722bd1e6e37d879aad771a5414286baad7302b419280a6ad6f410c3e356b58df61f1ab59c28521f515ae2b588792d631604acd56af81de587a9f7c2cf27dd5ab62729324ad571bec3cc56a9875a0a2a302c7830c0957ce16695f2a88b1334a2256a785e64e2ab52c18300d601ccacc87e0ad47238c456562b85ba58aab50c7970c7949e62989278ad3f3e04256569d8306064476f4485890a4c62a35c121041147263c891c88f171e2ca35569b859e0aea7d2c7131f494c7698e8074acff59fc74c818f1d555a662bc80f1021505ae1b6816a9fc33f840c881831c1d521e0d99486ab5f023c0be40d581aa56ba3f1c50927be197c3f0886d0fc550e629292a6a7d30bc4a1c4ff383923fcc9f4416b82d612a2a7ec14d29b53ec62be8fb089bb00c426e94fcad2f19c4069907ead2b3cc436056938a264be2b48c0f702f95a3e009827d07355a36289806b2a67224c44888951fda400cb0e50c38dfa150a3c9c01d10da21dc7c08f4d0fbe2254a9941238bb606e41e6812302fa1e2c3c980f721860afab45d1472339557e293955ea7bf14a432f93dead130534b43c4df235d3e9e1d5801d120a02441398fa6ad0b03bc0cd817cab5f06c4ad75683acae5a0601790faacff06440ca8e92acfb144cb0e567b83963a3230ac5050c2959e600c80750fc221e47a688a3287559de7a688791145481690285b6aceb416c00c925b27613f6633285271fb13e9e08a84491f4d12f628c9385097a0242b39c517255d59c626f85829acb15b434587e520063592b37c68b29d159b6272857d2cd719c48ad90f0a1d7197c875566983360422ad7c48b2b5d599e0e493e8a32f13ac8cb48858bc24c120a0c1411109599628c801919564e44b31c2172cc30884953565f8b264b6aa99d1a10a324e140488133097b192425e4fe19fc2386aa84d5c70e41475e025856d23ad2bc60328af100d1500e76f93e71dc1453e275942c8693006cb0a40eba80603ac158953305860b2c9df914f00fe034c37e84e92aa60d0c1a49657054e114489d54ef9fda53ba8a7c019229e1da4254514f81d60ac48a740b981725422b21c2d92c8559760d28f88acb70ac4a8f5643891a590ab2cc6ff279d595e3a986c0acab034c27482b128591e6e246879aaadf15b42b5553381d653ae151960ca607533c242d005264d084e1b28485077903ae075964f042544fe0ca8e14a23f0bccab74d69835a4c0a64ec4610c79228e7a986dd0c2d150e2938d688427084ca0144ef831e0644716421389de228c16182a5059604ac25c82130a86385470d95d31fc1228e075812b05860b2c152917309fe141410982b903021424b068cb129d513be45182cb02560a942778c9d0a870644b068e2c89df03ac09584ef0a86327615282c30425150e37e850905860a941658181223e13fcaac8357282632c41338691193913be15280eb0dfa0bc4170812b0972006427780730f9e1fa4479868b2ca614442a1913f2a65594e27290f089df0a9416582c30302060cb288cb1195a4b447048f892302099c07784ef07ae1a4c348820d0e4204b491d48a3897204ac4515651854a504ab27c0c12c953696167938a852b5444b06829509365834150839b248e36928a6d5632299593614e86c2ac971394925564989b6149c2a9563d89ca56ae3328556a29b09a443fc35510fd04ae075812b003201d43f2900326b215b447f868b1acb1394859412b81d60b0c37e82a502560304b1e412b854a0b0c0958213a29a1f3a095c2a51aca0b2c16184b90302060c0c8812b003245ac34584a910da21dc7a687df2342084c918412b854a504c1338d271d563a24695869325a203bc8379181242e42740098459025613bc10655778dfa13942a9555f89b6153aa7dc28529d313948954d658586359406086fd054a58f26b2c4b905960a946b24d6989b643c26b2c01922d658343458e931aca35a4254852529f5496e03a90f311261f847a6851929d2462c10d938490130b348b982b92c1a099428186c708b24304ae2801306ce07dc92d40eb81d6500a3fec7fd1e4503ae152880901d60b2c03f82c305e6505637d8270a7174c1428293ee91cb0bcc8bf40eb81d6))) (q (q (ReplayFast.packedGroup 6 0x4ae6af812b0ca2365c3278d9b0a66002c84580dc84270d5c1aa82130886317c1ee8c5288870d5c1aa83e307ea310a109c35706aa311c62b83e918e104ae6c1838906fe1264299835706aa084c6238c5714560f9c1f28b9702563072109c35706aa0d641098c43142e0fcc1f88b89183201ec06e80e10056004a109c35507ba0f841ef8c15170a2804095c07b01ba56e407040ed8ad602e409580ed0426110c6f686f10a2e135400b853d2d8e224a404c1831db51ff67a288ac88871bc428b80b905ea03ac00c84cd0886555c7194443ab4202e465a95750cba15f4705818300e61fa432286fb014638a41658caf115a1de434587bd0f4a08ca109c0ed025615ac10984431cf9181627b9304888702e46f686f127fe224c7f684d5002e53ba109c6f101720bd471a93ff112643cc983818f2b7638a2076c037250a04ac10980b901da37cc2218df109be170432791b6888702e46f9864f0a2e37cc64580370a5e47f47c284df0d4649a42c085970b2245bc2218de481db04ac10983650c0a57d40764007800e4cf2076c5171122227429784df24d21604378889911e600dc7c286951fbe0b848bf81c51012224c7f684d5002e4f8c254868b0d1a1a3c07687fd1cae54d472c47fd83f61ff2404cd0b2a6a34123fec52f09be49a42cb91fd0ff918161b286f1113223cc01b8f850d2a3f7c170917f0a5e137c934859711263fb48fe84d5002e4f8c254868b0d1a1a3c0768605034e176c0fd958b0ffb0a74176460599ba1812076c5170de2226447991e1112201bcacc933d1a1203b2302c4df23fa23a21b2c4d529b9084e01b92850de20bd41b2889911e600dc7c286951fbe0b841094365806e14bc8fe86f101724fc49ff94dd0c9233342668f850df649a435191330b2e124a17ac4d501d5084e8bf803723fa126c152902f101104ae1b2856b042639e417a807f281e3b640c1812a85eb39e40c7812b817238c473c801500e61f9c40e87e51f02400c6de812b099a0bd42b684ad07a31a2cb5e42f58cce1bec29885b50b7a04cc17a81c50c76445c11343658ad6084c73c96cf1e4a02e47188015031e0b2c30280731e461fa43f0885b03da3b643fe918103f61bec33996c108c64792109c0b9042637bc94380b91c720f441b28e3687a301ac93087e1264d0d9601b852f017203ac26684c70d461a7c9348e390a420f440df85811c7232f48fe85910afa1e2c30886490b5245bc0888e0d06ca57fa1e8c07f250e0f42302c06b10350f4605c8e390596063c035801900f21f840f692611c1a3fc471b42b381de0f44b0f42138566084a157c1930c09084e67f80370a5e47f49428f8509be3a0435192690a4216042cb91cd1caa39cc81d8153055e39fc91d821300fd48ee326852127ce22e444e94e12a69473667f806f039617348b787ed0c92231c31a86fb0926497a81dc52f09be49a42c88597006e3e14351928519fe47f4221d5ff02a6110a42ed2ad085f49843f042b3a50e005403580370a5e47f442e82b320765a7403987e1239a500c7948f8509be1a8c34f903d24d201fc2cb85910df6124c217503b802a40ec0398075031e0b0cb53807ea077217403587e1239a14bc26f92692476168481d523b806e3e14351852f09be49a42cb86fb24750ace42e80370a5e47f437784df24d2131c2cb93210322063cb4e8dd100fe1a8c91d84931ce616a415782b2a64300dc29784df098e49a42c885970dde217400a806b23fa01cc3f087e71ede4734351869f2d66124c8998649264201fc217d0430f7e477c16c842ea80707b49308edea6430b2ca0181ed26423ca2b59c06b10ba005403987e1239a14bc26f92690b2e00dc26386ef0d465acc2d0923aad67137c035885d002a01cc3f0903b239b37649308dd0a07700dc29784c70d4603bc934859723fa40ec739485da39a00540398ff10ce6137c2be90ff10b947360c796ce90bb14bc26f92690b2e00dc7c286fb23fa1a8c42e8dd9239921763f3881d0afa47f4051913300fe118c249885d1aad3fc68fe857d23020d5c7f851b7a7e200dc29784c70d2a49a42c086f10a2e226444888f3113a3f7c8db8630ac4b1a2c36855f58ca2193c741488391062222ad1c7410e4153860e288e485eb1bec17a52d1853a43ea17ac2f5003600d4b59804685eb02b4b5c82f521f548ee8fe91cd892644ce8f287c505ee11848bf510d854a137c17648e9806e14bc263869f0d4649a494385970b2223a21b4c591247509b61b4869304d939ce886839b05ee02b2474c2a50df6124c17686730d261f1447491e492b31f14474c7a30e4120b624991e4825704ac73c456ba3d602e411d856b1bce386425795a301d515ae2b5823b017220b4add86f109a604ac72e8e630f06005c152916b0d1623a2416d5bb0ad6134c11d851d017220b4179812b058633846728017054a4b4413385810d164734987482d8ad61bc42698017105a44ca465c01512b115ae11d8e610a731344075423ba3d614e426784af017215ac29c8f9904760a9400c88cb017215ac71b819100f21fa4322916b2d9639ca29cc56b0476589428e80eb054a02e46f886510de214e4449889120023fb46428de52da237aca70957d0d1657d2b68c7832c734b543685625817203ac6f750179fda05aa11dd6390ad60a94b0680b9047637ac2a0c4cf01d508ee15286f1095e) (ReplayFast.packedGroup 6 0x1dc85b83171082310a55ac12b05fe082c16186f7172e307455c853301ba194469c8ab5063220c481090f311324cac573853c956b0bfc1c58389071a11b410e8d2715b6081417e8ab4983b146460e90e7012a1fa4879902111260c6410e853e983b1fbc3fa8f4d21e6408444880770632088c29f4b9782561bdc17f820b05862ae41c4838d19c2335428c8b971b5202542368f4d19e22244a27853f1a0a314c60e4b9799aa07245cb4c5b905e3d3441890f3157233848738d1898a72b6c1024ad786ba2b5a623c7a70f79310e1ab8191030636ac8c08d52982b1354b3a4ba18fea408417390b695bf133c56ec02915b31bdc566c2e725ad2b2617f800a957f14cc0054ab982560bfc299800b156f0b5410543e7810a13e4849420b87160e241ab82fd057104ae0958ac907ce306410545ff8562584a105c20b0bfe335416d96c48bff0bd4649420b8a32082c2ff81c903062adc161835705720b8404a8f4f260d2ade10580eb041617fc0c18077156e14640e487e11e9a024400d87e7103a0e241c6815d040a13341ac8ab9157e0cdc1988067026608a429b89ad00252afe49c902e9573265c8174ab78bfe072410581830fc214647a6809100362cfc827949f196a4a1466645ff8416150410585ff156e0bd464d4ab78bfe082c28c806d07120e340478181157e1f848798f4d11262adc65a8ab900362b34942820c959b0d5c1ac817f0b7e210a55cc35706b22b6255bc01d293e490c0e28ab715722b3255fc181234601dc0d282cb195917fe10585ff0fc22afc047818100ee0b0c60a4abf982a0b641618d53031e01da55bc35706b23aa22ffcf4d0a320d5c1ac85ff0122490c0e28b01157d17fe105801b01d61334926420b956e17fc1054abf9aaa42646e445ff85b63052105cabf1e9a082c2ff851915ba331400e8adf23152b762ff8ab704162e840d185ff15b92e860478d5b15bb326c26a8adc957f082c55b85ff11222afc0478ab91ab52afe55c81a31ab52ae632893f08417082c55bc5ff06ae33745cb91811a0a194455b8f4d18452ade28c8b3f2316311a2ffc519188617fc6828ba10ca2308a2ffc389071a057410281c90a321c6c388835706aa0d642ff80c512722ae455b8013003602443f788192c561e5455f8daa9033146462945ff8392146462d8cc50ca2061c2e38ba1103222e411485ff026615b4b184c5b839214648c58f4d11220d9262bc5190392462c3f78c5380da4a5255fc3e9157d310e1058c42989b0b4495b4c4387120e340ae820503921464621926f167e311e6458b0119ed310e7a68c1d184722449f84c1d9e9a2244324864f1a1617548ac8cf7099e53725d0cf4d1e923fca5cbc1c506ae0d6466a8cdd03a605fc2f08d0a811f0e241c6835706b205dc047958a95cf0d5c8c084d515d2326a1b5c36b0fc12b7e92181c515992b7632880171a26533c9d5889302663fb4911963095b3490c0488add19992b361ab83591ab642646ef43e7972e04ac56483e71af6082e0de820a87cf2b645668ca109aa0d5c1aa83e705ba06ec246842c87cf179c38d871107160e341ab83551ace1e543c18adf205e00f426f8c5b189a0f941f38c2300f62e8256fc35706aa282c50f83e707ca265403d89e295b32b3465084d50e361c441c5838d1efe58ac6bd8d670f2a1e0c4ae8af9205e137c01e4acd8e360d5c1aa80c515d22b64b158d7b1f22359c3c18ae715be0f941688acc972f2e5c0954c19859a30525cbcce1172e338407584cf2cb635ba60ac2a3277d2b260958ac9182a47ac6704c1581722e5e17a8ca095932e5c564812a972f47ac0954b85802a5a92564c53301d907060d588e882572b2424d902f1abe2b245808ca70382366c28a812b0c92006c01b8d2124863d3444893909603126c1ac91829593362426781c11b36357c1aa83591592329c5748d9729e62b640a888930ada042484281811e952ba62be8ad8959304ac5648d5f0a662ba4575c00b1a412ba628c8357255e46ec67481c50392570c6a64ae3873e2b861ee8fab11892b760e2909895b706b44744ad982a258c2564c6731b2d21a600d80128383199c095416980623d42095cd5f07120dfc09581c1093221a4328864f02d2365a456c73121ed21a61c4837f09320f6c1aa821395ba0d7457f41c19abe0704674812b06ae0d541098d83115a21a46cb865103222b8c56e8aa908760e7c56c8b0108562b24a5588c495b30d5456e839f06ae2b8c4628a9d8e623eaa434cd5f0256084c4568d8306ae0d542f38a9d15c62b7456c87630e6221a44624ad98f222c0254ecd830c9e05a66cd879102d122b66c1835706aa2b8456d8ae90ca2365c3c88aed0ec61cc43c2892112164a2c57542139abe0704674812b06ae0d540c788ad04262b8456d83e507d201dc3f48645195d084e6af812b038233a410986511b2e0d5c1aa81a71a9a4d3c16587e90c8a2a7456c83f5195d2a760e08ce91a9a4d3c3f4864505960f8c657421386ae0d5457183dd15b907060958d5f0e361c441c4837f038212646c18f7f1b2e19443ca8212915b0d5c1aa8a9f153a0f7455041c1ac6604ae299812b038222b448ec00b01bd22b61aa83590376054408441c18382365c6af853306b2037467480e10056121448e8d88838304ac45681c1041523a62ed958a915b14cc221481b80a6004a221c00b01b9)) (q (ReplayFast.packedGroup 6 0x38bc73b89d301d63c2260ec4cf2cf1274e25e807f1c5e39dc37a89d3183a3ab600c84cf122d307671782c91ced274e5668f1b006238bc73b84bd00fe1bd455c82c91d5a0b9c60e89d31de938be5668e2f1d5a12f455c4e2f85aa38bc9548ef5097a01fc3788517159a513c44988991122201c4798f4d1fe63b5c98680c51e123dac86782e700363c6c7ef8695123e138426384f309fe02240b89092a61b068c04052a9a8322b3292fc0c302ae496e2759536a04f224c92f88909e4313ac3604e2fa56e3c82566c4bd159a409c73b8e2f1d5a02ce059800a9c5f38bc25e807f0de2145c8138e7721ab135400b853d284242fe44990a5850a3fb485250638a7a43548d05027897a01fc717902705920bd47845027959a12f4717801500ea1fa43228071204e418c77a80ed01b1418e25e807f20c632ba813c071159a12f49374acd9c5e409c56650638ef2125c37d91e8a04f409c75684bd00fe13e48318e770a1a3c8485f8f090de2418c73b84bd00fe135428c853d261a3b5c0d19114a17f418c73b84bd00fe135400e86f725ae0b848545063802e12f403f84d505ea3c2416486f72875409e83190271ced418e25e807f0a1a3c8426a800b097a01fc37885170a7a224485f8c8503463b5a813c4bd00fe36ce17a800a9b63005492d4acd959a38bc78484bd00fe13540758f7b1ced2b3671784bd00fe0bfc26a800b0dee3ab400e8acc9b5f144c26992a890d721ac7ad44bda04e12f473b8db31b5e36c479090630a22149c78d852b1d5a01b486787f70fde3fb43f8900310fa4544717923185aa3d0a8a8d297111d12f68318db11e424544717801524623c6c813852b1d5a0a6c3f790f3097a01ca918c527204f409c47851ed8fd219147ad5151a04e418c6d88f2111e2532429585271dea3ab478d932705ce47b2895c68b2255409e37c906309ca142c73b801924961bcc27282c90a8e4f5481f87e90ef219148108f5b0d161f1c8958463204d418e6d88f211e12418c77a9231019a03040698e771d5a38bc95687e11e9a4c6c27c852522a14c6e7849231019a39dc0698e2f01d6134478d92f98a4e23c2918c6ff1eca39dc858c0eb099a4f3a831c4b91f0e39da6d8d0631d5a36c477a85090cf253e2831cdb11dea3e1c73b81b30cf215f48ad90b11e12483c71780d109ce418a907d20f231d42c66d884b91de936c628490b11cee36c475691f31dae07240c18019260e49043f08f1b1e9a48c471780312aa63c248bdc52522f548c68f98ed71cee36c47568183260e1f847a68db5839248c26d8d6ad01823c248f98ed703064c1c3f486450fc214ac03785091b6a36c4338857d2ca61bbc16493390da61de4345860d205216fc88495cd2b823c6a952c52b27a547ce33885090afa4c82874c52709b640627c6c52b017e43a260ac59f0b7512f671785e70322062c77a8ed7097a01fc8f988770fbe3b5c77a8071030213440118017182a147c0248f8d0266079c05f94c4a3e7134400b84a7228b15b4843c14d0cfe421a60aced709a2008c00b886d10ee3d343ef8049209604cc77a8071030236bc6d98fa70cfe3e340f380bf04a112f62f380711f1638bc2688daf1b66066c289814d097a3e34b46853d25f219242fb92a529c24d647848877061e47ca25ec51309a2305425e931b270912f604585130a6601c42688023002e19242fb94e11fda1e4c8a2849701b50c1628c8f8b029254942b695132a5e53bc01494e1099e561c43693591e9a3d4c25e8305092e3c22a89d5250ada3e2c4498fed29c254bc78d54ef9e363e2c77754e1899e4f82a64c0d109d21be4a6454cd85a60afaa65c413057d52ae0068064a8af115c15f545588ba0bf2a01c45d2acd4b9622092e4a7af0064b4f8078a75751547b353a380964d767d391a0a657029c055827d2312093c8ec53218bb6069c30742b38bca0aca969c2e7063149be00580daa4d31bd47a68891289d497e4038f4d1fe5493600c91fb80d647ea91dc65f2c11488e3f7887b1126488a481c7e11e9a0a6c481522391464d72910c6f321c9484e29493d6a39b07f432151b78dee513c8c1c89320024392899cf4528f9445e2b6912ca077072459f480f80ee577c3f4419786be065c407883c9fe3086497343a187420d827a5c76707853aa60d780de9ce7062c0394ddf83120b1403c4dab802a1464a4f8cab2cc24e126bdc45b242535be2698513255d359e28594ca810f06ac0434d5b8ce652526aac01d299934b696995129a130d5c662c2cd057132b601b852f098d326e0d9814d244131c60d78c5298bf0d5c1ac81e7033605da62dc35506b20524b344c5386aa0d647e94c438a3224125cbc4d528ae4e32474c1a111d12b9e0a4963095b71f848278d9a95af4d64569c56d15a3055c27591ae957302e40054841a7462182095c12b05fe14cc0058840956b408485b4841957204ac4208ab505ce335255ac12b15a20b2437b8d1900d6210417083592c8e145c27c8505156a1fa48798645112632bca27853d0a7e1de469c86490c26060489484d51a5a247c6494ab582560bfc1058ad10592346455a807695a32104173812a956b063c1698c42908304ac17f820b05862ae429980dd07160e241ab83550dee210462d831905fa2b4456983dd15ad21064208517156921069f8812b05fe082c16186f7172e224c44c90f32042) (ReplayFast.packedGroup 6 0x3a7421a84d11e0642cc89684bc886b005c03a82c31d3a1f8c25e84350fb221b48b29350886b3d349c18d55086a3b1a3f1ce9d0fc645526c2ce9d0fc23d349c184bd1b0a45568598f029b0b13449ef4d81802a3a746c28d811ce6062c3f087e5209e3d3480184bd21663c0c268851f26ba48027d3c67f22aa1f847a68e9d09ee3e9c2688f03216612f46aa81c5062945563f28f810fc23a748aa8f0722c63e9a90fc4fd11e13e9e3f290030fc23d3410880151b0a36048d093511f4e3e2ca0c51639d3a01b42688f032166498425e5155a57e15b49f084d121d23c0a896d0d71d8e126c6c38d83029a03bc0cd952721ff04241b392470025435e00e9124a1672174b518ee4919b07d4ac1485d9d3a136429390e91e0e4be42858e67264e1f8494884bd251e42cc70f416d82da399c035885c82db23340b68e9c919b007446650b38a4e4cd4332859311aa3a7400d85251b5e1f849568e671ca3142c4784daf80da3d3442180910b7e4cda6d5c019243e490a401c1651cce005c6b784bd10063c0c2728dab21ae3a726d5c51b29da074c3f892a710fa04ccacd85812905200e0b28e671ade12f400b88031d3a148c0e992a7026619c42be8d6589b216f2401c0b527b905966b28f0302ca01fc6d78f0700163a746d581c50392200a6d7cd651e064abc981851526363a726b2c03f0a76005c6b28f070a121394338857d26423b1c89693949acb00fc29d8191264e1f3c6b2890082cb13640b28f07255a06443f290030f9e1a2c480856d2165059626c8071002e0844284867127ba15f499f9321097a3b1c9ca81650fca002480190ff009135be29493d2900741bc76347e38baa1f8a29dcd6f00fe144c70f84d11ca214ec32488031b5e399c03f84d1002e008c84584bd22aa412cb6d5155894e15b48d38ec70016449474e4e519c3e35bc401807f0a26134400b80231126224444a8fed10f2400c253930f009219d42b691549b5f36bc03f84d126ae005c72887db21e63fb403a86cb0951394601184d1002e012c024880300fe144c1088d851b0215f472884a910da3d347d396da9ca3008c268801700960a14024868b1ca21f9403a82c304cd3946099851309a221f4728930e9b5f134400b8023112622548798fed200601d4254804b0586458a401c07f0a26005c783821109a2008cb0e84bd100636bc3ed887b00924c3c099858124f615b400588a29b5f3fb425385e91f1657dc76348038a26005c26880232d2636bc4498891112a3fb443c9003094e4c3c025856f022e0eac4018588ac3b084428984d1002e008c6c28d8129e6192c4498891112a36bc7f68879200604cc25384a927b24c3c025856d0ae215bc3428587075604e47c787fb1d8e1f5c03785ca9adf01fc2898e1f09a2005c0118d851b023b94b328f071ade4c643288e671126224444a8daf1fda400c09984a70ada575c763806f2c39599670f8ee500fe005c26894e71cce4b1487980732cca5b6e0058e9cad4f176cb5350cda55a06448665583a466560a40cc5190392024440c87eeadb3074c8bd56d7a61232143f0504b8a3221b47c08f4d10f2225459f93870c4614ea79fcf4d20063e9c825439d86063cfc1ce847087cf0b541f356d58556453ab69ce9d21f23a1ab68c56d03022402b67c2ab29d15b2e13c82fc8fa30d441a987d09147135400b93e310da21dc7c087df112a012ca7984bd0a76192429e88791e9a5b2c0368f6701220c240e288a31e06210c2df9158ad974e3474e56c78cba17542c988d522b24ecc01c8fb68ffb1ff403b409f9cce027c78156c18f4a117432152bb89f24aeab5cc2c305965a2c6c384f90d8a4a22b59c7752339359e37f8d66abab575447356a78936149c2834ae187521cac5704d678cd6359ab52c519204e533ab51c593029a19a426f85baad3f144c00c806b1ce6587eb0f9128a58f3fb4963569da5221f849565675830659d2b46c0192d49308e99e8c22aceb413c3f09394abdb1704ae695ecacd32184a9ac84d2a6957c633485e12be15986b5193f0ac8f197cb18c5290a9d510e2859442ac3f59dc3f0560f9ce6062c9db560984e60c0414554038e2e1c642cf83950d4d11e613c940288eb117c8f1437588f20dd423a55ff849a1262afac52b0a9d3fae1eb8feaabbf2e0c1848bd2ab6f3ee494555999f8a4a2aabad4d7245e490aab3d09b0015555e921922f27fd22b61f488ac9fe30e9c7f85555859a56da9e5c4e5279540a63499028856f003c15b4fe98a4a3fa2954c663255102ce05a80b2a4ff03bc93f43a18e6e0e82a9ac4471e95484e284921284db0aa413643698bc60da2a89c02d2c1d3e1601b8f84a1b702dc86d54a9875a52a297ec12125f935d60958d748127147c04952c5890a4b12944c50525114f26295850b016a4f228a8c51d22a1034e37e80d32c794e76332939ca9f31bf49e354ef8cfa4f6aa41c6712905538629488f0a98b20bc18b54198a4612f279ec1e7017a3cf2934c51324d2433a9e7c7e11e9a3daa98dd28709794aa62ea92f6a5274a3c25e524b8bc207140bc51b58a3200749499390a337422c25e4fdf8182492a78dc5231e1301b44214ef580d2466c12e81089daf1bc47ef4e778a4254e2717c4d926692b3629295550fc24aac00080052369274e0ff83d329a512f67178acd13a63c2415184bd00fe133ca8f8f1a9c5f)))) (q (q (ReplayFast.packedGroup 6 0x4bcc080906f1f120b3428084f70a0a178415d94f524da0cac1798323003645ac34587750e1619243dc88030fe633946838cf319b2074c3c18b528fe721746be87f31a75217642e87f3101e35aa42ecd2b101f0b2c3c18b6c90071dd425e8d0f1bc20b2c3c1880e8e171d4438587e38f2a1ef23bac77519ca341c0c98cf28eeb1dd46d6818f1af91dd60c881951ad51c261cb837306aa3e2428087750bc61c24a7a872104c60a04aa547098a021414a7a827d057514ee29d8709176218bc5e147098c4e188c5db453b96962d243108b54886b00d49bf439d823a0eb445543058b56131c2cf41ab889e08dc10695c5006a004a0b2c279013a5152058c43d0739015e18284bd01623c1c0d5807f0c96015c70f84d5002e059477284351cce14ec253856d029a575c0058ec71d3a075c8da453b860a12f40588f07035601fc02b8e1f09aa556a21ac05703560c1425e80b11e0e01fc3258e1f09aa145400b81651dca4e440a6889321e63fb473993e128f23b1a058c0b10fc6399a058c0b12db6015c70f8305097a007421a91251d8d10d602b80b10a763c0c0b28ee51b0e360ca4340b180e2015c70f81651dca10d405896ac860b0c140b28ee50e1201fc7c38e671f163b1c02b8e1f1b0210d4783470980ae059477285330a765a8c781430582ca3b9405892a12ad609f493c81f31b0e360c384409f89be233202bc1651dca015ca64807e80af0c147338057251e3c0c267809e8f27062cb4f405780ae059477280b100b7055c938405789d602c402b81651fb63b9202bc031005a015c02d87930b3e159c0b291af1dc91e4e0b288051dc90c160b28ee50162055c0d7808109d63bd20b6c15700621384998416582da3c1c0b28f03060a01fc26787931cce200c74e80292aea466a401c30500151e4e0b28f03060a14ec3c980b110063a740158f509007006418281651e0614ec0b690ff1e0d0c163c9816d1e0e02c499283051c3e200c8aa8e66900705b478387e381623dfa182c1651e0613441824793899a1e4c27383051c3d1e4e0b28f0309d614ea0b2c1651c3e13843c94165816205b478393dd00fe13540b28f7f1ccd1e4e05881688c3f0054655430582da200c783416d82da01fc0d5c0b12c9505b60b68abf1d3905b628c80b103563c0c24284cf2632399cb52816d1d8e13d4a2d41ab8a321944058849b02da4e44a678e1f099a05a20b6c0b11126224487988071e9a4c9c7f98e671d8e03bca2d84f7256207144348090816302c41828f02816305b40d58e67018e01fc0578e9d01863b940588f07099e4c6401496a5112255d47638f4d097a068c077924b167d0c160b681ab1cce02bc74e80c31dca031c03f80b11e0e4a3c25e8305081b074c2e085190ca21fbc44988c7012a54c4a27430582da06ac73380af1d3a02c478380c700fe01b499641ab82da06ac781830500fe034405d885d1dc90c160b681ab1e0601ac0588f07060a3a7428c928f097a17048fb80b11e0e06ac781816d261254bc763430583563c0c03580b11e0e05b405b8ee5264e1f849478d85231a12f20d5c16d01623c1c0d58e9d016e02ec772848500fd06ae00c80b11e0e05b401481ab00fe034477293270fc21f947a68f81248612f418284ad0d165b3a182c66502da15b49d441ab899e06ac8799222835702c478384cf011601c429980dd090a00640b69309260e3b1c0c083052a4a412c941416d8356399c0b6807f1c3e10348d190f31126036c0588f070a76135478194f3263510360d5816d01b6038473380b11e0e361c6c1818103163b1c0f380ef029a1a0429d82531e06125401b917f239643720b6ce1f0356399c0588f071b0e360c0b68ee5017e3a746c08ec71f4e4c1c82d8181058603bc0a6840d1e0613449299217021615b42bb93e10e4221b43628f4d22451036077867f029a549c3f1416d8356399c70f80b11e0e08440b280d7099a1344781933f272612f42c0816c8357387c0d5807f019602d47729163016a3a7400e806d01963b9428580b11e0e147ca7084bd0b8221c492141ab81623c1c70f80170a2e14cc29d8f0309aa002c37894dd1d3a037c831889300da00744518133265a15b4b2f84bc81631034733908b0ce6103473380b1018602bc74e916500fe3b9425e864f0a2e143437893f12aae224c44880072002565c2df8ec7035651d430982c31ea902c68b2807f0a2e10347338e1f0a76135400b8f0324f63b940588e9d0cea187c95491a7097a3b1c0eb92a702665a1a30fd27b1dca19d470f840d1cce02c474e801d00da06dc8b2853b1e06005c03f84d50a2e15b49f1886d1f021e4c7a68895047202449c88927097a187c421527ba2ca103473382110166037a8b2c40d1cce032c06380b51dca387c40184d122c72174781440d881a458c038926ea2c7387c038850922c6035c29588f0a2c702fc21a440d881a034405d8ee522ab3a7400c885d1e0643fe92090fe881b01fc8aa8f03099e10328aac07f246e4a3c8968ec7097a5a34772440d8a6601c4221840d1e0644b60a491278062138c893440d9b0644b40d980b702925a6474e92370cea1034b5c9678813f12bc03882ab0de2027a896c53300e2110a87fd2371d8d23362c988cd22b142ce33a84df029a51b26c2c5130a2a4a4c78147e38936361c6c190fe886b399c21a8fa71b0a3b1a21ac6791cce) (q (ReplayFast.packedGroup 6 0x175e394872f17a90e764928756816704040594335875a5822059c39d020a02cc3db87bb0c2102ce1ce8099049602cc4348673154502ce1ce850d0bce092c0d58453013221a402c8173020a1924308860f066a3dfc95b85d7048e09743db94f5131e014c0598b5916ba25ec5b140b38fc602cc54d87f3875a4dea059c91111a6194c059853301bd1f8e5ba8baf0dbe2ea21cec24b0356114c21c8393013221a402c8173020a0d541ce873d02021e5481987b90f6e1d743f18aa311461fcc5a38b75175e2eac5d48b5d292209cc1d68309291224aa551cbc316f21b7c5de47e3820209743f180808fe70e7439e81010f2a1d7438c87b70f720d540d583932066092c2298439013221a402c81730fe6228c3f1898f12f62a6e5eb8b7f0dbe2f3a4bdc72912f5263e30c853b0b3e05448bf80df0a16557a4bdc757120e243c7fa882929262e0c5b395df04e65aa23f1c10104ba01743f1808891472d0c5c98b8f0c4e1e7c495890b260252d45c5826116b11fce0808a9b15621b7c555439d82a20e72342c2730e960eb4a5d8907109a3fd47d483c703aa52821cec09902e60e7412e82b8873b0d540d58393206604041258453013221a402c81730fe61a141ce86410b56164c87e8b48900724ac496890b11a61d5c32985f517550e7608281010f7a53a41ce853b0b56200c4518ba5177212845ce48a38c4e2d1c5a284a1169921fe5e08b530c4e2f621cec6ef097a0e7443f878317aa2e445ec8bc9063e4c0243fce3b1e52002c26a80df15450e7609984cd0b56137c7d7839d0f0638ec79480170016418c75c439d97aa2d4c5b28bb5073a2eb2401cbaf174612845e546858f761a123f9c263011202043f1c50b2ace037a15ec10105791db6326864b1dd11d9e5548a950c4e2ac2385cbbf17122f0c260c757063f2494a4942bd82e606ac22994c6849706ac22981730302531c18f824b0f72060404c8173020a130415e84f90e16022215ec17301320af4385c263063e1eec12e86858b661b0a260c18121b21854160431f830206ac229809902e604140a694c7063e436495d82c0863f06ac2298059029a0264342831f22fe05440c080df0102098c24d810509be09742da94f509821afa18fc1510d0a053402c870b09ea002c18f470b8302247404146858d0a21a4344c6f90f791a16a73873d02e61e543b6909288ff383c6f881891c590cae02b8195031a393a11bc4f309ee190a0d5c059076a1c2204cc059076a11443844059846e0264080805905fe05cc082832b035653d2195c323198908de45185b306e604040b98105076a35f4228832b04fa21a47d287bd0fe655620d5c97b131206ac394827f258609d44c741ab92fe25ec6d689888133040402c8173020a2eac0d5886917ae02643978bd51b0221fc3db8753179e1b6c5e6409982e6360402c81730202228c5c781ab10d22f5c3b385b3177e16ac5d98621069e04145d5855d0e9e264c0a680fb10fe1d4ca498bcd125224ac7e788b7115e4e6c34294bf0bea2f1c5a88bd504c6004c130880301421edc04c8342835701640b9810111462e3c4c98105175616ac5d985b3177e053407d94f5006a200c5a8811d297e188c459892d29262f5c3d68bd50e5e17d48d240598df60a9411b874103561c4c3a88e670fc606ac733839701f6060445184cd020a361424b83350026016427284df007a03ac385433589ea140430741ab854a08dc3a0869103560604451810506aa0cd4884847f0686114443f827d29ea13d42d9860e866b0a9419a847f82e606ac655433581f606ac0c08173076a0d541a1845110fe05345d8431f807a53d211bc2670357125c11b84f509e60cd418f832f0666228c13194f500b2137c35d81ab229a00f422980aa846f0ccc0c08689046e020c86c86890302228c08285b30c2108de0c081052bc206040b983b506aa03ec041847f0eea08dc43f4689830205cc39e80fb0d1246040be85e50f291a260c08333222a399c131873d066a0cbc082835521b2558c30792bb0a02442434481ab0925399e2d988a29c3f09cc9614dad84e65aa41d68729273d2d2635386be91471bec4514237a98e05f411b8b491005185627c8614906b20d403f4d878c5e4eea6c2cf7f06664ada6c1c4f3098d228e0a688a29afb05cc66248a3914619cc6be4d8188a233126bec1050202228c0b992bb2ab133ce3a887bc9157047431788aa91470a94b2b817301f6040467983550926228c6be826305d935f61a1827d126e004a679c3b506aa124c24080fb020205cc5d88173114532ae19482b89763445486c817d02ee2d2627e915691470ca419982b89007114c40148698ea2115443f427f88a21d4c13f887e90bb2a0c009480382ee081223fc45308fe531c86c4177ab5e05da384c14d093106ae14094f482eb5aa43928fbf0ead05ce1da844f029a126416681731f4a0bbc4524173876a113c0a6849902021c240b98261035605d43dd8803041a0bcc88f91730132140ca7a48038356199c0ba41ab876a113c0a6849906e60404384835510fe427417781ab22e61b14a844175820a113c0a683b50932040438481751006456c95d905522e60bcc10648038ea20dcc3ca86fb0f7905ce0b984988fe74aec3ca470b81da3392384c70b076a113c0a68499059a0bbc452870925e51c2e1da844f029a1264099887f1f4a) (ReplayFast.packedGroup 6 0x59e40498fed153d0d661568ca701a2363c26a8b7901a2363c6748b8302550ab61aa82ab04ca0b0cb1a868b01a2363c0958ae716a215b40c081af27ae33a2068c38b07120d5c06884ff0a560bf416040d181a22d14574855315b6139c65340d195b6329c0688d5f160236241c4838d06ae0d6406380bb19d2348400c9241005235345bb81770fde06041564b4595b6329c0688d5f1602362427a85090a1640c4adc8d9719d2006c6908191003248f45bb40d18cfe2b6c65380d115d241fa56dc4e516f633a40358ae906ae2b6c6c48b891716357c5c08d972c8e46046cd8d4d272a17345a24b8b95b636242688b7b170633a25c4cadb1b1200fc5bd8ce915d20e2c1c685092062365c01e8b8121c6357a5c0c4d10046005c1aa932703221f943e790030d1655a256dc03f16f633a400b8ae90a4e578c6908b8109ee14246cb8adb1abe035cb4e963d1b352b6e57490e12bc634846298181045e066c0398fd915b635325c1c35506b2053462996d102192e062938ae92a5259225bdd0a3156d2de6af18ab696ef147c1ab83592486024481d8d4d038a42646cd4ae98df62ba4161820b16eb1be40054b719e56416a5b3c5eb2b992ba637d8ae896cb0054268911726b12d8e26c8cac96ab00545aa807496bb47b482d4ae98df22ba25accab719d12d1e173852527552ba60058b471b1e2ba414286ef1a620b9c29293ab003a00a465e8b011b712d5687a9200968f2ba414286ef0d6e0aac0058b5507160e2417e8ca719260b9c5a394c496ab005c5aa801b26e2126c8174b5589aa012c801889527d92d3626a9420800f145c470889f23c223ac41b8f4d05ce3fa47b58095063251dc22080070c5a523c3b293ea9693145c8f08f4d05ce3fa47b58095063251dc3af8441000e18b4a4793ea968f0b9c1ab8f4d113e3dac8678ed7003632d434a82c109fe131a574cb49168e2d3465e8ae91ba2586469896350d16149403683571eb623844758843211a16fc2e38d5718b60e1c6ba932719fd2d36b1a868b00163d6c698920d11c12d1e09586ef16922d1c5a5c35519352d1e095838b07120dfc1c68b47169a2d2c0d8819b21de33c4b6b8d5296a30d541ac8f6c969b31c40954b4782562d346388d0518a606045a387fc969b04ac87288e1207a314c09581af0336321466e4b498dde363c0958b4911c22d340d9819b1b2e32146a64b4d9b1e2d2e629812a96931b4c5a3c68b2c692d16ae687e0968711cc5a0c86512161d6a551d59925d122f62fc87848c4b187431292ca8db31fa446786450ada22f436c4a9b89aa005c00e85190d9614f496b87012842224413983ab1e9a2a6cb044a9f89a6007428c84a90d9614f496b8701283e224413983ab1e9a0a2c54dc091104a263e22481151f51261e26a870092f71bf46e0476d9dda1db47754925881e5332467c0191fca12b22ebc74106aa004ca1985d711471ddc84e487fa9520eb47e348099df2202473d486981be1c2406b481b97522ef42fa8bd090073e6426a8e7e8fc702ec55c4767a93243da385d3012196196a02cc36d00b11c2628580888e03146483146858d0a09f415c42b3ad5e0acc8ff4685a8660afa2ebc501002514ee3618f390d71014e06e805301590e5e1cb9156878b1354ad342bd92ae24fc184893a84971d7c313844d119d077e22283c4813318640ef405980b20ed404c838f0e11073e313844d2941071e1f790f683571d5c865865482e7263400940b3930e004a04cc101049606ac2298439013221a40b981c70f7202cc3db8a9b020a0af438088a3039e1ca45a38baf174e5244130892b16ba242ca5a42bd974a1ca45df41d5954a1ca455640b380b2071c3dc873d0166040412581ab08a60e4c04c886902e604141aa81d520661edc15e86850c3214ec0a880e101ae16ac8bf966b0bad1a1639e810502a2038406b853322fe1d5c385891111a6194c2f384e50b6a13042ebc59f0e321e52260c2372c610af63b3898f153d0756125810110d202640e387b71535071e082817310d206ac229824b02021f8c1318925038e2e2c5a68bcb174e2f1c5dc86270bae13020e3c105049604040e381cf8e4e1ccc5d541c7820a05cc02c8869035610e4229824b057a02cc08087e3124a0264131897b0d0a03ec551825d020a073c0e3880303aa2d42401c10503aa264c5c78bd52922200c2998aad103603820eac7570982241c5c88ff52941071e5eb8baf17262f645aa8b670e921d5c1d685f5069e1d8c1398907122221347d488d30caa071c1e341cf820a184443f853b0b562d041398b430c4e2f5c5d78b930e921d5c1d685f5069e241c7d481cf03aa3b0a5a1c105168e12845a24b4196ce189c59e4aa382e621a40d58453049604044928247153e1d9c556898f89822ac2342cba517122f045e187330dbe2ef43708bbb0d5e2d2c5df8b5f0d0a2f0a4bdcb7516822dc45c18b7b16f21ccc31384c116fd24963f182630202092c0d58453087202644348173020a1eec492897b16ea2d045c18b7f16f61ccc12e8b572976241c7fa94a10c5e16a45bb497b84c625ec5e586df178925ee21c89250e5a25ec5e78b8d169e2f4c342825d16c11a163b1834f0d0925ee492897b0dbe2e4a4bdc72d08720d3c36f8bd716aa1d2412e8b6704e60eb4a5d89071f5204742d48bb6924b2f645c086df17a11f8e04c81730571))) (q (q (ReplayFast.packedGroup 6 0x5252124c24900cd2f4e31d846129612f469ea900526752f363aa85b4924b1d543a984c290eb1de499c4815a79e4f52407c6750baa23323ffc6951f091f5e1c283810419065e2fb81968d3304842308f3881cb1a643eb868b101e3a440728e3f059223fa072c7ff05ae1ffc072850309ea532c044480f8ffe123407247ff81ca140c27a87ff17a22f3471f939901091ffe74986991d220b1c3ff8e3f05aa275440786f313bd203e35887d68fff0b1c3eb868b0d3223fa3ebc0e50a061f5c1338269179a10741d887fe8faf039428183b7054a1f5c3ffc4990ff7113c22882c08faf1f5c16182df18e238fa3ebc0e50a06249413540e5901e039416a8e3f0d32006440a40e5901e1a2c5eb80e51c7e006434c84a910ee42349ea8c9a8d33126c74a800f09a2321a072c49b1d2a039426784d11d2e3d0c6fb40e589ea021404480e51bee3d0c06282ab1d2e3a441328ca70dee275435889de81cb127424f8d191a3a1a4c390875d0d16126c74a8017004612a443b87df00960a141d28265002e126c74a802309ea12a443b87df0092012c4398f6f10da21e47a488750c8a02240c08d171a3606ec95b81a31d263a6414a87830b8e180c07285710ade04e43fd87ff1f361f5c41492590d321b5c653828a901f2f5c5e98e3f19560b54407849b1d2a13d40428267055637dc06f84d109ca2752655cbd31c7e13d4161808904d6099c65382a51d21329e1618503058e3a4c20a82be97a72f4c1648c9b97a23a425e9cbd317a32f440754bd397a6126c74a800f16aa321eb0a8df697a73a4424d8e9509ea13ec1898ead17a531c624d8c871d2930661ae8a3297af306471f8bd709363a541b68c7104d609a41618c87850a0aac5aa8df698e32f5c24f849d1a3a346434983cf0e4130665eb84f5158d2f5e62d8c191d262f5c5e684431289316e27a84fb11e1306674982d517ad2f365e88bcc97af140c27a89d1058e0b2c7488e3f010a42a47b2832d1d2e1bc45184bd5a28e1c825e9c8f11d2d2f4624d8e95001e133c2688e972aa637da5e6c0eb05a238fa429c2bb064a583240ac2c31ee50c160928304888b11147fc81dd102a214a5e5c273060e0a2a5a0c74916823ea45e4c9070eb52d061438b4108ed2f1e21e92de856f5b1c942852d056d2f16158914e9787170478d4bc18c961704a184bbf854601a4080826497770b247ad88e111d63d348468f6b00024f525dcc1a70bb641bc93f820c976f224c44a80ef03464b1a0efc76303bd2ed60eb93830b9a3d1a476c8ed27052ece27f88f097270aaca8f4b65837602221e7c6c7079e53321b2c0f1037e0db42bc810e852b0d9407d82951d760b1c5c98ebc86cb38141b280fb05860a5475d8b6509f2142c8548ec105c21bdc26a956726963a125b2c365052a3aec07d82c71d7a2b1e0dd908886cb03ec14a8ebb0592393207dc0fb1d7e0d9470282951d76005c2688ac71c9a01d48798893271a3b0407d8ebf06ca38145638e4d002e01d484687e110f21f948018f8117663b0c272867116c92ece0358d431a8e45425d8d4fb16a92b1e14a8ac71d0a0b54ab34ac781f63afc5638f4d11220d9470280fb1d7e0a5475d92d91d8213945d8436586ca03ec75f9231052a3aec7608ab9099e3a145638f4d11224e32563c295219e3aea1b2c3651c991f8e2f5933886cb0a5475d86f3003203ec75f82951d7601d475687e11d823d34a8590cf1d0903ee14a8ebb06ca138c155803100ce1f8c8e88e4d003201d43f4891f0c8a03ec86f8f5a8fc70d94155941d158e1f8c7424ac79d820d94155941d052a022c06e8365052a3aec1558d43174a57e21b2c3651766137c70282951d82002c26a80df05aa2b1a5d9c3651766428c7424bb389b638145d8c2951d761bcc14d8ba70a4a0b9c3f787f5050a40044798f5b0dce1a2c34a86f90d790d9672683650a4e136c70282951d76464c3f0806b176238bc762926120323b0a5d8ce4d06ca0a545d7c0d72c952eb612f86b886cb381414a8ebb232643cc44983651d812eae00e935120263daa5d3c6f328b12e9637b8006901f0a944af4295974a3d947268d49054a1bf407584cd052a3afc2688e052d023d5a14acf651c9a03ac26686fd1a92351429390f11d8623c427c82cd052a3af4b4590d90386203a5d2cec1174a3814add8ba71c9a0b4495b8ec323d63a1475e878309aa005c37894dd2842224c1429001175358944af4ba79d822e9417a8e04974b2e7472682b10a82547c75f4b9d856203148a74b9385565832461c78311852a5e54b8aab06262a825c8c3af0e4a526a5c7c3a9171b08549734b8b843e4b7a029c05301c12e261d4822325ba4dea5c1c45d23892e0622e961a925b1cc497648a9844a11ca1d0c3a11f5a4ef22efc5df0c7920f6317844d1b0e5284459892c8e5f05bc097c09d040d04a609781288e0f047c02c4573822a086c9de44c988364402032c72f06be20f43ea88a9124615cc383878480c7018c017802d0991018e0318065053e05525bdc51d24992de626893d896ef13642634b5996b25b140684b59859a03425a8c525111d2d1660c80d09603074c54a4aeb8ada4f2a573c52921d92b6e2e0864b11852a7e7a78d548aa7199c82243598306072454a434b8b5a1f1a156c2f31a1103460688aeb06b20ab404580d11b1e329c6c48c8706962d6400b84d3071b) (ReplayFast.packedGroup 6 0x1ef44ad872505fe24ec9619059893e126c1398275127e3ccc4a9504b949228444fe83e906b929963118a64a08b244c7d9828ea0630fd41f189f895c728745718a08851f0e9421d83e3051d409e21d83e308e140164db83f513753fbe73187831cb93f9626892c49f5b01ac7d648a388aa228a5ebc01727491a661dd8698889306e45eb408d889202327f0c73706bd1cbe117872e97970e945e54fdb875e52ba6d9c5331b653e9e2ea8fa69edb19a47b64fcf803212a27e3c69124112dde2938b7683bf0fbc0ef49278cba249a7dfc50921d5059619281649f77032ca214ec1807651c2193c3271d8135ee3a88d7a89db13b494b4093802a024a54ec3e91539240e00a8902849f005c9d8414b8296093a7dcc6f12bd1048e47481229f6313e49444fafacae43ea7d6c51322513e9e284923a81db08440764fa391d2521a2e5c5210b95229e01888a6838307049b04f9d8a063dde19982ba9d8b3b145274f7383ae0a52404c4f509363c64a2588089edb140427d8f5783de53027aac4d51c6509167aa8245049a24da7aac00f0022262c12094849e8f103c2eb48a38a0614041c9844f11453cae52b84a114f53c1e5268a7d09422962781c9f1094227b277ac9a90942268a772c3a70602345c13989530d5e24ea763ca430d5e26fa762c4a114cd3b0e1838e1e9d83117cb65441b8856106a6afc7391abd3afe2728ae69d7b1b244ed437789ea0dda75dc011021216bc0874e9d94ee1b3c5424e85881e0afa1bbc08904820212149c49f09363cc2146c29306ee0a32733c00f1f4539367d082be9c0b113c1604dd18ea21dac84e4dc1873e24b26cdc9e1150e0fe45194d9783a648fa6c7c5c72b99362637a95a49b0b00a46d54d8184f61a9a6b5c9530db625826afc73d04d1354e27580e08837106c15f4d4793f60fa4507458b8b1628921f6c3ed07be0f8c4f143ed93a20fb451a4d1987be0f744e643e587ca273c1ff8a1e87cb0f941f489e299e319446784c7fa04e513a63cc6f52b0d263e4c78825051531de267851f00d6587c9834c739b5a4b5a1ded189077931be0ab84eb266131767a7905a989f261450783ef146930ee0ae83bf1e6e058c0e29058984b03149864c0389523fbc4824be98de60b245a382e700023dda5c0c3bb170122f6392875f11792f261c08383013a0bf2118c453046212625d1c3a92aa22e3e7e28d449683114419488b2966b0c4c145837908ed2bee1d78fba9167091c1dc40078de6001c657480d85a651ea20bc76f0f290ed61da826481e700b407943f78bc214c48e6437b9f560dd2180c115087e3ea2147c31308e106667ce8906827b31fc6378d53189e357c4878829027a0c0461281990752040412e8ba318060f845c74199860230946a98c4f027a31fc6af89131f6624444698909101a243c4148c6f18ee0ea4080825d1746300c082826304461f146398c7908e61bbc2fb870b03320de432a828f0a2a0f12180c13d18fe354c6278d5f12263ecc6378c7707521f0418083b506aa04045d18223171a11cc1ba8be9087a10ec1868c3b18ba300c57d8b81082e08d46b5430187ee04045d1413d98fe357c4898fb318de31dc1d48d471806346409e8c25061a2f2479a8be8827b34646a38c0318ee31bc59a822518fe354c6278d5f12263ecc48887d3121e20a41d4813d08ee10f421d88b2827b0ea417f8465060230ec57d82b518ba0d3c1f08ba300f60dec5a0813c86f70dec08a828f17d200fc04e822f01ad34666a38c0318ee31bc59a822518fe357c4898fb3075211cc1ba843d08760c3468c8c3a9a8f31dc6378b35044a31fc6a98c4f1abe244c7d989110fa60d541d483b304ba30946a384731fe210f45f48c3b08f216ea6a3c3a91792351a6bec7430b79357e6378d5787521d6a6a9cd4918fd35361d48fb89a934a2c484883927f932063058f9097930fe464083df07ee31745d184c982de11642644301860230941838c6f083a0ec41318c7905fe352424c83911792016459a4d49a97a24443e9830718de2bec1d68211048e08e459a8d4797d204e608a813897931d241d5844f08a2114c62e8c3b17d20d3c139898f17910cbe1db832f0931351621e84709a870ec420e84989a430ee468dc3db06b9346662e82b518492e461d484771f8a55425c7cbcb1167317415a8c3a8e0709d4148458d823a188c5c783a910ca242c45785890e061d62265c2d701b5111692384ca86fb1d3c1be88b30b19076e3b18b9082bf057c222411ba4ba02b2046c08d0236076a07dc15f042e03ea68bc74d04ee263a5c8c5f9172134266348c7d07c63162206c06d265a1032678c519204e14fa674c5091f61337614d82e70a4a49d265ac25f057518de236818f0c6d32ae3aa85ba8aa313f427b8550994f502ca004bd3a66a5b1a3a3c7471c1a1be40c087471c1a329c6558e0f032a3824247868321c613940a6880504a62f4c3e24b8184f22e02655c679003212e470393d50afa1fa4a8e864510e91d1e3a38ca7852a3f840c78e09014715f433980a29937123c8f447478e8e326a643c51926391d1e6438e0f032a382465386f706da5644169960d0d661d1c60b4ca78592326a643c181190e326e25c8e06990f14cc03882ff0dee0b2400c800b1d5a49bc6fa8e0b0a3250ec5e884cd0c9205347ca96a30afa0944a5985b698e319ecb5a4bd78cf6)) (q (ReplayFast.packedGroup 6 0x214451389db129e10fc5c84a2787e2281c3658a02929f273c264899690a328241f889e08fe7040c94587590e5227fa3c7c00f00223af4a4246258c4a111c0cb81990a0606c40cd968a8c4b1e3c0cc87a9088e08440cb842b0c4a1ce4131841710a20ea43ad890910724ff44a046258332065c215878f0f5218946af82690f2a1d74083895b0752253c3f99551142a25823f9ca7d138629443f98a158882241c7fa82bd0f3d18960cc878f0f521abc12e862514de29cc5008a6906ba0f7450b86e1127b0ad44f7462583320974357819708560b0c3c787a9088e2574312876f25c60ad47c8825712b6003c27d849d0a02190c182894d12c20ea449e8a530dc227b249ec8ab13561b844cc4625842221441d486251406286453e83dd154521465048a89143a0e7c1ee966925d118961d482110ef25544483890912263fd441c8fb30c4a4ff44fc4625887611dc23983dd126228343129492888f111c4ad484f927a0c444ab472380ae24f41ef8942888f1c8c0cb895d033243fc6f08dd1109e070c8a6844702ba27645158a730752110420b8795142e1d741e388511076242c9fe95511402098c533484f8a06106a223c1970386057439190ff1bc206646e884470a02105c3ca95b10eba2854427894308760f1a50ac3a9125224249bd8a27144211043cf86190c4244a450a4a2790c624a421d847307ba289c15e9492944f28340838a58888f06646e8895d0a0228dc8a381c302ba105c3ca95b1141e1d7422383c7109e24a4a4986192252289a8a6d14d1cb6458e1658056a29b0b241638e5ca28f25740cc849f093a10ac82189d11ac60b2467250ff832e257487f81030202253c4a28199075208744a5894126f624e43948909099220e44a183dd06bd41fe8a389fa8e471c8c831c1990e7a2502391c95b0e46451a0cbc011032e48944ae819721fe09646f081990a0213ec6e8894f126e258483182bd20aa35fa831c49f093a410c83187209bc32ba49758d748f1f25744a24197832e25740078011128a24dca4282230f1e2ba49758c531ae91e3e008800f290a1e3c4ae8945126e088c0cc8501093e127427d90431ba241544b082bd029a35fa3c7c78f0331065e4ae81990a02003c008907f02ba562c90b8945126e52141118de112820e7c1f990990e461cec0cb894aa133004400794850332140424f849d09f63744390896120aa0af425e4de18022003ca4281990a02127c24e84fb020a1cf44a58dd10e4217dc4b09055057a378283fc14d20fd289e5138621146d41fe86c89369fa700447e950638a0200443b7878702fa436275ec96112820af44a1831f1d79416639d8dd09f83134471c4ebda516256a4aec1990f6e1eb44ab89610dbe24fc4ab849f0936426215ed05922c508c61d682751f81066675e893b20fe0af44ae914d127e08c44a2830d127a0ad44ad8725033108c64ad895d0e4a3af449d83ad0eb2241c7fa82bd20c6003c00887b10f762584a4281cf12724164a498943056a24f48cd840307b60ffc49b8231076225028cdc75f0e4a0eb43ac890911423ef47a088bd1282252c0838936a29b003c0088307128a1ec43dd8961290a256c22583ad0e4a1d644838ff5039e528482c8938a13b13448cd50598c321884894894c857b3af415e893b12ba255c4a283a50f7e1f1c4ad86670eb6244c7d9828f213926460b98994857b0af482c841d1322257282ccebd20b2453449d895d127e09cc0ba895aa0b30af41d8906308a212648a68ebd1276257434087bd12b641640ba51c58d9205cc1f78a18a29b3af449d895d057a255c187893d04c6453215ec95b12820d7483f8ebd1276255c187893d057a25044ae83e9056a250a83fcebd127625744ad907f02e9466e2678e22a00b40144e4518d93921b244e251638c4e24e275ecebd12ba458c4ae8ebd1321277e4ef83ff140d45964e6835d13c1458e12f914c9323255c366893c82e7003c00881730d9226428abc49f093a0d54ad1515593a20fd44e64d47a062351a0ccc199128945463a887be9ad735ac4ab514d92a21b244ab4d81893e126c6c0514787464bd2894c49d093604b42cf5123875e1d6288fc3af074e28ca88bc7310e4a2822880c2792a7543fe0078011128a52141128934a1df28cc1e18a1c9d7b3af487787b112c143be75e90ef089e1abc83190ff2d96254c370893ea1ff1be4831800aa1df3af41db86b30d5e2ba43dd87b112c243bc5408a8714f6287c5389301120e3fd43709493292227dc31089b108f2298a877c6b31d7a0edc3dd87b121de258287ac49b099e3a9a877c75f0d5e2ba4007801112a6256c4a88943290a111c98089071fea1b843cf81cf127e188449c847912990f0e3b1843b07c60f0a0ccc95b12860ea43ac843b07c60662876c27928a943ae1d4847710ca242c3ac87250e4e29ea871c4cf1d41437e24e849b025a167c33395aca1971e943e04ebd9d7a09744a2895d128258dc4ad4ebd8d66257486589509d3b3a744f18ebd13bd3a7674e86cd0d9629ea831c2a520c5432e367893ca13b477c4a1507f893e126c1398275127e3cc44a9506392ba127c24d86fb12ae418c83f89610dbe24fc84ccf311ad541fe49d86fb12ae256ca5489131f66242441c849f093a126c3d98945068e0a3c79989430d821aec7d085b30b5a1d0449a894b25de2502831c95d0df6) (ReplayFast.packedGroup 6 0x3c0088dd10e721cf452089fd2516242448988391f663cb44ea841314220ad44f5830b17463cd41f989a1099202ca23cc1df144629241aa835713fa2844209c3dd06b9077e0ef87ad03be1edc2094425810613d42128423091e112e0448442882729345238413093e126c36d8f311485104e5268a470dbe27aa147c28f01050e761948f7683bf020c0ef828f8652112a0efca4b051e292439287b108aa020c1ce88b312da448c483884d03be12641db83df87be1b020efc0830a02003c008823904822684059817903be3cdc50843df893e126c1c186a6873b292c1478a490f62291c22a848f073a25b420986cd13a90e761ce828f1492115409280591a4227f21ceca4b051e29243d88a4709f6044c27a854f0106127c24d839d14863ccc4f585bb048e0f7c4df830904e621fc01f891d08973e74041439d851e044c3d884fb09ea153c1ce83df0b75104e1ed8d4315f627f21efc08306720174123891c873b1a5414787b10d810a3e5258113147e020c280800f09f6293414789bf073a18f451d862107be290c52487bd0e4a0cf43ab89071fea1b8442894a1292627ac4d08439142208e497e8bc90e5e027424c8067082221a21efc39d149a28fc51d862114961d7c52483ad05261d6c4f5890708964e3a1ceca4b149a1d7c51f839d148629241d682930eb627ac483844b1fea1e7c0e78619225226821ceca4b149a28fc041800f002229243de8725067a1d5c48389091fea228437081cf13d62684828823922522f2424c861907b6524c45e8a11082602ca147ca4b149a044c51f8285076e0a3c5238ae91d8e2924392839d07be241c7fa86e1039e27ac23c89a087bf4a2c89189fd12da049402c439d94921c9451d839d01061b8442889eb02ca2682147c1130dde1ef2089c113051e29244558a4d07be0ea41d783a3144625b44fe87b90b5e01645258a39024a048451d883d13410f7e5238a4d01060f7c5118339049a1ee41db8a4b0dbe27ac22884990d9a27546a1841120950f7e5248a47149a118c3df875b120e244c4268fb3125e0f7c50883570ede24dc49a89fc92730c948b9493787be284452683f113aa0ad44f58d810dc2290a49ac49f093a1cf41d9872104c20e641c9853a87bf0f741ef89fd04ba2752497c44108e20c2c18889eb13aa0ad47a58a109157044c523828f14921eac52587b314461c941d48759121220e42d086cd13aa098c97689fc8b43360435c428f9492044c3618113148e0a3c51187b90f66293436f89eb0cfa1682428c44d0c5e52822d0c0830652292c1268113148e1b3422182d513a90a3e4df83ad0226291c24f849d06262d641478a4b0e721eac52684410eb6244c7d984712cae1c843c383db0e7216844fe8263082e27541ef8a108b430f6c39c83dd082e2842147c463075a291c24f849d0ef252a48a887bf1212244c41c8fb3051e28443b88fa122ae1cfc4fe8a3907ea3f82089c113137e29241d687bb0f6a1ebc5118a4b149a11043928759121e244c4148fb30b42290445588508b4326fc34586bf05262f2c4f54335949226fc4ea833513d60a4c35f411394920a147638083093a126c3dd87b50f5e199c5118a4b149a0ea43928759120e3fd4aa786e113d605944d0862f147616a42d0859f12da28e408982191f8522ae3da8a4b0f76288c18689d504c658dc4fe485188e20fe41fa89d504c627f2427c44714a91e3e70b84cf1c31111e52484a114f106664b684a112e5020e2238695010606643d587b51ad51d261d483dd2571182e1aa873d0e41111e223819901061ed44ab444792a6020c0cc87ab093e126c4b086df1e6224fa041c95d128a020c0cc878f0c16252c24f849d0f1a1e1c3a48941073e111c1ee894306ae13247d08721127225843aa894d1156256a223c19901061e1c3c68791088d1e3e04181990a0213d449b860f0e761e443c3874912820fcc223d09915d22d6497584468e93066404187870f1a127c24e83550e421d242be93668e93140427a81011f911c8e50d8a210dbe279a0cbc723140d020e0cc84f5032e0214041842b12ba140424e800f09f6004424d8945290a213c4ad87a90e9221444a0878f069a4a2c3b784c9056a241c64089390c8624fc7cd894b297e3b944a689350b5623f2428c197109e066427a8083010a1ea44b0895d128a10ac4ad8011001e521439e8101020e1e5449a894b0eba2854a5b484f8022003ca42895d03324bac427894106aa1cf46e887c4909f25744a2895710a2066427a8085010610ac42783dd0dee01fa0cbc1970022003ca42895d05fe0664428894106aa1cf46e8916690a325744a2895b0752066494589131f663cd446289391286132449b822307e60dd2391ca0d093e126c36f89e50db63cc4502462587ba1bc403f419792ba065c4a242bd882e0afa0cbc62525d6065c0cc872308560af402b844780fe1bdc4ab42bd832e1c8c312844704220af442781990856250c3b784c9221e24e44a8843f1722256a427c94312ae0ad4185893e857b0f7483186250332065c391842b0f2a1dac4ab81970e460f742238211001e0044a428961057a2504a49810104ba24ac49789351276209c7d983a716691c8e4ae862528de066424f849d109e2d6482188510e7a105c39148518c4a111c1088197109e12744ae946f0332127c5ac904300ae34643e28dd10e72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9e041800f0202098437c806700163aa4937423182421ea40898751150e29c41d4875b120e244c4268fb304620cdc1a68a1f087611cc10e89b108c20d7450591570eba1e84193434d8f521d443b8915706ba282a19bc7a90ea2140c19b8a1f0ee2455c50583f113c60ad44fb8307196a272219bc3dd07da098c505423181662ba43d48a8714e20ea43ad89131f66242441c8907109a1d4424f849d14f6128452b823114161d0c7d08721143e1d743d087a3064e0f840838994864f10ec7fc847302ba084410e8225136251ac4bc42318f523cb44f1835d069a0ea4041800f09f60f6c23683f307ba265450f8771056a4b8c4fb89b1015a0c1c4e486af1502345c4bc82e7047e0392090cae90166048451a905908f2162a090ca2b016628cc3bc8725046228b42509301144a242441c88a1066e283c0908375064d0cde51684a1144a127c24e8fa10e861c9483f423194561c943bc849f093a1d5c484883911420cdc0e0c6931f41044e57480b30a0213d424f849d0936044c5158a3303821aa45178479146a1c943ab89091072228419b8fa10e7e289430685f50d661bec4dd8f0d09a208c219bca350e4a283c090832704c60fb2193c7631e8243dc51285f9020e26120e0c113016628cc51684a1144a4c0448488a1087228ac57484a1144a4164980891111a6242441c8a350ea2020c4fd812103820e8ca5c845b23be274419b832688732ba482c8a3514661c9c5158083093e12743a18fa1141e1b3c4e8833706ea43dc02b85f9084e26121bac107189d07065749059146a28ac28084fb13f604843b8845b23be52941ed8401218226140b7899f0c7e086c2d2896a824327ec6a394a4822702cc24f849d0f52044c5378a7107521c940908a670eb212844848913149e20e47d99027142e3e843a18a0107ea52e46a2893d13b1048653787a914e21c941d487510eb2242448988391f66409c50b877122ae24b4500411381661ea408982110ea2020c24f849b043a089421c89af12ee118486f812114c20dd43548a7f09621bec37c800b08863c2c10281c10ca23c321bac439022608944bb82231326040c1ba44398226089410e8ae90f5208443a88083093e12741d4875b12263ecc21c858d0ca61c0c3d087210e861cfc37d86f90016037c04185bb00ba09a2381c4610df61be4005820d0cab04842dd465387521ea428084fb136218fc81391df1339163686f85a512c910e605983a90eb6244c7d9891111a62424450890711ae044c10e87a9093a126c1ba86a908721d042da90df11fa26c44d189ab133618642fa83f50ca611c47a084cf06f21c1434e443995d21d4424f849d09361c843d093a686eb02cc3d48113043a0cd63cf8ef482272ba4059811314de0ea419a8439149e1ca43ac89131f660dd223cc7391ba10dd61ba84770f5210f421d8a7113de285c1fc82b513b110e653783a9093e127482c873f14e23e843928a170eb23f14813433594de0ea45748a6709421c9c527905921d61d641bc843f087a241c4d389ef11ae437c1498a5b1f2e29a2089c7a902260ea488f839f150e25dc5048291143a1d8c1f1837510c622847a0810514a90a463a8849f093a1dc47d091570e86213a089c7a902260dd479a847707b610f421d829113ee26644f383fb0ee24b8c4bf429181661ea4089837508ee10f421d82910eb6244446984391e6a2ba43a88083065a0c9c8ef899d21be4bf42dd43278936186432c84cf09aa3b9c7108f6d24c6399a148cd9b03bf27d415a8a1c822702cc43288db1216209c3ad8113016629e424f849b03be29fc3578f33138e2f2c4fa41df852213449fd81de85231c0c0efc9c701060cec37c800b064e27d413b93f705564272089c7a910ca242c3ad8a8710ce234c413849b0d5229fc08981df0e061acc4e341df89aa134437c8ef68227020c35989c704ea52b4148897709aa08fc32d85f9132502ce08981df08f216345118a3f14920ea43d48a4b066a1d7c3ad89131f6620f405989a125ce0fd408289fc8167044c51f81df144611e42c68a490f52292c19a875f0752126c3ad883d1222234c48488a10e4a1bbc49980830a0213d40078011046a040c30980b30bf20fec3c2865b0caa3be43b085152416561241ec00f0022088c08180b28ebf29245258a23075228fc51c85f526f62444469875f043a26843cfd0df0b691d7e51f849d0936195430c93a6866b16f451187a91496127c24e833507ea0f8c4fe8a110e863e8219aca3f1492288c3d48a4b0e4a25b489189131f66243c41482250752020c24f849d25c22f1c23989a113d610ec50881651f420ad439f83348b1b2ba45118a3f149a110452487c107521d7c2c6896d044a2d0a2c6ca3f149a020c280849f093a003c27d80110f3e28e408185a5016618f451d82230c42163425e89a1208608d46bf479f87521104007801126f62e24483891301663ecc974821d13421324a9a8a108ebf293452483a915d2140424e84fb09361d7c3cf8a3926f6241c7cd883d020227f41ee8a110992190c4d088fd1b0e28ea41ec3db0a0213d400780110166183c1f983e113fa284439e84168f3f003c0088103020a02cc1f989fc8ebf127c24e800f002216f439d8cab0e421dbc50883dd07c227f408380b288f3077c08987c508f2077c08987c688f311e40ef8a23022628fc5238a490752) (q (ReplayFast.packedGroup 6 0xe8c3ad89091072044c0468053150602641d1875b12221f4c3e3835b016204844ef835c824302cc26a808d08aa020c19988b312ea4bfc4d6823909320cbc1ef4053811a1f1c22a84fb09ea153c04c80b30106003c29b812102ea01fc20083e907fe264c50e89e1048201ec3b882b506660cbc07092e300a6019a0bac5370f8e140427a849b091a123c0ba84210c26264c2fc8f231dfa13441108e3702a225da0bac08309ea2d94221412181321cc4059928b121220e41d1853712221f4c058811387b60d7a058c08d0f8e115427d84f50a9e0264041800f00fe10041f483ff01620ccc45981130382260a089c49f093a3e8439f85bc8163020c28183e512fa1dc497182bb132e2d042b989668133023405984f509f6026405884550f66153c0898a07222e280450485370eae242448888a111a604840ef8083001e0ccc459896902ea26040e0c241035701ec197806701c105d62fc82210cb504861188421082226044fc85f9038d044e04680b10f661d448ab87a1093609840898faf28060e5402c85ba816302640468751024227ec8ab8771141e098c08983ed0161048604c817514120264090817584c61d448ab8771011a044c05883f907c6273a090c0990242023424f849d046205d40e08d4682eb281c1d487250eb2241c426808302ea0cc402b830b13ca0ad40d54231940e077e36689cc8243026409089fb011a281c1ed81750d9a097c4e641ab878627e20baca09140e127c24d89b70d820c4c799810513c904861ed808d022602c624f849b1e6636040588a31150627cc4e28307020902c63a891571b02126c24f8f330ee202c44f489f513ce26d482294a881633604058830b061226ea058c49b093e1d448ab86a704de36043b8875d016228cc0ba89ba8163041450e89c7074a02c413189e0820b1c941d48b8f0eb10266046849f09362a145438a0b013228d41d4810507b6044c7998d8113ee27241858d451f8a52d2082c1050227098436041058ea2455c51a8771143e2a1424f849b1e6636044fb830b04c60d041f6805681331d448ab8771143e02345428a87093e126c04c826304c2278c4e486c107d60c3c799899513ee041c6d68a568133023454280b3010613d427d87b314e2153c29b807f091a123c20e841f089502363d887af024208c408283f507c602345048291143902360598231024204141fa83e307f6077c1fc811308da119423483db0dde06ac81889cd06ea1dc422d8f3725c60ad4483815d133627944088307011a2d1c04c87a683571c941828759120e3e6c08381aa860b1d448ab877104c6273a0d5c7250166127424d8ec5066e1dc49718ef5060a12842fa81ab297e186447e8a5c860b275c15a89ed060e09744e041df8ea2127c24e898113061dc47d091570e860c9a082c23101660484082911703be0c141d483352b6e280219ac121016608c408281df060a0ea488b86ef0eb6241c484891111ae228446983351262260411185f925be2f1c32d878506f2133c29a87050ec21a74839433581660484118810503be0c141d4875b121220e488b835e860b140427a87a90c26126c53789931412088c2fc839f060a2e3423989af087a437c4fa8a61052629fc25884371e310c16432883b1b81077e11881050242127c24e81df060a29bc5048419143a3e8439f8a79066a0484041843f087a26bc4fa829302ca1afa19ac39f02061cd44bb883910c60cd220cc43b1b8220e44318335020625da182c231020a445c09083a90eb2077c11881050242127c24e8909122620e47d983050e7e3e846e0841914010c16484812103be08c408291170872353450189131f661b3c8b28305083327e421d8335020625a2182c77108320ad497189e5060a266a21cc8391b822802182c21d178d077e1188105222e02cc09087a9093e127418284a103be1d14762844718923e842fa875b0ece0cda0efc113024208c408283050106077c490883b12160dd4977928b12ee08fc17f80830d661be44e3830d13c201ec22143759aae28220efc121046204140898305222e1acc0ef8a01136e17d4186830721ee27344f282b513f1077e1ae8a6f138e17d41868307115a077c4f04305a22e29544ff83a92b6d041611880b302420c1408281071d8a10e452a83a90e4a1d644838913109a3ecc1e183370ee20dd221cc0b3088e1ca41d48759120e2424489884d11423ecc1e18f41066e1d741bac41525c63bd41a6c21d25cd0cde50984a114310cd688f88a8820b0c141188121066a29bc4c98291143a111c53c82230bf210ec52a872d21ee041449189771f66447c239433582421ea4182823107521c943ac89131f660cd46be8ae90ea2127c24e8fa10e421d741a64335875202cc0828327171a0cd2193c98909422632182c231016604843d487510a0213d424e800f09f61aa48ab875d0f421dc41938613066e0ea4392834d060a0dd43ad890911423d043c285f9020a26221bac72507520044280817d0eba29a450b898b14b610ec258875925be241c108884d1ff620221a6c34d142e25c44c5843b17150d3639283a90eb6242445087850bf2260c4b1843b044a4b7a19bc0110a0205f45378993143a088c2fc843b069a25dc88f8336869b29fc4c98083093a003c27d849b060a298425888091e4e08d431189ae864f044c17f8326866f11cc430884d21dd) (ReplayFast.packedGroup 6 0x13ec478805301621f1402c825f05aa0262058c0590356097c131808d09ea13ec24d87b90a9e3ebc041833307060e3c24c80b11fa506ae04680530106140c3df87bd049a06ac3fd832e8357020c04680530f7e1ef419981ab09363eba0d5c383071e57fa090c49f0936580c1dc408d80b2014c04683db04c21aac090835d15122a0c36d8a7e8243283450386db14090236029808d0f7a1efcb2b8121277e10841aa8eba8243014c04687bf091a11f43de8083049a01642818501093e127409084211a8610443bb87210e7e05d6008810e8243014c04687bf02420162097c0830cfa2472090c00f00223d1c132408d893e126c04682a505b25a54a0a408d80a604843e284f509f623c4340800b010613d422180df28960b7c155808c824313d427d87b9091a153c21240998106003c221824924dd0236214826480bb0b9c00c922c80b3016437c809880b3023402980b30106140c27a849f093a004424d80590e76044c02e812f0f8a2ba437d812124de51cc390876f029a06bc084808904ba1afc14982c0825f01643da809881cb1bec090405d80b21edc04c405981ca014c0598083093e126c09787bd0f821bbc19e800b035604840ba805d0d7e1a9c1ca805904d106660cc8a7314ca26ca0ccc199134e18844d241998c4e18bc52d41758166014c072812f0f821ef43778083067a002c0d581990166014c09787c101061ef419e80e50dde002c0d58503220238140ba41ab8106140427a84fb0022126c11c848f0482190c0bc84bd00ae01fc30984cf21ea3c6476882e7194d05d6029812f0f82020c3de833d076e13d40088443093206ec04481659a860422097c165011a16bc029868103321efc37d868103550396029808301ca05d43df812f03320cec0d5c2ab02410666007806705da0482097c12f0b5e02320bac12f02cb1eec04c412f80a603943de80830f820cf409083db0a0604bc5a08e05116504be28087bd01061f0419e849d001e13ec24d8067076e12641c884530c863052090c91d0105039602986810f7a1f040728083067a49bc16a837681cb020c123800f2c7d023604686810241023605980531e0e026407286fb1e56213c041800f025e1be4005844301be02342c587bb1d8a4c0448389091fea22840e78ef508a605941ed83b91f9612620b2c4a101061b3c45e89d700f60c9a046c0b309421c94041850100220ea42208759120e244c7fa8fb32a9e1b3c30c89d700f60c9c1fd8b8d08e63bd410f8207011a54fc0be412f81321be402980e5109e02cc795872501323c1c37d87570016020c06f8907109a04bc0079612825f1abc14f8a750dc23c0c17e953b08ae162c1e1833681cb02643da81210df60392090c053093a126c9d380830a0213ec7be864281cb213c05980990f6e162c1d487b51d8a1de40298f070a02127427d849b0b7a16d447e86190c8603941118327020213243f9831f066d03960e284410752020c24d812101ca0b0c1818f0302ca099a090c4771dce219c267949c81cb1bbc36a88e11e9a45ec5ba80e481331684361408d833225ba029c053011a1684029808d0d85019624f849d0c15014e0468053013201943d68a3080cb014c23c8357011a026450d87510ed6455c503841300c90266046806500a611e45ac87510ed6455c27a84fb01320c4c18887ab0a9e1bdc09089cd04be26da090c0b3093636e42688cbd06ba22fc1ed910e81330264059808d00a611e427a84fb09361eac2a78a2b0a6e36e42688cbd0227003cb0a40998f5a014a032c05308f22d640468a830f5a28cc18983110381014e04680830a02127c24e809906b6014c3d9811307b601940908a8314662a1c52a839f0e7e3e8450e8431048616bc4bb8667153a3fc40ba96af135e04bc4fa412182260f6c090406582260f6c04c80530f663064046809902261cdc1ed839f00ca56dc54140658132014c08981ab07b6071c1ae839f0e6e0f6c03289771f56020c0ba847113ea10fc4d7863925f901961cf873706b6020c977883900ca0dec57188630bf608640ba8993135e27d431c872e838f026408983130622346c0e0c9e104be271a0d5c3db06ba2a1a0bac30b1a89044e04680b30132014c3d9849f093a044c0ba8a85150e28d41d1835d25160f741f989071226287c4ca8f9b1f661dc47d082b525c61cfc4fb89b114ae0c2c21e8477043225e40d593bb0b52298a0d5c61923bd05d63d9835b02ea28cc1fa867d09360b0c3458083002201fc26784d51c5206ac52a88cf0b5e42ac73841ab802215b47e841758e620d6c041800f09f60d741fa84011a8e26143b882b525c6090c03d80ad13d219f406e80d905fe0cc401f883f2009044e046809900a61ecc089817502422a0c36689e082eb0d6c1ff915482430d7404c411381062a145438a3513c60ea418883f11f7a4ae402b89c9087a0c944fb40538132023405984f509f6153c3e38053150a2a1c53885370e560e8c9458909122220e43e9811314e21154041850300fe04844f183e507fa1dc4979899502de0aec4d88b410ae625e2090c35b0106004419988b3021202c604183331166003c0e04053811a1f1c22a84fb09ea153c04c8083001e014c53783a32516242441c80b102420ccc45994a70802262c12281aa824329b436689d881634a2c484883907461cc4089405381321cc404680531506))) (q (ReplayFast.packedGroup 6 0x44c0c18ffc8227403414a4107805e0a0a082c3cd0581039626c93928167108c24c40b18166043a041c673117d01965d286d280bf134c7cc4059846a2012029c1a9052900460c88d96801f014c02f8065001e1f1c02c801100ca017c04180b106623a7202cc05f00220194007849f0936014c3e387bf0d7616cc7998059145a29ec53c8973138627c421e8307020a43ac1ed83fb07c608640838a1901ca26a202cc49b093e017c032800f0f7e004435d8f3300b21cb48c686c9146227cc7618a828217144cb498f1d096d016624d849f00be019400787bf00221aec79989c9150e01644fb87271c3d041e02f801100ca2642072c77125c502c63408112811b005c4c3405f8106014c2a686b7002213ac4af812e80230044358805280230044032800f0696014a008c01104c6127c032800f0f7e12740088741011900460328053001e1f1c2d980110219003e02f80b101ca014c041854d0b621adc26687b1067a2ba4377810b08c6019428084f5001e13ec00886ad0016041c309812101120b0c2d184eb022618f411c8483092a123c0cc8131097a057c1cd828305c2065c885415f81ca014c02f85a302161ec4041833d022608e40cc850109f618f4275854d099a1bbc24d8cd11bba07046e6412181ca020c029854d02e9041e04180e5067a014c120811281cb042c02f80650106140c02987bd08aa0484120810702be03949cc811282bf017c02980830242041c120815f066601ec04184f509f623c46a9415f8d6a0992090c05f0216014c2d880650f7a140c24f849d0022048439f8fa10212098c15f412180be042c02985b10b46019405887bd01061404008812102e6071c1088239091e05e479b81cf0d9229b452f8a1b135a045c3b183ef0c46057a0e7c17314ce29dc53c8a19238a076a0e3c08300ca3a74199811300a50396041824108420cbc13440b180ca2a1c029805f00ca16c44bc83af0eb6019402f80530b6225e42d18a63021629c448887d31a92282c083899504423f6a02fc28f00be11540e38083002202c407241c7851e017c22a80830a06004412388b3038e073c742810e839f020c123828f0a06017c22a88b32996071e0088d430842043a090c9750d9225ca089c08309ea13ec47881ce80bf017c085c08300a6152c12681c681cb0044086810b20d5017e02980650106044c090805f048e03943de412181060044058808300ca044c3de833d039d044e03280830a9a1ef2085c011208d02c6120810a80cb316c090806503be1f140588503083602c40418503022604bc072807b033a5a2a0efc0b10106090402981c7851e073a058c12100ca020c28181c70f8a0e7405880530106073e275891c838f02c408980e48383005c28988fb261622542b6900325b604cca8a41abab261fba058c0b109ea42220cbc49b1de2389c78793471d4904be0978082816302c40298175810613ac097c6fb24dd02c609080650162125c3e24121802204840ba80528243020c090812f00f6090c12e826322d6110a097c12f00a600440bac5b30b5a042a097c1210e7a181c21485030579048602985b3002216b408640b180a604bc041406581621d443b5806500a6048435a826a825f13ac937412181621d443b5806504c902c60418503001e13ec058812100f6044c937832105823cdc26480ad03360362090c0b10ea21dac03281210e7605d2090c7ab0ea21dac03280530a0213d400887950c1e02ce2d8810881631d44029849f093a410c5ac82ff00160bfc04184eb0995026604c84cf09aa38d204ccfc11e4902362818e4c80b32a1451a83131391014e04184f5001e016404686fb0d661be404c826300a6019c05981010895014e02c808d0df6014c04c82630df21ed404184f524de022408081070b79026604680590df61be4359808304ca0264059926f00f602c2059c08d00b21acc73340b19fa6026604680590df61acc37c808320f6110a029c4f509f623c40418053013202cc48e80b1001e3e7a059c08300221a043e082470482042204cc0b100b2014c059800f0022126c04c85d71f3e51ca04cc05904c61d04058808d15d2014c041800f01321f04451840f076222cc24c963f06ee49ba04cc08309ea003c3408099123a02240808066816302343598058811b014c041800f011a065c0d586c101621efc3de824d0242019c09740b18162140c0d5965700b21ce424f849d277e2f520d5c1970162023402c80530d260aac15481ab03821f14340812e8383020c27a84fb0f72153c005926f06ee037a0d5c0830f7e1ef4aff83891145065e058849f09360a94360819703560bfc24f8053054a1b04041800f0022126c19486a704de070442e8a890dbe27d20e0c3ad2c525aa20d5c053054a02c44e586c1138a020c0d583290dbe26d20d5c49f0936065e79883408163016434580530166020c24f849d001e126c16181ab0ef21ce4131825f2cae1b0405887c50c92070417f832105b62d6439086a70f0e1dbc1378681038e15b475d88cf0cfa3e7c0c08f991f9a200c0e78045032e22ea0e3c05903561ce424f80530162070424d825f0d82020c19086a704de595c24e82ff16b21c843b78263011a071a0e7c9c7137226ec57089b6838f1f1433e81c7137226ec4db86251389071e0cb8a33144a36b44f44197874a0a2c41388650e4623140cb41c189ea) (q (ReplayFast.packedGroup 6 0x1b456f958511262244ac98f4d0b7e40ec59f81c525620a04766438d8de200a403684cf15be08d4ac292d71c4a3324449889105c20b6c1528fed2b263d3443c895f057616fc81d93870d161a4c8638e0f0b02129407bc0f72add0986289812b07f63ee41c682ab07fe031416d8c251a2a09821ffc65127e2224c80086f107fe579402b8ceb2d990ffe2898fb9236e053eb06814e87fb49fc1cd414f9d1234ac0d180ef029e422400984f724fe44ea1c6c6f10a2619449f8889911e6478444a9003112221e44498fed210a3ee41fe86f10a2619449f8889911e6478444d881f112a400c448887911263fb48428fb90ca20ffc6fa81a324da13dc95881c52b7637ec0c98229855e0e3411443ff899e194401193e326ea15b409992c12bae344474484ed07850ff632885130a66037c1fe91b7078637e468f84ec87fb133cb198dfb28923a221fdc3fb05560ff47518281818a58ac14043fd899e5374449900112be1a2c7ad82c72c1a3aaa1fdc4cf29ba2254801889110f2224c7f685131c02008c00b93e3261e4dd4254856d022e04cc34795d7234a07b474743f580660cf21f9c0172a850fc62758082846b2b7c28986f1099e537444c88f323c2005ca8d823487df15d42bd90c687db0e0c1a943eb8a6615ac55f43e98f06513c84b889287cb06a425e42bd8d160af21f1c48121690f7e6fa81a91bf50f0e3c1907087631d343a784b2875f2e8486743ad835238b21d3c87d264508d601494dd0de2224496b8f4d046a2cfa1c6c1330ada575a1a8c797046d08c61848c0a83bb199c554413b832604ec34d41078326061c704405380de4a52002c00500a6397c1188e17071a35c409580eb099a465434581071dde0b2c769410785620b341329195101a54449a18af106a249240ee95e70d52041a1c6c053000a397c77382311c2e463c3f08f4d071a3a5429980dd07473dac1cec01b220d0e36002853304622ae470b427185b209c21bdc78315b50de637d829283bb0ac419682ef21f503ce378802900da144ca6e824925ae2f04449889105d6564c7a688790b862cfc25a811d03b9003e00780f286ef003c8e04375801e2e0a1a9c00f2d1d0d4600787068253003c094411f801e047a1a5c00f29e90cf600796108677003cadc4337801e40ba19ac00f110d0cce00785068663003c79d4013801e004a197d03f16ce1f82122c18b05290016002854104620014122832f05860b2470982ab28250cbe299800b1d5a307437b8e90848b133c12242918556585c06e914e848b1504299800b048a1bdc02b8e9105963072122c0191d5a09148b1400580a608c46f3800529d60a42002c0530462379c2998fcd05221bc472e8533157238fc014806d19be338c28994dd25ae224c44882e1232a331480088072b263d3443c91730d162cfc30b938709fe1b4c36895470d2e158c3158fef0f061df43c08403000a22347328c3b0ba50a462998ab905210c9e34a922709510c867f68fce863f0374b6a4305856213ac149d6831f3d0a4672d8adf1c7d0a3e16e808105460f9c20a907a850349ac27c82d1184a0a3c130426b8546099a130c00f122a0b541f38085054e13e415d845722763cec882405385263dfc0298293178a0c12124d01f29b9014e182826104d60a04124805285030984135830505020a4402b426b84d63baa182c2610462385c6fb8e1b15be384c190830485270a4c62682310526031470b82611bee386c18f832180da06a414a85c7099e564cb61431f852603141188e1b1c2e0c1670a8783099e5374378830191260a9480096388527539c14942bd8d2a588a149c293057a3bac029c6f11dce56140298890857b0a4c130853301be092615e8249035201b414a85c716a21fdc17dc3491ed506ae03681ab219d092628b82611d2a31e41248890857b0984135429385023bac02b82610a66037c148c7831dce133c37894dd112640041558ba885031bd4130826b05220a4c6b682811ddd0a4e1308adf05231bd428b8e951d26460c63c426b8a2e09ac77c428f8e264672140d0e5058e2e9213bc45d1fc60bf2137d6b3057d09ae74c90cf245e31e2130d1eb157d092674c8053990a014a11acd2d04ee134ca0f87010756263a0eec24903b908c611a87dd0461092640988af0b1108c612482311cb6098411a4231846200fc299826284931bdc1244263923a3dfa124c2350462144c2698017261656142b68891112a21e4801930f1b422f5a118c2350462092472d8261802a35846ae84d30a66002c1c68e9084934b64449889121e63d348c985330016433c71f4231846a08c429982491aba35840058e9100da097e28984d32a665372124c0170dea134ca0f90bf11f508c628984d31dd61bdc00b8231283d091616489168487065488e42398d56504a11ac23909aa08d40758e5e84733b9c26a823505f6397a0edc5bd03b616ea11ac01709aa08d415285170de24b54aa3423589aa005c2998ee700161bdc74a94210a3208c61428ceb2a8d08860cd94c6843f0d441a987c883bf075c291818b247d076e39f907c839f06f42ed8178838f005c25641c180163a920bcc00f01de05e493f91c10419066684e8f0b09aa38820cbc6f319b905d691796d882e7003c140801282bf0e9c18088f8826324e48b5412f80d61f8c99e4121801e1424294865f0a0e432482a8fb08227) (ReplayFast.packedGroup 6 0x446c3a383bd829a43e21c6d3590bee401a1b1c513099e017c98387e110f20ec43f28f81200601ac01192a32cf9053e0a79195029e585401784af0d220a8c37d86a71e41053e0a782ab06c6017c60e82c30596504c02b414f829e0aac1b1805f0a6612bc1c6814921b6438c23483bd093e015c165818926b251e4743449fa8264df416194f088d306540c596d2871b0aac002818f07190ef655c8ea2829f0aac1b1805f0a66053c86d90e315a624021c6d60d00ad0d8e234805e863f0db40d88108829f053c2998290851b05cc3534281832a015a07bc363077903ce0a490f880bf0a0407b80f3029e0a3402f94dd11223d3459f903b038a41bc1c6428d807e0c7c15184eb099e0bfc079828100521bc4aab806d0a265374aca88911e9a21e4a1793870ac616244588829051a1bec600431f81e60a040458211029e14cc18f44038f0e369a1fdc01b07d703bc009428187d6053c1fd8e4b01e6133ca6b889103da38f444a900311263fb407b923701de069c14043fb8c3203dc2f380f3029e144c32e83eb099e1bc4a6e8893112222547f68879200615f41fd84eb2c2a054400d920487f7378c00b93e3261e5454aa3873325910fae079821107d50a0694f8de281ef03cc10884af01ed098632585fc846b171c30040f3895e00140a7853304c20a04079823509a645247cc4235a9ba2254801889111263fb433a9149046a21e4289930f0b024f8ca8a856d237d08d6a6e889110f23d34378814f0a2612946f184b500da4b5c59f85812b2a0b840e2862b22e640546f940f3895e001413082810de212bc002814f2292017ca6e83fb1126224444a8fed2006127c20180f3046a3922079c4af000a053c07982491f1638f224fc14f093e07b471e951527c604cca3c4403829e392c0798e8287f7053c6f880f31bc50a0615295f284c312bc0028abf04c21bc421b814f0502017e29984af00bd0a0625780050a2614f42588893112222540118fed10f2400c25a858127c654542b681330cea16e2130c4cf029e2afc378826105560a0473684031c810a06a6e88911e9a224c800814f219e3924872828084c3144ca6e889911e647840a784b104c239b4720806d07f50986a6e88911e9a224c7f69001029e433c724824921ca09849f144b1829e378c56e8de8894b006c01491ad1bc5128e2e69594893f01b4269851311f622447a68879167e4c3c311862b286112762e0864b18450c1637d8304893706e4ade448186ee083223cc49723cd11de37d8abc88e344d43f28f811f9e1a2c3f0887916aa5aec9ec44698a26133c00c842888cb4cb4ab9444b88c61f1a223c651032255b2220c4cd087705342be91ae8873144c2698015085110de33a84eb117d10c63c88c9a88530b246c4442585c21002031c063235e40e440281f51b3d108e2e0864b286a5002210c91d270110768f58dfa8837123c48d4419a3124f4220ac6510009104e24784bc829f539c0a74343801637e2135c1e522e1053e03884af01ee06bc13583430826133c03884af01ee14cc201800b029d100e10880f2829f01c425780f7035e053c2018df8829f53744499001049201c425780f7035e314c37890e507be0aac0a74413868601c425780f7035e133c29984150016104a20ad4dd11223d3486784031c49104e7008403818624521a1c071095e03dc0d7826b06851006abc9088868714cc00584d329ba225480188931fda008c03884af01ee06bc1088343049203cc20094e31d0d1006269824929ba225480188931fda4004378802321ca005c857941f01de0a14af28e8887ff16fc18a434389a6144ca6e889110f24c3c44a900311263fb437882351d46005c25384a92a2a507c399888a84d7032488a42618ada390cabe8e3c821713ac57840f7800a0fac130812b04d603dc1ff865127e222447a68f5305c2144ca1786f1113223cc8f0806d1126564c2e288791fda00a4206881908020d0c6d283ff0ca24fc44488f4d0a2650bc378889911e6478403688932b26171443c8fed2002421444d8029081a133c08593870d2e100c15796cd1ec2128c3e8440399de3d8444b9194868700a466d84cf021646549c3869706850ffe32893f111223d347a982e10a2650bc378889911e6478403688932b26171443c908500521034934881919ce393cae984cf0216015c1ff9386880301b437885130ca24fc444c88f323c200a440c838d11223d3459f81c5285e224cac985c50b7e21e4842840d2cba133c11a810b270e32246f583ff8d2e3d8415743fb9bd2339c12f438d846a379207bc02900da341c37884cf15be08d4ac292d71cda37c4449889105c23fb4ac98f4d10f20b348ca85bf20764e1c452868b0d261a4472b8581094a03dc390426b8a26392432886f11f724fc471e88931122225484290011fda21e4801826b1bc60aac1c68e4107f656ec72143fba3325b321c6c513236e0a06b068e4284d703bc267865119ae334c01190af09da06941e18e4284c3001413082810ca24fc44488f4d167e07147a982e10a2650bc378889911e6478403688932b2617142df88791fda00a420692691032133c11a810b270e1a5c135838c86873d8444b426b85564ac41358d4b06850e3626792b107190d0e7b08342871b32647038f61054a0d0e44b895e84d70b6c062884906862efc358826a85030984095838d0de2)))) (q (q (ReplayFast.packedGroup 6 0x3aca366c05f018631bc0ab816d09d600bc0168dc91b9a018a309c3e10d9a1bdc309800b01b6106a36dd04323d11b3604c912d0c251b265f4828505ce0b245dd868b0d7a1a5476b88ef11ea43cc3fb90e68c27184c1f046bb8016392a309c05f1cfa3c9c164800b003244d42588bd10fd21f84322812e81330f8404c86130d76098c1f886bb9dda3c542d881691d4a146435d8e27003a315c76784d5176e4e4235dc05f17263c3a309c613001602641f8862b81be3dfa309c3e10132002c35d86f70d92037c31586132a2d18ae37b84df15ea18ac28b91b72c6612f2364c3e10132002c5c986ba8d7f0b9c76b46bb800a12c402f8f271d6646dc37b8627897a33c40d48edc81330f8404c8eed1cde05a475280dd0c4e1aec71384d51b62028c10f46bb80be13ec78746278a323bb478a85b103220064224c6f12ad905a604581c081330f8437b81690016037404c84fb0837137c57a86bb0592135489a8ccb1c061fa43f08007204223cc31340998016017c2588e7d003210a41f8809882d30f8437b800b01ba017c20d84df15ea05a4315861308921aee26a8df288931bdc16484490a32540a309c4d51c39112675c8e9b1c96145ca81441b8dee00147938e7d096254121f0cf1300163adc03683e1083619ec35d850d036e418471c86f30a4a0a6c3f790010fda16fc2248613097a1de482e46bb80163adc7898dd71bb63a0435bc019089b0b2403a82758fd21f8481088f31e9a009616486f305ce14945dd8be91ed63fa4867917b28ee1b9c13a93fb004a11348ed441b87c2106c13183f107c1106e789800b1d6e3bfc74084430592006403a87e920421bcc1738acb216e57ba1f0c00b1d6e3c4c79486bb0d6e0f8471c801d0de60b9c14d943f0fde1e5c8009221083601fa1f0cf2901863adc2928f1305ce1bcc0368ad5282e12f416392212c0a2b2c475958f056a20dc0ce8ae506320f8455546b79e521aec0058eb71e26149435b8e3905361fbc8008053244257f477046b780163adc7898f290d760aaca8f86f31dfe3ca40368f25219e0ebc3f7807f0d6e564a35dc00b1d6e3c4c6eb8ddb1d02006416493d50fd21f848468645204223cc7a686f30daa0b9c7b58bbb0c023fa48bd877b0efe51dc01280270d1a170c2268f5c8d6f06a4ac746b5a2f61ace3fb8600863f052418f46b1802e1354aa346af8352174a356c3690e41196e06e8afc8ca706248d14639ab1e173476f4637832a108a317c4d5200d18ae26a8e3a8b5b2a7c82d458d89be16342d6460f833e5a422eed1fd22d90fce26a83f282431754090411380e2044a15bc4df056d176638c860e8aa714b42a944038bb2100a137c50504dd0a3e062828e872f0e2c1cb44b18a2612c2191c323220103d62ee80f4814b15f405246278de62d22312c3571af5188e28a906c8c43137c4074617858a18da15bd335056d183e3898fea8c1b145c7dc460b859e214a303c49718e118060368b50872f0e541cb459b89623c942918eae82ab0aac9a1913b02aa03747a8420f86ee083a07ac0f50b3517f67aa8f228bf7001477b4495890612540ab934289a73c2c74f84d31dcd0a0673482811e190936094859e8483090412686128baf00c427088008ba710e4b3d8e968b6724942d645b18eda193cb1745ada48e4a741cd40fd81fa09922d4c5a917322d841838b7c8b5316a4185830916b516a65ab831316e5168600c8fe6822315fc088458d8eaa567a0bec0ef2af605f2238c07f2c8a11c473f458b8c9e386a2c4c01d0a464d448098f6684c30984a794573803a55d22b1c6670f79078632881e082bf08640af454d829a4c7a2a5d3051c2915062b691c68a6b0074008450783ae192c8da4503899a53ca280d44529e505060a0839a89f700c48ae44f580363d42276c3bf2915134e28c8f0d18fe3b22265cf0d2d4a3b2225ac18b276e4c22259d13b07d512c628a85191d6504fe1b681b1027e4d22130c893210a0982255c19503163a22252c0eb1bc5127e34584aa890b3bf49218f2888e3063472a443983a63dca1d8c1e704410e360da807e86c739cc95582948687005c94d84a88643564410fc2cb0592015a0a7c18b0e8d017e02f8541029e10e428984d3043e12bc19088931fca14f400286ef0862458c238432180be150421c84d321e63fb489a8fcf05961a2cac880568543122c17995112be65554b4d82a109fe476212fd1130d7d053e12f86f100be3074161854118ee00a4267814f00d656144488ad91e9a3d4c59f82cb2b2a0b8402b816127161d1a12fc05f099e053c28980eb00320d0a10fc363090a087c56f805f0a82134c6cc8d95183a024c54d8320843f0d8c24284d30a26017c00a802900d631dc1c68879043e0ec412f448580be121426780eb00be00640a7851308523892242c36300be150402f8c77071a3d3459f81c5029e133c3c98747095e121400281950032144c928842900ad0e36267805f10da22449f085f72d250d8e1b1854100bd096612a8b8104b10d8e1b1805f0a26133c00c838d093e10a46d98057032a3a8a24fc05f0032133c0a78513068714cc2148342871b017c00c84cf029e144c29987cf1f5a1bbc21486cb08e20d0a1b1c14f00be144c29984cf0032002c21483431d460e341b1446986a6046a1c6c05f0032133c0a78513095e12140c5838d000a0b0c0b588770fbe) (q (ReplayFast.packedGroup 6 0x162414b800b0e52174c38182c91bde435c72a472980621624394906e8e8b06b439dd27f2a7a43e2394c00b0e17176c0d38481a4fe1202381c7030e1659d4892801d1bdd1c2e72a85ad1c191c0e70c85ad1cc1175e27582ab0d221b0a2c4c2970062162433d85e7086201fc163919f001637fc00b821124de391c03a87e90c8a1bcc2eb8f5a8b1300c48cf809900620a5c937867b0b1237bc00e86f30d660b9ca1f861d15f9175e57e870b16051626218807f058e006403a87e90fc240844798f4d053632fc65d8024898f0aac2eb838d8cf6159a14bc3f1006107a614b867b0342176c0f29263206607a47eb417582ea402213bc56d0e51094e27081570d0232ac56881472a3e0a7c93190330e4a0f8412981b11f2105f6a0088910b8214547844031871a1bdc04c817d0016131c2c4805f0062247413b8e011d62121626a951684ef1bdc28a82d521aa2b2c0428e1b058e13e40e98e2d21522af40d4827680631bdc02f84851d323ac49ff80311122576c1f58e8e890b1bdc155907b114e017c2428ef88b13131c005838d013205f42c4805f0dee14543818e011d62005c35884d526161a2c29e856d112a1cbe80187298d0259c2381c5150dee017c86a875f1c65162602f80c3282e1bdc16a8acb058e05b478c44c78b120e3404c86f7098e247439744c7871a02642c4817d0dee50044498fed00be192c005873b156e0b5438181b52896518420084f309f2424c22b872909be2494a409247098d1ca66fe801709aa05aa381c6f70e063a9c6fd84df09aa1ca239dc5c10a2a1bdca008f0911211c0e1638681184d16261c6809902fa002c92f85890c730aac453907a8b13145437b8005236e0aac02f960d1d4e0d261a49556890b05d49ff424d8b7a09342dd438d8c7205f404c800b071a38dc75a801d0e06247477e84850fde201c75a82d505ce0f9c48a80850b120efc0c084f909a256348548f231dbe115c0b894c305f91c0e1c686390016026471b817d1d6a0b9c2c484d10ebe3c8a1c6c00b0c7205f404c838d123a1c0c74b89150376068c03f85d31df51c0e31c838d123a02640be85c10d663864381963300fd0e3604c817d0e76002c3a28eaf05aa170426f875b0a421d9c1c647458a360b542e087450ecf1bcc16389dd2c091d7e26f875d835e1d6e16a9089080213e4849923508ae5204360473b81321cec0be46b38d660a6a2c4c01d002e148c2c4473b8a4601b439d874580fe06d42478401123611d48f4473b8b8258122c4cf670b1242943f746af82da166a31cc00b02fa026439d86af1d6a148c0b68efd03a61d1403f81a90c721d3a3a2c6f31dfa3ad4163846d1b520b5448f82e117be571415c46af8e76002c0be809902da1d1403f86af0e8a01fc2e0860103521fdc2e9917a8e8b1d1474b93e70eb323043abc64524411d3e35996d88e8b170403685232c091cee005817d01321cec75a8f230052166c24287ef20021d1403f81a90c7206aa3a2c2c70556537caa0473b801605f404c873b1d5e166c2fd87030e8201fa3a1c7ef01291d0616f873d958e583427c92348e770264005817d0b361cec39e807f0d5f1bcc74b81a90d5e081c746818703762d3a39ece970c9a170416387830786064c2368efb118207142e9885b08120efcae1473b8b8206aa392c7c708aa1ef22cdc6810acf055c568935b049b159c126417d8b3602640be800b0e4a017c73d8e450e6f192c2e0873580da308a392c5150592006402f913517a21fa43f0864b204223cc7a68dc31b7e0094758459b82fa0264005859b1cfe170473c81ab1c8d166e164800b226a1fa43f0902111e63d342cd8dd31b9e009475a459b859244d484687e100d6002c0be80990b8253642cd888e8d93110c27d417d8e4a05f437b8099001649bc364872f1be22e5c724472f92aa1272393c64b0e4d1b2637b8515059200641e28bd12b4a192c26686c91c0105f60be87258062138c1558f510bae110a36dc7251e1105f604c817d00161cbc7308def1c8e39fc258d4ed08371704359417d8132002c3978cff1a0637bc73f85c12ba21b6c45c84df0962471c2b685770afe180c390841b030205f423846db9c8e01b436d472f80d600649ea87e124c201ac36d8e368a6b148c29a42538f8a479423082528a6b005429a47298d0231d2393c68115f9000e00184648e4b3fa4316917a8b17192c2c54723a72646ac8bf426ba4fe09aa389c7c708ea1f12383d0c72469090e0ca940904851c166088307183d1c0e0e98efa82fb0f5c0be4701a4361f1a36dcf4d24c20a6c75a44b18ef21e0c8f4848f00fd0f863d187c482d333ac35840ff89fe553204cc3e101fe026402f8f0f096205a4752851902da137c71384d5002e00743788c7b261631cca1044b181fe0f8402f8f0f013212c4713926f0c2713549d044b180be44b4787441b891e1b6a07fc0ff0132467c1f086f700be0264005861301b6106c37b8e7d096238d4366c2c90789184e896805f1cfa371c6e586b71d6515a613a9134882715b4b4440ff8016184c04c83e10d9a03fc75c8b971c7503fe02f870109be1bdc07f868109aa005c28b8a452b2a31d42f4930a81ff017c38084df0dee380c209801b199a334400991c705aa15a42bf80ff218e48d483d414789be051c2cb880488270b9c7b5943f0fde1e5c800891b2442104a380ce35172e) (ReplayFast.packedGroup 6 0x1a2c16488ce82ab09dc275868102ae4d6c3aa8ae905561254b1f802f2c4609a4353831f06ce42548658154884b1464722423da24e0dea0dcc05f1d3d048e16981b90bb649441e6860f2a9a048c362823d1f61108e0058e46863f055cb1f800d063d0fe69bb944686e3121c23d839a86d7146491f42c58f2e50fa131cf8b04c6395213bc003251e055c275963f05565a0a131c5c70355098616280770eae1fa2088c3710221090e3928c46845722043fb935e83bf0dac03b409987f208aa008c1a900ad000e04c8031000600440ef826304c209dc327800b0846037c12986730485094e3278ea304a63892211c0990062000c00881df1726098213bceeb0016020c06f86131c25098e1308f11001618ac041c4e1010509860058261000a193c02f8f0d1d3e074c8da83f11c4109861318f1083bf002c04c8031000600440ef826100ae09dc39b860d03523a1a13bc64b0b821cd474842618f061cdc74881930de2108a0efcee900163a8429185c101e601fc75086010fee202c7f9858481e717049f38f1b1171004607980990062000c13081df002209dc2128515002e1bc4a6e86b126162254345856d0e5d10968cf8e2484ef133426a843b1c49098604c8031000603cc008864b0b82077c00582610b8253cc4498891112a3fb48018425002e4f8c13b955c884b3c6c6fc426189aa1cd46fc41df8022077c130805f08623c32130c1df0022066416f805f29e638844498017202d077e00881df00be467c78641df8332015c3c180110016017c1308e211d3e15b4283814d1f1e3b22079c6af000500463578011036a388c0058ea101e613343ad40f3803a005c07987d910da129c2b692c081e73d348f885848023467c357800b1d42015c711801d0a46005c78881af002203cc3ec886d117242bc25380e301de3b2c11a85f711d903ce7a684251ecd0046266800b0eb9000e018809901e6077c0018e5b002237a400584d500d315cc720401180be1b24734400383be0264079806900620044001438d912622448798f4d071a2e14a76957f1d0d0e3698393950ba61d1a129c1d32369000e070838d014616c412984df0de2000c7ff8af484a714547758d611aba384c005801909aa18bc1298e90871b017c1c680a31e190e3600286f1000500460ef80f3013201a4018800b0021000e0c8864f0a2a000cab6401181ba13ec02f80dd000a3a7c02f851509d6028c00c8f0d09ea0042129ca9b2ab9077e34081df00d2123c937825483bf01a401881df16b210c412941df813200c403480f303be0dee02f8e6883bf10c45ac825300be01ac24e8f0c81e701a4018809901e6028c7748e6b1e22170400593271d423c6c3f040f3806201a404c80f303bd09560a6941a83bf39ac7118015001649bc750801d03be10c478841df83be3b2c0cfc19f0a9903ce0188069013239ac218800b1d423c440798f0b16b2094a079c0190052077c0798eca84871bc457e40698062026400580690886090c02f82551cb63904734864f03a646d427d8de884ab095410f913521e6224c1bd84d511950dee85e8e1284ab087c02f84fb1dce3a7c1ce8daa8487002c2218e6b1d423ba410f81d31b0a36ac2d68f0b003645747114069848600c404c806900162d6402f82551c8239a4036912d24de37a426a837b0946393a1bdc4d5002e017c7348ced0a2a19ec0d084e31fda129c2b6861125761e343c38fc70d59095602f85150016015c10f91350fc21f947a68f8104aa49bc1c6818103420dec2c495db1d0d16260f48e0709aa4f8c6d18c4309be36b457b438da4de087c89a90f30032017c33d800b21660e3213bc68b04ed138e26a94f6871b38840cc94f71d3d095602f805704aa44b41bdce9f03d23b2212ac1a10bb60794896867b02ae2b449ad85750b3d01a604c800b00623a842918e6b043e00646c982430cf6015c5ac913503d21f848798ecb1e9a06842ed81e500d2388c93785ad242a53dc0e282e103320954760903280d3015c0058ea11cd607a47658d9316b20e34271806885031b6489a4243801600c404c8281048616c402b837b1cb63904736819300da4f921bdc0570032087c31b8ea30de2321a121c0571e2239ac77485c1043e1934121428180622d6404c858906f6094c1404637843e1704325824286f70264018858924de1bc41bd87271cd90dee28a8057043e0f1431b8e248503017c02b82811cd23c3400c837a8c6f1e0c31b45898016015c7888e6b1d4217040ca8019043e01e4241d08d0c0110862e681d70d690936385906e83d34eb43f0934e80d3055c38181e9049a01a214bc017169905d63278174806300c4241850d052e467c21044c79bee072c6fa448588720242241c0990016162424184c70e5200c400584430dee19cc32d864f000a12146f347298dee1454164801900ea2f441e287e90fc2193c6fb902111e63d3464f8ca30049131e2c4800b0906110c37b8031013219cc32d864f09f60012241c4c724de002c0188251aa0219ec0d9857d029a3e542dc8251090652c2263c4c7006109360ab8675123e004c02a824c8e07055c33a88e9195607a40a2426387e2098a2e9c5db035a1cec8374589806202642c48297123a1c0c7bf800b123a1ca410385d30de62af2394ce470bb641bc3a28e9700fe42ec236818f034e2a82381c589052e24740188f7f0132))) (q (q (ReplayFast.packedGroup 6 0x14c743424f8346516c27b817883e314cc005805f002e13545ac8517049e1cbc2f092b30346348c74f81f1070e07fc04082b51d82493a127c4d50bde093a09cc13902d214cc00582538e8a3a8a09cc139011a05a41294255838215cc86a42538382005c26a814d0bde07c612794292bad04e60b485330016017c09c84d52be2093c28b81f0849f14cc00582491d0d07c62c9852d16b24a1438584df007600e43778925100a40cc8c487a5123502360b484d50a660234070805f03e216c41278e6d1cde396c73485150b82535c448889d1786101c720424f82d2023429981f1049e3bac78a800b04a5093e26a806b0a6616c428b92af27223bb4996889283e305a4046824f1cda396c0b484d500be39a40f88e412d4a46ec0b68e4e849f093c02f8f0d1dd6005c26a851704aa3a8c00e861f0d5e4e1489896630b09095602f8254849f135428b824f255e3572127c4d5049e09b428b92af272235847488891112a007479f93b884db1354b39826c849f194420a8d610a2e4a1c748824f260e17b42fb93e3201621b20e0c5330a3214540e04255a50e3c320f8c05f250e39a2046c1690a6649bc0f8808c827317bc74f408d842214cc00186ef011a123c3408254811b14cc00584d508f2146400e808d25ae0a5c29e8273075622441458f4d1056462c3e9813888f3015c7518e410c6e3a920f8c53302d249bc33781f107e7123c12a41f182d214cc00580570e8a1bc4751903d1c8105a60b491eb02d20fcc24881f085eb137c339858283e30bd400280bd05e61bec23c870303e213fc055470385e6125c37d891b23be0b0217ac2a505ea13543818f3d1cca145426f86f12d561ac2381c51729ba22443818e652b2e0a52381c6f1017a4bc417087ff2c810fce0b483f3092314cc07643f382d22d64248826d800a00dc381416984da0b440b492b704db1354075875302d22d643a2826d1c9638fc1f9868b00be4434722426d9c96336426a805f29ba391444881ed04da38f2331c6630baa1d523abcb590eab14b482a86208ea70bd426a85170de2537444a90030e8a017c72286b10d16005c26a82cd24224a123a2c6f10a2e1354a6e889911e647844488f4d003a0a5c046951b25ae462c08a83ab05d60ba47ac472f8a32005c26a92b3038a4e5c8c581330fde452caeb4729833a4a62381d285000917be28c806d002e135437894dd2b2a4c2c358951b112622642f7900111e632bc8f08a9a82d31c0c28b82a50de205a2393c5930c8d1c2e00b84d5261602342b681332cbd1c0e5ac870b0e060bd4299805f19f603b415080048e070bd40318517002e135402f8cf519f23914378870329b91c2e28b86f109aa005caa3868b22191c0eaa3930b112601b454d90010fda17bc36a43cf8c420ada195c3cf05a60caca3246d9879e56441b295ca8d5f3b340898eeb0392527a150c0bd0542454a04cc6f127e25984449889b2002207c04c86d08a7f14fc6f146ad8de21fd47a688f311221b8c37393f10f2e0b843248f790575196e32e943c84db176c0d081e500b70b349f481a10cea57441b48fb10576016c177872104da0e6a243c4870c4118be37d891a8c5749cc37146138df619848114127a09235a417881270419182621c8d548b3f15cc81e921900ad166e0c9818d0529162630c85732aad16160e2836a8ae714cc37780028ad343cc403962d2555159e07682948a7f03b46f34507883a38546788e088a07006c6d744c78872131a280c53f112643cc73987472ad913d600d913689c73e2428291728947238c3684495a7e2423c15744878ea641a223dcf4d226e44c21a2c2cf0689112632585150fc243cc44e88930a061c8a21bc5150c96170428044238b26199c2da42638df6098a1d7c4ff09890cd6064962a865709b4390426389be4a142c98262863f4a142c9803b053f493c2dd42778dbe2b3a131c03b0cd220141f19188847b19440c8844884571bc481e416d838a44c20abc36d054e597493f940d2b120e6a0aac73b2cb90526379922105ce23ac41b90b681871bcc1d740b780be3c3203ac22b270d018e02f8e7a80ab14b419a400f80aa003a016c51326a9003e13b8ae9005a0c7c0618063001e055c05b823d001e015c1658074816f055c0618063001e09dc37781491c8239b428c80b682930064893805f1d3e087ca1d40c387e2018c00784cf04ee1bbc0618e411cd239b4036928f08ca39ba061c157099e015c13b86ef0032449c8168f0c80c7003c735821f00c62b5a03ac1570cea13ac3ce4063801e3a8400c800f043e01d43f488f30c8a133413b805701863c446c98ae90dde19ec29286d50ef21b4c34582ab00c5030e00c86ef205902de02f853d1cd22244a97928f1c9e0cac8278e6e80c712543e091b12c4501861b3837480b70f5c15f400f886e016c007805580c209da007c31f001d01467c18608801f5b54007814900c6449c02f8e7b1d6236fc6e180550ad1003e0a4912700c6017c13b86ef00a2015400780b71ce25b5c76840b784ee1bbc02f8783207a3914729806d2035015616382c91ce1003e13b8ae90292003c1f5868100aa00bca938cab22e1018e0aa805b84ee2ba4016cc6f005a030c02d829f09d6055c0b686811956018a030c02b016e052403041558d02055c0aa84231cfe449c73c82630acd05560ab912715722b442b6859b02aa) (ReplayFast.packedGroup 6 0x7243788476852f0084027805b013204e414b853301b237946f3853f0a2e072408386f127da22447a682cd054a025417082f5914a3314979833e852f041c075413980b6013c0108139011614cc29f8491051701ac70a82951c3a145c2e6826da3ee4d3a127d68d097904e602d804f250e12440024107899a2f4a04cc05b009e00845ac8107027202648f5823d034603bc02f8e3319921784959927f03f2530c14e839b06ce41ea04cc139020e016c02791eb013208f60d1926d09ee1204958409996b20084027805b020e026409c42299e9a44c427a88d482d3194424a4099847a194495981c502d2064c04c41698a2e017c20e8e2927e222447a681690121026607781a3242e4acc0fc81c513a6145c11482d1011213cc0e2865100be093c65c8099053a33aa127c4cd124a093c83495c70afe45a2127cf1f286d08a632891611126226c842881f045108f68f58df70a3201b40028e1505a21e0c37884651c3a14b411e84cd226223542c99069038a093a11ec6f1060214f209cc05b009e008409c8df11c5a14cc37d826d03bb036416586f12ac104e6083805b009e00845ac813903ba38546f58dfb0032146411e41dd8a660774145822b0a7e03cc6f9428b80be0a2c1158dec8517145c0ee86510456323c3c193f10de2224c1f4900105861b4434595b527d24d8a11bc8d50b26140a0eec22b1bcd04e624882f31bce3854002819511ca07f40ee41078042016c0278139020e383c71d806f0b9a162c6114107820e47acad481e1046e1cd4139c60d1be908de39a8df6820f041c29981c3046e03641038a95098e387470881c91c0508de1798107046e09b62488e1a846f12440eecde7000a387422493068273008402d804f027208dc26784cd05a247ac08385330cce077470d8e0f1c02145c2fe81c90a5a164c46a9069049f006c34a86ad0121077626785170de2141c3c1824f052a37d470581dd289d08de8f58236820f041c7168e1b030a383a083c59b020e385211bc05f0cce08dc7198e010a2e53740eec52d0b260774448423780be145ca6e82491122382c6fa852d0b2607766d7816980364a1209cc05b009e008429981c321b204e40ee80d902d21bec55541dd809e008426784cd0a66159c99a878f0c1a17f20b4c53703b904e607581391be1016e0b4804f227a00840278169046e2d6402d8533097242cc7cc41e5897237ca02dc0eb191e06842ed81e500be016c6f6425383121d1a11bc169009e0b3433a857d04a501d616684f309f2556415d919d1e6e0b842ef82370b02071403a42558a6613342438f9884a706cca8e92bb2d1505a60278f2f02d1093e37885c7190a238445c95eb0da105a602780210382093c0b4825304aa12e4131cde30e6e37ca12ac8f7009d094e25c80e180be0382127c4b91bd505a6010804f16b207040b4824f1bca37cc037806927c9093e25c804e838312e46f8416980be12e464782631bd904e607582491bc9048e0cd900e81eb57c471940e1abe237b2034c47f031606346f5404f80d2539c0108e250a66002c6fc806d009e1274713404f804237e428c805f1c42038426688d500361bc40278e131032513c703847b11210386010805f1c4201a429982491c0e57c406f81a3122901a601085331bd200640348e1301c238940058df901ea389c2b9864f27fe321c1c6821e81eb0084299800b1bf214640708e2500be388407a84cd11aa41a432d892700361a543cb81c501221bc431540f5804214cc02f8e210a5a002c6fc851901c2389432e8593250a006ca6e8daf112103860108de9003201a470992ab21e6224c3f0889d0a66017c71080e101ea389c20684371bf103d60108de9003201a470992ab0a2e1f8402f8e210a5a4a1c94286670b26140c6fc4069804237a401080691c4a14cc0058df90a3203d47138573088200640108ca916b214f4ad28891043e565c0918e0681eb008402f8e2119520952046cac1043d01a60108533001637e402f8e210a3201a4af8924d1c0d01a60108533001637e428c80191c4e15cc2cf864b0a01013e010805f2d463882010c08d0ce614cc0b480690006094c0e084d50dde14f444a900304da1ac400b930b0e6615b400580df09be16f457b813326ea013c01092c280d302340b4826d00d20adc129406982d214cc005826d01be023400b84d501ea070400180690dde4c2c29e86b1078a15b444990f3260e060410f83db0f2218443d787bb0d9e2bb458392e5160903d626a80f50ada1da49f140f5811a1754330816904a614b482a824f0a66002c28b826d09aa03d41458181027209ca145cb59257618443c687871f8e1c8207ac52d0baa16649e280f527663edc31f427382d2094c127808d09aa060498387cf0fca1a2c80182f484db05a4299800b011a005c26a8b590cf609b40db82730382000c377930b0a7a1ac42b688910d16469c97b86111e9a1e3414591092b82094a145cd231b3a4e0c6a842738cf62d642ea82530a5a41541e7426d811a05a4299801709aa09b40e080030dde4c2c2b6936f0dde005c26a824f043e2522136c169011a19ec2ea875704a509565ac862084a714cc005805f0e8a3a7a127c53300161d1472041f18cea1842034ce6f00d2396a09cd369260d023609c808d02d214cc005891d04a614cc00581f10b6207049c88893049e0704299800b04aa)) (q (ReplayFast.packedGroup 6 0x382c0e4917b28a61fd455a8e28820f0094299804f05fe03d402d800b00be008409e405b809e03d402f8021004a03dc02d8107099a07046598e33000e06a4714410780b603d407b804f05ce017c37a8021271a5904448874d1e9a04ac8bd816d1965016e07a80f7009e017c0108161099a0704002805b1c6503de02782ff0a66002c01080250a2e041c6fb8e0102ba46dc1ef40f5804a467c0278021004a03dc173805f03c207ac0ce822b099a03d409c8cb3000e4944714422b83c2013c07b805f05ce1bd401096410e9a04acaf88cb283c3013c07b805f00da0084012851702c2133433481c11c66382c2e380530d6a581447781c51c523fa40da83512895070646a906900361a547b592730d7d058602782e700da1bd4010938d15b25654b208893112200243a688071e9a04ac8bd834f198632640b091d281ef14cc02782ff0016008407b8df52be2017c6fe40f78a66013c17f800b0042380464b8c93004a145c03785c72c0a37ec0da944b09e613dc02f8dfd0382051ca3f848f0076444c07b924683834a146fe413d856e37f209cc51720d2235434a812324e63b5a091c00d003644dc8334107804237dc1398e0081c3162c0f08e3a80b718347054021804a14cc01082ff020e24740058f7f09aa4e3444a900311263fb409184d5271a226447985170dea4784358868d002e4c2c3998b9700b634dc0708e8e80b7135400b85170dea4c2c2b6938d112a400c4499001172e016a083c53305fe002c8cf810709aa4e3444a900311263fb426a812387f65392083c05f172e13540838eb104923a2a083c4d5002e145c37a930b0ada4e3444a900311264004358868b11220bfc5cb81af00b63a3c03781ed2b2a3ae42df852d28fe257cb65840080b7092491092c11d11009602d80250a66017c02782ff0dea002c0918ded1bc6379c083813922f61fd47a688f311223fa49ff87970cb637ca09cc1c503a6249c6f9412f8afa04e2095c2e700da1bd402f8517271a2b64aca96411132000401388f32a8e4c2c7f4868f0d1a4fdc2af84be820f041c02d81230a66013c17f800b1bc64864145410780b600940918de70a66013c17f800b1bc63224646805f1bda3794180860d025e041c6f841238a66013c17f800b0dea017c02d80250a2e01ac00c82c908524f545e884cd0fd21f8481088f31e9a4cf48f085bf02460b9c13a917b0632087464f41238a2e37f46fb864f1c06154c8d8906880b7009409585170a66135400b8021172e0bfc37a805f0d62002c985856d0e66016c2f386cd19b2391434681231c7a04e62ed81a701de49fca618f1f22f23e4c1cd412399ae334c070c06f24aa565202dc01709aa145c37a930b0ada4e34449900121e614cc17f800b172e094cabe8262804b04e429982ff24de009402d80e10246017c6f68c8f1f45048e2f386f50422145c00c8123003201ac0d0805f0a660bfc00586f50a2e37f46488c9505924f545e8903f0fd21f8432488f3267a0a04af887610d1e1a3470185c90c46187445b86e911b20b8c34e40e1827214cc17f926f004a016c00580e1191632346448de51bc604bc12a84211be504be173806f00be1bd428b8ad92b2a590400080270b9e1744aa393f70d1e5882070c5e70dea084428b801901c2048e16493d517a240fc3f487e111e63d347f4824b22f5038600c805f0a660bfc0058517192637f46fa842927aa13343f081ed090e380a02dc05f0a660bfc00586f50a2e135400b8b97261615b407081a100b6391433a95f109be184435d894715ea2bccaca87a90f6e187409e40e189aa4e344488b9700be14cc17f800b00b633647228cd51c7a07b431086ba80b71bd428b86cc804b14cc09c82ff00161bd40e0802500b637c46f180e102fa37ca02dc025027214cc17f926f033615340128019027214cc17f926f0382002c37a822b05920b9c89a8c870fd21924091902120c9009609c81c100be145c0128e331bda493470540258272145c29982ff0016070414b82e70dea00946f88de5194e5a8c6f9402585ce1bd428b801927aa2f443f487e10c8a40844798f4d025e016c6618024852f378c700924d1be90a2e6448df11bd6001e1638783000d08ae6f18e01045637ea0e0c05f0a660bfc00584d5172e070472282c91195098e5cb853305fe002c37a85170d9a39249108e4284a74f5472482491c7908860f3822123ea066c1e984fd2655093e0c1874683bb385425e81751bf5070626a86f5002e145c209930a82c709e408d405b8e961d34375404f80b656ec02741398272013c010805f097237b209cc05b009e0cd402d804f02721e443034139809e45dc01081c109725a8c1314099a08250da02dc04f0132313402f805b009e008409c8e2900be37b400286fb0a6612440ee41398042013c02d80990272058c12784910499093e6f38e1501d60b2c37884cd226a0a943f486452d561b4a0b1c13901322d6429681a701de274c90b865b0cba0da42c9857d0ea218443c687210b72054c92786a5088904e60278099189a04e402f805b009e008412780050a2e382c6f68dfd1c5206249ca801903921f841b58f4d1e92002404a816305c20efc662424f8a66016c09c80d9009e008414b83010516094c1278e08860337946f38df300de17343278c2284a7081c1458253260e43cc4498301217a3842180d68d1c06) (ReplayFast.packedGroup 6 0xf1a251ce21196e32cc226449d838a41bc21c449588720bea248c679278d121e16580788903074c145447f986e2fd41898c3088f719dc8e4447983a6072472c4141859a0a9c17a82f105de050217ac2cd05e911de0e281c920de0f12238c29b0fea23cc35986291fd1119637982e70052433ca1f87f10f2e21f49c4863c800b00142384449800a20d2223c0052b6511160028cba8883001465e4437800a3302219c0051ab110a60028dd480ff001403f4425800a33fa20ec00519f910560028d00882700146ec440d800a374a203c0051b9d10160028dba87f7001469943f9800a36da1f4c0051ae50f960028d7687bf00146f743cf800a39821e2c0051ca90eb60028ddc875700146bc43a3800a34d21cec0050cad0e36002865886f7001426b4379800a3c421b5c0051b210d460028d8c869300146c9433f800a39fa19ac0051e510c060028e8085f7001477f42f9800a38e215ec0051e250ade0028ee88563001477e4297800a3a32145c0051dc10a060028ede84e700147064263800a3b6212ac0051d95094e0028f24849700147184249800a39e211cc0051e4508ae0028f0a83c300146de41dd800a38da0e0c0051c3106e60028e22836b001465f4175800a39aa0b6c0051a0505a60028e9682c3001475b4157800a3ad209ec0051a6104ae0028d2e82470014757410b800a37fa083c0051c8d02460028ea080c73efc2bc812080bf0f642024025857e475400940118b2a07e4a894007839248fa002c005002214cc048807105fe110cb6a8006800b00440028091000e14cc55c802500e2017c27d965b01b9017e00382ab00be3a7c02f8019000e145c37884471d62041cab6864900c5041e0c0919680c7017c28b80190de2111c75880eb099a0bb43cd868b1d4e0b2c3fe400580220244003853300e2001403186c88123001c29984b9001d0096045801100e2009417f8533000e003c06e84fb002200948c787e11e9a1fa4810851900322f44045807105fe14cc003800f01ba0b2437b8005220e453c00d8285020d0096008808b00e2001c29980250122003c06e84fa815f124c37d866107f2184a048c0072cb60096008805f011601c40038533004a003c77380dd01223c3c1ce85888123001c155808b00e214cc00780dd00be3b9c6c58b450a3202bc89a87e11e9a13ac883810b2956006c8d980911d92071492b40af800e0196155960d043d009600880eb099a001c15183788023001c0328639015e055c00880070556048c299800f000a2ae402f8eb1004a583475340af800e019431c8011024601940958007015e06e2095c007055641ec48a810124b5004609180110ae6019409e8157000e04ac0ba863900be3c9c012862682af539c032413d827a0044032812302ae15ccaab801b2c2a001a0abc05f000e18e4787413d824604ae2998007001e2e4c002412380ca2e740034065800e14cc55c8065001e110c02f812309f63912091c533000e019400784430022048c27d837b02ea0012091c05f000e13ec73e4065800e14cc55c806300ca04ac00382b100be048a095c0070de20d22091d51f1c8902de0d2815680cb0044003805f2cb639f2031c16d000e596c002402d85f220341ba4011800e14cc095816900164a3c0318011005a01942998007001e001402f80251d4e18340d48e8a804b194437b802480cb14cc003800f251e001437b8519289e22447a682fa805b14cc008800b000e4a3c2998007001e001402f82ab1b7e3ac401682c3058e1cf478c402d8dee001c03282bd02790046299800b0de2001c947802d016e017c74f82ab024614cc00780050ca2134ca278893210a400400882af09425b32091c05f0a66001c007928f000a19449c284cb1122584c0d18f4d0245018e299800702d2003c94780050256002c221806306f6058402f86f7289e39144488f4d074505a60038b9d000e02e4095805f02da0a8c947800500c6391432881b52c26054400d88191ca643e4738878302d21bc49f884a1094505a6003928f02d200120dac05f000e4a3c67d80b91c8a058400282a305fe2d148b096a51126224472996132b8e054407790011e9a006c87c925326e639c41708783195e0b0c0bed0c7057505b68a4800682c3144c212413d8de2145c17386bf11ea23cc41b87f711320c648bd821d267504e63688433095904ae1f88006820f0c7410e809081ef452400740f59ca642b473e40e1847255c202dcf4d0db500961638024809f171c8394025a36e064c7ee402189be41a2003c533004a013c17f8007123a3dfc07a806d009e0bfc299800b000e016c010802501c240246118899112223cc7a68fe922f618b471d8e1d029256a40d481dc81eb14cc02782ff000e24740128f7f01ed001e012919f01ea013c29982ff001600840128107033a001c1d68cc30dea0bfc1638ba500ca32bc34587790d0210044af90512d95001e027805b0dea0084012817d1996001c1f24107809e03d402d802102c2041c71d84211c1d041e266804f01ea017c173806d00b61bd401080250a2e05f4ad48e350c02581483987f7097a1a549b982df036a006c6c1808881eb14cc02782ff0016016c0108e03004a03d48cf8e0081eb1bd4232940100de224c1ef90012441016e299804f05fe009407a891d00b64a34027810705ce016c07a805f0dea008401282b7000a))))) (q (q (q (ReplayFast.packedGroup 6 0x1494482829b23160b8415e848122e606cc33a92ba82f304bc1458001002a14948fd412f80021494097807f034a4c141e68505298e4c440e282c318ba462a097c12f02f20cd400080150a4a01c40458195237a01cc0e287e11e9a241414d82e1057a45cc1668cc50a0a477c18a902d0596036413b4179811605e2097c08b025e05e6a80824c825f000400a812f02f212e42224179825e000400a801d0a4a0ac4a7681d30fde1fc487990030c5a01fc82d82c321f204ccb648046825f000400a85c1025e01fc0ca848300e504be00085350a4a54b42b380710116036c0cf400182f2110421b82f90a4a07940e081d3000201fc0f4818f00321b6c91f81dd005204bc125400182f20be40f281c103a601c404580d9036a06e4a968273040e0d640c1904f037e1f840ee92ab0ad200043f7924283d305e40f281c100fe063c17c81d303d107960bc81b5037201c428341b585fe06d40bcc01902f201c41998e351996333c26c844d1c4e079470e83bd1c762b342af8e10877b0ccc00c8ccb199e11347138179218638d2199c01902f20ef42be8671066612e40a68d6509450cce0bc8333077a006470b90c309950ef619980190a4a01b425a8585097e46e4b07908d260e44d43a383bd043d12d600c806d0972386c8dc960f211a0a54983952d227d0cce00c96750db60ccc25f8e0f1c6613642af4333acea0844038808b23e619c42848e0b27b65344aaf41798de203ac26684b5003200a4257852500da05e470e853d0dfa03bc8f98e3b25560644a9687e90fc248fc25e86452b9a071436485bf02fe1a2c8ef867d2cb20bb419c87c482f31bc425a80290a4a01b40bc8333052a54b48f98e151c360b2c9b691b882f312d400c80290a4a01b404592412486074c3f7923f2b2606043a385bf23e63e240bc84ee8de312d42c280190052149403688151c4e490c3788870896b00640369341096a1f847a690cf1c4e1bc4ae644b580324d04014852500da205471386f10fda1fbc37a84b5167e44d40e29251043d1bd671391f323e2381a378c5c10b9a12fc8f98e068dd7071424e81b32a551ba627b921e8db74aac5e187e08db32f6c5ff821d17f91b4615294e88d9b1bf475f46c985963da22bac57522bd1afe03885ec8d771aecb25437b996e18041bd868d0d1e170c2e2888286f70dec25346bba91a53a235bc07f0f0614942f38071011600fc48280d9155e1b7c55886010f561dac5548f910bd22a92358c70d09e91abe09993ca8d5b2ba43314105879a46a408246a5850a1c0233dc195118519869109035078519663ac82ae8caf42348c7465181da0f3a327c4871ee208d2129c56b0bf508ee17d823b04a5192e37983192a9e1ba231cc193058e48843c1846d0c72239c142909115dd18e6379922108da4c4a26ac59109a907a629181e9237a09ca25ace271c0e12d47124637a242141a316c18f237918aea64800e8c4f54b4131424583220912311c2ff16b1187e33e964b01ae054488c444980e21204224923e898f2bac30141558afa3e9a058c0ef034a0db487c957d02aa02c42d784c68c3b1a2c14283428c273fdc1ba4495ac2a00bc155820b054e12521d3c7ef0fe21a3c09a8fed094e46941d345fd89a2147c00b918b1e0a4de43f8868b050a21f42fe86bc822353b43f8887d03a6148c00b8e7b09a23c145bc914327e9023e0a881a50222023a307c08b047918361f883de8c0f07e4a6045fd8d2a2de22fbc03f0bd917be142966e8bdb022c5d7425f8d16097a0dbc1b728a1178ea648e5a892b44eca834481890212522efc50b0cfe032c9ed45d983ba031419f45d18cda58c22e7c4ff28220b4c0099457227512ce88993f888f7003c0dc445d801e0be2199d1251c3905de2ed8332811f03bc0d29317011e0f340bb94c70e2a43f422e84b28773142423d41658bb6069c077927f15320ee40b245b185fe087c1638dea86b30d642d8439383760e4a2d8c747160238422cfd2832af9162e55e8ab306262aea1b2c3650f1516260e281c92cba0f121f4c2b707ca0fa435b45859c26327c65186b687db3894063837883a303bc4e982fd072a0fb2013c6f305ce149423682c7018642dc6d48831105e074c0e890011e9a227c36a8f5b1ed654e47f4868d004e5284840869c8b0717043a7439987be06d600c81b483bf063c0ef439385ae1c22159c7ef1ed505de07781a5079a023c1598399072605da2bcc89f00b512060e484808ae71be4ad54567856e0b9c1648b708abf149c49282a50a7f0b349df853680c706fc0314127824e369229ece3524823842012cf49004914de166826507d64fa4a7f4533835201fa28cd30500fd050615182cd2c1a050428bd3e9054e12ca28ac0530fde46ca289c86d27c11216481848488631be421840318dde00c2283c4b907bd140e91087832ba914062e384d2890b133c36c86912b21016e292805a851f0a3c39e41798e76081a0aac1a502a9057e0d18178822b04540af42ad8a461212110cc5f044101a60ae806885430ab4150403185fe00c227ac71b0bb1135e2f1860e872f0e0c1cb44d58bc64f0a0edccab03b50a46007829084d7066c13544d38a4a3c22232c1ab0b7e1192267c21f20b5046608c87c88997328c64f844d1c25131e27b854e897f38946638cc308991116203840d089a0de20dac1b9036a111422643c790aa) (q (ReplayFast.packedGroup 6 0x38c6a584d103ca240c7f687ed2c764c1a11bc4e50cca14a4b5189250666035c2a842298022045435f4131866613dc75f41158022000408a86fd1d7e199482b84f92c7a1394ae386fd059a0a9409891732ab2099491593bf0d261a447d0836706ea130208ac1150022077400095c708520bfc5ac80710a1e03ac29c84cd047241a402a869f0e4215fc21141158022000408a8229046e3e2c0e0888500fe09d434580eb099a5af211bc011045209cc56684b9038108a600880010a521994114829f159a03ac99384cd0fc23d3411b8e0b1ea61bf417083451d7d08de2928011046e000214fd3410452149492682948453004400085e10a4a4d04272836300320d1c039829f04521f821b1c191032a152a1a3c0290022000433285290a4a01cc91f87e1038a21e46d7858109761a542f086650a52190c37e84e50c0e1894a69429f802200046598e17003203ac44292ab1c521f9484682751f0212841bd41158972045414f95bb0a4a00541b187e11e9a24141708245237a071400880010cca14a403688430b7e190c79b8cc4853f004400080150a4a0a7c03987e11e9a241437f82e101d61334573834589f245ca14fc8850bc20bfc0c8819516b20a7c29c8eee822b0044038808b01b20054292811506c61f847a6890505c20d1400a83630fc23d34846824500e201fc0e186b72059045600880710116036400a801d0a4a0004442807f088e40b43c182cb090e46f43778b710fd21f940e282e105d2216c80194d32a320efc2048463068e0a14023821907ca04521b2c40908d604547d48047104a2f2a1acc2a50a6d0a7e26c88d5007614a449285930cca0a7a199c4e50cca14a42c98fd9193a0c7a14fcfd90c7a118414f4323827e14a437c85d109ee51fc889960c85fb0b243c1860309421b5a167d28107190046008965b060a0042047c08f00fd0ab617f8b45059a145a13ac2cb22661b22032d0c722e5001e00c80068023019400841b58cfa1f12008c0110c560544038808b279615b40bcc8cf021f1a2c35d40e39e1a493476440118c560064038844307d213ec071810f168a0d2411592411b0a095415e9107229e00444e9802f2205043e89a805d07f2101413a40e380320b241159241043e486412a40d589ce19c445f4005ac1a01fa000c0e3011601c408780e301aa0014000852502f247cc29c81b521863b720dad1f300da1bac30491bd0fde06043f685bf19d105e60bc80050dfe19f40718001003a14940da82cf091a47943e2871307c2477c96782fd0fc23d34aa482ac85fb416c16182a528290b3e2728015003a01c403682fd00e6060486c877506461fdc167853503a617f4152853f1e310c8e482918b05c2071427142fd80da1f848468f4d24860b3e8dc8ef2836b0014071862302f21bfc33e8001003a1494165905b0fd21f843228f4d23160ab40e280ef036a090c3de8cf30e1a1c5c8ef905e836b1de40cd86d682f306d40778525000205e425e82cb20b61f847a6918b038a1fa442d80050dfe19f403688430b7e3e240bf8181077e477c3e290d30f7906d60008179097a0b2c82d87e90c8a001406a8ee30d92066e34586d082f3001437f867d00020354246952d0a720b3c76e955f0e26479427c950e81c700149a080e3000a05e406a819b036a3b320cdc00501aa05e407182fd029a19fc00080ef0336549c90b87a70646087c26785ad0fc207141ff8f1a8647123c18ac6f912350bf625c8ecf23e63c52071c2fd02f2038c06a8ecf033603bc90b80050cfe0534a9387a7062a00040bc80d51d9e03bc90b85e7000a00542928057043e1e0c816819516e21b7c9e58f9117b10bf6002817900024d042e0814d05fa015c2678783032a1f9c7b784c685fb053433f82fc862b1ba498242fd8a4a01b48dc87f723160714999427d834a597493f87d7041a0e542d94277a4a2574c1e682d32a9a43b426b90c703d30dbc13241e5802a00743ed87ef2745067e2bb84d482f3483c000412f802609f417e40d58002005406a819f097a04bc14d8f4f1bbd04be0cf81790002149406a84bd031200148de81c91dda4c1c3f08f4d249a04bc0dac4e50875067e0bc80d500024e0c3f790f3099d05e600090d7000a4d0400080d5033e1f847a68db50a4a2414170801522e613fc0bc91fb1e01067e32984bc81c74d0400240d5836a067c000852501c61f847a68db52706001406a924d1e0106d60cf800101c61f847a6908d025e171c300419f8002038c3f08f4d1b6a4e0c14d819f29fa3bb20cfc0050ce215f40df915b02f1038e05180e282f300140b3c0eb099a5352071c0e3000200547398005272a035486b8f0081c7000400a801d102a038c00080151ce600748928f14825f0a6c9c18f1481c7038c0458071021f035cb25800481c710c4002c179025e000400a852500e2038c087938303ae583c3f791bd1fda00140c1959105621a2ca4b90d081c705e4000808b0afa043c9c187ef21e6201c07183bf269e01fc1b682d32c1a06fc21683230571043e0978001002a0074292881504aa12e4add844881c7075c2e68bb502ce038c0c08189021e0db403f4179833e1fbc8798179066a04bc1458001002a00740da8815057906d62be83ad082606d417782f1249e536c9a7807e836b0eb420991730d8a4d3c039807f03020d9430a419f82f20cd42be812f0002) (ReplayFast.packedGroup 6 0x50479b82730c86191c00385a704c6134457c4055834603fc0628055045209ca02ac1a307b603cc114828b0346571c219807b00fa03fc06282ff16b2022c09b826f1e6e0194131800700aa4b8a032c43305fe2d640cc8065054a03f20ccc01d0a4a0b841928f6722d61fbc3458fed03c9019679b826f2b8e45cc03288a509fe494c1ec960a81ff0744173852501fe066495981c5012a1fbc80092210a65066607f81d1035201fc910805b029223842bc82fa81ff074407f807f2442016c0a488e10a020a5207fc1bb05ae022427b829f051e07442e381ab0a4a0b9c07f829f0d66014c35a88ef1fd21e5c157819908b90abe0e28481000e17ea147d63305ae022c1458199051e2472156c7f723710a7e0e8841b04970b9c14d917b245209cc007843883a314940e881a904aa014c11487ef056e11ec0cc93830579074603f834916b2022c125825503460a7c15b80f3057a0744200429f834603bc1a48b590a4a01b47c5814d08f60af47c79225003a15dc86391b90fee4644854424b849611ec0cc801d224a0af2125c2b70453171c29285150c020024405966680b7003c91088e11e9a227c269805b0536433c8bd8fe90b7e117412581c50f2e001a0fcc377040904de16a909307ce0ae486380df06e604da0bec2d527d24acc15683eb02fa07e4177829d0a6e00f20ffc06105a208a403f814916b2064c3c185250bc2179c959838701de068c93f817d03f20f5c04082e105de0ca41a981ff249e3c7c3f7856d1f2242145cd8b0b044a0aba0bec2d10bc2571c07781a324fe49b40be84f9244a48ac92742678df60f8a114c1a900c107fe93b92b283df0eac6ba84d10bf62354834913100721a540ff9113032e099c16d82b683d70b54155849512be1a443498721218e0f5484940499fda01220f2c017034b13442544137864a41ea07fc1c900a61d0a047c0530529018600080610b8e0f140b68425011e092489884df03fe199c18f408f8002023c1ef8017009e022c06c80610b8a170c20e8415079e186426880491fda129c25485710bd21a3445b89090cce4c0457f404989a2005c00e85250fb61fbc43d8049285e3d4c9f99323026e0ba4715408f800201842e383c5009e023c947830481c703bc0d2931507f9023e00083cf011605d40a4808e80c30004030817503561acc0674061800201b429288431172180440587f70fbe013c1e78061078a178407183df231607142c4913100fe09241e1821b17ad038e00086010fee202c03083c502da0ab2067c3df251e0922030c0010a4a013c7f983ce809f00040278199084a05b429280ff03ca014c3f795c700c2033c1ef801d1ece0a94170916b0d260192030c15d02da109416680e303ea07bc14e941305ea0994177806081c70b3433480e3045209bc0f586430c8213fc2ca82bb2456470a114c48b2a22095caaa918883d70b343348f3704de556466284ff05e20bbc7ab839a83cb00040cc804f03c903fe000804f033219a4315839902ea0a6c35986f30fde16fc2e3815920020f143cb922103d6190c07f807e83cb3e2c1e241cd8fde1f6c00e85251ece4d4402482e9275d06660e68f2f009e06647c58254833307340278f2f0c5606e403685250b8e211c7c0805310f6005c334814d2d4608ac0cc93231a1a129a0efc5bf2d421bb20e6d6a3009e0bfc31581cd049600a40368f8b04e6171cac982b2839b07342688f8b04c6171c35941cd85361fbc7f6801701eb215c5d5404f80ba19a4000804f002e4d0429284e501ea5a8c73484d1230e01b42e38053108e21ec7c09387029a47bc25340f58cd21864b51829b0fde40042928001039a1344910805301ea39c20e6c29b0fe221f480187ef1fda400400b801d00022eac25484a700920a14345856d026616dc2c0932324424fe4738404fa6820004a6485250cd201b46f482e709ca1bcc0e695f120d2379434a804e839b00049b28ded0356000437982e70a5216fc2e38de503d60b1432140978a4a50ac04b4159803a0b9ca1f41558192125c39440e382b2413202ec4e51f75004626c9068800f14b4393400180ba001c00880010baa33a40c0901d0ef2038c0aa8115043d059e26680ea81c70044000852900ee1fa432286d50dde594a003c0e30022001c0dc8b5900ba00040388507003203ac0e084cd02ce092c92082732a5a41bc03f81c50596077a003c0e316b2017400384cd01d60d240e640078022000402e865d0afa038c5ac8bcd02ce001c29c84d1039b0d441b58484800f0074071805d0a4a08ac25c85fb039a46f400381c520de098a0e6c5fb031e060c313807e82cf19742be8bcd0baa5a8c8ac8bd303fe0c7a08ac52902cd038e29282e705922dc417f8011000201742ea807107320b24674901d03021de4049c0771e8a4ce202ec0e30126006408a801100020b2440a805d00364a1425140e380220004038811501260e6400c84bf0a4a022c9268e071f162eba049c019022a004400080710116007440a80d101c636646ca8379046e3c34268809312063fb4aee84ce81c7006400e8815022a14940088001249a038c1a8836b04aa3e2c44282b700fe087c26781910f0609d45b887e90fc21f948de900b0d1a1a3c17482eb10b6400c0e685c30b8a0f1c1b240e38a4a493408a8019003a20540688011000201c4036808b046e08a41088f8b1a9e))) (q (q (ReplayFast.packedGroup 6 0x14a4728804e8253142ca7040cd819a359a082c50b2105016e027805b1f0e001a078d5cd10da069202dc04f05aa016c07882ba80b7016c003804f0a16422416a8f65011603c415f817100c103c6003804f0a162eca02dc007009e3d94045805b052a171c078807b8a16422416a8f65156e2b1c03d9029007a42a491a945701fa04ba01ec03d218d03c665286b31ac500f6363826f0aee03c490394330252164401e838f21821a1203dcbb32d15016e0279231000d013e003804f2992000403d805b19c2339473285290cca4a3c72f802901a6178c17386f30df223c427b90cf287e1fbc3cb90010c7a1ef4910858f1cba175c821405b80b601ec082417d8792431c15f4105809e001c27386f9020a4a3c0a0c2ab052504160278151000239bc11481491cb243e425e405b80b6013a03dc04f000e595408281d30a46001c02794c900da022c03d91dc820b17042918007009e000403687ed11de59542f182e71cee1a54040c2ab0df23c82027c5250282041402780072682020400e800105fe2d64036817d1cca339466f8ce3002e17048dc87ed0fee3d9c8c582eb03b207341ac84d11cbd05f60be81990352001c02781050002343c0a082ff16b2179c045819f82fe425407786fd09ca0a9417686c1051a05cc39c8527033e03fc39084930ed61f120bfc0ef09ca1bf42ab93410f8e1c9412187bd06721c5c2f291df0d8205fca9e820d051a165c88c41a98cfa001a0ccc1050282013c00386fd0cfa12343898da482fb12c40404141820a013c00393410102007400081411cca449414a41418102000425882291cb1041602782ff16b2001c042804f000e1bf4272866515ce415c17f8b5900aa14a427b8089053a1b04b2686872682022c10284c10c7e1e842c795ca8113165432a94c0810b1bf4272866515ce415c02a852909ee181c14e86c12c9a1a1c09880ef05190206000804f05fe2d640038c8f0a4a13949a086fd1bce02246f985290cca2b9c04284f704523794303805501020a74b2686c10d161a5436b88e110f204c49b28ded102e36ba044c001009e001c9a08de70dfa149403685c1178619340e987ed1172231c9f386331bd61e5c24681b4810b000402780072682379c37e84e5191e0bfc5ac85e70a52199457384f709f208a46f2860700aa593404287c70f8a1ce43d0954d0f2902161618c8f2456124a040c7790f061f1c2468dea809f001c04284d90a4e000404580811bd20b9c37980891be6013c33292850b26035c00d85512d4250fa044c001000e149c0718c8b01fe149426c892500da17042c19605108a379c6f588f306e23fa43cb83148103001c04280e309b2149c49280010112065c06880ff010239bc258808f1cb50206040800681ff0e141c880390b19038e01d86a316ed023e33f86f911e240cc38991e509f2246c22d82c081130214003869516ee00ec26c8527098616049a69069003a24942f3800100da149404480d11cde17048dc84b109e21fdc72d88c9284a0b843708635038a075c72786f92066041435891e9221e1ae2044c0070d2a2ddc01d852709b24d34834892500020a6c37986b30fde16fc2e385c12002342c72c90e501c612f2042c00709ca00040448695010a37b46f485250de60b9c37388f50fee433a042c0890d2a001c00b808f0a3e13445bc887b10f202147f68285012b59bc0d2408f8002065c73440898002001c04580891bda37a4b2580d70356013c2e08df2811302244368017011e001c000808b2c96035c35c804f0d1606947348e7d0b821aca044c08f00024d947a6808909a21ae430e86c0811f1be4003408980020a6c73440858fb2005c9a8408189ca022c02780d70ae501ee2c0861e80c30f4c097405bacaa001e003800100f6092401480610602449402d407b80b60574000800700c20c04292806d01020ab403d40818002001c030830100b614940368229079e0ab49c1863680f70004125817480b701ec000800700c20c0402d83cf09620f7a03dc001000e0184180805b079e074c1e285c10a4a01b4300926123ba1fdc45c85812db24f9c0ba807f2486025459f801b05c2092427083af27dd016e0038001078a018403d807d0002001c0b68425011605d402d827700fd01f634086fb092e1c4a03dc001000e018403d8175198a477c032407b8002001c03083010b820bfc31586b307bd019624b862e800f03fc797800680ab199c1334007800e01fc0dd80ff05ba022427c860b2c55001e00381930b3603bc0c080ff0a4a01b4936884909ee0704958801d038a462c3f787f10fee3fb43f69003237217c485782fb038e133434581ee800f03fc17f8b590a4a01b400383ab0f06015414a85c700ca210c43688b9046a180c324856d00f60704062814080f7005c152916b20f61a2c08091110951019607f852524da212427c81c1011e00743f7909f1ecd01561d582ff16b2022c0be823c800f015411480f300ca01ec14583db01fe0b4493684f92456020427b95c7086600fc17f8b590116100409b861303323cdc003826280f7015407f808b047a49b403d866720ad01ee0ff80fe80cb03cc07f808b00ca212417c843705fe2d640be4065845203fc5ce827280ab068c1ed80ff05fe2d640458055045210cc1688783010a03cc27c828b245645cc30982d1010a13e427b84f308660bfc5ac83e72d16) (ReplayFast.packedGroup 6 0x422c001804f28a612f2027c055009e000c013805d1c3a031cb25805480bb06dc02a4027804e007202ac01d009e0bfc001845d05f6514c01384bc809f00740019453097a0b1c37982e7053605643f787f50f2e400481090b70632118c02782fb0cea06ea027c01d0006514c25e82c7174e0a140cb8695005313940cc401d80aa013c0018029003a0af4338850d0a4a01b40de92b701e615f416186ef2599015601482d1003a4adc014404f803a422c014c001005200740ba80031ade39ba014c01d000200a4027824900aa0f3c23b83f100020f3c2928003000e0f7c00b84d11e0a462c1d3943880ab00a4000804f0492015417082a5000245241ef84d1002e000c18080cf0a4a1bec0328797287e3d9cb3b87f510da23cc25488590dd90156166802900020074001830102da2d6432e8cc505761dcc27f84f90d8a3f540a492bf1e6e017a027c01d00060004014830116b2198c0148001003a000c180859302da2d6426f9285246641a45e980390d3e15d40574029803a000c0008029009e430c73e404f8052000c000804f26823992027c029003a000c00084e50dfa5a5c6f985fd23e611e2014c01d0a121b3200ec007000200740148e6c809302140fc4029800e00040148df1067e000c74186650a52149403682cd09ca1bf4b1884f905760b8448287ef0fea013c3f688f31cf600442c9869503bd00a60038001067e000c0698e82803b0074001800700523d9478a40298252007600e800716b20de40038429080e1034292800305b600a411c82a500aa005c268916b00ba1a2c34990c70952156c024405d802e45ac15d868b05c2300a02ac007000207742ec8bc480530b6c0038003066a164c2148667054a4a1426f8055248e0ed42dd401d803a000c0038b5900520de419a8429056219a4064815500ba07747bd84f700ea027c11c4075800e000c19a84d100e90176003802906f2452415840298052000c00380cd26823c02014c003000e3bac02e8f14803b0b7c00383932ca20de2001c0870106000c7c3850b005201f400e8619000e022c14d87f110fa1acc23891250b7e4c8c0af92f91db5021e2be8083037a0314001c07d05fe1864014800315d20a6c3f8887d0106007401f80070116021c21486b308e244942df9323050208e407781a9298609ac15840879efe15f433980df029a5a2443796010b71020e014807d05fe007401f8619000e00040458083067e49bc1289125035a0f12041c07d05fe025c272843b00fa0bfc2fb802880fb00a400e9125010e2d64041807d0052148c30c8007000201b4045819d0356395c73194ed0fde1fb42df86fd09ca0444293827d00fa001c0008d0716b2020c30c808b0cfa067a0d5c19d010601f4014800123e6127437e90c309ca17f4729419d80fa1864003800101160cfc12683c4810f01f40038001010e067419f9501078906769a0808380fa00a400e8007000205d473691f3224a393a03ec07d00b6020a062c67122b63942041c07d1eca3e1c014801d0a461864003806d01163baca7687ef224a1fb476685bf02bd01f630c800701060de4043828100fa001c04382810c32183a043d0d70051020e014801d0afa573c626912504a900a60ce81c90356001c01481dd173a0de2014c1c90356067430c808b037a3dfc04381cf039a031412a91250052020c11541cd8a1a49b40dc41c983560674291806d0a163d940e481bd23e64adc338857d214e0b0c7039125259a4d4c3778542839306ac7b2819d000e0fb4b2541ab833a001c00081ab039239b4b2a8df0839306ac0ce800123e603546f48de50dfe150c9b291248357001c000860d067d067617f8001033a06ac04b91f3039210846f241c985fe0fc404b41ab833a0bfc0038001067e0f7c91b862b078a06ac1e7419d800e07240ce94e703b906760e681a9039a0744a29819c83a3001c0d58280833b067403f41cd85fe18ac00394e7056107260e4805b24623e1c0038e1b0a16001c3a7819d0b9a383c76a80c7289907267c3850b0c32001c04591f328b6057c06385bf0e9e386a0d4c533033b11b40d44087a0c244f40dc407d8d02067400382ff0192021c24b8b59280e5484214849700fa1bec83a41ad800e000419f85db079e0b9c37996d90fea408485b807f035a18146ad4097800e00047368d051a0e1bcc04b8e7b0a4e13640e4862b0cfe37c40cb81590d2a1e5c5bb934d007640cc0da41c9800e000404b8e7b1cda0b9c291808b1cc65b643fa88f32a721a54a118bae812f001c0008e6d0de60b9c29180290392398c0e996d9012e1fd43cb867d0df206d481088f30bda118ca9c831b0d2a0a1479041c9800e0004736862b0cfe37c414d84e50df2013a0ddd0250f8106d637c87c4835717343a741a9858e1bcc9698579105d05c68ad88f0819f000400e8029019d052633a849a825f037431580da81e706f4b36404f8fe221f4014851f09a212dc99186950b02005c3f787f11fda400c8d0804b0266013a02dc1bd0df259b2027c5b7050a15b424f86bc800f001c0278f6500b605c40798007009e142c0a4812f158e12f20ccc6f90d8105c60798007009e142c097817125f23c3a0b8c12f01e6016c003804f0a161394b2586f911e2031c27e8e270bfa07140e492b11d9d03ce02d8171033203cc02b4199800e0e4c02741718b821d3c02d412f800e)) (q (ReplayFast.packedGroup 6 0x1e1c123822f8d0e076a115c0830a12592c47884fd048108a6103820d01aa020c14280810252139437c819929d208a48f487870d0e3f5206ac0830456035409c422b810613940418017007e14241158671045e035c15290c30d9a056c091802309a2012c5ff89bd0fb61f6443c95930c364912117d64b010508ae041850904564be40ad422b802e008c26891d7010608a633c85092c9623c49e5823f22b508365d78082840f035404142058a1614240d585490a8a291493041c7810204a426888cd02b5014602881c683ff444ca7441f98ada471c9d480d683eb0f6c3e38c83083e0d7462840018a1213dc0008245260a077a064c2c9043e4c140cf4001832a06042a2854709ee07d400080c903ae053407785bd242e15dc2bf872104d61a44350954a83eb062c27c860502d20594a08960d05a604fca2b911283df0b2403b81eb8fd2191443a87c683d316bc2d28f1683c347f40f0407580ea00ba0f2c06b23f1000600084aa83c7000425241df800259fa0eec0011a2107660008d2883af000469541d3800238fa0e8c0011a79073e0008d3e839b000474741cb80020fea0e4c001074506fe00081e28377000475141b7800237e20d6c0011a4506ae0008e488353000471e419f80023a1a0cec0011be9065e0008e8a82eb000414b41698002344a0b2c0011a2905860008e4282bf0004755415b800239120acc0011bf9055e0008eb082ab00047004149800237ea0a2c001192d04f60008df68277000474841398002378a095c0011c8104a60008cd882470004725412180023a9a08fc0011d25045e0008e98822300040b4410d80023aca085c0011d4904260008e9a820f00040b040f58002380a079c0011d71034e0008e9e819f000474a40cd8002055a064c0011a4d031e0008c92818b000469d40c38002350205bc0011a39027e0008d24812f000469c4093800204f2048c0010255022e0008122810f000408540838002041a040c00119a901f6000809080eb2ae40024067834e0594550400f8a3a21aa002c00100ce041c15595e5000200141f88156800b0004002800f02d201fc03a864d02c2019c08383a3027a571c0f5407580021e0c0028091001e05a423682c7055613ac0a8814500ea15b42de810d0cce0d6c09d816080eb0004002800f02d219640484067800a01c41484065840e060c0e581bf152900160338001000a1fa40328b9d00ee041a036c68b01d61334176406780022e7408382a3074604f416182cb00fe4654132880d2a2244ec033839b05de0ae4141840f0d524612033c001173a041c09e82cb00fe20341d1951122760a8c08f816700cd001600082a3173a041c03682cb000901b6322806d0546465416682f10d160ae4369844f0dde4612036c001074604f416682a7227617fa032c001173a041c03283a3027a060c0c78191052e01fc0ab85db05b202da032c001229205a202fc65101d6133499a80ed04a501768f580ec809f03b417d402f8002042c00591eb0a0e00ba006c00d021100be07681c080430b2404940038006007401080011d46542c1bc40218002007405c965502ad007600081dd000638947008021018225ea001c01d000600bc55c950b005f00040ab92311c9213a415591350fd219148958f5a805b000437c8156803b0074010c67d03b9007600080211c0207740138df10de60072013c52b016a142c2aa40218df2077200ec003231e1fa432293390ef23d6c345902103ba1be433e86a529d100461cd83f50235001e05f8220800700041618003000e055c7a182c91c91001e16482c315923d0c19d8559218a341c163802d1ce9000e00081dd1c020b0c164909b1be100060038003005e000402780210a160044a708e3a802300740cb869500020084285802f0006001c02e80650022177c7808027158e017a032c05d00420004285802f0006001ca708f2680bb017400e405f804200bc0018007097a004478c4021803a00bc003804f03ba065c34a8003066a017c010823880bf00bc003801d009e077402ec0010536005c3f78fed09a203d2027c04f005e001c0018335251e08e400e82ff0c560ac4061807f00020aacaf2404fa462000600e802f000e00041738525009e000c741928f1cf6433c3fa88f32a721a54040833e809f00bc003800300023a0c19f85290cca00746f881970d2a004473d84d108c900be032805d00be00bc027801d05fe022c9ee85430d5a035a032c01d05ce1bcc02e865d0baa017c2949055005e013c17f800101164d94a1f8f6b00ca1e5c3f78cf71bda517c31e90011fda139400b8197025a484c34a80d7045e07d412f813880cb013c000802f26ca007417386f300ba19742ea805f0a520bfc045943f08ca1e5c26684d128be18f49098c8b0b1e035c117812080bf00bc02e804f003a000c0008415083a033c1ef86f305ce50fc7b580170d66065c3cb87650fde1fc432d8fed200621f412484d117ae4c8c34b84a70952045c2ae868f1ebd00be027805f0002007417f862b00ba022c0979107005e496c0ad84eb084a05b41558af129560f3c013807f05ce1bcc067943f0f2e197416985cf1ad20f2483c86130571017e6b7805d87e2000c000804f060219c400e8df3002e0a6c27287ef0fe23fb4801887d00ba39f42688bd7264644bc253405d8006000402790e90601015615581e8809f) (ReplayFast.packedGroup 6 0x499203bce1d00ee384c290806b0cae46e203bc1c10dfe04f406090b0804307040108e130dfe023c0754021827a0704035809900420b2403b87e1010a38bc70b40858f06385437981c10cd6573437c8084813306048088244811f07042668ae703821334a868e1b00d6329409e8ca109f2006433585570182384c16486f3231e40fc81687e11c2a0214ae68e17195a4e4c7e386a30b32167419540858ef217ac2f981f51779020629580b52651016657480811d7e2ba431184e509f20d5c02c9345033101660408ae92c7a139428584f70e3e0e2c353933f0b2601647ec408196b219f41c4871b0f4e2ba4040852b004e1394b298557017e2ba41aa86f3010a33846858d050b8219343308c5106ba320a042c2c90de62ba400c96bf207d020604082ff071219f438d87a715d20dfc0da82430166082a040cb4b0cfa0e2438d87a715d21c440da8243091e1e52030d34100c219245ac81ad299213940db801501021be4478964b09ee0004268807301a61f9c07181471ede40cc8f487790106042c2a092bc810751fc2c980988103020403088f08103592c2a280010a822402030c0810a5602149a08f87003601ac03085c1010a0204293852b09fa1444a64808f036e056416495cd25961f84041408f80d6170404780d32b9a1f8492680c92269023e035807b885e464a030c085010214ac009801b00c2059c8154061810214ac030810b010214ac03080130036149c086808500f6532407a407b85921bcc035801500f50216040852b00c2144404281090026006c0358191011e042c164802128fa17ac8fb408f810214ac03080850a4e004c00d810d2caa14e407a40858102149c295864d019e016c00d80850276595429c813c810b0204295805b003601ac93087e111c24ce4041c5f9260d020603080810106041c326811081070184040852f0106002a040c4ff0102589c005408180c2192427e80130036020427f808f057602140978497065a1c4a047c4fd01020b4c166807f04c201f2042c2bf057603dc01780150126072404283f300fd021622b83bf090e0b2c3c187e910b6102c204835b08c6099412c82792312095c0b7820e810708ec32682528103062c0ca851902e901862948531000a021c009801b002a01ac296808b00c2044495687e10fca57347c085e91219018629485310026006c296806080f70cbc8c94061800a021c00a808b09a212e403e86f305924d642fa903e80a32cb4631821b17c500f605c80048077134401d40398cfa06d2009c05b0026539c066401380a20a9402882db00724ed40094039a052004e02d80810bce0144030807f0f063cbc088819300f6068c0ba85c700de0b6c07e8087002e024c0e4907b12be00f48ce801306ce1a2caac922b07aa3e9401c80f1011501ee797811105b6024c0e4926d222a13e403d9173245641ec19482f106ce2e6c9278375161608645a9407b812607249da8795082e1c6409b406180a20a94af240518e82016c03d814d035e01f43798081010e024c0e4807f00c206340ba80ef1f1e48942b6857700a21a2c4af82d50e0d018602d807f0f0601f4163807b035e422416a840109f22db4849968b01de018203dc05b00fa020406f81112c6618e403f405b9eca016c0828081035a01ea02dc1050726020402d81d700f5016e041863900b5020e08280812142032c05b807a80b7142c841805b018a01ec040d2310009015637f810a8077008c1a1401b807604e400d808309ce1be40a0403b8076074c00d815b01aa06ac040812309a2005c02a81a9010a4984af6886d0b3e0582042c17301aa06ac04081230076074c00d815b09a21934041867d1479020604186650a52006c0ad80810252134400b805503521784303808f10f63fb4042408f80aa06a42f080830a521994303801b02b613440b980810252509cacd86950b0218f431f846122260662042c4a90d16274c0ff40558036056c00b84d102e6147406a81ab010601bc2e380532b9a21ec43694270df20c9a01dc01b02b6147406a81ab0106532409c817300764d0409584d1002e3e2c0d4806f0b8e5734b02886d02c24a0c868403b810619fca7c812b0de6048c04194c9027219fc00d815b01aa06ac26880170df2592c52281f924c24daa00dc01b172604e200dc01b0b26048c290858101aa06ac0408129007e005c01d81d3041a19348b78359035100ee00d85930246020c26d803b0a4e4d0433f88f12c9604ac379808303f208149b5401b8106137409c801709b6149c262801b007619f42da85bb0ada04cc901403b8106149c04084cd00aa04e40ed84c5007200ec33e808f024623c4b2585bb09ee154c31f81c70f4a528c042933e811f1864041867d099a035404081290df216d404782a5092606d43e3871323ca1e8c1388f90811f020cb258619010204a404780d683b7164c2c8859700aa020c29380e303b6020c0408129011d076e26680810252020c10682a50dfa19f4176849323ca1a4c348895880ab020c06a81ab010204a4a64954509ba4a3c0e9812b0b02164409185c10a421934330816122de0b4c0d4954d00aa431a0b9c4e50105035604184e5040e1bf487884fd203a020c10384e50dfa19c486180d5050a02040cc94e90f0e59b47d7868703b603e40b942078106081c06a828501020834114822b09ca19c4b25819929d2)))) (q (q (ReplayFast.packedGroup 6 0x31c00d806b00320b248168191029e21ac0a4807701de1a2c09f83cb096501a6001802f005a01a405f807703220232034c003005a01d40348077011b064c0c38deb010b48646f24069805a323c01782211bca01a434183f280eb00bc001856d00d600640c8814f24c201dc43691f5094e13dca2e403f8ada0084041802d0372389c0db8ca91bd20344295803f000601d402981810322065403b80ef00ae02fc0f383cb027e052c23440758042020c713802d1bd2053c029c5c10a4201ac00c91b924c25764846886d00f21b3c256403f8042020c7138521005a37a42b68019007e01dc029824f011e565c3f0886d00f202342564053810606e428481b70a56034465483ef02ed00fe01680831bd206dc0108e2703723e340428e07099a565c289402180ea00b4010803f1ade37c201fc02d010600846458c8f003601d4294803f0cca025c02988f1279613dc03180d5249e00d49e581530df2139433282330b6a163c00686930d22444c390834b06621e84132881b016606d204bc02d010600843798de880a7008401680750132006c3328c8b191e14a40298de50bc2181c1fb8f1703d203543d085a322261b0411794e880a700b4010856d00ea026400d8e2f1bda147401f8c8b191e01bc2e380532bb223bc3bc95c70afe025c3cb87a10dc61c8434a86912a95025e3f58074810f01bc2e3927d2b7d018e10094c08043020c04382c9001a008403a821f01a2018c71281b7281e023c7178b7b1c41021e03a84e5001a008403a8529010600b433586f9203215cc2a7801901ae13dc82b913500061fa43f087e511e621e47c080db01a24a1c06a8e2101121474926808f03fa0fdc78b80970f2e160434a808681b744d43f486451eb6003401080750cd614a437c854f09ee022401680830ae6035c06a928700b2406400181910d1614ec06581ee81ab14a410187a52b01032e1c183b71f5d032627c847d09120e6c86e905308220b0204bc6b903321a2c06a84ad07762baa043c51d09764bec37640838106593c0174083804a1bf4064809702aa124403b8083005a006c04383b90fc24e5404740c9805a13340f14097805a006c04b80c900ed025e0168096810700b400d8149010603d400c84b900ee063c24387e10fce3dbc9f38155010f020c07a802503da47cc0474083805a003401080830036021c0aa80c981d61334add814907a209d2043c075005a020c08a801a809314a49ce84f70cd61bf400683e300923f62041c08300ea0304b1e40838dfa01d201fc02d00360034010802d0302061c8088de4805b00bc851805b005d00960028086801b00fc06480df16b20374a64800d01a6177c11b400d819203740068f870035003601f80df01920374a6481b709a200fc06f80c9005a03747c5819f0106087c161818b299206dc00b85c7035a2d640a695c72ae206c41b690d10e7e05ac00690c7004a21b2041c18b228a168201fcf8b01ba032401f808329920672041c0dd019200b406d801b23261fa432286f91d7e13dc272816502d219b429493390196020c0cb403f81ee032406e8f870036464c3f38f6f0fca3e0400a803f005a062c2e380df0cda01640a6823709ca32ac843856d121a180c3c18323024103de064806f005a171c06e8f870036062c164801900f21f8407b80c701be08dcae6815881ef532406e40dfa682037606e807f019200b406d801b01ee021c00a90ad02ea062c03987e51f02037c07b8087002a2434078c56d21a1037eb51808a81bb032406d801b005a065407b8087002a19a404881cb042218643c184870fd21f943f386451f023dbc7c581750b8e193c30180dd078212e42b8856f00fa0bf47e7868d059d037600d819501ee021c00a84870f0605343f08f490fd2216c16584092272118c0e28257097204ba06dc0c9002500b6064802d0026006a016c0db019200b425c807c805b35bc01640db805a35bc01680c901ee021c00a91930fca3e0406d80dd26dd036e06480f7010e464c3f2900300e20bfc06d807f1f1605d40c482110c3219bc01681b315520e74468890b0afa037c0ea91231559037e07b80c9010e024c3318bd7011503762b680f70192021c04981c9121a1884045402d8192037401681ba81bb032406c80978972006a016c0c9019a14a406c801b000600b406280970cde0b2437991930fd21f8432288790da61a2c06e84f701be03c4041815681e313445aa9141284d037e27280cc81bb3afc066402d819200b206cc05b0199032e3f28f810fc20054035851d280a2432064c0c900b2032a06ac1630735032e06481f30cde22d429880bf2ad64f4406a96c108be032c32040d5817e19bc0f988b5086a14c420c40cb8b561542064d607001500f606e803d01b1026637c8074811f01d404c808f1bca4f240ce408f813201d40ce808f1fbe381a04cc4e500e9023e3a38075033a14ac27288f10df213e416486f3011e1a2c36182851eea185c17094111c11023e164874723da4c1a042c52b28cd01de010808f010900860e0813d010a030405a8e131bce0b240108e1b00321bcc81f87790df201da042c0851bce008470d81c12d5a04f2042d0a1038101de28485d50cbe0214b184021804201da047c1c1027a030470980b51bce0b2403586f31c3a1484295801900ee463c81f8e1b0fc21de442185bf0a1219dc80c8085899a) (q (ReplayFast.packedGroup 6 0x5954a64801302f2006a003c6af045900060008007003e00148f9857d0ce21424272802100120064051901908061be49e584ff0a4e456c12185b501f206043bc802511fa01cc38e87e9051a191491c402585865a2a010c3f1000d007e002857d0ce2142400d81bd02e1001e003801f0042463c0dd401f800e06ec00287e90fc2191400f800d0cfe3e1c079801b00d6148499c81ed10861de40e685bf2d0a477c344401f803e008606c801a803f001c0dd82c90fd219147ad800700e2043c0024007800a007c0cd8006803f031400286fd00b23d9400d9655000614e40ab81310a4e4d0408b801900e64e540ef80b10399001e06280050dfa01647b2801b2caa000c29c8157026203cc290852700d64d0427287e90fc21914acb8843039a16fc13e815f05961b5c3bc8006803b0b247ad4005800a002400f80250026006c00a8107003a033425c807d00624f54164903f0fc21de40f68175034207c40488013003601ac0838025002a007c25c807d27aa1f842e585211086172416487e90c8a3d6c34681cb006240fc39688b711b207b40ba902100a61f947c088f3003a033404981c90ada2434045869d0af639dc17095d109ea3f5200fc01d019a007c03e802d00fe00840938174804300b403f815d004100b608385210026006c01681750b9a00ba01ec1ed239d00be035826c805b0444009801b031e00f40128015020e148400e80cd177241bc8c081a7025a477c0f28aa70c522ac2010c013007a044400d8107003a03340328174803f044408380130036009400a93d50fc207b40ba82c905fe00f400e80cd003e01fc236818f00cd007e00e85d3019900760028000801f0c1c6004009801e000c00080090026006c06685d5001a024c0e4865d01d614e4266808b17a614b42c990690c0e15d4919869f015d003e00180010012004c066801b00fa0b248c987e90c8a3d6c3459021002a197403e86f300360b2481f8779001a04442be80a50c22499c03f818109f242dc236861705c20a1413482c106b613b2004c0590cca14a4000800300b6006c00486fd0d9a594c82b85390262055a004c05b001a2eba000c0090002004c00d8003001e003400e8b590276044405b86ff0a7204c4067401d8006004c004801b0002003c006801d175e01f200ec0030026006c00a80090002003c95587e90c8a003400e803d054a590c03f806d0d910076001801300360024000800f0df2000c009801b002a4aac3f48645054a03ac266801d0f321b2200ec013003603ac26680030a7200245ac95bb00920482007c0c3020e073c0858055054a12e429c81090cfa0434a74852701c61a2c07f8275092612f438995e680131bcc009801b0592000c8c987e90c8a1b4c345903d001e1a34004400fab220762004c0030026006c00086f3002a0b2481f91930fca42343f3881d0fd2408402982ff207a1f847a4800f007e01ac2e195cd00420c74144831905ca00747c0801500d60644004801f01d215840738821102606fca3484a6803f170c3e6825b104604d4113856f023a1592004c5c30012007c020837d219a17d42b240218026006c00191930fc200fc03585c32b9a000417f82c90de640f43f48f49001e408402987e520060054846801d0322119c2378021060e00bc3e5802d008600242e1837d0ade1592021c5c3002a01ac02387c9044a1584997402185921bcc8c987e92042014c32286d311e6005481f87e100d60c5c2b78901008601a401088d911be1f2c030884a80d324a449587cb1042018607387c880a70b8c1438316807f004c00082ff0036000c16486f3207a464c3f487e11e92003c32286d30fce20743f2900311e6408400a903f0ef61dfc42f8889116e24ac46e802105ca0b8c48c801d002a01ac0c8802f063a0a243fc8135003e0464113402f860e00ba00ec01300361bcc81e8001003a12f4006811e805f11bc3fc802d826a518a010c6f30c960c6418b851d0dc90076379801300360b2400191930fd2191483b400f80360d3ca9181d1013e077400682d3079a035c56240018026006c001806b00f6000c009801b0a42170400a806b23724984846886d255a007403e813b00c219ec02b800f09a2000200ec52100d646e484692ad0a72000600e84b90222033c37d964b0cfa000200ec07d0276034c33f964b0df20006aaf8001260d003e00a80eb094e03c409d40078cfa05fa001c003010600bc01f802d2c964f2c0a680d6800700b400180211916323c003802f007e1394295867d27961be447885b509f20494a0880c90e25000e0038069005e00fc01082d3000655f4070959121a256a45b1868b00ee023c0358021010600747138e350592003a00ec5212499001e034801d005e0084041802d00a6323c6f98de91bd6170429085b10de6581481b806f00ee001c6f2405380d20074017806b00ea006404280790322053c0ca805300ed021601080830fd21f8432292611c4e488425e40758106087a034d2a5005d00fe2be803e80a702fc1d88221079a32c201fc0690ada00fc0018021005a014c6f985c10a0637ac03a8077003606c401780bf0a9901d6010802d1be6148432680870109014e034803f0de615b4001802100320b24029902d27ae2b0425e4069800600bc010802d00d237cc07a8cd10322053c003807680d3148400185c1007e1bcc0168069028a) (ReplayFast.packedGroup 6 0xfc2a2802500a209e41dd845f00ea00fc19b801080a302540288b11043a2cc204ac13300a2089410c8be48113013c042c6f3006501f663a8c6917ce10fc10e801700660b84142807d18420c5c15a825d106220cc62c8c4b21e6400c1a783dd073e416c025847319c6210203ec0330592339467082a9012d01ee2a385450a92013c03d8c7518d230dc03e830316b200cc00382250132020c59986990f8901f6610825d1896352463d407b8a8e15243e3854500f630c436e8c670d56319403e86cb183501f603d854509f21424635825d188a01f468d8417058101f603d854518621b74633827b0e1e1a9c2a48547010a1f1203dc5450a92013c03d807d0132001c1888bad181901f603d8545009e30e41d48547186615243e2807d0622303412e8c2b0e561aac61a9551121220e41b040858ed6151404893c1010501f65ac8033000e08940418699164501ee2a385450a92013c18580070122020c3e387c50ed64f02007c47f00f6003c634407b86120c2c5fe4071963e2c741898b1680d70094015804f00f501a60348b81000754dc0014069a85a000a032c151000501762748002809f013c001402b8056000a02dcd6f001500be0178088805b00b42d94053805a03fa000c02f000100de01788f109ee02d427286f9013600343d08563036a1e24065805e8067002c06080490062001c019806b00a6015c01b8195260e026c3f0926100e101560129018806f002c0608049000e136c01b4053800e002c060804909b600c40199219052a00dc9268521013601c201bc00b004a40640344019800e002c0538591030203040248031011a2d6402b8019030a063c28486711f625a9c03240198032015c0ca818f00d1001e06080170016012405e8037012a017402a92ad0fd21f943f386451f0220747b78085095a001c13a8056800f15b4005804900aa0644029802516b219f447886f92796001c09981530286016c11690b907361b5c161807c810b017402a800b0d160274a74805300162d6433e86f9000e016c04290b922250276345805500ba014c005802516b2015c9f3805b010a23c4a7484f7016a444a04ac00b09a2025434580a9176102563e788ff014a48640554063a9d2002a01bc063001600c401b802309a2005c061804b050a2f5c09980bd00da02744368094813b43e403285c700de573401b4063801600c401b802309a2005c061804b050a012405e809500ae00cc036886d10e621e47b793e7007a027403180648187002c0188037017a01b40248033002e1f6c8428fed034a030c01e8ac127ce015a061c7d910f2002c0188037017a01b404e806500de171cafd409d8016199426896b101390306b25800a800f0644ace869b0ada19f400340bf8092592a05ec00b0177142405cc02511e101fe001807f0015018e0378d8e8003018c00040818102000205bc0c9000102d606a80008167428c0004027804e0002008c0110001005600a84ce81630cac00040af8e460002056c5dd000102ae00a821e8153005419040a781ca0002052c0150225028e1fb80008143046c0004057802a015a04fd5f50001027678b8000813738bc0004099995a000204bc33d0001024eab2800081234e4c000408f9b8a0002005c001002a002a046d1fd0001022e7c28000810f4a1c0004085ab420002041d17f000101fea85800080fb414c000407b8152000203cc0ad000101de00a8d6280eb026c0004035806a0002039c0151e2901c600a8eec80db00547364069802a3baa033c0151d99019600a8e4e80c30284000405f802a126202ec0151e19016e00a8f0e80ab00547734053802a362a027c0bb000100ae0158000809302fc0004047814e0002021c1fd000101060fb8000807f0274000403d802a39ba01bc0151cd100ce00a8e5a806302d4000402f8a620002016c52f000100962958000804300dc000401ba1ba000200cc0151cda015c0c98e5a802b005425c8018802b000400d8021002a0bec9438252802b000400a8021052a006c17f8b590032094c2978f8509be1a8c34f939301fe164400085210b9a0eac017832b00fd0086000801b00b9007e0c1803c80371bf400f401980321bf4000801b00320304870401b8032006c00fc001018214acb1e957709f20004060852b002a0bcc7b180ab00665724160401b8dfa006600091eb00021944000816d0541005600080150ce6006c00c80bd03ce06843e14019802a00843c6878705fe00645ac802d079e0eac00f80250bf500b600c80ed00010096000836922d23e12010c0150ce615f414c401580020064012801b00be005200fc001017214e40014015802a000400c8025003603b48ba8252802b000401681fb03ee071400c801b004a194404e804f00421704000804f0df6007c17f8b59053a02e4001801501da14841298f8509be1a8c9c98493105a16041a086490c620b0c90e88c6805b000400c8025003603b44728252804b23dc0004021800203b4158401f800215ac0f0401ba3d6000200cc6fd000203048ba8001018214ac00d80190002030402c852b072e139496882a52cad006e000803303ee029a00cc001018214ac17b81fb0155004e5488a8f06262a2a004c2c916b90016142868b27f100060008151000a5954009801b09ca016433e93a9195615dc2bf80090586087c0be84948013001433e93a90ada))) (q (q (ReplayFast.packedGroup 6 0x2640278027106240047ad86d50d161de403180930552016a013c04909f200d404885910b2e021c0268055050a0b8403180830582004c22c83d70411003e018806700e1002e01384d1095e001c015800f00be0b2447f800b16a9009e28d804100471344011803f004e2de434a80290d720a14345803a8013464c16487e920421bcc004804d00171a2c142806280030004005400d801a002a002c005001500de01b800a8027004c95a40798102002a03bc0b50015014e0098052805300a400540398072002a03ac013015901ce053800a80e353bc005406fa796002a036c0bd011d000e0018fb480d7004c889401b8026006a034c0031451019e285800a80cb02f40394061817a01b202fc0bd1d05017605e806680b7004c79c4059817a39d202ac00306310136001831c809702f473d4047817a3be2020c6f9001500fe272800a806300c4005403589b2002a00ec67d0015003e268800b0026199427280bf2c9602e400e84f720ae003c01780b68023000c0088133044e071403c8b410e2500b6005801301c61364023847d091200b2015c0b30015009e005801710f622047f687df095217bc0254025802609fc00d83b7180e35245fd401d8016026c37c964b0172139427b800f019602d402f401380b2002a008c0250015000e00586f90cfa000c015846300aa001c236801102a61f143e3876b00260c2c00e804d0766009c1128c3f06ba30b2013cb2706ba2c8200ec00300aa001c0098313062219f423180110f8e1f143b58153005611b4a378027003a088c10e803f006a2c2402d8070806b0ecc1ae8034807f2c5401f8a92806b2c3c01f8a8c803b009c0a98381005611b400e8b3907660d745944027870200ac2368225043200741d98213007e2fb41ae8be0802700440a9802b0cfa004c013822504320192013c02b166e2a4410e803f1625004e33e846300221f1c3e2876b02a600ac0018055000e11b4026805d07660894595835d16750046231803908c6004c00880690056000c02a800708da19f4013876b00c2118401a806b06220c2c0208c3f181e0d7412e8c2c808300ac112804118262c6c1ae8101181101ae01a802b08da009c02e8225008201ac1818c41164a0d740808c2e80d730a458f835d0202305a020c0bd00b20844215910f03860104272853a80bb00ac2368c83187a0d741818c5104ba309a01ac02b006a097402e806b044630f41818c2680d72df41818b6a80bb00ac188830b16d2088c6074035805611b402e830b006a0d7461f822316fd00d601a802a80bb00ac02e835d18a2088c5c3405d80ba00aa030c4630026004433e946f00b20094050845b22fa02e202ecbcf0446320a01acc2d04462dba008c67d28de0094b25803900ea00fc008401380d2000c02a800708c619f4a37802b0f8a1dac026845f003a088c10e822500ba00d401f80610662004a01ac02b0446087402e84630b1600d403a833080bb118c54b803f169e0c4c59e405b817a01aa026c0bd0056000c02a80070cfa118c02e82230b52016c026806b8856443ca74405b861a016a01ac02b044a087401a40698cfa112a01acb1306262c3200ec01d006a0c4c032cafd007e2faa01acbdd007e2b0a00ec0590056118c10c8215003a493c01a833116be0c4c5de405d80ba0c4c1858bf680bb30f41838c0480b70c0c1888bf880ab19f4231809b0f8a1f1c389876b259e020a015c02b009f02fc00540478122164433e80590df2010cb5b402b808e01dc019802b0015011e005867d08c601fc37c802700020b240f5905a8057013c0158025008e01ac02c805d00d1000e027800280a3013c005404d809a1c141898230809b2fcc5f7830b17e1000e02e80650005012605c800a80871a7c04c401d965e2cdc1898b18801b02fc000c0011cca001472f851b0046134400b80330de602ec73185c109ca1be452292612b2658143ec886d10f6397425384a92b36509c34585870d2a0db435e8c4b050a0e84026400589b6026434f86a301220004732802119ca00cc02c85910b2e02c402a8e5d058e14847318fef0b824b2c03783eb052900069e68665003a0034000809b1cbd00060068001052a007402185c700661344011806f002e1474ae696050fb221b472e804b000a12a2021c00d00b6398a000c00d003a339402c80250146010c2f0809b0002397c26886f909ca3afc007845522261b0c36086911e66032c050401d8066463c3f48645009213dc82b800100b202d400e868b03fd012637c84e5013d003e00780510111003e2a2854900f6013c0288033001e00fc2a3850909ee00c40248c7518d230045f383a5061a308403e8c7d010a0d34432890b295231ea042c2b51a1101f66108be700fa0ad45cf817b01f63162028c07b0a8e15142a4805118ea31a410e822504462f9c5998b9f007e003c61b843d18f61f1c264810118b21d246254051809200c402784f70a9214242a2854700f601443e28545009e001c04885470a92021431d846123c61f1a042c04f000e151c2a484f701061f1c8ac847480a3003c01f86d900a20a24189830f18c62f8c60d8217172a01f463682b52b6231541ed84270ec63114398835f0faa248c7a0810318c101f615a842b2b6101ee0248031009e15242a2807b0a8e00fc03a807d012a0212008c33708be09e4008409580f615242a387c528de) (ReplayFast.packedGroup 3 0x11401240018016003c02780090001002e005808b0d2a021c163808d000a0104016801d009212f427c85c10c9a1bcc290944114d60b84839400b8de60844046800500820074005864d14d6009c930882e8017023401680870422001425e922111d620dc0134005818200ac027800b00da00440198047000a464c16487e90de6408401340118052001c01a80990d46010c010802b00c2010400b800b00da00b400e808700a6006400a80ab00ca1f9c00f881d00ba0044037856d119e1a2c03182a900d601d42288712805300ac00580290012012a014c02b001601b4016802901560b1c02c40298de600d40488597003a)) (q (ReplayFast.packedGroup 2 0x7401f804909ee415c01b802f00ee01ac03195c7002500060008033000a000c0468073010e165c00e8041005a015c13a868b00c6002c035808308c2114c01c400b8e260edc00d4003800203040188033011a001401a808b00e6021c2cb802d003a00f402b864d00064f9c29088b924c222740348a3d015e) (ReplayFast.packedGroup 1 0x3040288003003a00040038005007e010403c8009001a002c73e85c10c9a1bcc3308c831ce20d741b68c508017010428e80228013000400480068007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46594 : (runProg 6 (evenMask 217) (s46594,get4 s46594 0) p46594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h8 h34 h38 h54 h55 h74 h82 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s46594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z768,Z4444,Z768,Z768⟩,⟨Z1519,Z5378,Z1519,Z1519⟩,⟨(R Z2353 u38 38),Z6742,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3651,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u91 Z982 91),Z4704,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u128 Z1641 128),Z5788,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7011,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨(R u74 Z497 74),Z3840,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1202,(R Z4887 u8 8),Z1202,Z1202⟩,⟨(R u101 Z1898 101),Z6071,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2915 57),Z7474,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,⟨(R u91 Z1379 91),Z5113,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,Z6449,Z2170,Z2170⟩,(R u54 Z3176 54)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3479,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z790,Z4512,Z790,Z790⟩,⟨Z1540,Z5469,Z1540,Z1540⟩,⟨Z2388,Z6820,Z2388,Z2388⟩⟩,⟨⟨Z343,Z3706,Z343,Z343⟩,⟨(R u82 Z1026 82),(R Z4757 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u34 Z1726 34),Z5970,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u116 Z2624 116),Z7110,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3876,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1230,Z4966,Z1230,Z1230⟩,⟨(R u55 (R u37 Z1972 37) 55),Z6122,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u121 Z2945 121),Z7718,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z701,Z4216,Z701,Z701⟩,⟨(R u27 Z1397 27),Z5155,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2250 108),Z6500,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u128 Z3240 128)⟩⟩,⟨⟨⟨Z149,Z3572,Z149,Z149⟩,⟨Z817,Z4568,Z817,Z817⟩,⟨(R u27 Z1560 27),(R Z5581 u124 124),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2431,Z6889,Z2431,Z2431⟩⟩,⟨⟨Z389,Z3747,Z389,Z389⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4783 u8 8),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1811,Z6000,Z1811,Z1811⟩,⟨(R (R u116 Z2698 116) u124 124),Z7299,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4000 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1249,Z5059,Z1249,Z1249⟩,⟨(R (R Z2037 u8 8) u38 38),Z6152,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨Z717,Z4280,Z717,Z717⟩,⟨Z1457,Z5176,Z1457,Z1457⟩,⟨(R u37 Z2278 37),Z6578,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3614,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 Z924 82),(R Z4640 u124 124),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u91 Z1598 91),Z5708,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u128 Z2464 128),Z6938,(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨Z405,Z3810,Z405,Z405⟩,⟨Z1148,(R Z4838 u8 8),Z1148,Z1148⟩,⟨(R u108 Z1853 108),Z6042,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u55 Z2824 55),Z7372,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨Z622,(R Z4048 u8 8),Z622,Z622⟩,⟨(R (R Z1331 u10 10) u18 18),Z5084,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u57 Z2074 57),Z6303,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 Z3111 57)⟩,⟨⟨Z749,(R Z4360 u124 124),Z749,Z749⟩,⟨Z1503,Z5240,Z1503,Z1503⟩,⟨(R u101 Z2317 101),Z6656,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z773,(R Z4460 u124 124),Z773,Z773⟩,⟨Z1524,Z5418,Z1524,Z1524⟩,⟨Z2373,Z6768,Z2373,Z2373⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3665,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1006,(R Z4728 u124 124),Z1006,Z1006⟩,⟨(R u128 Z1645 128),Z5953,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2537 u81 81),Z7057,(R Z2537 u81 81),(R Z2537 u81 81)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3859,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1208,Z4905,Z1208,Z1208⟩,⟨(R u101 Z1933 101),Z6081,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z2929 57),Z7638,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z679,Z4156,Z679,Z679⟩,⟨(R u91 Z1383 91),Z5131,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2193 u44 44),Z6458,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3512,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z799 u8 8),Z4525,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1545,(R Z5503 u124 124),Z1545,Z1545⟩,⟨Z2394,Z6830,Z2394,Z2394⟩⟩,⟨⟨(R Z349 u69 69),Z3713,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u116 (R u82 Z1030 82) 116),(R Z4761 u8 8),(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z5984,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u116 Z2674 116),Z7120,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3882,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1235,Z4984,Z1235,Z1235⟩,⟨(R u101 Z1986 101),Z6127,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2949 57),Z7803,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z705,Z4232,Z705,Z705⟩,⟨(R u27 Z1401 27),Z5161,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2256 108),Z6504,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3578,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z821,(R Z4580 u124 124),Z821,Z821⟩,⟨(R u27 Z1570 27),Z5602,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2435,Z6895,Z2435,Z2435⟩⟩,⟨⟨Z393,Z3754,Z393,Z393⟩,⟨(R u54 Z1111 54),(R Z4806 u8 8),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1815,Z6008,Z1815,Z1815⟩,⟨(R u54 Z2764 54),Z7334,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4012 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1253,Z5065,Z1253,Z1253⟩,⟨Z2053,Z6236,Z2053,Z2053⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z726,Z4308,Z726,Z726⟩,⟨(R u85 Z1475 85),Z5181,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z2287 37),Z6582,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3317⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3619,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z4656,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1617,Z5713,Z1617,Z1617⟩,⟨(R u108 Z2468 108),Z6973,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u1 Z424 1),Z3816,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u55 Z1167 55),(R Z4852 u8 8),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u116 Z1863 116),Z6054,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u55 (R Z2830 u53 53) 55),Z7426,(R u55 (R Z2830 u53 53) 55),(R u55 (R Z2830 u53 53) 55)⟩⟩,⟨⟨Z643,Z4072,Z643,Z643⟩,⟨(R u82 Z1348 82),Z5088,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u121 Z2100 121),Z6307,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3129 u53 53)⟩,⟨⟨Z753,Z4380,Z753,Z753⟩,⟨Z1507,Z5276,Z1507,Z1507⟩,⟨Z2330,Z6719,Z2330,Z2330⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3460,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z777,Z4476,Z777,Z777⟩,⟨Z1528,Z5427,Z1528,Z1528⟩,⟨Z2378,Z6774,Z2378,Z2378⟩⟩,⟨⟨(R Z322 u8 8),Z3689,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1014 u52 52),(R Z4747 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1649,Z5957,Z1649,Z1649⟩,⟨(R u116 (R u82 Z2571 82) 116),Z7070,(R u116 (R u82 Z2571 82) 116),(R u116 (R u82 Z2571 82) 116)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3863,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1216,Z4927,Z1216,Z1216⟩,⟨Z1958,Z6105,Z1958,Z1958⟩,⟨(R u121 Z2934 121),Z7661,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z686,Z4176,Z686,Z686⟩,⟨(R u91 Z1388 91),Z5136,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2198 108),Z6463,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z806,Z4540,Z806,Z806⟩,⟨Z1549,Z5532,Z1549,Z1549⟩,⟨Z2404,Z6848,Z2404,Z2404⟩⟩,⟨⟨Z381,Z3721,Z381,Z381⟩,⟨(R u116 Z1034 116),(R Z4767 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1773,Z5988,Z1773,Z1773⟩,⟨(R u116 Z2685 116),Z7139,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z560,Z3922,Z560,Z560⟩,⟨Z1239,Z5014,Z1239,Z1239⟩,⟨(R u101 Z1999 101),Z6138,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z709 74),Z4248,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1421 91),Z5165,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2264 108),Z6514,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3593,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z825,Z4600,Z825,Z825⟩,⟨(R u91 Z1584 91),Z5634,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2450,Z6921,Z2450,Z2450⟩⟩,⟨⟨Z397,Z3760,Z397,Z397⟩,⟨(R u85 Z1124 85),(R Z4813 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u34 Z1822 34),Z6012,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z7344,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4028 u8 8),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5070 u124 124),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2059,Z6248,Z2059,Z2059⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z732,Z4328,Z732,Z732⟩,⟨Z1483,Z5188,Z1483,Z1483⟩,⟨(R u37 Z2296 37),Z6606,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3327⟩⟩,⟨⟨⟨Z247,Z3635,Z247,Z247⟩,⟨(R u27 Z938 27),Z4668,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1628 u64 64),Z5736,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u108 Z2472 108),Z6983,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3823,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1176 85),(R Z4859 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u53 53),Z6058,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u53 53)⟩,⟨(R u55 (R u54 Z2862 54) 55),Z7436,(R u55 (R u54 Z2862 54) 55),(R u55 (R u54 Z2862 54) 55)⟩⟩,⟨⟨Z650,Z4096,Z650,Z650⟩,⟨(R u74 Z1352 74),Z5103,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u34 Z2134 34),Z6316,(R u34 Z2134 34),(R u34 Z2134 34)⟩,(R u121 Z3144 121)⟩,⟨⟨Z758,Z4400,Z758,Z758⟩,⟨Z1511,Z5316,Z1511,Z1511⟩,⟨Z2336,Z6725,Z2336,Z2336⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3469,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z783,Z4492,Z783,Z783⟩,⟨Z1534,Z5447,Z1534,Z1534⟩,⟨Z2382,Z6785,Z2382,Z2382⟩⟩,⟨⟨Z331,Z3694,Z331,Z331⟩,⟨(R u116 (R u82 Z1019 82) 116),(R Z4753 u8 8),(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨Z1653,Z5965,Z1653,Z1653⟩,⟨Z2610,Z7076,Z2610,Z2610⟩⟩,⟨⟨(R u27 Z524 27),Z3870,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1225 u8 8),Z4945,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z1962 37),Z6110,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2940 121),Z7699,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z697 u10 10),Z4200,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u91 Z1392 91),Z5144,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2207,Z6471,Z2207,Z2207⟩,(R u55 Z3225 55)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z811,Z4556,Z811,Z811⟩,⟨Z1553,(R Z5548 u124 124),Z1553,Z1553⟩,⟨Z2418,Z6858,Z2418,Z2418⟩⟩,⟨⟨Z385,Z3742,Z385,Z385⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4772 u8 8),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1789 u33 33),Z5996,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R u116 Z2694 116) u124 124),Z7158,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z3984 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1244,(R Z5039 u124 124),Z1244,Z1244⟩,⟨(R Z2032 u38 38),Z6146,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2977 121)⟩,⟨⟨Z713,Z4268,Z713,Z713⟩,⟨(R u91 Z1426 91),Z5172,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6570,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨Z176,Z3602,Z176,Z176⟩,⟨Z829,Z4620,Z829,Z829⟩,⟨(R u91 Z1591 91),Z5668,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6927,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z401,Z3786,Z401,Z401⟩,⟨(R u82 Z1132 82),(R Z4826 u8 8),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u108 Z1849 108),Z6032,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u54 (R Z2779 u38 38) 54),Z7362,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4037 u8 8) u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5076,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2063,Z6264,Z2063,Z2063⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z742,Z4344,Z742,Z742⟩,⟨Z1496,Z5192,Z1496,Z1496⟩,⟨(R u101 Z2310 101),Z6610,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3351⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3642,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z967 91),(R Z4684 u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1632 u64 64),Z5778,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2476,Z7001,Z2476,Z2476⟩⟩,⟨⟨(R u74 Z486 74),Z3833,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u85 Z1186 85),(R Z4866 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1892 101),Z6067,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7455,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R Z666 u69 69),Z4116,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1371 27),Z5108,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u74 Z2150 74),Z6320,(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3158⟩,⟨⟨Z763,Z4424,Z763,Z763⟩,⟨Z1515,Z5336,Z1515,Z1515⟩,⟨Z2345,Z6736,Z2345,Z2345⟩,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z770,Z4448,Z770,Z770⟩,⟨Z1520,Z5381,Z1520,Z1520⟩,⟨(R Z2354 u38 38),Z6743,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3656,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z985 u81 81),(R Z4712 u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u128 Z1642 128),(R Z5847 u124 124),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u128 Z2481 128),Z7022,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u74 Z498 74),Z3841,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1203,(R (R Z4898 u8 8) u124 124),Z1203,Z1203⟩,⟨(R u101 Z1899 101),Z6072,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2917 57),Z7634,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z673,Z4144,Z673,Z673⟩,⟨(R u91 Z1380 91),Z5114,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2181,Z6450,Z2181,Z2181⟩,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3483,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z793,Z4516,Z793,Z793⟩,⟨Z1541,Z5471,Z1541,Z1541⟩,⟨Z2389,Z6821,Z2389,Z2389⟩⟩,⟨⟨Z344,Z3707,Z344,Z344⟩,⟨(R u82 Z1027 82),(R Z4758 u8 8),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u34 Z1732 34),Z5971,(R u34 Z1732 34),(R u34 Z1732 34)⟩,⟨(R u116 Z2630 116),Z7112,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3879,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1232,Z4969,Z1232,Z1232⟩,⟨(R u37 Z1973 37),Z6124,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2946,Z7770,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z702 74),Z4220,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1398 27),Z5156,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2251 108),Z6501,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨Z151,Z3574,Z151,Z151⟩,⟨Z818,Z4572,Z818,Z818⟩,⟨(R u27 Z1564 27),Z5591,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2432,Z6890,Z2432,Z2432⟩⟩,⟨⟨Z390,Z3749,Z390,Z390⟩,⟨Z1095,(R Z4792 u8 8),Z1095,Z1095⟩,⟨Z1812,Z6005,Z1812,Z1812⟩,⟨(R (R u116 Z2699 116) u124 124),Z7301,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4004 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1250,Z5061,Z1250,Z1250⟩,⟨Z2044,Z6233,Z2044,Z2044⟩,(R u121 Z2982 121)⟩,⟨⟨Z721,Z4292,Z721,Z721⟩,⟨(R Z1469 u21 21),Z5177,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2281 37),Z6579,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3615,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u82 Z927 82),Z4644,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1606,Z5710,Z1606,Z1606⟩,⟨Z2465,Z6940,Z2465,Z2465⟩⟩,⟨⟨Z406,Z3811,Z406,Z406⟩,⟨(R u55 Z1155 55),(R Z4842 u8 8),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u116 Z1854 116),Z6043,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u55 (R Z2827 u53 53) 55),Z7383,(R u55 (R Z2827 u53 53) 55),(R u55 (R Z2827 u53 53) 55)⟩⟩,⟨⟨Z639,Z4052,Z639,Z639⟩,⟨(R u82 Z1344 82),(R Z5085 u124 124),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u57 Z2076 57),Z6304,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z3112 57)⟩,⟨⟨Z750,Z4364,Z750,Z750⟩,⟨Z1504,Z5258,Z1504,Z1504⟩,⟨(R u101 Z2320 101),Z6713,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3449,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z774,Z4464,Z774,Z774⟩,⟨Z1525,Z5420,Z1525,Z1525⟩,⟨Z2374,Z6770,Z2374,Z2374⟩⟩,⟨⟨Z300,Z3666,Z300,Z300⟩,⟨(R (R Z1011 u18 18) u52 52),(R Z4735 u8 8),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1646,Z5954,Z1646,Z1646⟩,⟨Z2541,Z7059,Z2541,Z2541⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3860,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1210,Z4919,Z1210,Z1210⟩,⟨(R u101 Z1935 101),Z6082,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2930 121),Z7652,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z680,Z4164,Z680,Z680⟩,⟨(R u91 Z1384 91),Z5132,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2194 u44 44),Z6460,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3194⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3514,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z801 u8 8),Z4528,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1546,Z5511,Z1546,Z1546⟩,⟨Z2395,Z6831,Z2395,Z2395⟩⟩,⟨⟨(R Z350 u69 69),Z3716,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u116 (R u82 Z1031 82) 116),(R Z4764 u8 8),(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5985,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u116 Z2677 116),Z7122,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3883,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1236,Z4987,Z1236,Z1236⟩,⟨(R u101 Z1988 101),Z6128,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z706,Z4236,Z706,Z706⟩,⟨(R u27 Z1402 27),(R Z5162 u124 124),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2258 108),Z6510,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3579,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z822,Z4584,Z822,Z822⟩,⟨(R u27 Z1571 27),Z5613,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2437,Z6896,Z2437,Z2437⟩⟩,⟨⟨Z394,Z3756,Z394,Z394⟩,⟨(R u54 Z1115 54),(R Z4809 u8 8),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1817,Z6009,Z1817,Z1817⟩,⟨(R u54 Z2766 54),Z7335,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4016 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1254,Z5066,Z1254,Z1254⟩,⟨Z2055,Z6245,Z2055,Z2055⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z728,Z4312,Z728,Z728⟩,⟨Z1476,Z5182,Z1476,Z1476⟩,⟨(R u37 Z2290 37),Z6583,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3319⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3620,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z4657,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1618,(R Z5714 u124 124),Z1618,Z1618⟩,⟨(R u128 Z2469 128),Z6974,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R Z429 u10 10),Z3817,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u55 Z1168 55),(R (R Z4856 u8 8) u124 124),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6055,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u55 Z2831 55),Z7428,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨Z644,Z4080,Z644,Z644⟩,⟨(R u74 Z1349 74),Z5098,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2112,Z6308,Z2112,Z2112⟩,(R u121 Z3132 121)⟩,⟨⟨Z754,Z4384,Z754,Z754⟩,⟨Z1508,Z5294,Z1508,Z1508⟩,⟨Z2332,Z6720,Z2332,Z2332⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3463,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z778,Z4480,Z778,Z778⟩,⟨Z1529,(R Z5428 u124 124),Z1529,Z1529⟩,⟨Z2379,Z6781,Z2379,Z2379⟩⟩,⟨⟨(R Z323 u8 8),Z3690,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1015 u18 18) u52 52),(R (R Z4748 u8 8) u124 124),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u128 Z1650 128),Z5958,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 (R u82 Z2582 82) 116),Z7071,(R u116 (R u82 Z2582 82) 116),(R u116 (R u82 Z2582 82) 116)⟩⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,⟨Z1219,Z4933,Z1219,Z1219⟩,⟨(R u37 Z1959 37),Z6106,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2935 121),Z7662,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z687,(R Z4180 u124 124),Z687,Z687⟩,⟨(R u91 Z1389 91),Z5137,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2201 108),Z6464,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z807,(R Z4544 u124 124),Z807,Z807⟩,⟨Z1550,Z5544,Z1550,Z1550⟩,⟨Z2406,Z6850,Z2406,Z2406⟩⟩,⟨⟨Z382,Z3722,Z382,Z382⟩,⟨(R u116 Z1035 116),(R Z4768 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1786 u33 33),Z5993,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u116 Z2686 116),Z7140,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z565,Z3934,Z565,Z565⟩,⟨Z1241,Z5017,Z1241,Z1241⟩,⟨Z2011,Z6139,Z2011,Z2011⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z710 74),Z4252,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1422 91),(R Z5169 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2267 108),Z6515,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨Z172,Z3595,Z172,Z172⟩,⟨Z826,Z4604,Z826,Z826⟩,⟨(R u91 Z1585 91),Z5636,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6923,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z398,Z3762,Z398,Z398⟩,⟨(R u85 (R u82 Z1126 82) 85),(R Z4814 u8 8),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z1825,Z6029,Z1825,Z1825⟩,⟨(R u54 (R (R Z2776 u38 38) u53 53) 54),Z7345,(R u54 (R (R Z2776 u38 38) u53 53) 54),(R u54 (R (R Z2776 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4032 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5071,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2060,Z6250,Z2060,Z2060⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z733,Z4329,Z733,Z733⟩,⟨(R u85 Z1487 85),Z5189,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2299,Z6607,Z2299,Z2299⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3637,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z941 27),Z4672,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1629 u64 64),Z5760,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u128 (R u108 Z2473 108) 128),Z6984,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨(R u65 Z443 65),Z3824,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1177 85),(R Z4861 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1889 101),Z6060,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u55 (R u54 Z2863 54) 55),Z7438,(R u55 (R u54 Z2863 54) 55),(R u55 (R u54 Z2863 54) 55)⟩⟩,⟨⟨Z656,Z4100,Z656,Z656⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5104,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6317,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z3149 121)⟩,⟨⟨Z759,Z4408,Z759,Z759⟩,⟨Z1512,Z5323,Z1512,Z1512⟩,⟨Z2339,Z6726,Z2339,Z2339⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨Z88,Z3470,Z88,Z88⟩,⟨Z784,Z4500,Z784,Z784⟩,⟨Z1536,Z5454,Z1536,Z1536⟩,⟨Z2383,Z6787,Z2383,Z2383⟩⟩,⟨⟨Z332,Z3696,Z332,Z332⟩,⟨Z1021,(R Z4754 u8 8),Z1021,Z1021⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5966,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u55 Z2613 55),Z7077,(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨(R u27 Z529 27),Z3873,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R Z1226 u8 8),Z4952,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u37 Z1969 37),Z6111,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2941 121),Z7700,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4204,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1393 91),Z5146,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2209,Z6474,Z2209,Z2209⟩,(R u55 Z3226 55)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z812,Z4560,Z812,Z812⟩,⟨(R u27 Z1554 27),Z5550,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2427,Z6869,Z2427,Z2427⟩⟩,⟨⟨Z386,Z3743,Z386,Z386⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4773 u8 8),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R Z1791 u33 33),Z5997,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R u116 Z2695 116) u124 124),Z7295,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z3988 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1246,(R Z5051 u124 124),Z1246,Z1246⟩,⟨(R (R Z2033 u8 8) u38 38),Z6148,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u74 Z714 74),Z4272,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1428 91),Z5173,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6571,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨Z177,Z3603,Z177,Z177⟩,⟨(R (R Z852 u18 18) u21 21),Z4624,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u91 Z1592 91),Z5670,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6934,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z402,Z3787,Z402,Z402⟩,⟨(R u82 Z1133 82),(R Z4827 u8 8),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u116 Z1850 116),Z6037,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u55 Z2811 55),Z7364,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4040 u8 8) u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1307,Z5077,Z1307,Z1307⟩,⟨Z2064,Z6270,Z2064,Z2064⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z745,Z4348,Z745,Z745⟩,⟨Z1500,Z5198,Z1500,Z1500⟩,⟨(R u101 Z2311 101),Z6611,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3352⟩⟩,⟨⟨⟨Z287,Z3644,Z287,Z287⟩,⟨(R u91 Z971 91),Z4688,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1635,(R Z5783 u124 124),Z1635,Z1635⟩,⟨(R u128 Z2477 128),Z7003,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u74 Z488 74),Z3835,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u85 Z1188 85),(R Z4867 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1894 101),Z6068,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7456,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R Z668 u69 69),Z4128,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1374 27),Z5109,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2155 108),Z6326,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u54 Z3166 54)⟩,⟨⟨Z764,Z4428,Z764,Z764⟩,⟨Z1516,Z5345,Z1516,Z1516⟩,⟨Z2348,Z6737,Z2348,Z2348⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,Z4452,Z771,Z771⟩,⟨Z1521,Z5399,Z1521,Z1521⟩,⟨(R Z2355 u38 38),Z6764,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3661,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z989,Z4716,Z989,Z989⟩,⟨Z1643,Z5878,Z1643,Z1643⟩,⟨(R u57 Z2490 57),Z7053,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u74 Z501 74),Z3854,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1205,(R (R Z4901 u8 8) u124 124),Z1205,Z1205⟩,⟨(R u101 Z1901 101),Z6078,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2923 57),Z7635,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z674,Z4148,Z674,Z674⟩,⟨(R u91 Z1381 91),Z5120,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2185,Z6451,Z2185,Z2185⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3508,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z796,Z4520,Z796,Z796⟩,⟨Z1542,Z5472,Z1542,Z1542⟩,⟨Z2390,Z6823,Z2390,Z2390⟩⟩,⟨⟨(R Z347 u69 69),Z3708,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u116 (R u82 Z1028 82) 116),(R Z4759 u8 8),(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z5972,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨Z2636,Z7113,Z2636,Z2636⟩⟩,⟨⟨(R u91 Z548 91),Z3880,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1233,Z4975,Z1233,Z1233⟩,⟨(R u55 (R u37 Z1974 37) 55),Z6125,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u57 Z2947 57),Z7771,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4224,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1399 27),Z5158,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2253 108),Z6502,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨Z161,Z3575,Z161,Z161⟩,⟨Z819,Z4573,Z819,Z819⟩,⟨(R u27 Z1565 27),Z5598,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2433,Z6892,Z2433,Z2433⟩⟩,⟨⟨Z391,Z3750,Z391,Z391⟩,⟨Z1109,(R Z4801 u8 8),Z1109,Z1109⟩,⟨Z1813,Z6006,Z1813,Z1813⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7302,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z596,(R Z4008 u8 8),Z596,Z596⟩,⟨Z1251,Z5063,Z1251,Z1251⟩,⟨Z2050,Z6234,Z2050,Z2050⟩,(R Z2998 u124 124)⟩,⟨⟨Z724,Z4300,Z724,Z724⟩,⟨Z1470,Z5179,Z1470,Z1470⟩,⟨(R u37 Z2284 37),Z6580,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3616,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4648,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1608,Z5711,Z1608,Z1608⟩,⟨(R u108 Z2466 108),Z6941,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u1 Z417 1),Z3813,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u55 Z1157 55),(R Z4845 u8 8),(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6044,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u55 (R Z2828 u53 53) 55),Z7423,(R u55 (R Z2828 u53 53) 55),(R u55 (R Z2828 u53 53) 55)⟩⟩,⟨⟨Z640,Z4056,Z640,Z640⟩,⟨(R u74 Z1345 74),Z5086,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2086 u33 33),Z6305,(R Z2086 u33 33),(R Z2086 u33 33)⟩,(R u57 Z3117 57)⟩,⟨⟨Z751,Z4372,Z751,Z751⟩,⟨Z1505,Z5270,Z1505,Z1505⟩,⟨(R u101 Z2322 101),Z6715,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,Z4468,Z775,Z775⟩,⟨Z1526,Z5421,Z1526,Z1526⟩,⟨Z2376,Z6771,Z2376,Z2376⟩⟩,⟨⟨Z317,Z3668,Z317,Z317⟩,⟨(R (R Z1012 u18 18) u52 52),(R Z4738 u8 8),(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R u128 Z1647 128),Z5955,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u54 (R u34 Z2547 34) 54),Z7060,(R u54 (R u34 Z2547 34) 54),(R u54 (R u34 Z2547 34) 54)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3861,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1212,Z4921,Z1212,Z1212⟩,⟨(R u101 Z1940 101),Z6083,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2931 121),Z7654,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z681,Z4168,Z681,Z681⟩,⟨(R u91 Z1385 91),Z5134,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2195 u44 44),Z6461,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z803 u8 8),Z4532,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1547,Z5514,Z1547,Z1547⟩,⟨Z2398,Z6833,Z2398,Z2398⟩⟩,⟨⟨(R Z352 u69 69),Z3718,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1032,(R (R Z4765 u8 8) u124 124),Z1032,Z1032⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5986,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u116 Z2679 116),Z7123,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3885,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1237,Z5002,Z1237,Z1237⟩,⟨(R u101 Z1995 101),Z6134,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z707,Z4240,Z707,Z707⟩,⟨(R u27 Z1403 27),Z5163,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2260 108),Z6512,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z165,Z3589,Z165,Z165⟩,⟨Z823,Z4588,Z823,Z823⟩,⟨(R u27 Z1572 27),Z5615,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2439,Z6917,Z2439,Z2439⟩⟩,⟨⟨Z395,Z3757,Z395,Z395⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4811 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z1818,Z6010,Z1818,Z1818⟩,⟨(R u54 Z2768 54),Z7337,(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z4020 u8 8),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5067,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2056,Z6246,Z2056,Z2056⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z729,Z4320,Z729,Z729⟩,⟨(R u85 Z1481 85),(R Z5184 u124 124),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z2291 37),Z6584,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3321⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3632,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u82 (R Z935 u66 66) 82),Z4660,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1620,Z5715,Z1620,Z1620⟩,⟨Z2470,Z6976,Z2470,Z2470⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3818,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1169 u21 21),(R Z4857 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1879 37),Z6056,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u55 (R Z2832 u53 53) 55),Z7429,(R u55 (R Z2832 u53 53) 55),(R u55 (R Z2832 u53 53) 55)⟩⟩,⟨⟨Z645,Z4084,Z645,Z645⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5100,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2117,Z6313,Z2117,Z2117⟩,(R u121 Z3136 121)⟩,⟨⟨Z755,Z4388,Z755,Z755⟩,⟨Z1509,(R Z5295 u124 124),Z1509,Z1509⟩,⟨Z2333,Z6722,Z2333,Z2333⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3465,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z780,Z4484,Z780,Z780⟩,⟨Z1532,Z5436,Z1532,Z1532⟩,⟨Z2380,Z6782,Z2380,Z2380⟩⟩,⟨⟨(R Z324 u8 8),Z3691,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u82 Z1016 82),(R Z4751 u8 8),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u128 Z1651 128),Z5959,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2594,Z7073,Z2594,Z2594⟩⟩,⟨⟨(R u27 Z518 27),Z3866,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1223,(R Z4934 u124 124),Z1223,Z1223⟩,⟨(R u37 Z1960 37),Z6108,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2936 121),Z7673,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z691,Z4184,Z691,Z691⟩,⟨(R u91 Z1390 91),Z5138,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2203 108),Z6469,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3209 u118 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z808,Z4548,Z808,Z808⟩,⟨Z1551,Z5545,Z1551,Z1551⟩,⟨Z2408,Z6851,Z2408,Z2408⟩⟩,⟨⟨Z383,Z3724,Z383,Z383⟩,⟨(R u85 Z1070 85),(R Z4770 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1787 u33 33),Z5994,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u116 Z2689 116),Z7146,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z570,(R Z3976 u8 8),Z570,Z570⟩,⟨Z1242,Z5020,Z1242,Z1242⟩,⟨Z2016,Z6140,Z2016,Z2016⟩,(R u57 Z2955 57)⟩,⟨⟨Z711,Z4260,Z711,Z711⟩,⟨(R u91 Z1423 91),Z5170,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u108 Z2270 108) u124 124),Z6516,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨Z174,Z3596,Z174,Z174⟩,⟨Z827,(R Z4612 u124 124),Z827,Z827⟩,⟨(R u91 Z1586 91),Z5653,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6924,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z399,Z3763,Z399,Z399⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z4822 u8 8),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u34 Z1831 34),Z6030,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u54 (R (R Z2777 u38 38) u53 53) 54),Z7347,(R u54 (R (R Z2777 u38 38) u53 53) 54),(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩⟩,⟨⟨Z608,(R Z4033 u8 8),Z608,Z608⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5072,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2061,Z6258,Z2061,Z2061⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z737,Z4332,Z737,Z737⟩,⟨(R u85 Z1488 85),(R Z5190 u124 124),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 Z2304 101),Z6608,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3639,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z945 27),Z4676,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1630 u64 64),Z5770,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u108 Z2474 108),Z6986,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u65 Z447 65),Z3825,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1180,(R Z4864 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1890 101),Z6065,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u55 Z2869 55),Z7439,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z660,Z4108,Z660,Z660⟩,⟨(R u27 Z1363 27),Z5106,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2144 108),Z6318,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z760,(R Z4412 u124 124),Z760,Z760⟩,⟨Z1513,Z5330,Z1513,Z1513⟩,⟨Z2341,Z6732,Z2341,Z2341⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3472,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z787,(R Z4504 u124 124),Z787,Z787⟩,⟨Z1537,Z5457,Z1537,Z1537⟩,⟨Z2385,Z6788,Z2385,Z2385⟩⟩,⟨⟨Z334,Z3697,Z334,Z334⟩,⟨(R u116 Z1022 116),(R Z4755 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5968,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2618 u52 52),Z7107,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3874,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1227 u8 8),Z4955,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u55 (R u37 Z1970 37) 55),Z6112,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u121 Z2942 121),Z7706,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z699,Z4208,Z699,Z699⟩,⟨Z1394,Z5150,Z1394,Z1394⟩,⟨Z2214,Z6476,Z2214,Z2214⟩,(R u55 Z3231 55)⟩⟩,⟨⟨⟨Z139,Z3569,Z139,Z139⟩,⟨Z813,Z4561,Z813,Z813⟩,⟨(R u27 Z1558 27),Z5568,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2429,Z6885,Z2429,Z2429⟩⟩,⟨⟨Z387,Z3745,Z387,Z387⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4780 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1799,Z5998,Z1799,Z1799⟩,⟨(R u116 Z2696 116),Z7296,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R Z590 u44 44),(R Z3992 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1247,Z5057,Z1247,Z1247⟩,⟨(R (R Z2034 u8 8) u38 38),Z6149,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u74 Z715 74),Z4273,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1446 u124 124),Z5174,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R (R u108 Z2275 108) u124 124),Z6572,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨Z184,Z3604,Z184,Z184⟩,⟨(R u82 Z920 82),Z4628,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u91 Z1596 91),Z5671,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2462 108),Z6935,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z403,Z3789,Z403,Z403⟩,⟨Z1135,(R Z4831 u8 8),Z1135,Z1135⟩,⟨Z1851,Z6038,Z1851,Z1851⟩,⟨(R u55 Z2813 55),Z7365,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨Z618,(R Z4044 u8 8),Z618,Z618⟩,⟨(R Z1329 u18 18),Z5079,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u57 Z2067 57),Z6301,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3105⟩,⟨⟨Z747,Z4353,Z747,Z747⟩,⟨Z1501,Z5201,Z1501,Z1501⟩,⟨(R u101 Z2313 101),Z6612,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3353⟩⟩,⟨⟨⟨Z288,Z3645,Z288,Z288⟩,⟨(R u91 Z979 91),Z4692,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1636 128),Z5784,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7004,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R u74 Z491 74),Z3837,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1199 u119 119),(R Z4885 u8 8),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1895 101),Z6069,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2904 116),Z7462,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z669 u69 69),Z4132,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1377 27),Z5111,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6328,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u54 Z3167 54)⟩,⟨⟨Z765,Z4432,Z765,Z765⟩,⟨Z1517,Z5363,Z1517,Z1517⟩,⟨(R Z2350 u38 38),Z6739,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3443,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z772,Z4456,Z772,Z772⟩,⟨Z1522,(R Z5400 u124 124),Z1522,Z1522⟩,⟨Z2371,Z6767,Z2371,Z2371⟩⟩,⟨⟨(R Z297 u69 69),Z3663,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z995,(R Z4724 u124 124),Z995,Z995⟩,⟨Z1644,Z5907,Z1644,Z1644⟩,⟨(R u121 Z2516 121),Z7056,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u74 Z504 74),Z3858,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1206,(R Z4903 u8 8),Z1206,Z1206⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6080,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2924 57),Z7637,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z675,Z4152,Z675,Z675⟩,⟨(R u91 Z1382 91),Z5123,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2188,Z6452,Z2188,Z2188⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3510,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z798 u8 8),Z4524,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1543,Z5490,Z1543,Z1543⟩,⟨Z2392,Z6824,Z2392,Z2392⟩⟩,⟨⟨(R Z348 u69 69),Z3712,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u82 Z1029 82),(R Z4760 u8 8),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z5982,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R Z2646 u119 119),Z7119,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u91 Z550 91),Z3881,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1234,(R Z4976 u124 124),Z1234,Z1234⟩,⟨(R u101 Z1985 101),Z6126,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2948 57),Z7782,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4228,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1400 27),Z5159,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2254 108),Z6503,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R Z3263 u119 119)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3577,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z820,Z4576,Z820,Z820⟩,⟨(R u27 Z1566 27),Z5601,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2434,Z6893,Z2434,Z2434⟩⟩,⟨⟨Z392,Z3752,Z392,Z392⟩,⟨(R u54 Z1110 54),(R Z4803 u8 8),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1814,Z6007,Z1814,Z1814⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7332,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4009 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1252,Z5064,Z1252,Z1252⟩,⟨Z2052,Z6235,Z2052,Z2052⟩,Z2999⟩,⟨⟨Z725,(R Z4304 u124 124),Z725,Z725⟩,⟨(R Z1473 u21 21),(R Z5180 u124 124),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u37 Z2285 37),Z6581,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3618,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z4652,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1614,Z5712,Z1614,Z1614⟩,⟨(R u128 (R u108 Z2467 108) 128),Z6971,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩⟩,⟨⟨(R u1 Z421 1),Z3814,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u55 Z1158 55),(R Z4847 u8 8),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u108 Z1862 108),Z6053,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u55 (R Z2829 u53 53) 55),Z7425,(R u55 (R Z2829 u53 53) 55),(R u55 (R Z2829 u53 53) 55)⟩⟩,⟨⟨Z642,Z4064,Z642,Z642⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5087,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u121 Z2093 121),Z6306,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3118 57)⟩,⟨⟨Z752,Z4376,Z752,Z752⟩,⟨Z1506,Z5273,Z1506,Z1506⟩,⟨Z2329,Z6716,Z2329,Z2329⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,Z4472,Z776,Z776⟩,⟨Z1527,Z5424,Z1527,Z1527⟩,⟨Z2377,Z6773,Z2377,Z2377⟩⟩,⟨⟨(R Z321 u8 8),Z3670,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1013 u18 18) u52 52),(R Z4740 u8 8),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u128 Z1648 128),Z5956,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u54 (R u34 Z2558 34) 54),Z7062,(R u54 (R u34 Z2558 34) 54),(R u54 (R u34 Z2558 34) 54)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3862,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1214,Z4924,Z1214,Z1214⟩,⟨(R (R Z1957 u98 98) u118 118),Z6084,(R (R Z1957 u98 98) u118 118),(R (R Z1957 u98 98) u118 118)⟩,⟨(R u121 Z2932 121),Z7655,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z685,Z4172,Z685,Z685⟩,⟨(R u91 Z1387 91),(R Z5135 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2197 108),Z6462,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z805,Z4536,Z805,Z805⟩,⟨Z1548,Z5517,Z1548,Z1548⟩,⟨Z2401,Z6834,Z2401,Z2401⟩⟩,⟨⟨Z380,Z3719,Z380,Z380⟩,⟨(R u116 Z1033 116),(R Z4766 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1765,Z5987,Z1765,Z1765⟩,⟨(R u116 Z2680 116),Z7137,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3886,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1238,Z5005,Z1238,Z1238⟩,⟨(R u101 Z1997 101),Z6137,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z708 74),(R Z4244 u124 124),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1404 27),Z5164,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2262 108),Z6513,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3591,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z824,Z4596,Z824,Z824⟩,⟨(R u91 Z1580 91),Z5616,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2444,Z6920,Z2444,Z2444⟩⟩,⟨⟨Z396,Z3758,Z396,Z396⟩,⟨(R u85 Z1123 85),(R Z4812 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u34 Z1819 34),Z6011,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u54 Z2771 54),Z7338,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4024 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5069,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2058,Z6247,Z2058,Z2058⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z731,Z4324,Z731,Z731⟩,⟨(R u85 Z1482 85),(R Z5187 u124 124),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u37 Z2294 37),Z6605,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3322⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3633,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z936,(R Z4664 u124 124),Z936,Z936⟩,⟨Z1623,Z5716,Z1623,Z1623⟩,⟨(R u128 Z2471 128),Z6977,(R u128 Z2471 128),(R u128 Z2471 128)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3820,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1175 85),(R Z4858 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1881 37),Z6057,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2859,Z7435,Z2859,Z2859⟩⟩,⟨⟨Z647,Z4088,Z647,Z647⟩,⟨(R u82 Z1351 82),Z5102,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u34 Z2122 34),Z6314,(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R u121 Z3138 121)⟩,⟨⟨Z757,Z4396,Z757,Z757⟩,⟨Z1510,Z5313,Z1510,Z1510⟩,⟨Z2335,Z6723,Z2335,Z2335⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3467,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z781,Z4488,Z781,Z781⟩,⟨Z1533,Z5439,Z1533,Z1533⟩,⟨Z2381,Z6784,Z2381,Z2381⟩⟩,⟨⟨Z326,Z3692,Z326,Z326⟩,⟨(R u82 Z1018 82),(R Z4752 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u128 Z1652 128),Z5960,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u55 Z2606 55),Z7074,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨(R u27 Z522 27),Z3868,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1224 u8 8),Z4937,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6109,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u121 Z2939 121),Z7697,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4196,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1391 91),Z5141,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2205 108),Z6470,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z809,Z4552,Z809,Z809⟩,⟨Z1552,Z5547,Z1552,Z1552⟩,⟨Z2415,Z6857,Z2415,Z2415⟩⟩,⟨⟨Z384,Z3739,Z384,Z384⟩,⟨(R u85 Z1077 85),(R Z4771 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1788 u33 33),Z5995,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u116 Z2692 116),Z7147,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z582,(R Z3980 u8 8),Z582,Z582⟩,⟨Z1243,Z5038,Z1243,Z1243⟩,⟨Z2028,Z6145,Z2028,Z2028⟩,(R u57 Z2956 57)⟩,⟨⟨Z712,Z4264,Z712,Z712⟩,⟨(R u91 Z1425 91),Z5171,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2271 108),Z6569,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨Z175,Z3599,Z175,Z175⟩,⟨Z828,Z4616,Z828,Z828⟩,⟨(R u91 Z1590 91),Z5656,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2459 u64 64),Z6926,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z400,Z3784,Z400,Z400⟩,⟨(R u85 Z1129 85),(R (R Z4823 u8 8) u124 124),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6031,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u54 (R (R Z2778 u38 38) u53 53) 54),Z7348,(R u54 (R (R Z2778 u38 38) u53 53) 54),(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4036 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5074,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2062,Z6262,Z2062,Z2062⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z739,Z4336,Z739,Z739⟩,⟨(R u85 Z1493 85),(R Z5191 u124 124),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2307 101),Z6609,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3641,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z954 27),Z4680,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1631 u64 64),Z5773,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u128 Z2475 128),Z6987,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u65 Z450 65),Z3830,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1182,(R (R Z4865 u8 8) u124 124),Z1182,Z1182⟩,⟨(R u101 Z1891 101),Z6066,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u54 Z2875 54),Z7453,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4112 u124 124),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1364 27),Z5107,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6319,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,Z3155⟩,⟨⟨Z761,Z4416,Z761,Z761⟩,⟨Z1514,Z5333,Z1514,Z1514⟩,⟨Z2342,Z6733,Z2342,Z2342⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3475,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z789,Z4508,Z789,Z789⟩,⟨Z1538,Z5460,Z1538,Z1538⟩,⟨Z2386,Z6818,Z2386,Z2386⟩⟩,⟨⟨Z336,Z3699,Z336,Z336⟩,⟨(R u116 Z1025 116),(R Z4756 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5969,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2623 116),Z7109,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3875,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1229,Z4962,Z1229,Z1229⟩,⟨(R u37 Z1971 37),Z6121,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2943 121),Z7707,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z700,Z4212,Z700,Z700⟩,⟨(R u27 Z1395 27),Z5153,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2222,Z6498,Z2222,Z2222⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,⟨Z814,Z4564,Z814,Z814⟩,⟨(R u27 Z1559 27),(R Z5569 u124 124),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2430,Z6886,Z2430,Z2430⟩⟩,⟨⟨Z388,Z3746,Z388,Z388⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4782 u8 8),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1800,Z5999,Z1800,Z1800⟩,⟨(R (R u116 Z2697 116) u124 124),Z7298,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u74 Z592 74),(R Z3996 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1248,Z5058,Z1248,Z1248⟩,⟨(R (R Z2035 u8 8) u38 38),Z6150,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 Z716 74),Z4276,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1447,(R Z5175 u124 124),Z1447,Z1447⟩,⟨Z2276,Z6577,Z2276,Z2276⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨Z185,Z3613,Z185,Z185⟩,⟨(R u82 Z922 82),Z4636,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u91 Z1597 91),Z5691,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2463,Z6937,Z2463,Z2463⟩⟩,⟨⟨Z404,Z3792,Z404,Z404⟩,⟨(R u82 Z1138 82),(R Z4836 u8 8),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6041,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u55 Z2815 55),Z7371,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨Z621,(R Z4045 u8 8),Z621,Z621⟩,⟨(R Z1330 u10 10),Z5081,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u57 Z2070 57),Z6302,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z3106 57)⟩,⟨⟨Z748,Z4356,Z748,Z748⟩,⟨Z1502,Z5218,Z1502,Z1502⟩,⟨(R u101 Z2316 101),Z6654,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3359⟩⟩,⟨⟨⟨Z289,Z3649,Z289,Z289⟩,⟨(R u91 Z980 91),(R Z4700 u124 124),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1640,(R Z5787 u124 124),Z1640,Z1640⟩,⟨(R u108 Z2479 108),Z7010,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u74 Z495 74),Z3839,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1201,(R (R Z4886 u8 8) u124 124),Z1201,Z1201⟩,⟨(R u101 Z1896 101),Z6070,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u128 Z2905 128),Z7463,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z670 u69 69),Z4136,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1378 91),(R Z5112 u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6332,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u54 Z3175 54)⟩,⟨⟨Z766,Z4436,Z766,Z766⟩,⟨Z1518,Z5375,Z1518,Z1518⟩,⟨(R Z2351 u38 38),Z6740,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46594 ok46594)
