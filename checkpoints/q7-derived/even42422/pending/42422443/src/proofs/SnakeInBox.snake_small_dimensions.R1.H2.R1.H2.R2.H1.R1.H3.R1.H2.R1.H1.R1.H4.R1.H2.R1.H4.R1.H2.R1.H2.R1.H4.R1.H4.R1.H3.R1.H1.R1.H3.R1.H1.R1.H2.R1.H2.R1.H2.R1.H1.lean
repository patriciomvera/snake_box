import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s41753 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358904001) (lf 8117360107336654782484) (lf 57349)) (node (lf 123705863954585) (lf 900827139401121836) (lf 122059079008326) (lf 123705863954585)) (node (lf 57730333745223) (lf 8265105231896812109908) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307497681061) (lf 6051171644292049518604) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 918820095354028164) (lf 3178801) (lf 8117360110635189665818) (lf 918820095354028164)) (node (lf 7315267629) (lf 1008916280780783688) (lf 8707854103567829532742) (lf 7315267629)) (node (lf 5436465225) (lf 1153019920293822476) (lf 5436465225) (lf 5436465225)) (node (lf 13429788191944845590572) (lf 96766418878476) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230220957683957892) (lf 3195229) (lf 891800693055733792) (lf 7822230220957683957892)) (node (lf 1482805) (lf 8265096191712208519192) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 1112516662047604768) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007219) (lf 6051198666989325418510) (lf 2007219) (lf 2007219))) (node (node (lf 86322065875085) (lf 3539327) (lf 8191345250811324891172) (lf 86322065875085)) (node (lf 8523341871) (lf 1080959579623637036) (lf 8523341871) (lf 8523341871)) (node (lf 123710025162911) (lf 12013142084) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980598971) (lf 1062927584633323534) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1204359) (lf 9482770504547611443392) (lf 81369766592532) (lf 1204359)) (node (lf 1351717) (lf 963877534318641198) (lf 15972810840) (lf 1351717)) (node (lf 12175328519692063703106) (lf 1080989269927690336) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 108203214755541699262988326) (lf 6493920523659648335884) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 927837191354310794) (lf 3506491) (lf 891797393983979546) (lf 927837191354310794)) (node (lf 129754184654988) (lf 1135023667417153620) (lf 1062971565098647632) (lf 129754184654988)) (node (lf 51133264076821) (lf 806234503185203220) (lf 51133264076821) (lf 51133264076821)) (node (lf 9298240007368015970476) (lf 127552744914956) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 48929945346069) (lf 3539301) (lf 8707854082677108604960) (lf 48929945346069)) (node (lf 1564857) (lf 7822194192156302082076) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 990890335318802468) (lf 14832853147) (lf 14832853147)) (node (lf 8121131061) (lf 6051252710184853962766) (lf 8121131061) (lf 8121131061))) (node (node (lf 52229017165839) (lf 1116999920173121560) (lf 130853695766576) (lf 52229017165839)) (node (lf 11806492703664705568816) (lf 9150611975841031946284) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 53332690018385) (lf 135802974306374) (lf 53332690018385) (lf 53332690018385)) (node (lf 14020102025498824900700) (lf 999877188910776334) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 4630814725) (lf 3178773) (lf 990873288056700948) (lf 4630814725)) (node (lf 6912598055) (lf 1026927929504596020) (lf 108857020432452) (lf 6912598055)) (node (lf 1679437) (lf 1112470481216372748) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760200) (lf 7305604284502109274124) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10134659219) (lf 3162439) (lf 8191093047033168429088) (lf 10134659219)) (node (lf 131403519221903) (lf 1117015865977405536) (lf 8560289170271767347292) (lf 131403519221903)) (node (lf 1761367) (lf 1112479278249050138) (lf 1761367) (lf 1761367)) (node (lf 131407411994799) (lf 8191246158425383026700) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1269787) (lf 3211631) (lf 8707655926492527198244) (lf 1269787)) (node (lf 3825639449) (lf 9371846795140289593372) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 98418102501424) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443416757) (lf 738668410120208398) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218076311) (lf 954870333855924252) (lf 96762929479728) (lf 122606218076311)) (node (lf 1153027619828400288) (lf 9371846808334429126708) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 106390194929469984315408416) (lf 135805256138832) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 115457138711704186634747966) (lf 84672327663636) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 8707583863400931000346) (lf 13356032135)) (node (lf 1515685) (lf 1135014320964337722) (lf 1044957166320730180) (lf 1515685)) (node (lf 5436465223) (lf 135799081828364) (lf 5436465223) (lf 5436465223)) (node (lf 16712016073) (lf 8560009903114404757516) (lf 16712016073) (lf 16712016073))) (node (node (lf 99516071190675) (lf 3260753) (lf 10738139168) (lf 99516071190675)) (node (lf 106114751783085) (lf 1135033563021803622) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882133) (lf 806234503990509600) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153054011731837160) (lf 1152998479011446796) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 18143888236557) (lf 3449251) (lf 1062939679261229092) (lf 18143888236557)) (node (lf 4228341787) (lf 1144046257217454108) (lf 4228341787) (lf 4228341787)) (node (lf 9298167940976408625308) (lf 1466448) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 113643749955258445145505848) (lf 9530015758) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 35736342749209) (lf 900827138461597726) (lf 8707863098672456384560) (lf 35736342749209)) (node (lf 56630687899719) (lf 9371900862525073948744) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007331) (lf 1071977669606621276) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841345) (lf 8707583860102396117012) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 155655) (lf 141304224751809) (lf 9932668948) (lf 155655)) (node (lf 123708011454621) (lf 1026915282369413164) (lf 140750776959046) (lf 123708011454621)) (node (lf 57730333810761) (lf 1080987070099095636) (lf 57730333810761) (lf 57730333810761)) (node (lf 1099008067021611234) (lf 7305550241306580729868) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1171471) (lf 3473717) (lf 10335322138) (lf 1171471)) (node (lf 26941055082509) (lf 131954818703432) (lf 8707908146763358076998) (lf 26941055082509)) (node (lf 6107603027) (lf 792711603165724686) (lf 6107603027) (lf 6107603027)) (node (lf 13429788191944442740780) (lf 792710506137124876) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 5838675991) (lf 3162463) (lf 8781541979780278698016) (lf 5838675991)) (node (lf 101716973625493) (lf 9150548914451132366872) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297584074776) (lf 1153057305031344160) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023603) (lf 666610815545278478) (lf 2023603) (lf 2023603))) (node (node (lf 121506840682645) (lf 878296495538143256) (lf 8707863092075386617892) (lf 121506840682645)) (node (lf 12953575583) (lf 9371810775139363586092) (lf 12953575583) (lf 12953575583)) (node (lf 140202699579551) (lf 120958292295748) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846250171) (lf 8117459183229922230286) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1062930883168206868) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 1035935128356700206) (lf 129757136912476) (lf 88255274414894044026257412)) (node (lf 1925325) (lf 1144046261780856928) (lf 1925325) (lf 1925325)) (node (lf 131407143526599) (lf 666609716033650700) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435940877) (lf 3408193) (lf 999883785980543002) (lf 5435940877)) (node (lf 3288719375) (lf 1026938375871692886) (lf 1071984262045827152) (lf 3288719375)) (node (lf 102762974726248130400632900) (lf 12013699092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438324327) (lf 891789696731480076) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84628054252200188107210772) (lf 3457383) (lf 8781650066171335786528) (lf 84628054252200188107210772)) (node (lf 1564851) (lf 9150359765465805717532) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 1044933530847346724) (lf 14698569883) (lf 14698569883)) (node (lf 7852564565) (lf 720654011073822734) (lf 7852564565) (lf 7852564565))) (node (node (lf 86441664369572614550798358) (lf 711654507528044572) (lf 96762929381424) (lf 86441664369572614550798358)) (node (lf 11806492703664302850080) (lf 1135039059036438572) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 53332689952801) (lf 1044943977214443590) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719085) (lf 1152999578523074574) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3326229) (lf 8191345242015231868948) (lf 10000375941)) (node (lf 1892519) (lf 1135014320561684532) (lf 5906235460) (lf 1892519)) (node (lf 5436448781) (lf 1112473779751305228) (lf 5436448781) (lf 5436448781)) (node (lf 136905372803303) (lf 8191048000041778364428) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161240211) (lf 3293511) (lf 96767761055776) (lf 14161240211)) (node (lf 1071961176731410598) (lf 1035953271707844708) (lf 8707908158857985982556) (lf 1071961176731410598)) (node (lf 103367511432038939215151126) (lf 16577151002) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372026984762365821102) (lf 76971720179724) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10404369013426366930962) (lf 3342703) (lf 11006574628) (lf 10404369013426366930962)) (node (lf 8120639513) (lf 9150539909450900865052) (lf 8120639513) (lf 8120639513)) (node (lf 105181121531399715324264476) (lf 990890336124108848) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 974951) (lf 8707601871202370748430) (lf 974951) (lf 974951))) (node (node (lf 122608365592719) (lf 1026927927893983260) (lf 1062946276331094064) (lf 122608365592719)) (node (lf 680003) (lf 8265042170506912530496) (lf 680003) (lf 680003)) (node (lf 141302345474209) (lf 135805658841168) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358887647) (lf 8117261028144852451348) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1646725) (lf 3178789) (lf 738675005847797786) (lf 1646725)) (node (lf 1908913) (lf 963877535526600768) (lf 108857557385286) (lf 1908913)) (node (lf 6375989319) (lf 135799081926668) (lf 6375989319) (lf 6375989319)) (node (lf 909419) (lf 6493992581253686394892) (lf 909419) (lf 909419))) (node (node (lf 86321931657349) (lf 3490133) (lf 129753110380576) (lf 86321931657349)) (node (lf 132504104607919) (lf 138554572824700) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348761) (lf 16577200160) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153054011731804336) (lf 9445723834631716569100) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 51129237069837) (lf 3187075) (lf 8707755005684329529380) (lf 51129237069837)) (node (lf 137451705688242) (lf 8264916051025648255006) (lf 137451705688242) (lf 137451705688242)) (node (lf 69825498701911) (lf 14765416540) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933496) (lf 120955809267726) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 35736342732825) (lf 1026907585788018718) (lf 8781713125362212110384) (lf 35736342732825)) (node (lf 98531217785703672605851654) (lf 1080987069293789256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971973) (lf 1112518865231642718) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889590881) (lf 738671707312914452) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 548899) (lf 141303956250849) (lf 120956211920916) (lf 548899)) (node (lf 1008911880453079196) (lf 1116999921515298860) (lf 15570108496) (lf 1008911880453079196)) (node (lf 15570903238) (lf 9298185950421209350228) (lf 15570903238) (lf 15570903238)) (node (lf 1099008066820260004) (lf 8190993956846249820172) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 5301985295) (lf 3408183) (lf 127553684439066) (lf 5301985295)) (node (lf 11068532859376786243596) (lf 1144024269602144328) (lf 129749620555856) (lf 11068532859376786243596)) (node (lf 14698602707) (lf 98415820701710) (lf 14698602707) (lf 14698602707)) (node (lf 132507057823917) (lf 8707655913298387664908) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893319) (lf 3318163) (lf 1044923081460154400) (lf 10268893319)) (node (lf 9002839869819446395028) (lf 1080990364607496216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241869907) (lf 16577232932) (lf 6241869907) (lf 6241869907)) (node (lf 1859795) (lf 8781316789903305113614) (lf 1859795) (lf 1859795))) (node (node (lf 990879889489084564) (lf 900827138058944536) (lf 11811717168) (lf 990879889489084564)) (node (lf 17114325179) (lf 1080973873275011116) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161129118) (lf 135805256138820) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889607277) (lf 78071231807502) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1597603) (lf 3383707) (lf 8117459186528457113620) (lf 1597603)) (node (lf 12148121765) (lf 1135014320159031342) (lf 129757271130206) (lf 12148121765)) (node (lf 1925327) (lf 1117024664419237990) (lf 1925327) (lf 1925327)) (node (lf 9076870068535266164902) (lf 8559955859918876213260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288604685) (lf 3522881) (lf 8781713113267584204826) (lf 3288604685)) (node (lf 61026184060943) (lf 1135024766928781398) (lf 1071977664975962200) (lf 61026184060943)) (node (lf 121510330785941) (lf 990890334245060628) (lf 121510330785941) (lf 121510330785941)) (node (lf 13503584176538450182222) (lf 999876089398984716) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 88520954929301) (lf 3309929) (lf 96768029491236) (lf 88520954929301)) (node (lf 1564823) (lf 8264925057125391384604) (lf 1564823) (lf 1564823)) (node (lf 53332555817045) (lf 1071955128611618852) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712114405) (lf 8560009904213916385294) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282395) (lf 783712106397941788) (lf 1062946276330995760) (lf 105014166282395)) (node (lf 106115288670369) (lf 9150422825756193669166) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332555800609) (lf 1071965574978715718) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445872513900345131228) (lf 8781641049076476379150) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1171591) (lf 3490073) (lf 8781695095570539806740) (lf 1171591)) (node (lf 15503581351) (lf 954870335869190202) (lf 129749620490308) (lf 15503581351)) (node (lf 7315628109) (lf 806234502648332300) (lf 7315628109) (lf 7315628109)) (node (lf 136905372803301) (lf 6051252709085342334988) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 29139004497941) (lf 3195211) (lf 8117360113933724549152) (lf 29139004497941)) (node (lf 1071961176664227982) (lf 1117018061242564708) (lf 8781713150650979549278) (lf 1071961176664227982)) (node (lf 122609976533143) (lf 990890334647713818) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107185) (lf 1062926485121794060) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120407194837147) (lf 3424627) (lf 129753378816036) (lf 120407194837147)) (node (lf 16711622837) (lf 9371909845535072895004) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218701) (lf 1044933531652653104) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023655) (lf 7305703364793423233038) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140627843104910) (lf 1116999920441557020) (lf 1044931877553242160) (lf 8191210140627843104910)) (node (lf 1859779) (lf 8412724209487914467392) (lf 1859779) (lf 1859779)) (node (lf 1153045214564941984) (lf 129754385449048) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881521099734106334) (lf 6493974571253223391252) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1171595) (lf 3162411) (lf 8191093043734633545754) (lf 1171595)) (node (lf 7181131821) (lf 1035935129564659776) (lf 1062958370958999622) (lf 7181131821)) (node (lf 6375989263) (lf 999897532962947084) (lf 6375989263) (lf 6375989263)) (node (lf 15906726115) (lf 738667310071709708) (lf 15906726115) (lf 15906726115))) (node (node (lf 117108257235077) (lf 3424599) (lf 87966299488288) (lf 117108257235077)) (node (lf 16174817457) (lf 1144050657881211000) (lf 16174817457) (lf 16174817457)) (node (lf 53332287332425) (lf 98417028759584) (lf 53332287332425) (lf 53332287332425)) (node (lf 958547) (lf 9445732841830971326476) (lf 958547) (lf 958547))) (node (node (lf 51129237020685) (lf 3416479) (lf 1044925280483409956) (lf 51129237020685)) (node (lf 4362592315) (lf 8265096195010743402526) (lf 4362592315) (lf 4362592315)) (node (lf 69825364451359) (lf 15570722920) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615707) (lf 130851414065166) (lf 8389615707) (lf 8389615707))) (node (node (lf 4362346521) (lf 131954482855966) (lf 14764703812) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 9371972920119112007752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930162274341) (lf 1112518865902731368) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304359002361) (lf 8191093040436098662420) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1204357) (lf 9482770506747171700960) (lf 130851816718356) (lf 1204357)) (node (lf 303139) (lf 878304193596047406) (lf 14764703832) (lf 303139)) (node (lf 647235) (lf 1080989269256601686) (lf 647235) (lf 647235)) (node (lf 61029942616135) (lf 9445372553860781031436) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 113811198828687) (lf 3522871) (lf 891797393312874522) (lf 113811198828687)) (node (lf 130303739076749) (lf 1026937276360065108) (lf 1044956066809086032) (lf 130303739076749)) (node (lf 1744981) (lf 990890333842407438) (lf 1744981) (lf 1744981)) (node (lf 139104127590573) (lf 9395896332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546503) (lf 3375461) (lf 1044923081460219936) (lf 10671546503)) (node (lf 516119) (lf 9297870667660967264284) (lf 516119) (lf 516119)) (node (lf 104576584825608357357961242) (lf 1112497970618089508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007157) (lf 84671925010446) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 1026904287253135384) (lf 120958090969136) (lf 1302559)) (node (lf 1581121) (lf 8412724198492798189612) (lf 1581121) (lf 1581121)) (node (lf 53332690051161) (lf 140749501890628) (lf 53332690051161) (lf 53332690051161)) (node (lf 14020102025499227619436) (lf 1062927584633421838) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 990873288056635412) (lf 2483134469)) (node (lf 15369412773) (lf 900827139937992756) (lf 140753058660456) (lf 15369412773)) (node (lf 1925339) (lf 1144052859924365436) (lf 1925339) (lf 1925339)) (node (lf 57731273498697) (lf 6051225687487578062860) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1204243) (lf 3227973) (lf 7305649331493499338784) (lf 1204243)) (node (lf 97318524477583) (lf 1035951072684589152) (lf 1153043558988234840) (lf 97318524477583)) (node (lf 1098999269653364884) (lf 1062947928283119636) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192090799) (lf 1152998479011282956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715631349909) (lf 3260781) (lf 792723700276658212) (lf 101715631349909)) (node (lf 2023575) (lf 9371729701549977747484) (lf 2023575) (lf 2023575)) (node (lf 68725718605853) (lf 98418102403120) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549845) (lf 90169483231246) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282383) (lf 864776894858919964) (lf 8191246178216592326704) (lf 105014166282383)) (node (lf 1153027620231119024) (lf 1080980470479093806) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 70925010280529) (lf 122057803939920) (lf 70925010280529) (lf 70925010280529)) (node (lf 1139548161054703836) (lf 8707908115977032499214) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10134610055) (lf 3277083) (lf 87971265249306) (lf 10134610055)) (node (lf 1908903) (lf 1026927929907249210) (lf 130849266401348) (lf 1908903)) (node (lf 14832738445) (lf 1112485874379390988) (lf 14832738445) (lf 14832738445)) (node (lf 15638241481) (lf 720652911562194956) (lf 15638241481) (lf 15638241481))) (node (node (lf 83418980732527781374738436) (lf 3342667) (lf 8781442900588476366880) (lf 83418980732527781374738436)) (node (lf 4362477615) (lf 1144039659006836836) (lf 4362477615) (lf 4362477615)) (node (lf 1108007568553853078) (lf 1044933530176258074) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419347177) (lf 999876089399148556) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8043618171440365453450) (lf 3252619) (lf 90165322743844) (lf 8043618171440365453450)) (node (lf 1515673) (lf 9371954881531346681884) (lf 1515673) (lf 1515673)) (node (lf 8265136760400524181660) (lf 1466436) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 113643749955258445950943320) (lf 8191147080333092323342) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 18144022470681) (lf 878297595452440606) (lf 8560280138883256778800) (lf 18144022470681)) (node (lf 97926681079912863791333380) (lf 1135039060378615872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106993846205060452603936802) (lf 1044956071842349148) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 9408965512754617893054) (lf 720657310145576980) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9887797121271134789636) (lf 3309867) (lf 792718201376342042) (lf 9887797121271134789636)) (node (lf 1342130966965354530) (lf 1135014321366990912) (lf 1044943972181147718) (lf 1342130966965354530)) (node (lf 13893165199) (lf 1062947927746248716) (lf 13893165199) (lf 13893165199)) (node (lf 1941613) (lf 8560027917512914272268) (lf 1941613) (lf 1941613))) (node (node (lf 6641530511650192507012) (lf 3227993) (lf 1044923081460056096) (lf 6641530511650192507012)) (node (lf 1482931) (lf 9150395792063801491480) (lf 1482931) (lf 1482931)) (node (lf 48933972287513) (lf 990879885126164512) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023669) (lf 8781713105571002810380) (lf 2023669) (lf 2023669))) (node (node (lf 10478164982626875768844) (lf 3383707) (lf 999889283538681892) (lf 10478164982626875768844)) (node (lf 4228341807) (lf 9298167906335885885470) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664121374) (lf 17181335680) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8255135803) (lf 78071231709198) (lf 8255135803) (lf 8255135803))) (node (node (lf 88521357631641) (lf 878297596391964716) (lf 15972810820) (lf 88521357631641)) (node (lf 48933166964805) (lf 1135039060915486792) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598382910851810972958756) (lf 1112519965682810988) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 141304358969585) (lf 792714902841458708) (lf 141304358969585) (lf 141304358969585)))))) (node (node (node (node (node (lf 155653) (lf 141304358772929) (lf 8191147083631627206676) (lf 155653)) (node (lf 123708011454623) (lf 954870334929666092) (lf 127556637229126) (lf 123708011454623)) (node (lf 48933703852101) (lf 1080981572540874836) (lf 48933703852101) (lf 48933703852101)) (node (lf 134706081112293) (lf 6493893502061884063756) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 918828891447050372) (lf 3375413) (lf 8191147086930162090010) (lf 918828891447050372)) (node (lf 3020201997) (lf 1026930675532202056) (lf 8560289158177139441734) (lf 3020201997)) (node (lf 6510223433) (lf 1153057303689166860) (lf 6510223433) (lf 6510223433)) (node (lf 13429720636300764741676) (lf 792710504794947596) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822230220957885309060) (lf 3244381) (lf 8117459193125526880288) (lf 7822230220957885309060)) (node (lf 11363716797751741530148) (lf 9150539907251877609496) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 66526426767385) (lf 1062947929088426016) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056439) (lf 6493920524759159963662) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 125353654517827) (lf 8560280132286187012132) (lf 121506572230805)) (node (lf 8523341855) (lf 8412580083304722071596) (lf 8523341855) (lf 8523341855)) (node (lf 140202833862815) (lf 16576544836) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816747) (lf 1071934784022282254) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1335431) (lf 9482761497348356702400) (lf 990873288056537108) (lf 1335431)) (node (lf 55528894341157) (lf 1008913530592428078) (lf 17180917848) (lf 55528894341157)) (node (lf 1695949) (lf 1080990369439334496) (lf 1695949) (lf 1695949)) (node (lf 131407277777123) (lf 81373255860236) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7600842271574514024582) (lf 3522875) (lf 891797394520850458) (lf 7600842271574514024582)) (node (lf 129753983254668) (lf 1144030866671910996) (lf 1071978764487606352) (lf 129753983254668)) (node (lf 48933972254741) (lf 1112479277846396948) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298226494919463764140) (lf 129751768203276) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 48930482233365) (lf 3359079) (lf 8781641058972081029152) (lf 48930482233365)) (node (lf 1515687) (lf 8264916049926136627228) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 1112510065246175268) (lf 14967070931) (lf 14967070931)) (node (lf 8389566565) (lf 6493974567954688507918) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882915343) (lf 1135014318682636312) (lf 140749300564016) (lf 52228882915343)) (node (lf 11806492703664705568800) (lf 9298185928430976794668) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70925010329689) (lf 990900781685899334) (lf 70925010329689) (lf 70925010329689)) (node (lf 141304224768237) (lf 1044913185855569934) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1155205) (lf 3227925) (lf 999880487445659668) (lf 1155205)) (node (lf 1368227) (lf 1035935128759353396) (lf 108857557303364) (lf 1368227)) (node (lf 5436448837) (lf 693631311851765772) (lf 5436448837) (lf 5436448837)) (node (lf 1621361843598311496) (lf 693631313797922828) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 10403094675) (lf 3211591) (lf 8560027928508030550048) (lf 10403094675)) (node (lf 131403384938639) (lf 1135030264486920288) (lf 8707863122861712195676) (lf 131403384938639)) (node (lf 52232775721043) (lf 806241100657721370) (lf 52232775721043) (lf 52232775721043)) (node (lf 140203773452463) (lf 8560181039900245147660) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 32437673631771) (lf 3260783) (lf 8781442902787499622436) (lf 32437673631771)) (node (lf 8120639541) (lf 8265096193911231774748) (lf 8120639541) (lf 8120639541)) (node (lf 105181121531399715726983244) (lf 135801497845808) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9298276040562678857908) (lf 8117306060842591354894) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014032031887) (lf 963877533110681628) (lf 990888681219424304) (lf 105014032031887)) (node (lf 1597507) (lf 8486403096093294919738) (lf 1597507) (lf 1597507)) (node (lf 141302345490653) (lf 129754385449040) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634616894) (lf 693635711039127572) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1253511) (lf 3359007) (lf 8781370839695903424538) (lf 1253511)) (node (lf 15637880997) (lf 1144021520219095098) (lf 1071978764487606340) (lf 15637880997)) (node (lf 6376005711) (lf 891811141905858572) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 8707583855704349605900) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235091) (lf 3293521) (lf 120957017227296) (lf 117108257235091)) (node (lf 132503030849709) (lf 1144040762276560998) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106603545) (lf 1112479278651703328) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445818464107210014896) (lf 8191345237617185357836) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 51129505521691) (lf 3473785) (lf 891802891542118436) (lf 51129505521691)) (node (lf 11585104751532957909018) (lf 9298275991627431346204) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 974928) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284712) (lf 108861181181966) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4362346527) (lf 954870333990141982) (lf 8781650074967428808752) (lf 4362346527)) (node (lf 56630687948871) (lf 8486466154184659615816) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772442787) (lf 1153042462899437660) (lf 15772442787) (lf 15772442787)) (node (lf 70927023808609) (lf 8781370836397368541204) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 286727) (lf 141304224686305) (lf 108861583835156) (lf 286727)) (node (lf 123708011454617) (lf 1026927928967725100) (lf 720976) (lf 123708011454617)) (node (lf 12101532535098123534404) (lf 9150593983432754987092) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9003074085041039229092) (lf 639588118269378572) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3154239495) (lf 3506485) (lf 10335420442) (lf 3154239495)) (node (lf 59926672416805) (lf 1117002671837872200) (lf 120952453791824) (lf 59926672416805)) (node (lf 14430150867) (lf 806241099852414990) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091627) (lf 8117360102938608271372) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5838725143) (lf 3211615) (lf 87966836457504) (lf 5838725143)) (node (lf 828761849185206420) (lf 1080987066072563736) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103972048137830297449857048) (lf 806241101328810020) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056419) (lf 666610816082149390) (lf 2056419) (lf 2056419))) (node (node (lf 121506840682637) (lf 878297595049787416) (lf 8707908128071660404772) (lf 121506840682637)) (node (lf 17114341567) (lf 7896107278036934131756) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161194702) (lf 122057803939908) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846119099) (lf 8191246159524894654478) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597579) (lf 3326211) (lf 1071938082557165588) (lf 1597579)) (node (lf 10773348927599370608644) (lf 131953072824366) (lf 130856648556636) (lf 10773348927599370608644)) (node (lf 1679499) (lf 1080990369707769956) (lf 1679499) (lf 1679499)) (node (lf 9076870068535266394310) (lf 666609716570521612) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288604687) (lf 3440961) (lf 8707854079378573721626) (lf 3288604687)) (node (lf 7449485359) (lf 1035945575126450262) (lf 1071986461069115472) (lf 7449485359)) (node (lf 102762089264516544363790356) (lf 135799618699284) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438324271) (lf 76971183210508) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10330573028832560988180) (lf 3539303) (lf 8707908125872637149216) (lf 10330573028832560988180)) (node (lf 1466535) (lf 9297933718055750565916) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 1112516662316040228) (lf 16846119067) (lf 16846119067)) (node (lf 7852564533) (lf 720654011610693646) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572614550765582) (lf 878288799225069596) (lf 990888681219326000) (lf 86441664369572614550765582)) (node (lf 106115691323553) (lf 9298276000423524368428) (lf 106115691323553) (lf 106115691323553)) (node (lf 70925010329633) (lf 1112516664597741638) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224719069) (lf 8191345238716696985614) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 8560280123490093989908) (lf 11074117765)) (node (lf 11745419427) (lf 1144021519816441908) (lf 120952453726276) (lf 11745419427)) (node (lf 6241755205) (lf 806232303625043980) (lf 6241755205) (lf 6241755205)) (node (lf 16175145191) (lf 8559982881516640485388) (lf 16175145191) (lf 16175145191))) (node (node (lf 7748434236364146507923) (lf 3342663) (lf 792721499911225376) (lf 7748434236364146507923)) (node (lf 1071953480082833550) (lf 131956697292900) (lf 8781713149551467921500) (lf 1071953480082833550)) (node (lf 103367511432038939215052822) (lf 98416626008090) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372022478413690945710) (lf 990868890010124300) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10404369013426501148690) (lf 3482023) (lf 120957285662756) (lf 10404369013426501148690)) (node (lf 12953526453) (lf 9298113862040845713436) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928845) (lf 1112510066051481648) (lf 123709890928845) (lf 123709890928845)) (node (lf 974935) (lf 8781388847497343172622) (lf 974935) (lf 974935))) (node (node (lf 7010483411371519295630) (lf 1035935127148740636) (lf 1071953475720052784) (lf 7010483411371519295630)) (node (lf 811075) (lf 8486403099391829803072) (lf 811075) (lf 811075)) (node (lf 140752589668572) (lf 120958292295768) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358887615) (lf 8191048004439824875540) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1646745) (lf 3227941) (lf 738675006653104154) (lf 1646745)) (node (lf 1908921) (lf 1008913531800387648) (lf 990900775847329862) (lf 1908921)) (node (lf 7449731143) (lf 98415686647820) (lf 7449731143) (lf 7449731143)) (node (lf 876643) (lf 90169349013516) (lf 876643) (lf 876643))) (node (node (lf 99516339658901) (lf 3539285) (lf 130852622024736) (lf 99516339658901)) (node (lf 12953460909) (lf 139654083993726) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882121) (lf 135800424005664) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153054011597586608) (lf 8560289126291302236172) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 18143888187405) (lf 3219847) (lf 90165859713060) (lf 18143888187405)) (node (lf 1126004372998078618) (lf 8486403080700132130846) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001951) (lf 16577691740) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058410315186360) (lf 122055320911886) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4362346525) (lf 1026927928028200990) (lf 13288128580) (lf 4362346525)) (node (lf 127008023060679) (lf 9298167929425630068808) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930430971941) (lf 1071978769118249054) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889590849) (lf 738671708118220820) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 9518817198302440767492) (lf 141303956250817) (lf 122055723565076) (lf 9518817198302440767492)) (node (lf 1008911880453079192) (lf 1135014320024813612) (lf 15838576720) (lf 1008911880453079192)) (node (lf 647245) (lf 1135039061720793172) (lf 647245) (lf 647245)) (node (lf 1099008067021611172) (lf 8559928838321111941132) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 43433863536647) (lf 3424567) (lf 129752707727386) (lf 43433863536647)) (node (lf 97318390243469) (lf 963886881576763476) (lf 130849266401360) (lf 97318390243469)) (node (lf 14430134419) (lf 891811142040076302) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091597) (lf 8781442889593360089100) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14429659287) (lf 3490145) (lf 1071944679627030560) (lf 14429659287)) (node (lf 1098977826827436180) (lf 7895918118056491204636) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8255152219) (lf 98417297096740) (lf 8255152219) (lf 8255152219)) (node (lf 1859763) (lf 9445399576558056931342) (lf 1859763) (lf 1859763))) (node (node (lf 990879889489084556) (lf 954870333587488792) (lf 108863462883376) (lf 990879889489084556)) (node (lf 12819226783) (lf 9371846803936382615596) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918370892693662) (lf 135805524607044) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68727732019293) (lf 990869989521752078) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 8707754996888236507156) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 1144021519413788718) (lf 130856782774366) (lf 11611185285)) (node (lf 1695883) (lf 1144046262183510118) (lf 1695883) (lf 1695883)) (node (lf 9076870067985174806694) (lf 8781316788803793485836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088333) (lf 3547567) (lf 6493992592248802672672) (lf 5436088333)) (node (lf 7449468943) (lf 1144031966183538774) (lf 1153042459476590680) (lf 7449468943)) (node (lf 134705007206549) (lf 1112511163684077588) (lf 134705007206549) (lf 134705007206549)) (node (lf 13503516619794991923246) (lf 1044912086343778316) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268893333) (lf 3178861) (lf 792723698934480932) (lf 10268893333)) (node (lf 2023615) (lf 8412499009715336232988) (lf 2023615) (lf 2023615)) (node (lf 68725987057755) (lf 1112519960850972708) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114389) (lf 8707583856803861233678) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606352326811) (lf 878297595318222876) (lf 1071953475719954480) (lf 122606352326811)) (node (lf 141300197695649) (lf 8486403089496225153070) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010313297) (lf 12013207632) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153060609606975724) (lf 9445723835731228196878) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1237127) (lf 3162395) (lf 8781713109969049321492) (lf 1237127)) (node (lf 11879637157) (lf 963877535123947578) (lf 130849266335812) (lf 11879637157)) (node (lf 6241755149) (lf 738667312688955404) (lf 6241755149) (lf 6241755149)) (node (lf 132506789388489) (lf 6493974566855176880140) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46731190542357) (lf 3244363) (lf 8191147090228696973344) (lf 46731190542357)) (node (lf 1450033) (lf 1117018065000661092) (lf 8781713156148537688168) (lf 1450033)) (node (lf 1108007568553951430) (lf 1112510064575086618) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303419363561) (lf 1071933684510752780) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6862900449933387776138) (lf 3473779) (lf 130852890460196) (lf 6862900449933387776138)) (node (lf 1581241) (lf 1080987066340999196) (lf 1581241) (lf 1581241)) (node (lf 139103322218653) (lf 1112516663121346608) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023639) (lf 792711605111881742) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140627843072142) (lf 1135014318951071772) (lf 1062946276331159600) (lf 8191210140627843072142)) (node (lf 55531042054213) (lf 1080987068756918336) (lf 55531042054213) (lf 55531042054213)) (node (lf 140752589668512) (lf 135805524607064) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445881521099734106302) (lf 87970862596116) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1269899) (lf 3195179) (lf 8560027925209495666714) (lf 1269899)) (node (lf 1342104577880981538) (lf 131954280783936) (lf 1071965570347958342) (lf 1342104577880981538)) (node (lf 7449731087) (lf 1112511163147206668) (lf 7449731087) (lf 7449731087)) (node (lf 16846266603) (lf 738667310608580620) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136316053) (lf 3490135) (lf 87966836359200) (lf 117110136316053)) (node (lf 1080969475564880044) (lf 1144052856904466556) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769429) (lf 135800424103968) (lf 66526963769429) (lf 66526963769429)) (node (lf 811091) (lf 8707908114877520871436) (lf 811091) (lf 811091))) (node (node (lf 10477894764999764770828) (lf 3441021) (lf 1062939679261327396) (lf 10477894764999764770828)) (node (lf 4362592303) (lf 9298113863140357341214) (lf 4362592303) (lf 4362592303)) (node (lf 69825364418591) (lf 15839158380) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389615675) (lf 140747018862606) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509830169) (lf 1116999920575774750) (lf 14898937924) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 1080990367828721736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 64328208785445) (lf 1071984266676387944) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304359002353) (lf 8560027921910960783380) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1335429) (lf 9482770506747171700928) (lf 140747421515796) (lf 1335429)) (node (lf 811043) (lf 878307492130979886) (lf 14898937944) (lf 811043)) (node (lf 745551) (lf 9150621006130030886998) (lf 745551) (lf 745551)) (node (lf 61029808365639) (lf 5682263784414951669772) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 783713206178758790) (lf 3359035) (lf 84667764604954) (lf 783713206178758790)) (node (lf 96768634421388) (lf 1035944475614822484) (lf 1062970465587003472) (lf 96768634421388)) (node (lf 51133264076883) (lf 1112510063769780238) (lf 51133264076883) (lf 51133264076883)) (node (lf 9298240007368016167116) (lf 9395961868) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429708439) (lf 3391845) (lf 1062937480238137376) (lf 14429708439)) (node (lf 319511) (lf 9371657643955939688476) (lf 319511) (lf 319511)) (node (lf 14967087323) (lf 98417297195044) (lf 14967087323) (lf 14967087323)) (node (lf 8389599349) (lf 693632413309550606) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022454287) (lf 1026927927625547800) (lf 122057602613296) (lf 18144022454287)) (node (lf 70922862534689) (lf 1080987067414741036) (lf 70922862534689) (lf 70922862534689)) (node (lf 53332690051153) (lf 108863664291910) (lf 53332690051153) (lf 53332690051153)) (node (lf 14020102025499227619420) (lf 1071934784022380558) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 999880487445594132) (lf 4630618117)) (node (lf 125906229502117) (lf 954870335466537012) (lf 130857722298476) (lf 125906229502117)) (node (lf 1794187) (lf 806222408020246540) (lf 1794187) (lf 1794187)) (node (lf 66527500755017) (lf 6493947545257412608012) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1543675923) (lf 3260741) (lf 738678305187987488) (lf 1543675923)) (node (lf 131403519221927) (lf 131956428857440) (lf 1062977062656868440) (lf 131403519221927)) (node (lf 134154714497172) (lf 1112518860265586708) (lf 134154714497172) (lf 134154714497172)) (node (lf 140203907735783) (lf 891789697402585100) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12416393365) (lf 3309933) (lf 8117360116132747804708) (lf 12416393365)) (node (lf 9076653869361316282518) (lf 7822320292945868685340) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057749) (lf 135801497747504) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549813) (lf 738668408778031118) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326799) (lf 878307490923020316) (lf 8560181059691454447664) (lf 122606352326799)) (node (lf 1153027620231119008) (lf 1080987067548958766) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332287299617) (lf 127550328799283) (lf 53332287299617) (lf 53332287299617)) (node (lf 1153060609204256988) (lf 8781695092272004923406) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 11208351879) (lf 3293467) (lf 720660607338283034) (lf 11208351879)) (node (lf 12416589989) (lf 1035935129162006586) (lf 999920069864292420) (lf 12416589989)) (node (lf 15906480269) (lf 12013633548) (lf 15906480269) (lf 15906480269)) (node (lf 136905372803273) (lf 720652912099065868) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 83418980840616371454885892) (lf 3178833) (lf 10737975328) (lf 83418980840616371454885892)) (node (lf 4362477613) (lf 1144039662764933220) (lf 4362477613) (lf 4362477613)) (node (lf 9076798001593970114710) (lf 1112516661644951578) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856689) (lf 1044912086343942156) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8043618172539877081226) (lf 3375481) (lf 90165859614756) (lf 8043618172539877081226)) (node (lf 2039993) (lf 1080989265364287516) (lf 2039993) (lf 2039993)) (node (lf 9298167940976811344028) (lf 2023492) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 113643749955258445950943288) (lf 8560081961807954444302) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214846493) (lf 878300893987373086) (lf 8707854091473201627184) (lf 2214846493)) (node (lf 97926681115941660810297348) (lf 1144046259633373248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504023779) (lf 1112516666074136668) (lf 15504023779) (lf 15504023779)) (node (lf 2105473) (lf 8117288049742616723476) (lf 2105473) (lf 2105473)))) (node (node (node (lf 95118293049477) (lf 3326251) (lf 7305703371390492999706) (lf 95118293049477)) (node (lf 1417261) (lf 1144021520621748288) (lf 1062958370959065158) (lf 1417261)) (node (lf 16040845519) (lf 1112518859728715788) (lf 16040845519) (lf 16040845519)) (node (lf 68726792478821) (lf 8707601870102859120652) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7822122132367603810436) (lf 3277145) (lf 1062937480237973536) (lf 7822122132367603810436)) (node (lf 1532083) (lf 1080969473886257176) (lf 1532083) (lf 1532083)) (node (lf 66526426865689) (lf 999887084515123232) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056437) (lf 9445804899425009385484) (lf 2056437) (lf 2056437))) (node (node (lf 88521223397525) (lf 3408255) (lf 1044925280483475492) (lf 88521223397525)) (node (lf 4228341791) (lf 1080990365010149406) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424395685918) (lf 17181892736) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114833147) (lf 990869989521653774) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910173) (lf 878300894926897196) (lf 17180917828) (lf 106113677910173)) (node (lf 57729259987013) (lf 1144046260170244168) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678058756990325784612) (lf 5460875833932270125068) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304358969569) (lf 7305703368091958116372) (lf 141304358969569) (lf 141304358969569)))))) (node (node (node (node (node (lf 286725) (lf 141304224751857) (lf 8707655917696434176020) (lf 286725)) (node (lf 106113677893785) (lf 963877534184423468) (lf 129755660517446) (lf 106113677893785)) (node (lf 57729796874309) (lf 9150548947436481200212) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307766132901) (lf 78074720927756) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 918828892453707914) (lf 3391797) (lf 8707655920994969059354) (lf 918828892453707914)) (node (lf 7315234853) (lf 1026930679290298440) (lf 8707863110767084290118) (lf 7315234853)) (node (lf 12396644407632502292552) (lf 806225706689396750) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 13429788191944845393964) (lf 7305703363693911605260) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1237015) (lf 3277149) (lf 8560181050895361425440) (lf 1237015)) (node (lf 11363716797751741530132) (lf 8265105198911463276568) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103972048137830297584173128) (lf 1112518861070893088) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2023651) (lf 81373390077966) (lf 2023651) (lf 2023651))) (node (node (lf 121506572230797) (lf 878287699444989976) (lf 8707854084876131860516) (lf 121506572230797)) (node (lf 12953575611) (lf 9150449846254446313516) (lf 12953575611) (lf 12953575611)) (node (lf 122610245099679) (lf 12013207620) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816731) (lf 891790796914212878) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1597575) (lf 3162371) (lf 999880487445495828) (lf 1597575)) (node (lf 10773348923200854310916) (lf 1026916381881040942) (lf 122060555403356) (lf 10773348923200854310916)) (node (lf 1679555) (lf 1117024664016584800) (lf 1679555) (lf 1679555)) (node (lf 131407277777095) (lf 666609715228344332) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214715405) (lf 3350935) (lf 1044919782925271066) (lf 2214715405)) (node (lf 1062946280693858444) (lf 1008923977362178134) (lf 1153043558988234832) (lf 1062946280693858444)) (node (lf 64327672045637) (lf 806241100255068180) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298240007367613317292) (lf 130851279847436) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10330428900450345598996) (lf 3408231) (lf 8560289137286418513952) (lf 10330428900450345598996)) (node (lf 1515671) (lf 8412490002516081475612) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 999897534573559844) (lf 16846151899) (lf 16846151899)) (node (lf 8389566549) (lf 87970459942926) (lf 8389566549) (lf 8389566549))) (node (node (lf 52231030431759) (lf 1144021517937393688) (lf 891809487940780080) (lf 52231030431759)) (node (lf 11806492703664705503264) (lf 9150620983040286703660) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 53332690018337) (lf 999907980940656710) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304224768221) (lf 1062927584633487374) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1220741) (lf 3277077) (lf 1062930883168370708) (lf 1220741)) (node (lf 1433767) (lf 131954483036212) (lf 999907975236206660) (lf 1433767)) (node (lf 6241787981) (lf 806229005090111500) (lf 6241787981) (lf 6241787981)) (node (lf 1621361843598295112) (lf 693631314334793740) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 14161191059) (lf 3227975) (lf 8707601881097975398432) (lf 14161191059)) (node (lf 131404458745999) (lf 1144037463741677664) (lf 8781650099156684619868) (lf 131404458745999)) (node (lf 52232775721031) (lf 1112485875318915098) (lf 52232775721031) (lf 52232775721031)) (node (lf 9372026984762366017742) (lf 8781541968785162420236) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 50031738724379) (lf 3285391) (lf 11006410788) (lf 50031738724379)) (node (lf 4362543129) (lf 8412670146501176623132) (lf 4362543129) (lf 4362543129)) (node (lf 105180088500219139439820828) (lf 98418102566960) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 991351) (lf 8191093037137563779086) (lf 991351) (lf 991351))) (node (node (lf 122606218076303) (lf 1008913529384468508) (lf 999895880608383024) (lf 122606218076303)) (node (lf 565315) (lf 9371846811632964010042) (lf 565315) (lf 565315)) (node (lf 123710025212065) (lf 135805524607056) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711701987074490430) (lf 7305604288900155785236) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1646727) (lf 3440927) (lf 6493992588950267789338) (lf 1646727)) (node (lf 1908901) (lf 900827140743299136) (lf 1062977062656868420) (lf 1908901)) (node (lf 7449747535) (lf 1112497969007476748) (lf 7449747535) (lf 7449747535)) (node (lf 7449976939) (lf 8781370831999322030092) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 3342673) (lf 122056528871456) (lf 117108525670547)) (node (lf 12953460911) (lf 136355549110392) (lf 12953460911) (lf 12953460911)) (node (lf 53332287348809) (lf 1112485875721568288) (lf 53332287348809) (lf 53332287348809)) (node (lf 1085498367919587504) (lf 8560280119092047478796) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15944730714125) (lf 3506553) (lf 8117459195324550135844) (lf 15944730714125)) (node (lf 138001528610971) (lf 9372062967922403770396) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690034775) (lf 2023504) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445854497302812360888) (lf 9530114062) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6509830175) (lf 963877533244899358) (lf 8707908134668730171440) (lf 6509830175)) (node (lf 98531217821735768226848834) (lf 1080981571735568456) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 1044957171353976926) (lf 1876069) (lf 1876069)) (node (lf 70927023808577) (lf 6493992585651732906004) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 286739) (lf 141304224686273) (lf 9932767252) (lf 286739)) (node (lf 864779649745649816) (lf 1035935128222482476) (lf 14764703824) (lf 864779649745649816)) (node (lf 12101532535098593321030) (lf 9371954912317672259668) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1062977070778040484) (lf 639588118806249484) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 3154370575) (lf 3522869) (lf 120956614574106) (lf 3154370575)) (node (lf 59926672416781) (lf 1135017070347386952) (lf 122052099637328) (lf 59926672416781)) (node (lf 14698586323) (lf 1112485874513608718) (lf 14698586323) (lf 14698586323)) (node (lf 139104127639725) (lf 8191147079233580695564) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893331) (lf 3244383) (lf 990879885126402080) (lf 10268893331)) (node (lf 1098979476296319140) (lf 9150593950447406153752) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 1112485875990003748) (lf 1794139) (lf 1794139)) (node (lf 2056403) (lf 8117234003248553295886) (lf 2056403) (lf 2056403))) (node (node (lf 121506572181645) (lf 878304192119652376) (lf 8781695104366632828964) (lf 121506572181645)) (node (lf 12819325103) (lf 8412616112101741101100) (lf 12819325103) (lf 12819325103)) (node (lf 8265145767599913156766) (lf 135804584968260) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9372081034554964132026) (lf 8560181040999756775438) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1335443) (lf 3514795) (lf 891794095449096212) (lf 1335443)) (node (lf 11611185315) (lf 131954482987054) (lf 140752253354076) (lf 11611185315)) (node (lf 1695939) (lf 1117024664285020260) (lf 1695939) (lf 1695939)) (node (lf 9076870068535266394278) (lf 8117234002149041668108) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088335) (lf 3473729) (lf 8560289133987883630618) (lf 5436088335)) (node (lf 26941189316623) (lf 131955758227542) (lf 999920069864292440) (lf 26941189316623)) (node (lf 102762974726248130400632852) (lf 98416223453204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438291503) (lf 76971720081420) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10330573028833030774806) (lf 3178857) (lf 8781695102167609573408) (lf 10330573028833030774806)) (node (lf 1466519) (lf 9371720694350722990108) (lf 1466519) (lf 1466519)) (node (lf 9224371956933029675162) (lf 1062947929356861476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852433461) (lf 8117288046444081840142) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357615255) (lf 774704907143184412) (lf 999895880608284720) (lf 88521357615255)) (node (lf 141300197744817) (lf 9372062976718496792620) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332555800657) (lf 1062958375723958342) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224653533) (lf 8560280120191559106574) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 8781641052375011262484) (lf 11074183301)) (node (lf 15503515811) (lf 878307492936286266) (lf 122052099571780) (lf 15503515811)) (node (lf 7315497029) (lf 1112477078286237708) (lf 7315497029) (lf 7315497029)) (node (lf 16712016103) (lf 8781343810401557757964) (lf 16712016103) (lf 16712016103))) (node (node (lf 1220629) (lf 3457353) (lf 792721500716531744) (lf 1220629)) (node (lf 1071961176731410574) (lf 131956696973379) (lf 8707908159957497610334) (lf 1071961176731410574)) (node (lf 103367511432038389123694614) (lf 135800021352474) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192107241) (lf 999876089399083020) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87421711769747) (lf 3359091) (lf 122056797306916) (lf 87421711769747)) (node (lf 1515701) (lf 9371900838335818137628) (lf 1515701) (lf 1515701)) (node (lf 139103322218709) (lf 999897535378866224) (lf 139103322218709) (lf 139103322218709)) (node (lf 2040055) (lf 96766553096206) (lf 2040055) (lf 2040055))) (node (node (lf 8191075032088930599054) (lf 131954482839580) (lf 990888681219489840) (lf 8191075032088930599054)) (node (lf 1630403) (lf 9371846814931498893376) (lf 1630403) (lf 1630403)) (node (lf 123709958095008) (lf 135804450734168) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358756543) (lf 8559982885914686996500) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 109961364422788) (lf 3309861) (lf 738675007189975066) (lf 109961364422788)) (node (lf 1044936280432230564) (lf 1026926277485690944) (lf 999907975236288582) (lf 1044936280432230564)) (node (lf 5302181903) (lf 135799081992204) (lf 5302181903) (lf 5302181903)) (node (lf 1007723) (lf 738667309266403340) (lf 1007723) (lf 1007723))) (node (node (lf 117108525703317) (lf 3359063) (lf 140748226822176) (lf 117108525703317)) (node (lf 16174686381) (lf 139654084452478) (lf 16174686381) (lf 16174686381)) (node (lf 48934106505241) (lf 891811143248035872) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007733) (lf 8707863078881247084556) (lf 1007733) (lf 1007733))) (node (node (lf 51129505521685) (lf 3375485) (lf 990882084149657636) (lf 51129505521685)) (node (lf 137451504287898) (lf 1080973872335487006) (lf 137451504287898) (lf 137451504287898)) (node (lf 69825498701855) (lf 14899634270) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056315) (lf 127552879132686) (lf 2056315) (lf 2056315))) (node (node (lf 6509830173) (lf 1035935127282958366) (lf 655428) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 9371954905720602493000) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 64328477483077) (lf 1153057309192093790) (lf 64328477483077) (lf 64328477483077)) (node (lf 70926889394241) (lf 738671708655091732) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1106053) (lf 141303956119745) (lf 127553281785876) (lf 1106053)) (node (lf 1008911880453062808) (lf 1144021519279570988) (lf 15972810832) (lf 1008911880453062808)) (node (lf 745549) (lf 1080987070233313366) (lf 745549) (lf 745549)) (node (lf 1892455) (lf 8707502790911056789516) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598982) (lf 3473719) (lf 130852219371546) (lf 9961593105864873598982)) (node (lf 130304007577765) (lf 1008922877850550356) (lf 140746079010896) (lf 130304007577765)) (node (lf 14698569875) (lf 98415820800014) (lf 14698569875) (lf 14698569875)) (node (lf 139104396091565) (lf 9395798028) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546515) (lf 3514795) (lf 990879885126467616) (lf 10671546515)) (node (lf 516153) (lf 8264852999531353325596) (lf 516153) (lf 516153)) (node (lf 6241869851) (lf 135800692441124) (lf 6241869851) (lf 6241869851)) (node (lf 1728691) (lf 6051225688587089690638) (lf 1728691) (lf 1728691))) (node (node (lf 990878240020267148) (lf 963877532842246168) (lf 11811815472) (lf 990878240020267148)) (node (lf 17114325167) (lf 8412679162496524402732) (lf 17114325167) (lf 17114325167)) (node (lf 9371950412022486253726) (lf 130853897093188) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889492573) (lf 999877188910710798) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1089541) (lf 3244301) (lf 8781541973183208931348) (lf 1089541)) (node (lf 15369347237) (lf 878304193998700596) (lf 140752387571806) (lf 15369347237)) (node (lf 1794243) (lf 1135043461646352504) (lf 1794243) (lf 1794243)) (node (lf 1908841) (lf 9445399575458545303564) (lf 1908841) (lf 1908841))) (node (node (lf 5436219405) (lf 3178821) (lf 90170691190816) (lf 5436219405)) (node (lf 61026049777679) (lf 1026943869671735392) (lf 1062971565098647640) (lf 61026049777679)) (node (lf 134155184283858) (lf 1044933529773604884) (lf 134155184283858) (lf 134155184283858)) (node (lf 13503584176538449985582) (lf 1062926485121695756) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805780631) (lf 3195245) (lf 7305703376888051138596) (lf 10805780631)) (node (lf 1368215) (lf 9150368772665060474908) (lf 1368215) (lf 1368215)) (node (lf 53332555816989) (lf 12013928496) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114357) (lf 8781370833098833657870) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357582479) (lf 878300893853155356) (lf 891809488611885104) (lf 88521357582479)) (node (lf 141300197630113) (lf 9371846805035894243374) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332555735073) (lf 16576610384) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153060609606975708) (lf 8560289127390813863950) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1368199) (lf 3195163) (lf 6051252716781923729434) (lf 1368199)) (node (lf 1368229) (lf 1008913531397734458) (lf 127550328864836) (lf 1368229)) (node (lf 7315496973) (lf 1112479277309526028) (lf 7315496973) (lf 7315496973)) (node (lf 16175145189) (lf 87970325725196) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801155093) (lf 3260747) (lf 8560081971703559094304) (lf 46732801155093)) (node (lf 35737416622125) (lf 1135032459752079460) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951382) (lf 999897533902471194) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507192074417) (lf 1152998479011381260) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8043492070650799079562) (lf 3506547) (lf 140748495257636) (lf 8043492070650799079562)) (node (lf 12953526425) (lf 9150593952646429409308) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 1062947930162167856) (lf 139103053717661) (lf 139103053717661)) (node (lf 2039929) (lf 792711605648752654) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140077751713934) (lf 1144021518205829148) (lf 1071953475720118320) (lf 8191210140077751713934)) (node (lf 97926681115943860034904130) (lf 1080990367291850816) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589652128) (lf 999920075568562268) (lf 140752589652128) (lf 140752589652128)) (node (lf 9445881521099733975230) (lf 720657308803399700) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1155085) (lf 3244331) (lf 8707601877799440515098) (lf 1155085)) (node (lf 1342130966160048162) (lf 131954483134528) (lf 990900775847395398) (lf 1342130966160048162)) (node (lf 14966972615) (lf 1044933529236733964) (lf 14966972615) (lf 14966972615)) (node (lf 16040943843) (lf 8117306059743079727116) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136348821) (lf 3539287) (lf 990879885126303776) (lf 117110136348821)) (node (lf 434227) (lf 7822122132363240767512) (lf 434227) (lf 434227)) (node (lf 53332287332377) (lf 98417028825120) (lf 53332287332377) (lf 53332287332377)) (node (lf 679987) (lf 8781695091172493295628) (lf 679987) (lf 679987))) (node (node (lf 10478164982626875818004) (lf 3539325) (lf 1071946878650286116) (lf 10478164982626875818004)) (node (lf 4362592287) (lf 8412679154799943008286) (lf 4362592287) (lf 4362592287)) (node (lf 105785658228184424664186958) (lf 15972810803) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833435) (lf 891790796243107854) (lf 8523833435) (lf 8523833435))) (node (node (lf 53330676293657) (lf 1135014319085289502) (lf 15570108484) (lf 53330676293657)) (node (lf 1646665) (lf 9371981927318366765128) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 1112519965414375528) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304359002337) (lf 8707601874500905631764) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1597573) (lf 9482770506747171569856) (lf 891794094777991188) (lf 1597573)) (node (lf 11208532131) (lf 900827139535339566) (lf 15570108504) (lf 11208532131)) (node (lf 876623) (lf 1117024663345496150) (lf 876623) (lf 876623)) (node (lf 108203214782563847118798918) (lf 5903624713299868942348) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 927828394254614662) (lf 3391803) (lf 84668301475866) (lf 927828394254614662)) (node (lf 129754184655012) (lf 131955624009812) (lf 1153042459476590672) (lf 129754184655012)) (node (lf 51133264076869) (lf 1044933529370951694) (lf 51133264076869) (lf 51133264076869)) (node (lf 9298240007368016167084) (lf 120955675049996) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7895918115861830975622) (lf 3424613) (lf 1071944679627096096) (lf 7895918115861830975622)) (node (lf 93696104730989123072213014) (lf 6420241642551826022428) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 135800692539428) (lf 14832853203) (lf 14832853203)) (node (lf 8121131109) (lf 693632413846421518) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165851) (lf 1035935126880305176) (lf 127555160834096) (lf 52229017165851)) (node (lf 70922862469153) (lf 8486529189186280128556) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010329693) (lf 135802974240838) (lf 70925010329693) (lf 70925010329693)) (node (lf 14020102025499227553884) (lf 1152999578523009038) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 1044916484390387732) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1008913530995081268) (lf 140753327095916) (lf 8412526040113556504708)) (node (lf 1925259) (lf 1112467182681440268) (lf 1925259) (lf 1925259)) (node (lf 66527500738633) (lf 84671790792716) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812111379) (lf 3293509) (lf 738678305724858400) (lf 1812111379)) (node (lf 105015240155279) (lf 131956428505155) (lf 1071984262045827160) (lf 105015240155279)) (node (lf 1098999269653364884) (lf 1071955127537877012) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192058031) (lf 891789697939456012) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416458905) (lf 3342701) (lf 8191147092427720228900) (lf 12416458905)) (node (lf 1515577) (lf 7896107269240841109532) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 891811144321777712) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547861) (lf 7305649321597894688782) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365609119) (lf 900805696709787676) (lf 8707755012281399296048) (lf 122608365609119)) (node (lf 1153027620231053472) (lf 1080989266572247086) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 70925010214945) (lf 127555362160720) (lf 70925010214945) (lf 70925010214945)) (node (lf 2089087) (lf 6051225691885624573972) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3326235) (lf 720660608680460314) (lf 13355835527)) (node (lf 1450149) (lf 131954483085370) (lf 1044956066809086020) (lf 1450149)) (node (lf 129757137707148) (lf 16577036300) (lf 129757137707148) (lf 129757137707148)) (node (lf 16712081641) (lf 8117288045344570212364) (lf 16712081641) (lf 16712081641))) (node (node (lf 83418980840616371656237060) (lf 3211601) (lf 108862389141536) (lf 83418980840616371656237060)) (node (lf 1369129474381430828) (lf 131956831969382) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53332287348821) (lf 1062947928685772826) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419347121) (lf 1062926485121859596) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1286173) (lf 3408249) (lf 999889283538518052) (lf 1286173)) (node (lf 16711622809) (lf 1117024659453181980) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811278492) (lf 13289021510) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 113643749955258445950812216) (lf 8707655914397899292686) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 35736342749213) (lf 878304192522305566) (lf 8781641067768174051376) (lf 35736342749213)) (node (lf 97926681115943859833552900) (lf 8412670170690432434248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369789603) (lf 1062970470351863900) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841401) (lf 8191075026037589147668) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 112711552966797) (lf 3457325) (lf 792718202181648410) (lf 112711552966797)) (node (lf 3288703013) (lf 954873085252239432) (lf 1071965570348023878) (lf 3288703013)) (node (lf 14966972559) (lf 1071955127001006092) (lf 14966972559) (lf 14966972559)) (node (lf 68726792429613) (lf 8781388846397831544844) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230220957885309074) (lf 3490139) (lf 1071944679626932256) (lf 7822230220957885309074)) (node (lf 1466531) (lf 9371846792941266337816) (lf 1466531) (lf 1466531)) (node (lf 66526963769417) (lf 1112511164489383968) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007267) (lf 5682263785514463297550) (lf 2007267) (lf 2007267))) (node (node (lf 88521223397517) (lf 3441023) (lf 1062939679261392932) (lf 88521223397517)) (node (lf 8523341883) (lf 1135039058096914462) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195679) (lf 108863664209988) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980599019) (lf 999877188910612494) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863954589) (lf 878304193461829676) (lf 13288210502) (lf 123705863954589)) (node (lf 48933703852103) (lf 9372062992111659581512) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678076773038304034852) (lf 5682236762817187397644) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304358969537) (lf 792714903646765076) (lf 141304358969537) (lf 141304358969537)))))) (node (node (node (node (node (lf 548869) (lf 141304224751841) (lf 8781442893991406600212) (lf 548869)) (node (lf 123705863938201) (lf 1008913530458210348) (lf 130855172161606) (lf 123705863938201)) (node (lf 57730333745221) (lf 8412724220483030745172) (lf 57730333745221) (lf 57730333745221)) (node (lf 134706081079461) (lf 639588117464072204) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7527046286980775231620) (lf 3424565) (lf 8781442897289941483546) (lf 7527046286980775231620)) (node (lf 7315234829) (lf 1035937878545055816) (lf 8781650087062056714310) (lf 7315234829)) (node (lf 5839167571) (lf 806234502782550030) (lf 5839167571) (lf 5839167571)) (node (lf 110016824868412175078228012) (lf 792710505600253964) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2080579607) (lf 3342685) (lf 8707755003485306273824) (lf 2080579607)) (node (lf 93091568007182266614972436) (lf 1080981568514342936) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103971162662587912732344344) (lf 1112519960582537248) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023635) (lf 666610814739972110) (lf 2023635) (lf 2023635))) (node (node (lf 88521223348365) (lf 878288798956634136) (lf 8560289139485441769508) (lf 88521223348365)) (node (lf 12953575599) (lf 9298023798844391161900) (lf 12953575599) (lf 12953575599)) (node (lf 140202699612319) (lf 16576610372) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816699) (lf 891790797451083790) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1204363) (lf 3227907) (lf 1044916484390289428) (lf 1204363)) (node (lf 10773348927598900822020) (lf 1026927929101942830) (lf 127558113624156) (lf 10773348927598900822020)) (node (lf 1794253) (lf 1135039062526099552) (lf 1794253) (lf 1794253)) (node (lf 128108608413863) (lf 7305577262904345001996) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288457229) (lf 3375425) (lf 990876586591584282) (lf 3288457229)) (node (lf 1433647) (lf 1026938372113596502) (lf 1062977062656868432) (lf 1433647)) (node (lf 51132995510293) (lf 1112485874916261908) (lf 51132995510293) (lf 51132995510293)) (node (lf 1957999) (lf 140746884644876) (lf 1957999) (lf 1957999))) (node (node (lf 10330573015638421454868) (lf 3424615) (lf 8707863089876363362336) (lf 10330573015638421454868)) (node (lf 2023609) (lf 1080958479038251036) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 1112511164757819428) (lf 14967070875) (lf 14967070875)) (node (lf 8389566517) (lf 720654010268516366) (lf 8389566517) (lf 8389566517))) (node (node (lf 86440483642843358226989070) (lf 711654512359882780) (lf 96762392510512) (lf 86440483642843358226989070)) (node (lf 96718788228421268019740704) (lf 1117024660526923820) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010329681) (lf 1112511167039520838) (lf 70925010329681) (lf 70925010329681)) (node (lf 139105067180253) (lf 1071934784022446094) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1351813) (lf 3293461) (lf 1071938082557329428) (lf 1351813)) (node (lf 1368199) (lf 1116999922052169780) (lf 1044943972181000260) (lf 1368199)) (node (lf 7315529805) (lf 693631316415168524) (lf 7315529805) (lf 7315529805)) (node (lf 15638257893) (lf 8117261023746805940236) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403111059) (lf 3260743) (lf 8781388857392947822624) (lf 10403111059)) (node (lf 855780697969049742) (lf 1035953267949748324) (lf 9445732885811436437596) (lf 855780697969049742)) (node (lf 52232641470535) (lf 12013748250) (lf 52232641470535) (lf 52232641470535)) (node (lf 8855513644349823500462) (lf 9445624755439914237964) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10404368998033204142098) (lf 3309935) (lf 11006509092) (lf 10404368998033204142098)) (node (lf 8120705081) (lf 1080980469271134236) (lf 8120705081) (lf 8120705081)) (node (lf 105181121517887267174711324) (lf 135801497911344) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1040503) (lf 8560027918612425900046) (lf 1040503) (lf 1040503))) (node (node (lf 122606218043535) (lf 1026906486276390940) (lf 1044931877553176624) (lf 122606218043535)) (node (lf 581699) (lf 1080987068354265146) (lf 581699) (lf 581699)) (node (lf 141302345490593) (lf 130853897093200) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358985967) (lf 693635712381304852) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1253509) (lf 3490079) (lf 90170288537626) (lf 1253509)) (node (lf 1515697) (lf 954870336271843392) (lf 1071984262045827140) (lf 1515697)) (node (lf 5436465167) (lf 98415686582284) (lf 5436465167) (lf 5436465167)) (node (lf 893035) (lf 9445453618654073847820) (lf 893035) (lf 893035))) (node (node (lf 117110136283283) (lf 3391829) (lf 127554087092256) (lf 117110136283283)) (node (lf 16174686383) (lf 136355549569144) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769431) (lf 12013797408) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153054011731837104) (lf 8781641047976964751372) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 51129237069845) (lf 3539321) (lf 8560181053094384680996) (lf 51129237069845)) (node (lf 104466155454618) (lf 9372080982320913285148) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825498701915) (lf 2023512) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153058410315284664) (lf 9530179598) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214830105) (lf 1008913529518686238) (lf 8781695110963702595632) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 9371909869724328706120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139264581) (lf 1112516666208354398) (lf 57731139264581) (lf 57731139264581)) (node (lf 70927023611969) (lf 90169885884436) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 548883) (lf 141304224555201) (lf 9932832788) (lf 548883)) (node (lf 1008894837821505688) (lf 131954482970668) (lf 14898937936) (lf 1008894837821505688)) (node (lf 15638012103) (lf 1080989269122383956) (lf 15638012103) (lf 15638012103)) (node (lf 1099005867797004452) (lf 8117206980551277395980) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 5301854223) (lf 3359031) (lf 122056126218266) (lf 5301854223)) (node (lf 59926403915789) (lf 1144024265844047944) (lf 127550328864848) (lf 59926403915789)) (node (lf 14295916691) (lf 12013649934) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091621) (lf 8560081960708442816524) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671562903) (lf 3277151) (lf 999887084515360800) (lf 10671562903)) (node (lf 1098979476296319124) (lf 1080989265095852056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6376104027) (lf 12013830180) (lf 6376104027) (lf 6376104027)) (node (lf 2056371) (lf 8191020979543525720078) (lf 2056371) (lf 2056371))) (node (node (lf 720662262378037388) (lf 878307490654584856) (lf 8781713118765142343716) (lf 720662262378037388)) (node (lf 12819325087) (lf 8486403088396713525292) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161194654) (lf 127555362160708) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2072701) (lf 8707754993589701623822) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3547567) (lf 891794095985967124) (lf 1597587)) (node (lf 12148056227) (lf 1116999921649516590) (lf 127558247841886) (lf 12148056227)) (node (lf 1794255) (lf 1135039062794535012) (lf 1794255) (lf 1794255)) (node (lf 9076843046387410583718) (lf 8191020978444014092300) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219407) (lf 3506497) (lf 8707863086577828479002) (lf 5436219407)) (node (lf 61026184060967) (lf 1117010368419266646) (lf 1062970465587003480) (lf 61026184060967)) (node (lf 102762974726248130400518164) (lf 98416223518740) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826438094895) (lf 990868890010025996) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10330573028833030774804) (lf 3228009) (lf 8781713116566119088160) (lf 10330573028833030774804)) (node (lf 1564839) (lf 7822203199355556839452) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 1112518861339328548) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 8191075022739054264334) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615247) (lf 878296495806578716) (lf 1044931877553078320) (lf 88521357615247)) (node (lf 141300197744801) (lf 9372080991117006307372) (lf 141300197744801) (lf 141300197744801)) (node (lf 70925010313305) (lf 1112518863621029958) (lf 70925010313305) (lf 70925010313305)) (node (lf 139104664527069) (lf 8707854072781503954958) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 8781650059574266019860) (lf 4764852231)) (node (lf 11745419399) (lf 900827140340645946) (lf 127550328799300) (lf 11745419399)) (node (lf 5167947789) (lf 738667308125552652) (lf 5167947789) (lf 5167947789)) (node (lf 15638257865) (lf 9445426597056309575692) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004465171) (lf 3162443) (lf 792721501253402656) (lf 29139004465171)) (node (lf 8781505959783715618958) (lf 131956697751652) (lf 8781695136252470034526) (lf 8781505959783715618958)) (node (lf 122609976631495) (lf 98416626106394) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363565) (lf 1044912086343876620) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 102815008792731) (lf 3391859) (lf 127554355527716) (lf 102815008792731)) (node (lf 12416622745) (lf 8265105201110486532124) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928797) (lf 1112511165563125808) (lf 123709890928797) (lf 123709890928797)) (node (lf 2089207) (lf 792711604306575374) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140627843104918) (lf 1116978478823964700) (lf 999895880608448560) (lf 8191210140627843104918)) (node (lf 1728707) (lf 1080980471687053376) (lf 1728707) (lf 1728707)) (node (lf 1153045214564941984) (lf 135804584968280) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 140203773386943) (lf 6051252713483388846100) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1155211) (lf 3326245) (lf 8117306067439661121562) (lf 1155211)) (node (lf 3959808045) (lf 1026927930309902400) (lf 1044943972181082182) (lf 3959808045)) (node (lf 7449862223) (lf 990890333708189708) (lf 7449862223) (lf 7449862223)) (node (lf 16040960235) (lf 7305649320498383061004) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 3408215) (lf 891800691847757856) (lf 99516071190661)) (node (lf 132504104607917) (lf 1135043458626453624) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882073) (lf 1112497970349654048) (lf 66526426882073) (lf 66526426882073)) (node (lf 958563) (lf 8781650055176219508748) (lf 958563) (lf 958563))) (node (node (lf 51129505521677) (lf 3391869) (lf 999889283538616356) (lf 51129505521677)) (node (lf 1564735) (lf 9371846796239801221150) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 16577708126) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523849851) (lf 129751902421006) (lf 8523849851) (lf 8523849851))) (node (node (lf 53330676293661) (lf 131951999082526) (lf 720964) (lf 53330676293661)) (node (lf 8486430125394151096454) (lf 1080989268317077576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 1062977067421630568) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926620958785) (lf 8117306064141126238228) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1138821) (lf 141303419248833) (lf 129752305074196) (lf 1138821)) (node (lf 1335331) (lf 878300895061114926) (lf 17180917840) (lf 1335331)) (node (lf 876621) (lf 9150593984532266614870) (lf 876621) (lf 876621)) (node (lf 57731273482279) (lf 8781289767206029213708) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 113811198697607) (lf 3506487) (lf 140747824168986) (lf 113811198697607)) (node (lf 130304007577741) (lf 1026937272601968724) (lf 999920069864292432) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 135799216144398) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057627309) (lf 108861046964236) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14429642899) (lf 3309923) (lf 999887084515426336) (lf 14429642899)) (node (lf 466967) (lf 9150296715071022415900) (lf 466967) (lf 466967)) (node (lf 6376087579) (lf 891811143516471332) (lf 6376087579) (lf 6376087579)) (node (lf 9224480056518695862450) (lf 6493947546356924235790) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 990879889489035404) (lf 1008913529116033048) (lf 11811881008) (lf 990879889489035404)) (node (lf 17114325151) (lf 1080981569856520236) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 135805658841156) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 1044913185855504398) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409392645) (lf 3260685) (lf 81369766690836) (lf 1409392645)) (node (lf 12148056197) (lf 878307492533633076) (lf 129757942218856) (lf 12148056197)) (node (lf 1925315) (lf 1144050660901109880) (lf 1925315) (lf 1925315)) (node (lf 66527500755045) (lf 5903651734897633214476) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436219425) (lf 3195205) (lf 738678304382681120) (lf 5436219425)) (node (lf 91277957943850287122137102) (lf 1026943873429831776) (lf 1071978764487606360) (lf 91277957943850287122137102)) (node (lf 120960574963860) (lf 1112516661242298388) (lf 120960574963860) (lf 120960574963860)) (node (lf 13503584176538181550126) (lf 1071933684510654476) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805780629) (lf 3244397) (lf 792723699739787300) (lf 10805780629)) (node (lf 2023591) (lf 9297942725255005323292) (lf 2023591) (lf 2023591)) (node (lf 68725718605909) (lf 16577331248) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549861) (lf 6493992582353198022670) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326807) (lf 878304192388087836) (lf 891809489148756016) (lf 122606352326807)) (node (lf 869299194036617376) (lf 8265096203806836424750) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 70925010313249) (lf 120958292295760) (lf 70925010313249) (lf 70925010313249)) (node (lf 1153060609606910172) (lf 8781650056275731136526) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1630343) (lf 3244315) (lf 6493974574551758274586) (lf 1630343)) (node (lf 1450151) (lf 1026922978950807610) (lf 129749620555844) (lf 1450151)) (node (lf 15906611405) (lf 806241099718197260) (lf 15906611405) (lf 15906611405)) (node (lf 16712016101) (lf 720652910756888588) (lf 16712016101) (lf 16712016101))) (node (node (lf 46732801187861) (lf 3293515) (lf 8707655924293503942688) (lf 46732801187861)) (node (lf 3288719405) (lf 1135032463510175844) (lf 3288719405) (lf 3288719405)) (node (lf 1108003719927611542) (lf 1112511164086730778) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303419363505) (lf 990868890010189836) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8043618172539944263818) (lf 3539315) (lf 891802890871013412) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 9298167905236374257692) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344076) (lf 1112518862144634928) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926621024345) (lf 8117360104038119899150) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1318945) (lf 878296495940796446) (lf 8191345257408394657840) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1117024661869101120) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 1112511168515915868) (lf 6913040483) (lf 6913040483)) (node (lf 9445881518900173848766) (lf 720657309608706068) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 3020136461) (lf 3260715) (lf 96767358402586) (lf 3020136461)) (node (lf 1342130966965370924) (lf 1116999922857476160) (lf 999907975236354118) (lf 1342130966965370924)) (node (lf 16040714439) (lf 1112516660705427468) (lf 16040714439) (lf 16040714439)) (node (lf 16846282987) (lf 8191093036038052151308) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136283269) (lf 3211609) (lf 999887084515262496) (lf 117110136283269)) (node (lf 483379) (lf 8412490000317058220056) (lf 483379) (lf 483379)) (node (lf 66526426865737) (lf 135800424169504) (lf 66526426865737) (lf 66526426865737)) (node (lf 111830139851395718072385586) (lf 9445777877827245113356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478164982626875817996) (lf 3359103) (lf 990882084149723172) (lf 10478164982626875817996)) (node (lf 8523358271) (lf 1080987066475216926) (lf 8523358271) (lf 8523358271)) (node (lf 105784551419033653416149022) (lf 15973376110) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523833403) (lf 78070694838286) (lf 8523833403) (lf 8523833403))) (node (node (lf 6510092321) (lf 1144021518340046878) (lf 15838576708) (lf 6510092321)) (node (lf 44535120453701) (lf 1117024662405972040) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304280612) (lf 1071986465699643500) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304359002305) (lf 96766955749396) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1138823) (lf 9482770506746634698944) (lf 81369229721620) (lf 1138823)) (node (lf 1017911383462019235) (lf 954870335063883822) (lf 15838576728) (lf 1017911383462019235)) (node (lf 876635) (lf 1144046261109768278) (lf 876635) (lf 876635)) (node (lf 108203214782563847118798886) (lf 6051198665889813790732) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927837190347636870) (lf 3440955) (lf 1044919782925172762) (lf 927837190347636870)) (node (lf 1062946280693858444) (lf 1117009268907638868) (lf 1044957166320730192) (lf 1062946280693858444)) (node (lf 64327672078421) (lf 1062947927880466446) (lf 64327672078421) (lf 64327672078421)) (node (lf 8855504637150434525356) (lf 122055186694156) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1253401) (lf 3457381) (lf 8191345248612301635616) (lf 1253401)) (node (lf 1515699) (lf 6862963500321660567580) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 135800692604964) (lf 16846135515) (lf 16846135515)) (node (lf 8121131093) (lf 8117261024846317568014) (lf 8121131093) (lf 8121131093))) (node (node (lf 52229017165847) (lf 131954482806808) (lf 129754184122416) (lf 52229017165847)) (node (lf 11806208975238511067168) (lf 1080989266438029356) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332690051105) (lf 108863664357446) (lf 53332690051105) (lf 53332690051105)) (node (lf 14020088513050675347548) (lf 990869989521817614) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 1071938082557263892) (lf 4630683653)) (node (lf 1368103) (lf 1026919680415924276) (lf 140753461313646) (lf 1368103)) (node (lf 8634058124478226382986) (lf 806225706555179020) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13282196222757368004680) (lf 693631312992616460) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5570207763) (lf 3342661) (lf 8117306070738196004896) (lf 5570207763)) (node (lf 131404458762415) (lf 131956429316192) (lf 1071986461069115480) (lf 131404458762415)) (node (lf 134155184283796) (lf 806234503587856410) (lf 134155184283796) (lf 134155184283796)) (node (lf 140203907735727) (lf 8117459182130410602508) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 828750302635278484) (lf 3162479) (lf 8560081973902582349860) (lf 828750302635278484)) (node (lf 4362543157) (lf 1080973872201269276) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 1112497971423395888) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547829) (lf 738668409583337486) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421577519247) (lf 900827138327379996) (lf 8781541988576371720240) (lf 87421577519247)) (node (lf 9445602264933327044768) (lf 1080990366083891246) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 106390194929471084095537184) (lf 127551335628880) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70927023726687) (lf 6493947549655459119124) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 8560009910810986151962) (lf 13355901063)) (node (lf 15637815461) (lf 1116999922454822970) (lf 1062970465587003460) (lf 15637815461)) (node (lf 1695823) (lf 98415686483980) (lf 1695823) (lf 1695823)) (node (lf 16175145161) (lf 8191075021639542636556) (lf 16175145161) (lf 16175145161))) (node (node (lf 86321931657363) (lf 3244369) (lf 10738073632) (lf 86321931657363)) (node (lf 11879702701) (lf 1117019164512288870) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603593) (lf 1112518860668239898) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419314353) (lf 1071933684510818316) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 18143888236565) (lf 3424633) (lf 1044925280483311652) (lf 18143888236565)) (node (lf 1531963) (lf 1135039057962696732) (lf 1531963) (lf 1531963)) (node (lf 9298154428528259072156) (lf 655411) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 113643491687329514818043960) (lf 8781442890692871716878) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214846489) (lf 878307491057238046) (lf 8560289146082511536176) (lf 2214846489)) (node (lf 1630279) (lf 1080980472223924296) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 1112518865097424988) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841377) (lf 8560009907512451268628) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 774704907278172292) (lf 3440943) (lf 792718202718519322) (lf 774704907278172292)) (node (lf 3288702989) (lf 963880284506996808) (lf 8560280150977884684358) (lf 3288702989)) (node (lf 16040714383) (lf 1112519959240359948) (lf 16040714383) (lf 16040714383)) (node (lf 13429788191944845590604) (lf 9445471633052583362572) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7822230218758660702340) (lf 3178845) (lf 1153009474127560736) (lf 7822230218758660702340)) (node (lf 1466515) (lf 7896161310237346398232) (lf 1466515) (lf 1466515)) (node (lf 53332287234073) (lf 1044933530578911264) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007251) (lf 5903624714399380570126) (lf 2007251) (lf 2007251))) (node (node (lf 121506840682651) (lf 3506559) (lf 1153011673150980132) (lf 121506840682651)) (node (lf 4228243487) (lf 8412499018511429255212) (lf 4228243487) (lf 4228243487)) (node (lf 140202833862871) (lf 135802974158916) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980599003) (lf 1044913185855406094) (lf 16980599003) (lf 16980599003))) (node (node (lf 106113677910169) (lf 878307491996762156) (lf 13288276038) (lf 106113677910169)) (node (lf 57729796874311) (lf 9372081006510169096264) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307766132963) (lf 5903597691702104670220) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358904033) (lf 792714904183635988) (lf 141304358904033) (lf 141304358904033)))))))
set_option maxRecDepth 524288 in
private def p41753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x508e39787b8a8431e041b4541f87a21c5aa0ec96b126a1a12a0dc355076d506698f8932a82f106c9df5415826e01b2a09c8a5107550462338f632822118ca0981bb2401504e05b90dc920325ac480541188ce3d8c22f940ca81701bca05540f80e6030c3dd540d80e2502e028809ca813030c2938154a80f1164038940583160202a01c427084650063a9874f0b154ffe2f485ef231d4ff619587130c594fee99c83d890b3251442c53f98f9216429fbc42908461b4c31286c4a7eb0ebc1d9833aa7e7109421593f185fe0bf4019511fa7e216b42dd911ea7e34ab42da9116a7df04f403652a59dc616b476c529d8376163294bd297253a16842d692c6a53b4a5c94e859925494a5e2d185b90b5e4a5a9f6c3cd25d60cec1f783f1048610cc23a8033092613529f5c06d06b204fa9f4c1b503720cea97bc455006e01e497b86828b27244449d458f8b2610bc2c753e7a51a3e840548ed8a7cb045c26a53638e9e0e449b147d58e9e1f529f1c2f901d60d3c187436785f60d9a9f0c5c50ab9236646c8420a7bf22dc46e4367871e0d9a3b3c74d0ecd4f7603893a4897f1d3425f53db87160ee23b5c74d0ed526c603780711d023d340549194934f269c04689b0a7934f240388f2300de394c05490cca7b325ac49a53098e9a4c229ebd36506094f561ae9308a7a719749e353d1871620041df436385ee050c1b153cf85ee0d8a9e6c07300e20c9419081ca92ef25e44bb53c980de01c49e493cb9c0602cc7a953c9814a02b474353c78e9a0d6c3b253c58a2e068c0a353c386620efa9e0c20907794efe05e8146916f25ac45b53bd828e4be441944bf8cc212fa9ddc48b09ad4ee641d88a5117d4ede484896911b522c645888b312e9221e4b08886a76b0354182489b92f2226a7e1c1691f854ece7bf80a9249d4ec632593aea377471c8dd83f7235d4ebe124862ea75b22a41cf53a5870e4e929d5cfd51c4a05847e153a98bfe1c5a9d3c1d106094d763a6835b26b92536068894d06094e9612282e5058d4e8e3a686570ec94e860378ed1050645ca9cfc74d26b94e7639b868f0f614dd63a2834326e94e6e1ca86bf048a0b429ccc74d06b61cbc32e8764a72f0e5436353778e6e4dda575c35307160bc41dc4abb95761f8c575539581e615629c6c7450e3e4bbc3af88eda71a23b29c5c373073d22361c8938a905f20bc446430585ea0c129c9c74f0ef61f429c8c97111cd04ae9c1812aa71f0be41a5873b061d4e364bc895aa71701cc973c2fb25cd4e2634a87b6a70f22ac4afc96112bd4e160969383905a2592189c2f906254e0635f82caa6ff01cc9b6c2fb26d94df63bd87b2a6f70be41a5830ea6f31a5415053778d1e1eca9bac75f06060746442895c839b073419881d09f833f040b49010a6e71cec3da53718ef61ed29b7c82f1161213e4b0884ea6db0e141b34929929624a29b5c74d0e6a0d443b2494da6d204a2426c971109920c6418894d0ded4da6442884ca6cf176c3175365915222164b88884a6c71e1c3ea488f9062223c18e492392f2248a9b0c2510d7a18c29afc84f12c222aa9aec72f0ec921464288e1d02c638b2428c16902c23f6a416c82d10a14d6e17d874f0f0e1c5a186c2f906190c4617c8310a6af01bc9ab935985060a14748535780de45041438e68a6ab25e447642cd8ef61f4a165c2cb065e0b329a9c18904294d4645d8845928a21129a7c48b09751eee290815486170be418547b78f761bec3db534d85f61e041b6534b8ea6044c24584d4a6931d343988b02a68f0bec1b353418e9a4d029a2c7390f712c163a68b048c271d4412685e10c59183630686fd0c250f0624e84a31e190ef61e0832107794bf6210807925fa233a9a1c7ad1046155c9a0c35b0e661da25ebcbd7186a1f8461b533f8e7a182299ec187267701bc0248080a67322f43208829905224c299bc06f0532116c0258082a66b24dc999c95911714cc619783b889971d2c265532f88b201240c6808091ef0d5c3b5487f916e25ac47b42b7856e0c7443f896111250fbe1e683eea65b1d3425fc35b0ed512de25b86ff097d4cae37d870d09694ca61498082961b0d6417f810d25d52c26124863096070d6c3b44b0196022c0c58484dd16194c9e07984baa64b0d743b54b0586ba1da2580caff160a13845804aff89ce13cc57f532380e2027a3b1c7310ec54c86038809d013e01b408d839306b24baa98fc96910e14c7622685e90d054c6e41b9319928a241298bc3c50be20f6298ac3c5089a17c402083d890f320a443c53138cde10fa988c91111794c3e09b80f8a61b22f4436c91110d921ce4b58872a61719a41558274a6131cbc3b35307808217bc112530586b209b2981c96911814c063338682a5ff21c497ec96910654bb61cb877b25d920f64b4883ca5f704d419d52f992d2214a97bc93b122220e2435c95910d54bd62f58682a5e70c5c18c83a2a5e314ec392879a9227245448952ef890e1322976c74f0b061fd43ea40e981be03a401952eb8ea2092419d52e987224b9e3c3836aa5cb044c26b92d908ea015c03583eea5c70d54102813e8d871d3c36192e184a218ca96fc63917ed4b76124862ca5b70cfc17a822306054b6608984d498371d243a58c1a97630dc41b98bb0a5af0cfc1d052d58bae187a119c22d046600ca3acc7450eb12be619f834515f1) (ReplayFast.packedGroup 6 0x2294009487b914a21ea437c8a510dd2176452885c9093229442448cf92d6233a28cc9150a3123ce48a88f291d324544744861922a218248fc94b123d21f64a5887c919b252c466492f92e2253a48dc97112dd24464b8891a913b25c444e485f92e2217a431c97910c5176648885d891f7251447d482792b2209a48bc959125d23e64ac88f8918b2564462489592d22252412c969104924264b4893e91fb25a448446f792ae1bda46bc9550ded23564a886f691a7254c37b45d9922e176228cc8fd0a31108646a842091a3234c21048cf91a2108244bc8d7084122564678420863b225c18e4893912a0c72448c893063920ae448831c802720ac0094827904e004a412c825002551e60398071039951b6226946ca7fb05f4040842702a94f563a693d4a75f1d449d753b18ea24ec29f2c49327c90b363a782cca7470d6c9d153618ea24d829b3c75126cd2bae4008aea8f7701cc3dd47638e9a1d8a47bc74d11ed2c0e3a68b0296131d44584415780e6055a0a9c07302a50566039815882b701cc0ad43f3879a0fca04dc0710135028e03880a28fa31d3c3e84af9868e2be21b6c2fb06d91f663a787d88fa71d3c3e9415580e6055224bc3cf092d02160378084810f01bc043407f80de01fa3b4c74d0ed11d963a687648faf1d3c3eb40cb85fe032a187c2f9061d18be3a8862ea5c31d4497046338ea218ca315c7510c554b6e39592daa5bb1d4496e462d8ea218b2318c7510c610fc61e683f087db0f341f6421f85fa087a04ec0710139020e0378082810301bc04052d98ea64b62269c75309a5136e3a984da89ab1d4c26a44d98ea6136204fc47f013d1c2638493fca73320149cc53498cae4d2260dc745183522e645c946ea77b1ad44a1c5791286243e4a2890e9183059405e93bd00f122e69098455118247f48ca948302ba24c48068037241609748a3828f23da0f1425185f107ba22e44ac8937260124c602b921308aa04dc022806d07ea103c12e91ed2422482c8a383c5007617a414783d928f222f410a89110b9224c4a3d9216a92b0cec09c830901f14a8e23b843e8a3f147c95154839076520aa49c26704ae52460d881ad0675520e909825d04d2451c30691ed051e17c45ad82ed164920ee0c4900d23da20eca33d20b080e519a41dd1ed078a00dc9098455107523068ca8d651ac251a474c88c11eca01c4028948302ba523c8068165211606bc3dd809b018e0af415c948d84ce0ceaa41cd651ac25234a4794832019523e09b946584ce095c9f494650419520e90994691d3247b4a4185e928cd5236a40921328d23a640c4900d23da00dc22a83c71075522e211842f0ab1522603881af0f76084401080c707560ec404d948785720cea4a3c911128d20ee14380791076229445f83d7290b128c90554838cce0a1c97b547d8f7e1ad294ec4c1098a483c23e851b0b8a4a72a32d3e900e20eac172833b00b2026a460d47d0b9246541da804f078e484c22a91ed00765204a32815d0422085409b920b201a0594251908b07ae06cc45a920f12d213144605481a8fe47b2a32d1ed24265194a33547da8de47b48ca947d28ff0fe4905547d84d247b401d9213089a485c1e392110bd20f6445e89111262482ca3dc7570c8951e612e82eb05e218345cf547580a651d2a3bc269082151d602a833aa80b01bc22c9404a8e7047c10748c191820f9aa38c6650d6951bea348e98a8db0f64a35d3350d0551a603784590316010c040546784d24842a32c03b08aa0f1c2f483d91172256441a828700f1518e251900c813f01c402d82c3013d518639b87b8a8bf0d2c1aa80f8a8bb0d3407c545b837e0cea951c51d0e2d4a1e943846908d64a8a292c52528455166135833aa8af21e442d4899863a22cc44c5423903e508c410485592d62152988c0710a4e07149885455a8aa395471e81631d395156a2a816102de4232a2ad0e302d241626b4cd691ad60ceaa29c3cf087d514613d931ca89f47c43ca91faa81301cca0452e985f64ba2a1eca6b14f61f8c53b4905920a251445d5311a87a0552438d31110e1513619082c8a84b03fc0ca40a180e202821b5c2fb071e0daa992c74d2649028604e80a1004a5092a20c2fb06d50da617d83689277107420c841312755046a08846d08d2118422f94411eca483c0dd940c89af1d4c26b492792c2249aa23c211041e0d541dc5441a8221184909828128221184234920f08da3d94a2081c9038e11842368f6508d648549098d651ac2117c9f082a705860cec8f6826b288e4842a25d3e128930a9c13a544787f650caa22c26106755106a20941108c2117c2369443a8163d92a20d41108c2437c0588e98929f253c37b543f821e0e4c0e5543d80420272593c817164d219e48a8866a65f01bc997543b9c1602c479454398b621512a1bc10f27d550d62a2890111b924d649a896b11b950ce20e841908264c742f48933126e25a44ac8871117209d400283d88e871d0c38b5431848a0b22a17c7530236135a421c9591085214e429931192d222d249dd31d0bd224ec98883d491e3258447853e180a24c8a9ddc51b27c119d633a843e8cef1d4c9dd46758cee19d438b542d80e20282a15c30906754a1e473927308de49b2473c46508c64a1a426c84d11cd5046a0891fca8533aec0538f84a7f3171c9fc54278f9e1642a12c6b9087d)) (q (ReplayFast.packedGroup 6 0xe643de8619242e484432f866110351e4e909883b241a001c7b28793174e48524dccaff242d1e4e4198f6508aa1994a0686f788fa11e490791fd0a1e4bba288c455172e48541438511295e403445c807902ba05a484580c3292e054c217878b285a0af41b445118cca357c6b188392826164c4a388790d0a1a0c3c9879713720a9c35a86b30bae09d413b801106fa236428886f70a2a228c9e749b9813650b402e847d23fa483c1e3850f11b1001e41d920d2426001c20e847308da11c490a91fd241e4b7c143845513521a1449b893d2666504ca57900d008a04dc02b806d07ea47b4905803b093a0f5a4d4c79514e6171c90b4007800e4b7a1e4c21d0065001e9098287000e0f2441d920d1ac23594a4d845526410f2641d92131066483422a83c902d2422c33389b8879311543339358800f484c4d4883b07924b7c22a8287241a52bc8068137000e52c40ae94090b96083aa58c4552941001e22a8287295e403409b8aff076a084c10685c702ba05ec90780792116000c00393c510b2199c21054af82e200dc03c43c987924b7aa10c17b284152b62938958a957129c1ee43c9935220ec906921308aa0a1c33383c8a94f00341124a738f1e1e5490b83b50dae1f2440f49ef826a4c421e5c597294d0f2616988390b26504c0eb8d5f1ac61a0c34287230f2a1e4c90b83b50dae2bfc46c83cb079227bc53986f706ea4dbc1d24aff8a1a143c4ac920e935320ec9069213242a26a457f92dea94714e43424aff9ac2359457f949b82d2524c84541ad835a4c42a4ac04d29292bfe57f8455294552664a386b2a6b3066400789b921152bfe0cc866508aa20cc4dc908b02d2003a4dcc1b3241e143c9ac400fa5f21454007814693534b7c909921510764834a4c8aff135226e40b48171211640340618137008a083407d80f907621d04a19c25d061926e622a943293530b4c332845503ae357c6b188391066164c43c82870d061a1439187950f26485c1da85c7241e143c44a801107960f2437b936f135205a40b8908b201a030ca4d8152935326a44dc81a5074952a62878894a94f1514a52c4a12415003e007889495ff484c22a815d15fe528e14394a180f200ec8f6549f8c320fa2a4ec3e90d66251c4644aff82ba165c90992150cca20ec9068455107220cc41b859325f24c6457f86850f2a485c2e3920b241e143c44a8545001e12849e2900d02f6422aa4cc83b241a484ca4c921308aa0574a19815d242a484c332883b241a115403a8839106620d42c9887910862bfc3428795242e0ed4109811f026e40340ca920b006e128406c80b9001a003c44a850d02b6526e1af8278a933083c1088137076a403490592170f6e05c43ca85af16ad50260b4817121165024806549781860552a19c287264301e445cc03904ba451a41dc8b908be484c22a8aff264220ec7b281bb035e483c845846925ae47f4806805d026e0114991806d054e0fd42079211286647b2498c2c1264520ee96f8aff2426115445c841b26420664238920f0366422c460900d08da47f441d8930a64322e422f9321284f50347b25321a6424b7a9fdd3fb07ad4c8645c8471241e11b48fe85c508be146c2c684d108e64c8490a41398a2e2302098c13102720cea94ec26923292e9e23f940c972f0b0423f942c917320ec909845500ea35846b28aff11720b4ca138f65172e06bc84592d7201a04dc60f93e904d609841a9835b24220a9410a85c92416485c3758ba6983f0b4c04f824504aa096490a82a50dca2e061558b80972f509c7b288b905a620ec90984551aca2e5c2e485c52416485c907940d00a210bc23f84790136485437391fd054e19943df83c7253a1ad44a088cf0a2e422c3dd815727ca4d8c60f548d82ae422a5cbd4271eca22e41698aff107601d41078211026a5034028920b084610bc23e84790136157490784d923fa0e1c2629447101a0a845cb548388f201740515427814e22e25d3c757174d508606180faa82f0f741eb85e927f70fd49ba9210a7f3199c9c6c2a904ed4dd631283eea6b322549a1c3c523d94ca60de81b726214c9e13a800b01294c866b08d6512ae4c4612b948ca5cb11e402e809c90770624806817f211600dc0ae921308aa2bfc03c883325f220ec8ca92e508be505c0cc940d014e3d92972c15d242611540c4900d006e2bfc03c883302fe422c9728f6525ae503423e847f08f2483c90a91fd0a2e1994977c3c711294b9641d92df814e465296bc1990376230496ac517241d20ee0ae883aa50f117ca16809d0582017490a846b23f92bfe143921292f3115c9a14971878a4fea4b7c051264125ae24592e4918300dc46040a188fe02824b4c72126e92586270938c92b311ec9fc495788f6509a4aac27d26b1254e3a0932692a301bc994494f8a022bfa4a5c74925a918863a486208c3b1d2430e461f8e92187a1ebc3c507ad0f6e1e283da87bb0f141ee43d5878a0f521ecc3c507b113363a584cc89931d2c26447c38e964bba3aec7450eb91d863a287608eb71d143ad475f8e8a1d7a3a3c7470f851f163a387c48f831d1c3e043e5878e0f921f4c3c707d1251631b92de86070bd4181430785ea0c1a1f3c3c707cd24fe1b892d6923b0beca10491591664a1a473c47d262122ce23088e6914722cc45148d592c22352448c961112122964b0891c8027) (q (ReplayFast.packedGroup 6 0x664a21885725f2210c99988ff23da00fc25384fe80fb00d403e8f65250f4a1c9729411232901f60038e9902fa422c0c3900d017a0574a37920d006a106c20991ed007e129c03e944310ae4be4421933311fe13fe06c83d70a8a13fc905483f802622fa03ec08f0069016e3e4858a806b00d49069213000e3a6441f8f65268647b422683c500fa06ec90781af2116145c0cc86671172108446c88d110b221bc9999427201a012402d9473228d016e9a180071d3220fc7b2807d033206bc84581bb241e145c01a920d23da0f14909844d0cce108442c9427201a012403f933b0846225c2c988d12666233c4a088d910f6243c45c81b5037235846b28293232a4c749089495028e098c02d809f26464854153825126161acc34285410a7e00141eb857707ea0f841f791fc84c7098c9f454959ac2359405c800d292a4c2c04f9214a84f02f40b38146806b484c0038e99107e3d949a191ed00fa06ec90781af2116145c0cc8459280e4cbc04280350096403413d91470be202f422683c50cce086421088d911a221644379333028e08a406b83dca68701f441f8f650376483c0d7908b0a2e001c74c81992426062ca21920d08a22164333934308414c9e19d8a73822a0464019483f800e3a6403e819914e6509c90984510cce47b41e288d910ba510c468933310f621bc467883f1172010c03f9473228e0a4c8ca82a9264d51ce22880410be20864a5583dd0452403424c8301026e040a45cc27b050a22e403f544382ba05f40c3908b277e4032a13c5150a1e422c0d9920ea7f306c40ac8369123a1c3437d84bb0abd307e0c58459010901f60038e99284e108c03e94429373012403f484988a21e5434443cb8cf6151a06dc853295501f6a13842723da0f149098a7308a2036c3338c1f00fa52f48ca82a910924fe413a835f0016055c84585150796233c44a900d107e24cc09b8095172e083c0d192170b8e483a1e5c3c5007e129c0b383ca9093114498f88791266225c5cb89b88797114428a80bd11b2225442488ff01b20f2ca3954bd800e3a64021807f23da0f149098a7308a2036c1499147008217c4a5e93c5a9560f741ec900d09320fd409b80fb15ff0084036407d800e3a649098667284e109c8f683c514e6114406d815d02fa061c03e908b201a2bfc28a80bd094e217444a93c511fe483c2a3895929831e5490b54bf843209d2a5ec451117a22d42c988950d0e143c4d4920ea97722d428a8894a84f484c33391ed078a29cc22880071d32010c99e8081201a05f401f908b0a2a225445a94ab0be217a4a1354b984ca4842a5bc5990a8952d6286850f087e11ec9074ba780ae00ca5cbc4510f2a1a12292c6d712b20ed42e387c90a492cbe211808081b7001c74c8b2f1eca036c0ae91ed28de48345d3827b0f2e4b948fe83c72426114490a86652969036e90992150cca51bc9068b2f1eca001c74c92e523fa0f1c5cb80db23da1e5c22894b5912a24cc34185f1228e012c0408423281552ce44a89328f2f1454287908b11ce483a06dcb97165e3d940038e9925ca47f41e3921328de483422892150cca075c0be81872116403428a80bd11b22254424885d126622d447f81470d0a1a0c3cb91ed007e129c2f880d901b615141eb810709fe0d04181888b294720b409654a1854e026a5cbd46f241a001c74c8b2f1eca484c90a866504f647b45cb808500fe108c00a809c972f001c5cb8e98a8df001ca37549b8a1e51269ac8274a8132254977c8ff0a892cbe909921514e619940038e9925de4654a048b2f02ba47b41e280430102109ca24908b02ae0d7c9fc8451263e21e449994a3112d51261e2845129352cbea249409242a4bbc8ca82b1242629cc2978089000e3a648f694a12116010c9fe80c3201a129c59754b18d064cd4a554b2f859612dc59754a1a3da0f1490a84510cca526e28a889512661a0c98e85f1284d5126909921514e64bbc8ca9409000e3a640be908b0a2a114433291ed078a236444a887b12664c2c98e8219284f48441329146a813485453992130cca307a977d2130cca29cc0038e99183e114402192ef00fe47b41499147056608642f8827528321a0a977c0071d32484c228866502fa422c28a91ed078a2254499931d25de48429acc87b11b14c862f89146a5df484c22886830be2097c8a34c1f800e3a6413d91ed174e010c03f8b97830e2e5c01f900c974f0574042807f084e00640248155201a059c8454b97878a484c22880071d3205f40c3908b201a14542538895116a23fca55867d0a8d2bfe8f683c511b2143428a908b02fa055400c807e94e7001c74c9469241922e60259146910311bc239920f03763d9241dc49d24151e4e1da820c8def0ed4109451182f6525a16ec2b304e9001e41d920d242611540038f65050e0b7420d841d08be14440dd81af241e422c234816923fa0174a5081af2116066441c883310f24be40a3800d28924c8a288c2dd08be001ca1342dda426001c7b282871076483422a80751ac2359416e8199035e422c0b48511106601e401c88b9228e465460f826127d1144641d920d02d2484c22a8667001d0b760038f651076483490984550a2246541468793295e4034a068051008a04dc23e847f08f2026c036920f242a47f4153850f0cca0f1c37b8897126622044a3868505ba1ad4359878f0f2a) (ReplayFast.packedGroup 6 0x4be442288fb0a0a522496a908b023e02f40b2948501b114168f683f5242217249058411242e128c23c87570a0a18fc260861507e54b5610d8d611aca5224107908b033206ec96a8418926311fc49854cd88d618641f254c59d323d94a6292dea9974ee41ec54c98ce619c438b54c781f203ec5a4c74106192bd68f6920d241612741fa8e990076113c8a385ef07b222ec98c821b201a12dc0b88b451272483c035920b04362bd49a48b490eae140490b85c71685531674c91ed089e00ec1fa921104ba451c2f7803587b222f4436914723da00ec01a93a88a171d5c2d1850aa98713141f342dd8cd2086416e45058b2e17242828757242d52f628f87170ce610faa5cc8cf1215514e33488cea8871484845410386a21d9a07ec103003203f29f6c219228d211e0d780a29087115c34d88278f5e1e9c28f94530e2d151e1c6891c883305949df421b800e35846b2815d0832086c037845b02fa062c0c38043211648348069337010602f48a38297007a465410c882723fa0f3402b944300da047c0fc813d026a4b9490593ed1eca128419782a901b209b4423884310da21e44818225261609d42f29215082e198c2a35443807a0fd420791ed2422112c2539307261a0f5a413c21b000e4cdc8a3845b0086020c10c8297232a061c806803d02fa422c05e818b241a10640ae88271eca0144a21806d023e07e4a05920b08fe128490a80d9261621e44235443904e3d94a21821b030e40340039337228e00f40c5920d07ea47b4a0bc44b282d510e10d8007266e451c22d80430106086414b9195031648340be908b0a2a106445e88b510f24be49859443242a0664a52c47f2815232e4858576904f0f1c10d8007266e451c22d80430106086414b9195030e403401e817d211602f40c5920d0a2a01bc20c815d08da013c1548013104a209c45f88cb120e21044348875261609d490a84170cc652948f684a7260e52aca5a92110bca01b40128546a94b0fd41f394a501b21514274920aa96f11e499154b5826e403490583f92943128c1eb546f87f651ca469c1992941086e74c841902ba51bc7b2805104364b940cc81f9037606bc907908b0a2e47b401d844f00f2230441a900d26660114469806c843751bc7b28e99083205746b08d6523fa47b401d844f00f220e44198835282621b443c92f926064ccc10d921508fe027ca0693e9033206ec0d7920f2116145c0a3800d04c209ac8a393072421086e8f683c70832001c33c8d5f1ac619a423588d9296a0a9c13a800b0432451c12e919528fe11ac1e383d707b20fa430c821aa96b0144991809b08fa06bc9078517211552c60dc9495836a4c42a46c45728c71eb434d488180da220409b946291a70fd41eb920b093a234aa31c3d728c6482aa39c5ef07b151be74c841902ba029c8ca91ed0076113c03c883910da09748a393a984324ea2a0bc4a707ad4fee253900ca75309a411285ef2421151e36694b50a8e1a6a469c4a3201a06249064779904620843bd87d88bef0e443c387d884ef180c9d4421b8e5219a423582ab2616236413b821b09121de42fb891f11a54fde21184310d3d4f1604e80590675151e3c78546a687122c26a4419800e09ec20c845b25f7010c04152878db6183a5bec8590841106674c841900692dce2878544935304f497d495989a2047249cc50f296d2206203920a8a4b4c0c45a441984fe098e12e9194826315dc06dc90f118d023e07a830e80fb1ce43da40358506451a003d46f241a00d422f841b0826001c74c921300fa47b40478f65250e066444081bb035e4854907908b08d247f402e893101b64034098804904530a7403f41319aca35840478f65006a4a1c4409215013e06e490984130836117ca37920d000e3a6403e91ed033206bc84581bb241e11a48fe805d01b6403409893231262465414082a727d210740258309020612641148933126e4c7c9998275000a505a114d213006a117c8f6808f1eca4a1c44092150376483c23491fd00ba24c48ca8281013e10746b08d65263a098c90840db807e129ca13809310ae17a499993fa8127036ca13408f806a11c4907846d23fa11cc90a80071d3201f48f6946f241a107490988b9011e46541548229228e0a7410c808504ea50640494229811e46541549213000e3a6403e88b9006a11c4907846d23fa11cc90a91ed28de483420e8413009602040498933126e4c7c9998275000a4f142f494b881272e5c98e921724221f249fb408fa426001c74c807d117200d4238920f011e06cc8458473242a47b4a37920d083a106420989a90122451c02085f1043224e43438093126624dc412886b266602e405e822907ba4034180849900920402048c04b052601fa047c03508e2483c2399215000e3a6403e91ed28de483420e8413242622e4292900d26760124213807f12b2485c3db8795012224e48a38293011e2df413286ea927317c410c8687283209d2292d213000e3a6403e88b9006a11c49078473242a47b4a37920d083a106c20984a70a4a465415484ff0be2451c0258081084e256490b8795172e24cc49c931f263209dc2a3835f02ce5232292d46f241a47b425380cd006a11c49078473242a484c4d485250f6e023c25b8b72a50f4a1c01a44ff807e52c203ec0071d3205f48458187201a02f40ae946f241a00d420d841300fa)))) (q (q (ReplayFast.packedGroup 6 0x53cc22c829929de502a14cc2630086020c8f683c5201a001c86f845f08fa11fc907921528b6145c42d885910f219a4210844d24260a649f69320a9e7098c806908b017a010c8f68007241a0644a0b8515010222d421192f9281606640a354c5a8de4c34983546d8bd251b2990c27b04c6010c5c594c48127403484580bd23da00fc131800721be013c0cd80ab232a53a4220845908b648340c892130a2a024c0489320a9d3098c02183c51716254490994e9228d53c643883d8a9df06649058841817a00fc10d93511082105497c8146a9db11341eb54eb8a164842a74c44d043217c400988bf07b1516e05e945aa9cb1e1ca71c3910fa553861c78158a82f00fca0b543788fa0714a054e9992361e625c5c2970105232e42a88ca967b50dc03642c181564652131c00721be35846b28e9917163d94160826302ba05840b7908b241a030c3dd81bf03864c4459e919484c72e2c7b2826308f23a6400394e521bd53769059439893a50e297ec5f125fd2cf6a708e9885833a6400390df201a05ac5c58f6504c611e4a7242639d322e2c7b2800721be35846b2826302ba05840b7816b2116483480680c30f7606fc0e1931129b9098e74c8b3d04c63a6400382c121bd098e74c8263167b113c8f6426397163d9423f921508fa483c22f91fd078e3a641318b3d241a143c97e4b3da3da2e2c7b2847d241e10bca7191fd1ac23594a74908b0306525c0df81c3241613641fc84c5167a516420854e997163d9423f921508fa483c22f83c71d32098c28b92fd80720a0c33492fca9cf046c26c54e39d32001c86f94e329cb47b422782c18582537297fc6650d050b0613182191d32098c01c8b8b1eca0144991828300f24bfc16054e397163d9423e920f201a47f474c82630072001c86f91ed089e482c1fc812309461694262887f87ae21fc283545984b25162977c51528b6167c97c92ee8c171cdc30554e1800e02c486f54df8cce4c72a6ec0b12329536e28b94d988de2252a6bc3ed12de0fba131c263228d24360b08517033a15dc485890d10aa23140a3800907cd521e04e94872645098e74c800721be02c413154d5869e0c3aa69d20b26a3128c10d935107ad532ea658078a9a30b0c162833a896312c4a6454c5a6164652a5ac1c703920ceaa43c393290d527e2cf8b72a9130a9c991546583061e260618158892f10fc0ac878906d1031606284cf092d516e0ce8517028d0b0615382c1242a510e3348274a6eb11fc04e52df88d6527a94ec1c328b52e2e74c8007014a437a59dc3910f0e0da2115c3cd0455086e251821a9183018419d4881817a036210dc12301b100d622b87af0966157a003c007043600d422d85048a1711dc9ba450580860202115c66f2545021622d8297010900d61158f65299e483c282920b026a04f401a850b23da3a646b08d6504d2099412c9195228e4fa414492e523fa13641fc84c505362e2a282c0350a1647b474c821b1ac23594134822b1eca0144036826b04b201149f492e50136083410791fd070e0ee42e4920b07f21412081c735020518fe0d188c08a1700d474c821b000e0fd420791ed23fa482c01d844f04563d94a67920f08d21314285811f026e52d480688b51176128c981884511f6141c1f385970b32168c004920d242e036422b87ad02ca510c2ae450b84563d9402880350436001c6b08d650a1609ac12c865f0cb24fa4a06809b041a083c2118431070e52241dc450b84563d9410d8d611aca5192115ce99006a029c94e40359d3235846b29211006a2cec09b813d201a482ca478037242a142c8ca822b228e0a248f6844f080e17bc31f897125ca18648fe422b9aca358401a8b3b027a523c90a8e99026e403401b920b299e483c028822b2422011c8f68255089e101c44093e9116a4b9498191fd25af1314a66450b9676482c09b822b24223a6410d91ed080e14149088b3b241600d4a678d651ac204f48f68407023e04dc80684a3241e09748a385ef1d3200dc22783d9117623ec2859217076a086c12b85c927d2084296ac4c50c322f8a59dc03500a208ac74c821b1ac235940368047008a451c8f6900d089e51948ca82890c7e026c106824506a609b231fc1af25ae422a282d1ed201a482c251920d096e05c459d40359d323d9401a92de860303e43a080fa806b47b4908825d228e17bc74c844f0076482c203803484573a6410d94c50c7e4834a67920f23da08ac09b900d2416104425b8171094e16649728201168508ae74c91ed007618fc90684530a0a4654a6283f52422086c6b08d6529a2403402292d5228e0a242f783d9117a22fc4369413045601e4180816901f2030c84552d584c209549f492d4a9a300ec10d879708a605c425383d7116a22ec97c93190a8a165c1078199035e509c84554cf837611f4a06548f88fe027c9f4940ca913203c34d463fa98a0fd474c91ed0076113c31f8137201a482c20884a325ca0f5c0cc81bb035e22d4907908b25f2521628b84188c7f3a648f6844f007614148ca94c507ea484410d8d611aca18fc8a382890bde0f6445e886d04324c1a96ad2e508212bd62e4855c8c7f014412a826127d2026c106820f070e17241dc4505a98a484410d8d611aca523c12e8af5298a01446b28d610436523c12e91471d32403401b83f5242247b422785ef07b222f445a88bb1052) (q (ReplayFast.packedGroup 6 0x1bc00390df1ac2359428391ed1eca108c213845908b6483490981630cce422c06194970066056410b835f071e179c8ca828104f24c7c49994df2422103c13583ed07de046c45cc6270675179e333800902ba098c04888b9228e09e402088710bcd483e02085ef260e4c341ec51fd88ea0fba283c263008600240ae800721be141c8064797878a51b2160c79723fa52041604f6584c6010c004815d01011e5e8fe83c704c6010c004815d00de001c86f8051010201fc2118441084a116422d93e1241a484c153816d02c61e5c806908b05be030c8ca80332822085c333935901b9179e226931685833d94907900d0582451c13180430012057400390df26764cbc03f8441084e116c8f6920d04f6484c02081630cce17c484583d9018622f40ac887906be179a160c00902ba098c00390df01220b02907c263008600240ae800721be141e0b6920d08b2020204ac66f0d91003639f85068013098c0378d611aca00340248009012a014499d807f0846109422d93e1099a0b7c14e85b184c2095411980c106750ac6a4c8896812b0024131800d0092001c86f8d61031a0604906908b0b62483c15891ed0896025405d520ba97215da158c5b1241e098c006818d241a001c86f91fd23da0ac49099337228e0104905849d07f202fa90ac78128810ac6131800d031a48348f6844b0b62483c8fe8469078e0604845800721be14543338895056116c6131800d031a48340c0908b0a2a0024024800721be35846b2847d07d2502c9f081c7242a02ec12283f524160cec8f6849d0b62112c2a2890304c24ccc8a3804107ad48566b28d610012003413183e908fa502c0e3818d241a01248fe91ed08964854909845b266e020c8a3827b04324bbca2c9210a5df0104a62521584c600340c6920d23da112c8fe83c71aca358400483e908fa502c0e39311232a4f8415381990302422c28a86792822485413d883d8cce236442e887b1079485633c91ed1aca3584004800d04c60fa423e940b038e4c448ca93e1000e437c122833b027609841a99459228e18342f8828b15ee07c45c14d63a61a08926afc28129bd2d16235945291f7521c434c1c7013920f69f681469077199c14094b30d0519d623e809c8c4b01042f883dc8bcf098c13c938d043246540489146801f199c44a40098012109c006800f2116030c131818102b2525c1c78f6508b6484c8f68459241a001c86f920b093a02ac8ca809106d2451c37d870b265617c43088b44812b0fd4905849d017e000c977400f84c6002422c920d0a2a00347b2809523da110400390df001e11cc236921523fa015c905849d287223fc48192f92666051c00183d707ea101ca7545d9918a2342007c263001211649068515001a3d9404a91ed08b6484c220800721be199c00782b191fe537204ac00721be066c04a908a80133d94131800d009247b400482b12115152602482b18302020204ac2630302001c86f81990342525c293920e80131524906800d05620024907847110760252158c26308964cbc90640098012179c8fe4095800e437c0cd8263001a01240558083232a0a4c5c585d9228e484c00780410be222d41ee40098a92483428a800721be066c131800d0092015c23a920b093a50e447f8903107a4be49998147000600241eb83f5080e0fbc9088625242a11cc00780950bb20ac48ca45e78a92483400390df0336098c006804908da02ac041919504f60a4c5c585d9228e484c0078041043217c443482248bb3098c5c5866724251526006932f04c5141e11d830c8437199c467400d84c635848f68043001a0fd410d80bb28fe47f2266d40b07264f821f4c47d0392502a10dcf65000e437c10d82c0853311dc33a421b801a519c8f640dd8cce0a0413a40938cce09d2006c263008640348f6803f000e437c04991fd001a0a6497280810332482c251884121160614a1b920d241e02fe22583e907ad02ee23c805729ad003604991fd00ae40348f6803f078a098c00390df1abe358c211844108b248342539417084222f445d884511f64c6490581230b62086c06e85450a92141c00680bf0176107c2898727098213341f983ed11de1854207892f2422179c2ec4299800e437c7b28263008647b414c844d24262e2c16042999eca47b400390df0532530490682c1201a505c45e886d04c6010c01f89510106451c13d93a8a983098c990c04326414fb60068274853340348f6803f000e437c84580bd29a5024e131804323da403400390df01260a647b29437241e108490684592643061404044218896129ca0b83e9920a527a14cc09304c6010c8f682990882112c040818524190a66236804f23da4034131800721be0a6421184270852116422d920d2426129ca0b88b5117620f4981931907d20f9c30a84c1084248549908199012a0a9c05586c7232a1b5c90b87950b6e1522990c00721be527c907858d0b2a165c3e494c10a91108600390df04c60a6422c920d23da4034253941711764c64a4f920f009e11b445a930307ce130441e88bd128e116c90984270846108242dc3430eb51086332846d009e0acc04a81990b2a1ef435a4299809e024c131804323da403400390df0102061490682c1282e22f443682630086020c13d803f29d22e2c4a8800d2426451c2f882248127001c86f900d23da422c0498f6504c6) (ReplayFast.packedGroup 6 0xd6419d55b1835e5292ad7c65f00d956b610c930aab57017401955a9886e1b2aad3c47900ba4b941f68199098215da185c34f0615569605b90fa8d6f017447186b7128e107c3584561888a1582294cd610909144606185110a521eec18084b501f5568e4a386b48047008c30983eeab431acc4a4c87b1291567e02b83eeab3b047c2cb82129f03494417682e7015a02cc7c08eb500864f842118082ab370144133825727d2026a990c459264156661a6830a8a170174285544b818204cc07f53bd8c0e180438b5263813a4c8c0cc82a727791ade23c88e311b6251c47e85790aea066426080a307e60a9c30a86b6a0a307f4972504f88ca118c931504788ca110ca0b93df241940fe17b837b113140ee49a8682a06b113c01d83d6a057115c21c868b0abd1206240903e800750e447f890325f24ccc0a3800307ad1f0e1c382c88de3046c26a46938dfa12f2257c1bb25c91206240900708c240d42338f1108c612bc97281bb016e3f8a240c4671e2212043788e3308c240d465e80430176103ca9a905120561a4c829448188ce3c44230903508c612bc20d8413197a09ec3788e3325ca06ec8158fe30902010c05d840f2a6a411c03f808320a2414c0ae84590bd24134a1c849d12064ccc1ea45078a36170c28346f188ce3c4423184af299e02cc7f1469388be107420985e9263a24cc49b8693263e4ccc1ec80050de21194233944b1e211bc622f841d207e11cca258f088d27101c2029036895f40ec232904e895712bc37884aa862f0d04349412f82161f0a093c12f062e049aacbc3430eb9230602f88c0ab2b259c3af559388d60f9a256c487095956461c5958ca5470f34951558f80ba11e41f6558d86aa0eeaac5c11309ad0c1e0e88306ab130e3c1b4552788da549aac3c4fb0e3e1d72ac2c54d0e721ec2ac1c583072e1f5aac0d5811e763d1c2f48f48ab0356042f785f11f7156067c085eb1efd47f626b91fd09a955fe3a28349020e2242abec44d08863b4293dc44f0892360292bd27b24ae0fdc948557b843239aaab0c10b12c1325e07995608d130f8493c46818d02105c3444c3d992e30f40578c68992f029c05a8c96aacf5594ab355798bd2554aabbc03f2add55d62f885eb1d6555ce20484051ef155c642c88e0aadf11342f4840507b155b60578e00aad71b3c9c655699d4602a47b755679a82322c0548c56aacb559405380b51929559663380af1875558e2ff851e8c5318a41f955618e820c42aafcdfb015e38a2aaed55b1d2238540578ed0aab7556c8e480a91eb9556e05a80a71f3155661479130aaaf467c1449150aaab045401955539cf217c47795551815e3a3aaa7c0b51eb55536aa68ecf08863acaaa6c44f0892493aaa5d28f1f4602bc8e855438812550aaa4c0af2335551e23185a10909551601f9514982f0a341458e6a90b71c8442d4c0b8ea21d3c3624c0587fe10041fd92489803013407c4b018bd217ac689494f9602253c60084e909c6302a600cc0509ea305a4a7c4fb129e13bc6005543880a0ffc92155418cca119444a457b833213042bd553f82d214540a3553d808601b2a9dc40322f554e646e88b7282d15862878463119d156e2ad84270ac1046608c810f00d90dae3c0836aaa6f01b41229304aa6b010c5c5553382b21bd40aa55318f7e15e2a97c8fd116954b6a098948aa5705fc3dd5529898a549e02783e6aa4b11bc334947ca84f1454a135523894224e2483c85d120d54864198078aa3f0f5c4828544aa3b1214a8dc21b11b9546609b804507560ec4a6380c12621545e22d933aa7f34fe40aa551588860f5aa89c66704f10f2e1e583dcaa2301b40879310965f010c59793e09717116c5c5550f88fe4f82a86c0511261542e3eb87d106421bec3b355098cc22c0a352c71d0eb11a7634e84290d49541e35e82510c5954162938156aa0700cc9f8824b06751df63be877f087d54061c087c0a9ff18dc4a542c5858a06e4a1654fd8a1e111444b54fb881e015c28554f988b2062c2ac54f79042207c3978b02a9eb1c843af54f38eee4f3aa77c7250a821e6aa75c209077552de02e94b6a9d31dbc3e054e18e4a0d149da54df8fe60e5435f82cca9bb1c7c27d812927061d72a6bc3770745534e37d86ff0afe135419887d4a98b1aec3eb54c186ea0e8aa4cc4e10f85520637c8707097551fe38f84fb0fca451c3ae546d89e61d729f1c73b27c51a4e06a812886d7053c1b545518d2615443db546788c612149db8574a8a70dd49f6c7eb068e1d749d4d38707454e3633786a0a6b31dec3ea53178a3611ec21f45d9878e1762986c59b09094bbe30c864110522322909c293010d48461cb87d8a41b16cc2424b738b362dca299c5330cfd25460258950a3db5384a4b46f5871e2472264c6f50991465621c8558a28f4e1c1d050df80920634043508b8302525a02dc47b00b540360bd81b3292d3d9623e81bb013935963d685c90aba10e434d4d61912a236a49ec285088e199c2f58683058221be437893c8bb34b7c33285d88bcf236c24245078f5a155a160c2190449098e46288de801302cc003c2c100ae0f34131804300120574037800721be35846b2850707ea3d94211842708b20fb41f7920d02da058c806908b292e030c08d803302b21784126838f288a087a14cc3cd0531141e1608057079a098c021800902ba))) (q (ReplayFast.packedGroup 6 0x579eaf38f732be205f4af755f1abce3dcca3c95efa1da02b400355eb87ee4c52af3c0431af635e402894372b7e48d487695e728164f84ade83f52bd6141422c8007245a16a4231850f23f60f14282845b247a001c220951cabdb237424255ebabce502c02195bf00a235e46bd93e12b7a0fd48769437246a05740c28181245a406c21091faabcf010cadf90ed286e48d4211847908fe02040039209247e06141e3922d0a1e1114af380b72345579e021808304f6254414b9155247a19a4aa089330d0617c48fd55e582aa10bc04e55e3a60e21ac43a55dd88de0ac2aebc49d1271573e0708032a8570184a1555c7887e507e1e7941ea8b7057ca2d5587a1da501c0c593dd1ee5542639993c6a9870f1c2878469112951fe2c187d4a01b149c8064d639ac60f62a3cc00703ae4f74a04d1fb0806488a9eed0ed23f60f140038467015e110c8d1804328d21414a9a809100fe48b4213923d22aa09ec3338219262a22f445a8879112a09e4287851506be48d484b81b302ad4f360ab815b0186065a9e4c48b09a54e861ff92dea6ff271c0e8885a8793030c0a94061879a01841e44ad988d2530a56ac113027d2b463b9879a95971cac1824ab580e601bca2a4a838e8203cca6a4a6d8692561a512c6a70f8128261be95d69363078ca6048b1821204a2278c7332a1100a63938304803f0d1c38d8773074622c43cc4017802e007c2788a6d00522b2c36795e5136100a60148a8315a113c60148ad1002e10f421586ab0d36204c52b4029802e10f42158a090d362b5400f89b126fe29b4038835300521b64367881705962ad451284f10556578a014c3b907162b643ee8028a6ff1facaf286cf0051282600f801715961a5450493dd1361445e0548f4c954f0d4c1dc4a97ab5e1ba2541c017087a10ac4f4869b14af197499649e986b64c224e3c721060500a6014800693330d2c446c73b06191aae4048357261100a603780711ee602a4753401f8052005c21e842b0d3e1a8c50482e7144a01cc9a6947e802f01bc00f95c714da223488b801703c607c40fb81eb13d2266455a89c728f24f34087813f0b0203b4553825d00d62a5c5658a8305da137c50495dd1ce5005e88b888d003e295c00b802985da2b2a00bc06f0052005c11e86ab1ca14d5e0468f248d5700a400b8a09047a1aaa88bc01f2b8e29b49e482d9144a2b2c52b95eb0052005c504823d27ba4d5a446d5c714da01bc110888d053e579c16d8a08911b09a4110806f111a0a8c5044f819c2a398c0568ed0911b0a0c00f828504f6571c536806f27423b7477981e303e227a44cc888d00d60bcc54184071f01295e038940914da4e949bf8a2514ae445c1378a08a87f03ac09f540980e601bc88b8a09281207c40f58999138e063e075818ea81301bc72a828721d14e860378a3f850a398a446c07300e250fa355c2872189007e037801f0d560a82278c4f1150601ac4cc850109ea2232278c4fd09e222365689341152d1aae12e9409003f1aac55a8a092bda0974446801f050e4e8200fca090d562ad4af6825d2b8e007a446c6ab156a57b412e8a092b8e573c00fcab509062a0c56593dd14da075c1338269003e28fc19f82e700d628944cc821306e60e7c45588a712be25dc4468ad527322b443f795e98a02565e3909596ab9f01bc73882851da1007e00b801f2b9e57a4541806d09e2325c54b55ed94124f740378029002e01c49ab955d047a099414395cf1d0e57a42418a82ab8f571c50493dd13620bc456555eb80de0b8c15046ab8d56571e03782a104ba0a8aa04c06f05451aae5658a0927ba1aac4d84ac78ee64f3a4c1c3950fad1aae1788a0900de01c41738a250d56080410389e9138e023403b8e15050a097470046ab94da0dcc9ee81d713320d1435589e9073e229c4bb898328122b54446cac715b22234a3fc26f14ad2b1e1b980730fc253a413786a70d5a295c563838f28820924325870b0c5950261a2880b27324bb42e58ad115b21534a3f8a969307158c2c185c70b022b6455388af15aa4e6456887e509de571a457c7e10d5f1dbc3a346ab94da26641a2837327ba075c0cc8107011a08340ae86ab0d5e172c2b181ab10ce22bc1cf46af80e206242a78a971ece3c142518f608d57041c1a283730b2e260c3ed881110161ffc1d38ad115aa2b6445388a90e361dbc4bb8863123651fca808747034e1e6c3cc86af0d56145c2289408abd357a4ae98ad0abd314040358998abcf01bc9ab829f1411579603882d305b20b2c51253dd85ae0b6c51293dd14d9578e0388fa700de3b7c0549292abc325dc3e055df8eba1e6c48d895cab9f01bcae78e9aabbb0a0c143917ca7db1c6c9f655db8eee1d1a572c1a121512aee55d8ae4abb30d3439f82390621575e3bb856d0e8d574e39a95d2abab0d4418755d386a21da2ae8c3510e6a0c32ae7c0711ece57360548006a22f10f4215806f069a08c414d82a3061a0bb439f873b0d35066e0cd8f2b033a3e820cdc1a30336445aae5c5b31dc1572622a8078ab8f01bc03892951dc202a47d455c58e760c3aae1c1671c89234699988d0ab830f341e7958aa7b70d5c3fe93daab7f06bc0be93fd01020084211809cab7b0e4c0368119167a04ec122833aab770464a2c55b98e662c123e6c7cd037a1642adbc24904d90cd619a82c8ab6b01b408c82452b67) (q (ReplayFast.packedGroup 6 0x4a4c8e0916b2cc2085c01980e9021a4faaa54c3f512de142c88090a107f23b22939c47d00a2581a936c28b0cce5972850c3c5236a3aec93895f32c8e1134132845f08fa11fc8b1926d24e647ec33289332c1e52a48505667aa82236ab2ed65d0c4d5996290855ea2030fdc201850b236e02dc8805663816e441ab30c0410be247ec4378224acbf583c46d565385560a04b29565da83252fab2dc19d0a2e15da5bec51716fa516ab2cd3cf2caf2274415549f82da129ca4f56558a42055a905c50f0b3e482a285c50b12dd594ea21941923f5189e2f8828b0d05142e23c83f500ba0fbc313850b1af74b946bd94b6aca31accb27c2a7296d592605b8e62ac3702dc728526b85561aca4b7c96f08f2586c00350a1a1420614935561b880a586c05b91ba92df25bcb24564d9d9e101c764564987ea5924b23964b9d9e0fec75d564987ea10141fb8ec32c8f0144021940b2b7a4f824b7c3f500ba0fb41f796472c9225bc7688ecf050a0864333931d10de4c1ab24c3f5080a01741f783ed12de398405b8e8eac8f0fd4b23805d07de0fb405d896f008e39c2b23c3f5080a01741f783ed017625bc0238e78a7bb11649ee54658a425192a54c915295249b2b22cfeb094645aaaffc07100a2011c9f842f387120bca434c1972bfe064a02cc05910d1590e8b6842122dd59061418d1aac7f109c21c86a0ac7b017497281b5290d58ee3a8875300ba0fcab1cc1af02ad40ae22b869d20561a8ab1bd0e302e23f4ab1ac4652c6716e4242563180f24ee41eb562f8506459ab16c2bd0372026a429d41710a6509ab15c46508c64b126f6c59b0b6637b293fc40507ee49fab14c2831a6132c665884a7093a32ba658ccb10946372ab13d417277252b2b12c46508c24422b11cfdb0b5a3f62b10d1230b3644a2896d12d218e587e2f7961d8432358aaaacfd9282e4452309c75107e501a6a5b82bd25ca11e4a86805104d2099c309806907de0fb4384811b25d5184e1338269296e0af415c92e508f20f34a86805100e24fc405d95f707e61d443099554ac3710141fb9104a8870864a2154bd88ae52f2a07c423281d58662328484ac2f0a0c8615615850645aab09c28322e15846231960f8a2e2252a6cc50f0cd2536247dc47d00a223eab06c2ff05f60562240c4650901582e04e81bf290d582623e9607838a02723ddc17f035e1eec010809cac0b02d4003560380a23dca472c87b11c906ee23e81bb2859580626b8594abff030c0ad55fd884610c435155fb8e7e0c32afcc6fb0e16183a9e2d3e9278957de3a9811b067557be4718484abcf242446d547d88de51f2aedc7bf186555560288071262201a4aaa55d78e6e183aaa2c4a32a8956d6087813e9ac701046b1451182f614424b7c04312dd4d4601f9350921b11a448644ff88a213fa00fc7eb003d18fe28b863eaa83111caa04d6588ae3592a6ec34929b9514e38d9452a9fb118ca7e558788ca4832420c15f108125ae3a9896a9d4f113475355598896575a9bfc34326fd1f362e387ccaa5311b4a9454eb851a5562a37c34b29d551b638f946c92b30104a37405f80be25628fdc44d23f552ae01f94aa92d30bd44b4544b808a512a4e3c343138d22be1bb88aeaafb0df4aed462988ee18a2a7ac44f2af9154640585508c4b113431254f3868653d2a57c37d29e50b1623f82c4a95b114ca575479836652b2a10c44d28d60f6286fc45921bd505640393d4992f0d3c64b4677822619da9f2c75327c94e8e39893a2a81f10c435042798cd209e2a04c3cd087d4f7629092a2a72f4f7c1ec467f8a4205fc2ae4273870e0b3a045c08b04e514de29b867ea5fb143c2bb523f893a0fe481a523d8e7e182291cc045026e5082916d3970d89488e0d883ab0421176e2ed864725b9485e0c1940ea413057428251fb85164bf28d1c44308ca51bc8aad3df090910860b6842093df45544f7806ca2ab014c98850ed8b4a13142348576a0374c0c00583e690af10642518857266640d27b9c04528293a9e25186249af70e4c16449039206485a6bcc35d0ecd240ea0489031d4e47ec01d80a91ee602d48d1950d247e406c87684491af635e4133825704d209749f4923922aa4b942f79209212f18644b8501b920602cc7534903a3f6485c481901b007e579c84b80bd2b6a0fd4221922d02be4d44911523584f61164041522d8886240c80d95e7212e56d41fa80432b0e48b428a9417094e059c45d93192bde1512481d22323f6579c84b932f245a1454ada83f50896127400385ad120615140ae816327ba43b4a3c8f7311ba01447b295472469240eada83f512064c6499988e107ae0f540209155266e48f42f49239081e48242308484a873112ca1c5479916e56d41fa804300de35ec6bc90ed2b0e48b48fd941720364cf40c38423084a116ca3c807f247a3dcc98a8051099a16c48aa55ef8b5a488aadad5b521da57bc7b980ad242d57beada90ed2bde010c6bc80510176482400380b7234624c4a9a8269247e1b8491c8b092beb18645f955f380a2010c0408b2f084656f4a0555b5808635ec6bc95f328f202047b9842300a22cbca0584cd2b6957ce9119469245a001c2d684452bce425c28a95ef02ba061c80d84a10a8a240c999941723f557c62508544aae355c4a2d55efa446485c0218d7907fa1024904923901763dcc13480af2345) (ReplayFast.packedGroup 6 0x1094a8154a988860f14a549315008217c4999942111be1994b0391e2a95344f48a190652c0e1994b2f528388c2118c8dc513f8be217a489f526b890a581c893c5b523ad448669a9672a0c3117c230846327c222049414d038462566243fc4cd039e502a0a3d2df0006110c285814710fe441c2308d03224e446c2d08265218a01040ef9121093a45541eb4d039a062f5623e8b1187d20164a2c487f8a16000c96f814708862c4405b91bd23c216a413291410082474c262887f03ce048c802932f23b6127405f487f98662f5443f4c33807e128c43f4bd5a00a127499791da977f010c02894a916f706049f9933a9623051c23e83e900b202dc6aa945885635514a0b92ae83bf010c22c8185853a020a0a3c44303be22d499992f92606237cb30912b220e1184242964f224e166c8908459265e14147f0815d030a418428b80bd028e06642b594a5299a44ba0efc44300a20f145df940b294a026c22f847d0dca0a9c0ef912b220e44bc8938619161209145bd82c90cd20e5415885711865077ea5286e5161202dc8de91e523d218645f98b7b00d6077c5884bbf8886014403881992cc2340c86b912b220e256423090c52cf244bc37286192c9e449c12a8b0904c24a745f9906100d649ac08a943907120e4c5ea82d9177d49ae02196492cee2504935564f9a0611f4b2756799a0611fcb2756778a2e010c221890110aa59dc7f0932f01f203fc890815d0932166c2a25677a82e02f48909675828e11649045661acc202dc8de567388fa0fa402c9438ace30104a395661acc21b9405b91e523d218642088b0917e5598623f80b71aaa593e2089646ac9308bc1188033084a020aa28c0450266030407d543984c2095419d5339854e4f7296fce81016e3952600c10f06750c261848c0098974c0c96f4bd18266030408e4881854e33b2001c0510a1601c41e684790006312c02193e127e202ec2079339233e11e49f0940b00a20f34038804327e202ec20793390c1a110c05b911b218a44ac02085ef12e20f6430a88bd11764ccc1f988791052211446f86452a8e449ca1b858120c22f442d6850109e6448422c932f0a0a3f840ae888097a343141538485048a09b41a9841d17a20b6ca5f5339854e4ce4a1c9577216550e615380432c92593cabb85bb0bd2110cb3088bd11764ccc2c9931911be121420d9439083a5142a1cc07f0106057422c943922755986221954507aa3f9424e932f2275593e153957722715926153913f2aef4c5445e887927bb199c14294bea67302dc1538443267233b62f48ceca6730a9c93690c299db199c140964f000a5082625cced000611e4028850b2672394c734931527ba3a3ca7d840f07de185462553dda62a4ccc46f88bd0b26110c74485bb090a10744aa931ca673142c00180b726714efe9ef9314a67339447ecd315008217c494888bc96171994a1046c191ba22dc0e3d545262a387a001c4790886014428593bf28164f840cc8fd9038e474c86b86c1200a4cbcb2491db210a127428a816300051b062dd819908f2110c038803f2a8a128c0918841266621fc84288df09820714b0c83f323c247a4360842127ba476a0e3c479079a57fca0584cd038e11e4a0593e11fb25984b24932f079a57fcb23840f099a55dc2e681cf064a04cc1db93391fba2c2c0f88bd2ac930f34aff804700e25922b30c479281606641e695ff2c8e103c0239661286e59c486a8fd120ae199c2f4803f10a6508491a90d0ace3011cb388ff7108241dab38d1d11ffe41fc33385e9007e214ca109235239959862219661219e434c7e8966faa8e4f7caa2566188860f14b3096692cdb5514b35d33311be551c8cd5669a006551c33388dd11b61584b08900126423efab30c44323a2473c7ff9607007e597646e88b72add3f667ec80b721d159469ef95469fb311e41e695ff281613347ec81c784aa071ab27cd5f283203727ecc47928160f34aff9647081e011c0388fd9016e4ce4b24c0c300c252a299cc479099a502c1e695ff2c8e103c023844300a201c40e7811b022a0fcc019822f0c2a512c24c90e70bd24ce41ea5577879a57fc23c80510dca1af404f83f32952046c0e74fdd8b52447a7ecc443016e3f6445e93330b26237c7ee95471abe44927eecd5f22313f662218fd92a8a3f747ef9547126a357a7ecd1192aee3f629dfd3bf1d0158ee24c83d49173103c13588b907dd581e23185a909094efe9df9648a88b0e3416441c7838e5112a54c261253949ae334926aa77f0f34aff8047295222f49df95f3881e02ea9dfd3bf2ade00146af8933263e593c06e54a9a952103c02383cd2bfe02eaa15c0710306485c0618101037e070ca1554a98b26357c9dfc0b71cc14c0623c963a8a17142c3a8875307ea01441f893011b3a0fe46da53018ea61d441fa805107e20fdc67780b71a7d4a46145908aa3f70a0498051019b360fec6de50a182be4efa845c86d058133b673180b71d21312e45e894718963a4c23286652ca1312e45e8593016e39948fd8e508a17142c6258c6700e2014402193f1079a366c1fc8db298970fdc6258d3d016e33b2625c05100e20f349f8804318ae02dc625496f85561ad210ec0c3009601c421284270066422c10e929c8a174404285896f07ea01c402890a107f252a402195f32c8e01b41328423085a11fc041827b2522))))) (q (q (q (ReplayFast.packedGroup 6 0x1b06221965b16f61b04aa34b7b9dbe2dec7395555aaf2183422182a5182e2e3420894b7054e5552b3fc41d08c6597c73b414784ca051ab11ced90b723bc25b6ca83061e1cec2ad41478006533ca26811f16da3a8c0a387150e021c4caff8c6b187e31d425d8609094617a454c4b6d88864c046328c4118e6588c63641478006513409a805104c2011c75194cf291e1b94b3e84d90822051c5f2825528724fa404d8b6d072a15cc5fd567d80e20f3423c94b725ca06e49f4950304a259ee9f283f2a89b01441308047289a0f3423c930125ca0954aff81b92789599e2218c5118e2599c63756798b364552b3ac24504d959a62218e791dca3bacb33d3150b36118c8aa5661870e0ee280dd01b1169596e73b8b7b1ddd051ea678c731c5e3b046388eeb007e523c0a38eeeac93011c028813704aa0984a2693e925c9591e0608032ac43536445a5559902e0ef2a15c38b0fad0136026942aa97319942f88285284152a62cd850f2a39235e801960f1f7d146628c88d6a6a321e499c94b699eb131467a530b8a2e15e296fc66705021a126e4c6650d09341629b83d48cf7107c45b890107aa19ec2a1478983021e22285c92912c5000e28580031a0a37146a18dc91fb234726e4cdc5261637246a182ab25bd4c2e6a18dc52a1e0a9c96fcced04ca3702682c0030a1634dc682930b016e341c332965f19c60aac67692dea617110ca8782a7016e49b46768ce325bf09946804d05816e3412904c7b91035442698a88bd10f211f499c93e086130f34208413b82760c22831c5172972596a67ac12318652f5605e815f26a1051e30c85e9089a25c208ac5e9089a00fc1ec80df917a164c6af40038006001a06ec19d1081000e285800325be051c06f80dd2191043628a954081bb037c22183c501ba0434b128bd5022a442483192092182431c67a95470cca4c8446e8561217d482622193152cbe4ccc33288df2a8e44a2831c2a7023e110c1e2847d286e502c0cc9063265e49b48639055217e16b428a9121acce1212831d121262a597c45a841f0cca4be48318fe310a602f4b3a9122a24341547e7803f2a8a128c42980bd117642fc422845924120362884cbd52c4a110c02883c5165e4f8404d815d08fa043c884813f265e060467a93152cbe22ec3329319225255648915109821e047c22183210276073c9909109262a597c45d8665263244a489195231fc5442622190b92182588c7e74cf5a182431c119905497ab42f488e8b7b8cca597a119c665043b583c0b1c8db2a8d0456028804300da104412c810d01ba0454b3d82c8822b010cb3c93e0821b037406f844308fe543ca52809f099a0a9c0cc810d023e043c08a833b027644840e2926d217243047e79623217904569368ce0821b077ca52819908fe13340b1809f00860144038806d0cc209ac08685cd043a08cc08a8b7b043e00cc212818496f71c4437e84b510ff0c34a2542338086073c5bd833a843b077ca528199013e448425b81bf253a13644a78cf4821b010c0ef943717aa448417f82f90e2a1c04074c4b501fd037606f8043088601441e2944d2c8e58940869109008608cc153805100e20cd409f932f043a108c2168505010603a413d82170cce037210ec051099a21fc164818106560874282433586620cd2884c3e928610436b128043088601441e28071165e4f8404d8423085a11f4087808304f6043409f932f01d2085c333910901bb0374a24887910e6238c4a084852c42447c2b386b4a2130aac875410d821e589408f804308860c8409d81cf26420534a548033042e4c2c884911d225258840868fe2ac8f09940b156238b420432340c8bd0b261a02aaac66723f650844998005263e0372a54c44310ea21e499988e32aaa5514b11848482c7543c153847f0822058cb23544d80da49ae13284109ac717c46b1512183be199cb2f8fcf20aa214c85f4fff87120eda587c5f10bd2430a125d1552629058e6768cfe821b131461940df961e02dc22183c501be043494182652cfa058c125926b11ba236c45b9315227a44ec8a1850f2a81092e02184592642020c13d94a882c7010c02880712a1e529408781cf02c60604061813b2c9108ce191944c82c7110c1e2813f0642073c990926b11ba22dc0b195452cd1058e8e78fff08424732086c0b7161e037c021805100e211f4a1b83e900b2502c9f0819904ca08cc086932f054e0b24333824b02c609ec03f8083084a03a20b1c443078a058c02085f12841058e89a90652276118428a8163107904360ef810c977f17c458542338086014404f81df021a04ecb30833a821b110c11985bb021a118424288dd116e4c54aa28fe4846741fc8e688531ffd043683d88411ff5037e02180510822448406f860d2a6e44fca8786e517dd037e1ac804300a201c45df8423085a1414041823301be043409f4bbf84aa010c02884cd281604640e78bbf16794486021805108fa4f848909536961f02dc021805100da2c3c2085661a7e60612587c051008601b432c82592b5e0994038967717aa59f4a2c8b0f294a5982587d283088606fcb3f93150be24ccc58788df03e61212b3fd283227a44e489a90650b52581c26288db11fa596ab3ec0432cf71334b3cc423030959de9f88d0b2ce717c456756618592026ab2fc0410be20a2ca10564faa8a505c8bb56498a0a) (ReplayFast.packedGroup 6 0x11fc6edd3392645375e0bf96549ba706242ad4dd18332026a6e6c4692c1d369e17c80fe9b4b17c42f491709b433554a2c91e496f71cdc308484d88ca2dea256c129109a12b26b0c34b0675342e6a68cc30272329266ecd0d1a16523a66bc0b50005335628b95dc99a3017423c83ef196752dc1288d7a8c87190cadf4c5788fe255e0d7940c8007000c0034147807e528209ec5c50a36255a002c0510135000e0018147000a010c20183f7299e04f41fa95bf280e315c03880511ee632cc1e693f1017532ce22183c524ee49d493e90a3205e166c08688ff0015315e1fa92571ba202ea483c00b120e509a5bdc6650d6504f61fb840307ea010c02894a500da04f40fc850527e6523c05d8da0843b118c22183c504392bee2328461237d24ee2cd8905a82e24140054643802a00640d7817d2bc90ac6abb913c8467584445a401f8cce5842005c515094e059c2a240058006051c00f82b108860f14a67804328d256fc002800b0466110c1e288810cf6236c83f810d23a908ce8e7908323c616b408685e6801747348eb962b210208cc8ee4005808656fc002800a8bcf11942f34005a99e2bec002849d0b5a199c140965f0c86119448a893b1bd657cc967464395f6533c22183c50c8612145bd88dd0a2a22dc8388cd5282e59247e54005a56e42a423282ab0a2a0012005c0432b7e51a466b94cf2c56110c1e28cb30016551c46e88b7262a551462b906f19a259247e4400b878a110c65994cf2c5601449588dcb214e199428b82812ca60aacb08821b289245dc46d88c31282002ca268261090a51c409a967d0ad20f9c93a4cd7a8d2533c96286652cbe460413296848563007c02195bf28d20ac21b0d3df2a290ac6a678443078a0d8466b859b08c6110c2428443078a237446d88b729b20ac495f8df71bf2414c24e96492a2a01048c74cd7a15e4b4495a851508ca16b4334852886c34abc96192cb215658ac28b86691ac2551a00fc01f06c2467a669c2a72aed2dee22183c52a390d86162809f294a06d4114946915f6352c6a4945923b108a6a678d4f1a9a26a4a2c944d23be24f489e401f8452007a002c2810cce110c1e2821b112a512446e8933116a0014242968b25bd08a61628443078a51a4a5295b1036a08a42318afb06c232cca2c8dcb16f63342659c4631b9a2dec6694afb88c6110c1e294a8907b546c4404361aa1e0a9ca34836119da37621b0d4692a1e0a9c6ed809f058a26a4a2684432d0508a6a5281b52a1e0a9ca6782c5045211841b094fb1b4e3694a2c4361883a597c02194cf00a24184b4093012cfa0984676918684530b1402894cf008651a4a8782a7294a06d411481992b62110c1e283610c8651649f98cd50502141428a815d1079190e66b8dcf0a2a086c2d695ec86c30b1404f8051299e010ca34950f054e52940da8229033256c422183c52d0242b4429851506c21044980967d13520d4ca8e85970b5a08540c3904286c3533c028809f058a3dcc0368cb3135108a66eb8dd528b24b0200fc051008651a4a8794a52b6206640da8cdd003d052e0c38228803f4b242218de90b36118c162848511ba236c45b88fd05624bf46e9801f29f636bca2c401f888637a423192c90b36121446e88b70562236c47e92fd1ba61304471882910aa24042878051299e027c162847f03ae01c481983cd260259f41f986291352098430a86bd043e00cc1a980b9003e0104b2d9515093a4aea00fd18b20ea45f4321814b093a13bc1b08543003e2bea819c051206610447b94dd380a2027c16283df098a374c822833b1ee65a3613584109bd3533c04f82c51bd226a419d944d231209acb0e92cca593027c1628ddf13520ceca26918504d6596c964492d925a19028eccd4b1a924764a1c893d22755a2e29d9514ad13145c41d568780021762b42d2c505564b026edcced1bb55a0e676926d230542b667690acad0333b46f2493d808224f2960cced258159fe15596698cd2599e10c94489bbb1264a8a4cdd99ba37749f98853267a32e2b2dc4432c3b17bc13e961c828f000c0a38403080a0fdc6368c6b1db63af4abcd2e52aab06e4748c1b528b1315e28b821a828f051c7448e910006533c7468c570cf63a2a986c26b291d315e0a38003299e3a342318e891d22315c62c8443261a3a4c33295472aaa237473488b72c92551471055559d2201042f8895528414c36a678e8d18ae31641e2847f291e1eec1308e3b1cd2199c28b88d1262930663ca92de8cf712742d68443078a551c46e867b0ac12deeaa385172a352206231930c8d831fdc16641c7835e54aa0a3c44300060f1402894cf1d461b040a396672cfe071c7b98137008a3064440826b04b2523c9f4965b16f61444aa388dd11b622dc98a8e751c72043473e4881acd2104444094b6838f110caaa81c72ca255e2b3cc8df2a8d051e001944d026e051aabcc4431dc638bc2d69155282d55562218e2b1db23b5ca28d679282d1b067518003299e014436081891ee604dc022944d1832514417f82f901f130663a98327066e1be4382930118ca31cc62a8c6d04da184426285f10cbe3062a28c0030d8204dca2680511ee6062475194cf2aaa09ac12c840f27d2026c106838728b22f449e494508d833a8c00194cf00a2110c0a386c108fe4c8c1539579038e4ccc46f954724da39daabcd26d1ce5)) (q (ReplayFast.packedGroup 6 0x9a4a86803b050e40cc33382330f2e463281ec6f90e061d3c90447798ef253dc58186fb0fb140e63328796a06f14b421f50338cca00ec80dcaf7284140164389442a007186442648578a2e215a7e5c0691a153e162028f4780d2376a6f4cd251a4e4f12606c7bf1819372620183f724f936fe333941c9b7758d49ef81469b6b0cbc3194da18b4e12126abc44f295a4ee4a554d45910a4eb266ec5f10bd24632653c7951b9104860038ca70806101466e8ca7024202a4a7d88d6824309740038ca7050e048433c807504d21b8415184050cf218345cf85f1229d33760548fa287e3015c1f84cd784d257347b64b83a976505a5bfc4fb0ebd2bde2f885e9229d1a1e78d81651e111a0e341841d09091a0620f85428a7353b498a9644856b17c4340931484534ccc46f9634824309a46538121051e08a4202840704ba45aa114c25d22f6100c8b84121994e09a466b8121080a001a090c2290dae0ed43ed844f024204dc12e8d57015245c4954928f207a1994a358ea682430fd40eb82d30cf2097417682e70c1a355c5bf8b8315ee0dcc1a283a7015222ac6dd8dbf2552342c94782b500ae22447b98121207908a629c8407080a17a41da83f504ba342c8b58db31b6a015c7b990370452351409a94f726221f2c1cb92930422199466e4229a06e00ec22783c50b8e1724946928b0d0e11c4a568171094e08a26a2c26704ae015c1da803b089e085437b94f702ba351403c9293107219942c9931c8a73097401d844f078a368409b8d570a720ed412e8da1026e04d401d844f198a02a48b88dbd251e40f475388bf282601e4988815d02ca488c8524da19b42376e685840307ee49e26d0c3f504ba355c01d844f078a015c7b98da10a73171c2e480a922e24a3c81e929f25321a1c2518471295a05c4114c2290a7136861fa80571ee6355c1338257076a00ec22794f7042a1bdc0ae8d4500f220e441a8593266636848b8928f1d4e40f26d0c40325fe4af26abc5f12a7636926a2c39708ee1f241f6811b09aa1c54afb4d0b9a16101c1fd92689a174a3c1fc926e99bb057497b4cd784d2329c66b8405080e3e4266bcf9708063e8a662c74d0e9e2082653d5cd050e097401d844f0cf209a4ac083d9117a21b482282c11e8d30ce10a810f04212e563328533ac3214ccaa046878c4a4fec3434955894e40da343d28b1d4e40e229cc8bd116a22fc2c9889528261a1c29c807891af20dc7c883f91f0920de20183f71f0d1eee48e8b3b103d0f2e09b9352846717c498a908b117908a620f8837263220d4999844d0795087601d85570aba12640ae96308307060cb324003800601d466b821d045245044aa821d19ae000c22791c9046640148e984032a8a22fca0980b321ae22f443c8229228200ecb13807923b605948428051035e1eec04d847f054e510c8f44233843a335c1149141000601d44aa9043043a335c114914123a647242018d551aae000c227823308fe0b1404f93c5064a587c6d04233a086087466b82292282474c8e484030006113c8f480511ee6533c8f085a10466103c8f2967105634f7cb0c4233843a335c82191c90006533c8f08045026e01447b991e908ca08a48a08d551aae113c1e2841104b209ac9f4809b0a220a9c84285172cd108a68218cd7043a474c8e484030006113ca67944d2066478408f8135200a16846198fcb098a46f210eccd70006113c10e91c1045244e42f8828f00a208cc1fa840507ee47448db847929f60fbc8ea861508ca19943418933121252243594233851e17c4028803b16164c548ea88bd08fe21e46ed422980060a1c66b821d238208a420282328453087466b80030452351c6a2803b1bf247543328797046709948e84229a38202cc867421d99ae000c003821d04520a1c6f48403089e00ec02894cf11ae11fca069323035e0a9c15882332a8a22f445f8879282601e40b293dd20c908ce1e28fe51f7e4c54333823291af37a4a678403089e00ecb368fe5177e401a114c003050e2e5410e800719ae000c11488d715f74b940da8fca8453027c162847f089e533ca26940d026a06640d782291a1637e46628139194d235e0038cd715f6000c10e8b950806113ca67966b0cce100c22783c52a8a40d466e8499093a237446d900127b2086c46b86850a1a1eec0bf878f0846157a66ed54720052e560018cd7000e08741438403089e00ec0598fd12a8a22fc999941311be01e4aa3815d02ca434c4739056843b000c143800319ae001c83090710806113c01d807500e2014402294cf1ee604dc10e83cd26024b94a5b840f27e20914306913f27d20f641a6835b117e504c03c815d01f24f9414f8af7172a2e8210ec00319ae001c8309071026e01447b994cf008a113c01d807508221964ad7826b0cc2096410e847f19ba50342f8829f036a2bdc5d084d9172b13bc5ca421da99e4a0c201821d2286478c8df93151ac6131480d421d826e533c0228051080601c43328b0b2cee17c4686913d27d2144410e9064a0e337a4147906f816642ca6f4c40300a200ec05990b30be24c5445e8879161637a486c5061a066410e00380030166410a822c6670f2d410e66b90c8a06704dca264bd197a221fe26986ff091621fa817c16529b654827e5c05104c2011ca6783cd260257fcb3e4cd799ae001a6fcc261291d37de332931c9bd3) (q (ReplayFast.packedGroup 6 0xf5c6718e2d093a38aa671d41719c521c642e8d1110e211942378ecc9a2339947198ee708423bba438c3c510e238b471782190cd2526a438cd111dc619a4a5f8871282d34461e282190cd252fca2488750a1e4ccc671c1471dad19ce42b95350132217423e867310812176221844b1d9521067288e1f1cea108473b4673aa1a215ca9a847908fa37d46888269200a22f443c8f8510ae54d423e84791bea09a4a8682191a22117c028809b1cce066469886731c5e397c4208ed88ce719a41e2851729b6236445a885d0ce6516c711409984ba02641edc443000d03762f78ec9007e128c2628ce307b5026606e953510ae0144a8680991ca239f470f8e7119ea02740e28e770b52586446e88b7028e39ca67ad53510ae387c728847908fa39bc73b85a919ea54d4739409981ba148422b953510ae0144a86807101324f8404e82a7038a09a482a505face24ccc46f9606a0ab401445e8879288652fc7698d110cc65022802c04107ae59c471884a31db5344676f8d111cc919ce70e81471cb5026623c82690432037402884111cce026400c80c727d5026615e8457013224741b495f90ce60b8cafe4e67aa6a215c028809b038606fc71b4df59bea396271bd20f18ea31dc9884df59c523aec7668ec91bcb169467a4d119c663bbc6f28ec481bb54d442b805101ba02740cc8d111ca238e470f88411ce53446028809d03324f84153953510ae344420a84170886390c72c8e29214237cea2b94be9a2334449f04de7a886379c7324d1184d234426f4c46508c63bba688d50d10ae54d41538d109bcf3b7c4208e329bcb16ec67a45bd890a3794b0385bd1de137967338da11cbd34ce7758e3128b63982698c0411c82392c71b8e4d1c92390c693c5a92345037642b953508fa03742218d2504d2349a688cd110bde3a82688c0411a220f62693c8572a6a03742218219241e3a82692ce511c72387c5ea8e7281bb3b247218e591c5203747664d1fa8863932688c8bd10f2510c7524cdb82ca4232429d06d10a645da66cc069082132de1da85c90429328e0b5816f2021215e42b806928ed177621693f7281e1cdc30787050bba591c19d4be3abf6223434e4bcb8a36115c22785c3237d0266217809902b5239e86285ef225e425c8834857908a01d4028950d04ba09a447394cf2c5a3dcc0348bcb04f6099c12b8b0919b20b9c1728be3196e01b400c8cdb1606344442b809d041a084c12d940f0aa6065242bc19901324fa46f48d1f1946215c6604d1185062f2a66dd62905062fcc30c8d16996f01440388067196e26a454493f0996f0a0c6884be3908a09a44738bcb19b20b9c12b826704f601a4028962d299e097482290c7196e01b400c8be326224fa49e2811d09a61bfc388860f27ee422a66cc84511ce2f2c0288f73299e097404d8199035e3364acd82831a3e328c66088571a4d33661418d0e996f431c4d48be3850634a25e5c26911ce21147ef8bca9607071c0d7809d042610bc2e58cbf02b61bec3c085f71606206a5e5d50d00a23dcca67825d108a113c01d83c5013606bc5e58cb717c6566a65bc1af089e00ec1e2961f194634cc660918f1a4d2f2e028809b035e533ca868bcb196e566a65fc36902b532de6f38cdb1bea463c65b4be3ac3e32846988d25231e32fa5e5ccd9196a37cc8c78de491cf09a412e88452a1a239c802806916120b9c82f80b32a1a211412e826911ce0af4802806916120b9c82f905505ca099cb209615050645d468e916311f64c4430c916f179613140f18be302362daa863c2831a55417eb0b8283218e57d485c50558166584a802c8e7108a3f7e17382df172133fe099806c99c34014b3848e784ba239c00380b32281239e00380b3000e014404d8199264611f422f94b704d20974422844f078a54341338257161244b4670814111ce011408c84d9039e0e5c67f961f2172430496a90bc99ff441489291192186145c2628669043251245f186ad17cd239e2278cff2c3e239a67fd1252232215c7ef4ce3916a4c0ca664ce199fe587c6718ce1253a415267fcd0119fe4a7482f51bf8f5a08728c7c669205d3d1e147866525ed096e143825a908b21141348f469b3f0fdc2018d9ea31b056c0ca4fcb9f9610141fd828322c53f2eb0983f72c5d211631a84051f95096e141915084a7096c129833a81b34d04411400ba82e22ec98c8845094e214c05e800b0332567406c502b87b20f5c2f284992055462e1419626a28702a40528fd6849f540c127833aa2830a0c85a50a7ab9a429a89fc0a9014a444289ed3d50d5608523dac77b0e5e1ed2880c9030b7a169c87250d788ae519490b838f0ce70da448e86730d3542be3d685c9103d42b621c855ea1570974a8c50a7a08a3dba852c2a7297d428e1418f38a1170a0c8c55085881e0fb2841c283218914d629a8894a1031e8c38b47078e0e12d283fc4730a2e068ca985045800e02cc143803b208a09a409090e6a0e302a479a5033816640ca830c38b0d9140ce0548f2485770aec8194da785fe369a473cfcf217a113c01d9545117e4ccca0988df00f2551c0ae81652182239c82a50438b724552819c2bf06751bd698487670e66157a0c1d21728ca1bd40c14d6185f235827c2c2a7288508ce403810282430484134823300d23e126d4d101080a0fdc6d44f859f0a342a119c25d0242) (ReplayFast.packedGroup 6 0x377c0058cde977f32ec65c833a967b11f402c4943a59a19cc961484181ba010c028826907b61c1466c8b3c8e0b010c028809d0b7b108c16f808287b70144a5b809b08222cf206ec0dd07b6215ca868ed30b7a01a467145bdaa1a215ca678eef01323be422683c500a24c5445a8cd3013606bc00f8e4c87b7215ca8680dd1da60f6c2018ede87b7543442b80dd1cca026477c844d262a4ccc46f960722123bba06ec09929ea0374138826907b6533c04c88571da23bb477996712666237caa38edc87b7010404c885700d209a468f83db1da23aec76785f1212d0f6e42b806904d2347c13380410b7a11f402c83db1a223f7a2eec5ef12e116f642b806904d2347c04c82710863398c776905f1de50b8e0208bbe84e30104a5c40dd8132215c06e8e291da23b2475383f9117a4d4475d40dd8132215c02883f708063af423c94b7054e037208cd547090a16ec72f40dd87ea0fdc2018ebd1dba0fbc9ee86151292213204cc85700a201c4a9a80992c5a0374138825d18aa31441338257023109c642b80dd086209c422182e2886354d42de42e3aa6a418a158c2e3013909c613480dd0132533ca9a88570862097470f8e771ce639c4aa285a105610376028809901ba01a40a4d4771ee50466acd8df5278903761108051013258b4a67953510ae0f14a86826704ae01a41348d1f0bba03747198ed318fe31f47778ef51c9a02f4221959b13524fa4b38851705ca22d410c820d25f25844907815d04e2052206ec099044217741348069299e54d442b80dd02311776134825704ce0144b1681af013a026c16f82e705c64fdca0782ff018e1cdc19d87050c1d037668f84432a9a0374714411984d201a442b953500a20264b1694cf2a1a347c802933311be22d448a83c50bba19a442081192c22588c24248418dba0ed43bc85972c3110c6a9a885700d2347a171c431085e108c028962d035e026c0ad8cbf2bf21e04afe82e30d35177668f83c51d763b3c7668e430cd2373445a967085e73124622833a8233393c70d8dbb1c89026608c806901324f84153953510ae0f14028950d04ba099c1348e7d18aa31447378e711cf2582c47d86690c32110c71c8cd51ced0466179806901324f84a9a826704d20b9c20881188b570f4421284370d42575c34f41199b920104110804500d24f8415c8051013a215c1e281191cce41547ef8669088611942f7967112e222d45448619112a379c72083db0a2e3b02179d53510ae0bcc2d5825d1ce2100c73945ab85e654d442b85dd211616aa2eec2f32a6a215c2ded50d04ba39f22d5c2f32a6a215c12e8e731c3e39c472885bb056255121edcc6518c623ea179c85701324f8415e82f300b254d462e8c5b26210bce1ed80072a6a215ca868ea52a1a215ca9a809927c20a9c13480691a160bcc17382e5057a342c80287792666165c46f961885e737a44208ef50b7a07169ef96708133026413d953510ae0144a86845f08f211f40e28dc904d216ac12e8e7d1ce2394473b82f30886581c36e82e711c6236c04d894711fa06644a145ab838a09a412b826700a201c4216804527e254d46e4847d08f2117c04c827b10ae543411082f30dba0b9c04d81990b56010469981990b7a237446d88b711fa59c47308c771dea3bac77b85a9253a1efc9858d3085e7095c133805100e210b402293f10bba0af4179809a838b11e4a9a885704d2347c12e8dd1038a33d47384dd184d211e4a868b0908fa117c04c827b2a6a215c028844310ba55347698ebb0c32423436e82e71ba216aa846cecd1da6503c3d68ed52726576a0e2c04110ae54d423c82691a3e54340e28d339da63b3c75d8d118bde425a0e2c04110ae54d423c82691a3e11f422f809904f6543469993f7281e07142f28d1107b21eb499988df0b7934ce12b826710ae54d423c82691a3e11f422f80512a1a1b7417385bd0136237442a88b72ce231d463b8d33253a34c20e2c04110ae54d423c82691a3e11f422f809904f64fdca0785e507b222d499988df038a1eb42de41c5878a0712845c44320c7097473840dd9d76037476648418b7a237447188b7128e59c477595251ded071642094d90389250e73c8e6f1ca239dc73f86190b521efc83145ab882a105c221954d1cb23b4c75d8ecd1daa18643df85ab12861ac2831c6b1083e15e27efc05118ea31dca43409981324f84a9a8dc900d209a42088fdea0ab4f8415e950d18fe31f49884e67a7c20af46348c67262138de02094f12885379e03893f101864a740198705043d0266a9a80991b92379c028807105720af46fac045085a4fc412e826704d20b7c17385dc9bcf09a4028809b01320114034953510ae5434208825d0232379c73e8ed31dea110cb0f4de788fa1364a868b0904ba104442b8df51bce39e47378e7725aa39ca6fac411088655347648ecd25aa3aea6f3c47d08be215c1e282191c6e483c0e18eeb1cc23b3c7618edb1c9616a43348ddb898a418a1eed33307b9372642b82692c9a349e20284031db5347eb258d0b87ee10147614099908a0262671cdc91da521c668584051bb5026612e80988bcf53642f348418082397c7718ec11dd619ce2da91a2838b010472e8ebf1a4e3b9204cc8572a6a026442e80512a1a19cc9f0809d054e21c469281c5108121c60cc885d008221c40e28ce3117a21e46f38d1e99c7)))) (q (q (ReplayFast.packedGroup 6 0x3ab2209c09900a24c8c23e8eb11d5218641ff83c71cae119447388dd11c6236c4a39303299a19a45a2856f0d6109c60b5809904d209c4028809b03324c8c23e8449013202cc7ea90f70272416c0e1c1c3037e4c42138c2a710a609c405990ee84e3119430c88e482d702640a4827104d20144a86807124a23aac878901f02d621041e6847925ca52dc0cc82a70572510c43b887910b2243c41c94ad00f2492c20984150882428484d96090a42493421f86710c5a0fcc26092490b4a15da420c0991d5643c480f82690292490448b809900a24c8c23e924d01360664927816b180a210420a924901b7131487680db2999210604c924f00f220cc98188412999245e04c924f248218642358909854e239633495a12885210626292488e132314b3c4271813209c42f3c285050e39b22b2ceb3051e457a138c09904d21c24138885311ca111c33285eb25fe24cc98f85e684e302641348709088e159423e93e1054e210442985eb25fe24cc98f8909200609c22b2c44710a6159497f85eb11cb14e47364565888e119449985932606238c47288e721de0f1c1ff95412c3218642b283e491cf581c1ff80b31d5123967588857816643da429ceb3108b02cc87c4841829219948af8e6d216e3fa48ab845502d611ac30c80792a5a1aca384d24f1d5643c48ac901f0bd605ac7a34673aae2551a320c6730c8242641fe909c8c8319cc32090688ce705948178079078e20e443c82708c834274a2188e52a8d179e85294b68bb3026474a4539816642da218c5d3185109c6a21915682930464712803d1cd9046601c80371fd1037605990db0133097406e950d023209c4422814922a6010413480dd023209c442281490132543491d8cdd197109c60228187165e0b7c03f414981ba0114034809900a25434038814904d2183413884310bb2347429c45d98e1234a468b93f10bd2190229cc43102320524134827101ba4cbc034826711f611341e28da522e245b48b1916f0c3253644964431823205241348271089a0374997806900a21194133843108fa0164b0489710002343ca438cc11a56346469185150bb110c621884650cca11341e285390bd2179c2da848511ba4f6445b8d050435179e22690b921822df428796868a73461c861856111ba581a218c44d230642fc8b291810bd2186429c4149823203749978099078a099c0a48d2f1a5a4614862917311f611142da85e72311052613480dd00d2543458482670132183408c932f008a0f140288071108205246e2929b254e23ec22596712c424a820a4c07100a2026406e8069008a09a4306950d161221040208119265e05242188df11b5e19cc6ef48419bde36b49f885ef0c83186456444318886099c06e932f00d202641e288fb08624a1494492812c4259c2218c26711f6010406e932f0132250c02080990b52468c91b41498886239c89541199b92215ca86811918fa31fc04c8ef91cfa0144669809b2962543442b811900a239f404c8ef919a64c8c23e8eef1da64c5499988df089a581c73241198232037403480510291046604c94f51b9201a442b8269023239c47688ecf1b4a3aec0209096823309a4133809929ea37240348857023210c462a8c511cde394473c88fb0c3217a473b85398c82581c48b88de88633724138411984d2099c04c94f51b92215c73d8c7918f623ec21840dd84ba543406e85390232454a29cc25d00d209a429c917107f6458a29cc3f7080a459a08cc25d01ba3f9c04c80dd0232533c42094690c86214c13485388b7b095c133804300a258b419683392b3616f49e24539807e11341e2893b0a7245b4b10916e927711341e284652c9e24ec45e88b52666461c8c0859311be17a45ca493b8cca11341e2964f2cde22d4b07906c90a745cc7fa918920ea24ec8c2484184ba046406e88571c3e39c4a6788571cee026473d844d2cde39ca08cc0dd01320464420825d22e642ec7f5844d10a641ac5ea916a90a750dc99096429083046402180dd078a014422182691082199412e88531f9e3fcc5df8ff12c123ef47f685bb2c32237446d93d9021a4c7491a8fee977f581c46e88db0ac23112429c04300a22efc23e96092816066442990b492e34f84021805104ce0b7c041914f27e62bdca4389710c323462429c03f088632ecab79039266609ec46f80832c3211642dd8852997745ec5ea9072977f19942328bbe96fb2c3c85c90972185210606e8099108209747fa48418232037412e84650886026402890c50cd22df48c4960910812df61e2842116fa46149909074988b536c7f793211f792efe22183c5177e45e485e842116fa45dc990906c977f110caa2933311be1214aa385bb218121068be90c517aa41d208cc00710ae388c028885701ba0264a7a884104d20464b04825d1a49046601f846502323b6472d8edb2cba581a08cd5452666237c08c48418132037442b825d1cf5037604c950d0082037442094cf28d2190c4228bbf188a17c465cd315117a21b4624c28505813116955905325964b44858893b888624ea5dfc271000e09a442080dd08862efc03482b9008651a4028962d299e010404c826705ce0b9416f808308464fcc9e2874d1be236bc6ef903d1bda468a5dfc0dd1082190ca3480512c5a010c020809900e22cbc991809b02ba07ec21681b527e2099c12b959b177e) (q (ReplayFast.packedGroup 6 0x21844454b95849a00ca40ac3570e6220543b347078fd64dfa284d19105124512112c4b70e0e14240238225026650e2112c4b701864cac18084b5091a0892383c6f90e0d2e3e0b48cc896fb46445b6ce95014e3d82584c4a3094247c2581cb6116ba1f8c5a949ef888659ba088c10f022202724b8c007015e3a024a1ce9d1c46059c71e4935926a4acc2cd92949277470474480a91ea924d62ce85a7251524b694b92b9251a16cc9564917a6460e4c04e490d88ae1eb4ab54493880a483a08bc493022e032a484c04b242523ee399876691f318b46c048cb90ba18b4090885890bb217405488cb191d239e028832b065257fc16488d3885a4c8a465c05910ba02d469a48c980ba11e41f7485d90ba316a43bc137008a12d46d3485d90ba02bc6b995351a69217631688531ab2217422d88770a7214140ae817d1952331c01f84430c5a0cac194831f065a323c6b48d5d299e129c28a83f71ada166ca8f4877a8d218b242ecd590e0a327a429c049265e061c42948598152324242bd4fb0add214e380871505f20bfc25a81008d63011498745278a4e0bec17f86b0908b116c99e42fd80e20bf417f83cd2b5510660bf8418908319bc22b9316906b04dc25d4709826e369a382c05900051ace0be85048d6306cc0ad464180ce018c019462d8c5a02dc673462d8c5a323c0568ce68c5b016469a453980de14e22ecc3f7214d16f620190a68a73010c29c45a5850a31422b7cd9f1b0a0ff46be422b88ae08aa2b2c40317a914e617e82ff079a2e9a284c7010e2a12d220cc5212c191056229844f2495104e30194bc8803113428443dd8b5a12121edc5e52c750e3e81c8df70002312c49942bd8c06558a15cc3f7208909e6217855e84e3113c42e422586d205620e1c4450ac223744404149869e2db206ec3dd106902662239587126a1144653405984ba016404c8d5a80d30a1403440db8a2e232c20c40c782e252b498d952280d3199c2f5903b0909016602c950d013247e202cc0590132356202cc09900d201648f5409b888e111492f4059818e036ca9a932f02920164022806901320144a8680dd2646026c2118199010609ec0e1826907b5036e063814901b601a404c8ea9018e052406d80c7029201a404c90ef00d2026405992408293016403480512c5a4c4413394b117a1016623e805911f60c8498840db8292031c04c8eab1cae014475680dd2646026c23e81991d62036c1348eb2838718d430c8c05082208920a4c0c70132052420a844908a643c48ac924b04320a0c0e1909b0892026402880dd24924c8c23e924d098a1694486840104d255320e1c0512c12485ca32924d03320d7c13c924910ee243c8764149818e011403480512a1a037404d81490c6a18646028411161254445d9838f178609bc1124149818e014406e932308fa11ac0e186690132052404c827104d22112138c3c721e2426c92485a51bb5070e02880c701ba070c04d414990ae493206ec04500d2014415e82692622104467f40c781ba031c028962d0b7a4c42063c271018e037404c8149203e3fa471284490132407ca67901d20424094a5b84092a8e0a0c15388dd10e6510a0a4c271018e037404c814922b239b4224809922b2533c8ab915d22b64b942049547033206bc46e906910aa52120a4c27101ba001c0a48415082e111c224844508ca533c04c80511d623aa47568eb51d5e11e42d0963d24c60ec43de87bf1d721b74857414984e2001c2ec805101ba533c04c8149296e026c0cc81af248a4264141813882930a9c01e80dd299e09a404c94b125ca104492286690506052432042718572031c30c846b01ba533c02882710826105420b84491ce614e473b441384e20ae406380dd299e02648ae816b22b509c613882b9818e0374a678269013201442098415082e0ae430c846b1d623aac75685398b42131409188c9118e251c48786b311a615da15cc3df0822301415c959a8a1311542238eaa882709a406e83df0822031c6028099299e014420982b90a12026a15cc61907be543415c863105be0a0c5c7450980a20374b16949488273ac475582b182d63ab20a4c0512c5a27bc00c94cf2a1a06bc04d82b91352104a063c26901320524759809904d2493c224915f01ba533c063902724c2491c84f92e50506071e0cc8138829309a48a783c707be071c02880dd2c5a533c134809902923accaa6902724ca498420889ef003219a4141902f213e06bc15840c780a258b4a67950d035e026c15c89a92622031c209c2e505ce2c0a0e3c66501ba533c134809902923accaa6902724c215940e392e5033206bc09c909e838f533c04c926124aa493c028962d0822491c4f783c707fa00648179547213e23740e3856124b90f6e92390f924ca4954930925d078e11ac33484c508a2482a06ec26901ba01a4021805108220f6cade870481bb026406e8e9481b70ffc06d40dd813203748ac80990a7109c604c915881bb0a0c06e40db82d6105406d422596122fcc1768b8e82d70ffc384812388024b5a06ec09901ba39b485b80b322b1037604c814904d201440b5846504e211e4a5b80dd1c4a3acc72b8f85043221d4484886b11f218541f783f307ea130475685bb0246142431b822484e305ac2328269013201441388eb31cae3aa41ff861912124c8c04d847d03323ac4209841501b6) (ReplayFast.packedGroup 6 0x3a0402180ad1e9a000c22d808102ba307c898804100a216d422280bf2a3e043428a960920ed071e0e390769beb465c8c883f7089200dc0a388bf282601e41328283226137c60b88449006e0fdc6f7c4a72a3d37b624e91969bcf48b49ac4763a78e1d8c397869a9bbf11fc028809f00da245c08895b29b93001c6e48e951bb701646e8c0a91ec137260038dc92a8617a46e886790cce508412e825a9ba34114020825d1cd5373672a80ad1c0937268fa920305723a826e2c231197122c627788b08487090c01947838f061f426e1c3c5089653622ffc6d90bfd36be12282ce9b5b01c423f93129b4b10a48ca4ae5aa2e000a0cdc19b20ba2b9478e4d9f8aa61eda301c72110b63a644ae45ff8bfe53243d486030d3917fe34f86a10c0617fc8404525aa52149498a4d7390de43e26b7c58129cd2c3e587886f2255178637d85e08bc700c410f87110e16178c81b4d6d8e221bf425a4d63821e160c0e74c498eee1f02437c86f218a17bc87d486f8bd217ac85b45e18e161842295c64d275d093612685e1043d0a4e9a38369018614ac14947a7989221bc8fd468b8f4e1a2c3d795c69a67083c698c1b7037a50e2697d40d05364fda696d6032d1a523a468c66711a134ae10c8d23889a358a65cc34d11191e761228cb88ddb1e7437687a087530be41a6833a874b08c4ae8431587520c541d24d1989fa4fb261cc33f27ae535a5edc721274e216a5ecc3a1270e216a49ac563252e24d25ebcbd917ae30e45ed425b8016096c1428e6a9a17002c60bcc1719b23a02682d19700b23d9a483c44b120d2f663de8bd881bb113c06e4af588ae2bd22b2c4430ac90e3e1fd838e818f114c06349ef880627ba67fc44725fd24162258904910311144404cf183f63ffa622c1d71fb92d161e38b4481770bf405d497984fa56b2384c0c323d9148e02287088137110c04d40c58a46031208cc03b023110562248414827b06f409e48b98806551235bc44b2955125e08d8cfe892718b4678446990ba370a149c073092d04c66628978812311bc35b408b88d23112005c007001647da024c4450b5a57c2009c1a30a2e1684098400b8926043414987051ede110c1e2921f001645440208d191d46010c04890e9009251a46829017245222f445f85ad10f2241484981b302fa54149fe807f06be02e413d82190116004a048c705015a3dba005cd0b05261c147b78443015a02bc45c90e9233e405ca34809102fa002c914890521253416149804928d2405ca0b922889270a4c3828f6f08ce110c1e280ad21d2012480b803f015e55a48cf804328d248a4253859b0a1e505ca8f88b502ba4c0c44a809100fe454413d82190cd248ec68294fb240a54a490f40498e0a3dbc2498049233d346603a8d0b8e0a55a2249c705092501260448293214e3a8c0c3809122a2012403f821904f60a4c22182691a0b483c91b42938806487a005c293088602444a8815d08b248a42da85b321d2240c0c3817d076a405c005909285270a4c01f90170122437c0c392290b6a43a245cc0ad015e43a4694919e8a8b15ac0864493815e3dba220c019298e08c407c429780ae22e213ac05127de523a086c007021a3a7c13a919b00b202a47b54275800e043405a8e9e821b35b40218493021a3dac02c919b052e48c422d93370106453413d8219055619a413a887510d6110490080bb23e6103c983922e888304347b580592336124c14b92310086116c04182ab0cd209ec99b914d043209d443c88e310ea4ccc0038465078e47cc221804107ee2f0c05b84852a2a4394298946924490a5e0868f6b0cf21c148f9410d800e5524086827b0926001c1498297229a48c422382dd263e24cc68592fe821b001c2498465008602b4041807f21ca47cc220845908b605740be8187078a4894918908f2026043425386650a2a2e0c47f84830a89307e99b87048927124c9198007266e48c422386671a0a466c1498059012247cc7b583c508ce02b4872817d030e423c8098d19183e348a68cc0070806486a682c0071ade35b405780b71ed637e48724493a466001c8a68493246247cc02087051ed602b48728d0528d234649124493800e54d48cd8493015e3daa249d1f3000e110ca9a919b08b6010c6b78d6d00a2529423f8083122e09ec10c8493245e3a44695485590aa509a695c0b721c9104e2ff84129a53061c0484d25830e26e2691cb8324493476225961c9a33127490d4d0b8be247ca682c625117a21b42f88c488d271c44349460b8d1e182a67fc58126852bfe3ca89028033006457f4cf585f20d349f44ce7814e3c1a671c10301f1337e0ae820e99bb1afc1ca87d299b353acaab4cd5922e0b22669ccc91d5e12847124cc9894612747164cc785ce50c2660c3870726084a65fcc3917ad2f665eb8c3917b132ee1c982ce98731f9461c4bd98fba2f6261cc7eb187132e61c995f6994f0b941a99660993f3aa40278e0681bb00ec06e4b9d973a554a06ec0dd00f12e865ce91f70bd639b25cec5e90bde39ea5c6cb9d171a18ec5d04c7b85ce59d2359c45b0d6531e6225949e9897112c1fc8599120931162628599247e54bc97e4bf384c654a257ac7ad15e92f56afc869a8a0f115c2834bd1849a17843174bc384fa59fa5dfc05919ad04c623884c50262549a43fc87f09b12ece0838503207e56525d3c30502ea))) (q (ReplayFast.packedGroup 6 0x5c60e582310cf20a720a4c15d28aa12ac0a486c916e2523400684570d410526211827881df05744378389012e25140e58253150605241de8171079203bca2a855b1b4a522c3d6880d0d922dc6150800b00120a045c0909521d605847524b61a23e31142d0911481df21bc1c4815d02e203bc0e58149012e2a0c997933b00fe108ca168dc516c2163c0ed81ed16e215045bc4bb7a1a244340578f2c8b1f002400380af1e4905c60a4858e82af2f24765414990de0e2404b81cb04a60ebc09b815d02920c2c0b8804b0102108c213942d02ae168e2d18b6180122c267b48ae5815e001a2d1c0070b46211e05780088b473c140b38f1882e305740a48a831856054c0ab9505004210bc42385a3161205c45728008961300247028b091c4a38ac71a849d0b5e2eda584c903021a3a6c2ce8b09176d168e5b08e2d1dc63b5c7458ee91d5e383c25185a3176f0aa45db4b619ed2029c004486f869e072c1db8d610df22faa04bc9450396094c541834f070e21bcb3083b71ac2082c0ff82050ea61be418783c919be0b1c16480971a5e10cc5b095170006356a697c55b1b4a20343624cdf869e072c1c383b703fe336e1639375059124d61238033008e0c2a215c1ff0712073a070c34f01c210aa496c9351259187e493861e989711644a84293985a44fc1494c3180b22efc7094c2d9e6244fc7304c2b82ba05245ae4be39c2e02b47324b8f80fe03bc1854b6198ba2e3c6b54b5f884a10d42ac4b5d92863f045adc17119b52d1e99d830a839701ac0e54b3f80b22aee00386ffa06637320e5c2f1039512ae21490ac8397072c1298a8315761c6439d87350e7e097418580cd01d61bfc29794650ab6082c9978be316ba2cfc5a38b5b16be13dc1e984ab272225743ac87db0fba56341c58b6097c7156c105826917c504be2b9812e96072e7475946ff9576097418580eb0df20be4a8c8c2b04ba0c2c07580ef15761cd437c825305f21bfc1d693108dff5634175838b00fe1bfc5814c2b95761be417c820b26220eb42ea4b039606240a5f5c137061d2f8e750909102c2439a5d2c74d0e9e20625c8c3cd10e226fa5c6d44f00152aee1a79432956b157c2ea49a78d1e18224a2c74f07163582437c3870ea209446b046ff87120eac1e494548dfb0814a1f41cb84ba072a2c7c34f027d15ae0548f26887b03ac97144338b1e15ac086442b861e1bfc06541cb8dfa2a0c4cc894508560c2c075843b0abe0d3cafd8017087a10cc038830d0df6574431a82f105ca0bac5f186c72b0221bc0e5820b076a1f4c55d8902839701cc0388ab50396269a437c2f107120eac035886e8dfb25141a7843d08660c3437e863505f20bc417292eb20c24b724a2c34f061a1be45f58d6107120eac5c6827b12892dae3ee8902928b0d3c18686fd061603acae895fb0c6a0bc46258be300d621bc5f78c2b0c7630b2437c86f128a2e4459f81db16d52e4631e8c30971b0d3c18686fd2ba257ec185863505e20bac0358b9118962e344a2863d1749312e031862f079a09341234beb869e0be418686f9065e4c42129c34f070a094c5f5830c96a3150429f8a94852702b47674253869e0e141b482f905260edc3818252969f21c46c38d83081236420b7cc5d1ad605bc674429383fe081462583850526525c9a34293885e10d4213829296270e141b4456b962615ac5a7857316b115ae2b6856b16a12c4e58a8b130ad22c6a625c34f070a0c3c5f5c6fb06d12f2674580af1c1d2b960538f04848f03bcae74243848e090a464c77712ee0aaca8041c7888e4482004c00715ca3a0400490c901b6533c88b40db800e036c132919d04aa09840868ae51d0200248648d371a6a11246258f4d1bf24fa48d092e5232605ac8cb40db95ca3a0400391172322036c1fa8ae51d02001c22491310072071c8c9840f233a17bcb3888bd10da0a0c16041c787be464400180db15ca00248648d371a6a104413582590cbe19649f48d2e81b737b400490c91ee63fdc5728e81000e11240868463226200e469b8d352322071c8c98c4b1e9a4b94464958f033206e40d781b50c2a130483b945901b6467424185dc838f2b947408007222e2b94740810d000e37b400490c91ee63fdc2249131038e2f242d09196838f2b947408009219211fca0689570506071a5e4c10d2262001c6f6800921923dcc7fb919100062f2448183f715ca3a042248e4123412f2633c8ae51d0237c48cc83f7007200248648d371a6a1f6c2e487ad17d61bb44ba936f062a2f241a983af291e46848d1919d04b237d49f489a919bd37c6287859b1be139066dd91969bdb01447a68ae52b9a3a02625cae501523a02572d19100124324a349199008639047a694cf0c86043483b91970b322b947fb890518960fd46f64ae5830e2b92720c009219251a48cc80071c8204342cd8e431c8a002c33d919688830064a2e84409c9b505c99988df1101391600490c928d24664359845b20ee4cf44828ff69c83001c7208e438806465a720c009219251a48cc800708ce390446e919708960f72720c44b0012432445b94171fee4cf4806845b20ee002c28a83c5043500260049196817f100c0034009a32202fc8cc80091d024c8499790771fee159400340bf817e001a6fbc6bf059102fe8c880b31d02010c0568f4d017e0fd41fb8ded8176464a05fcded0166) (q (ReplayFast.packedGroup 6 0x319a591c25d08aa11a41428d0e96031154142846888ab2cc402c8454919721746cd445588aa001a2b7d3371a35115622a8b310ade232c62f456f90ba18b4598812118b51156598885d08aa14e412e856f1ab20b8c687438f8a7218b4a34885d0cca214c1c7914f1bb2363c65a8b2309fd0e3e42e8b0119fe24cc49b930326660e3c59c8d7d1b524c5468b4b39809e4e8222ac4551aed167e2cf92fc96472c04591438f99220e3c6494b378a2e2f0a59ac6950fba29e2358c0b518b50bfe17c82ff0d612cc65988008966722a418a4b31800e217433c8d59000602bc6474b2f84420a72596cc670162124a591c5f11b1d2c8642e8d408d0b2bdc5808d8e88ab2c8c590845508d22c943429567165a325463380a5092604846c04b2d9196199c593cc7518be10143cb804104ba3142342c0590d092c96ab28b27016a2c92590cb21164719e444a4b2188d22c8c22a8b20965318ec5694b218a722ca4a348b21088e02bc59687050c86533c6c78d7d1b12332c6c58667078e11841ff85150b3614a2596d4690a72010c03787130e021c546498c9d19320ffc30488531922321425e85e9094e2a645ee806527e12c8629c8b25164236f46c08da919d92ca6316849301563254592c7051b012c8e22a8b23164a2ca4a348b2b8c5a001a594c25d08d214e45948de31b6e34846d18dd9088e11841ff80690b72372a594c25d0a722ca43338b2b10a62bdc6d4862d2842010468d4b298cce14e45958af71b522ca4a10804119412cae2288d811a26363c6cc8d7d08c20ffc2d9806896532bdc27f4b25964611543754b2388aa1b5c6a0862d28d235243168d511aaa34e442985e9194a199c27f489590ba001a342c0031a71115613286d30d9a1b5422a80430d0a1c1402894a511f24fccad781f90a091a16a7d868508d222546498c87192a199c64883f72cbd225623480af0156124ca348db708a22c8a342c4691206322c69e8d4108ce18b422394691a921e5433383c70d0a24cca6188951a9a14542938cc288ab1b3423486d516522c9422a8b22964b2ca4ab3870516492ca6ab38b278e0a317a592c0b51a712c8e2348d411a363604001926d16430aa464a45898b120e5c08d87d50e1a136a58fc37f020e223a58ec6c70fa51d9e76b80b525150f263b383c88293434c0a490d0963702b4701493580b224d41df4b19963238748a18efe96332c646fd80ad1c512c668a180b31e112c5e3c6941e962b4a1c3084a3f8dd2181437349cf884a1a8430849bd870e0ba41df49ad9c7e3abc0b38e248ecf1d9c67280b519e52516021807e926b0e241c38004920f02d492846f392c6257448f93910bf61bcc25448c980065572437d0d5238e02cc7474767816202cc6a146fd947e39422c7c87124aa493c1fe92468ab7347c759443d869e03cc09f44338346241a1e4cc4d18b202dc63443639cba3b2c0568e0e839738acae18ed68377109421b86a2831f02cc05a80a91e4503861058817077d025e7e58d1e802b0d3c0e58015065e0edc09b82550615019e0578f9e80c70504a57401b86f60d8a00bc56d07061aba00ac0970c6a574c04b801b0376063c0708015039618d41a7826d00ce018c0358239045e094c00b863d13a2273c01940179392005c0194253937a26fc01940c9885a56a204bc1cb019221bc1c48333012e0be412993f5069e2234002826501dd094e0e580c904a64e3a187c20b101e0ef2129c1370779091e118864b04d9032606481bb039608c414d40c9803606ec0c78015012e25140e58253087a17945418009048e03245958b21165a2c7c58e8b290ee61f7448188c912da4bc41e440c98012156c34e843301920c3a2adc0090502002a219c6d908650c3e004890305ae2ce459a87e31661091e00485e5069e1cd4123828100161a744098766848f57441a78735061e26b44d7822f00c6091a21ec01b0376063c00a8097039600241a7843d16660b5c592443d847257ea219c27f1d410f265938b22831f08140c741bb887a06ec22c932f079106ee0dd834f111a012c9f18dc500fd06ee00a886f0712025c4a281cb150610cc1de820b040a163c08186fd03762d8c2798b568377040c58a84f30a762c5c5b2855b0fbe15b47d981bb258d163e1de820504162a0c2c786fd96862d2c5a687df1205163e1de820504161bf4081893516c62d9c59b8b570b1e1f8c04692b903763ea249ac103126a2c565ac8b6b16a924d629d92b30fd21f7c5b246fd96362c6458a87df0a764aca2c7cb57163215b45b3455b962e023459a443380360be4437833327ea05c404b8b2f0396054a1e4c30b009602020b8c0eb032103be0778171015602bc88841719f2e02dc7984153800e002405b858e80370d3c37e801a8293167c2cd90cc81df43547ad80ad238d032610595588037094c437838902a60d3c1e480c92a0a00544a292d9027e0e241058432802b21bc1c48253069e0574077820b002a0f2409f401581de072c10583bd101e205c0ae8097128a2a0c1a780e1029201bc0b884370852156c0438015003624d22adca8301de072c10583bd101e05740b88429069e251404b8817029208c45a34171869e2a0c0e58945012e03bc10583bd102e203c0a481710ab600340058b7188b61a6a0b8c34f1506072c4a2809701de082c1de8817101e05240b8855b82ba2e3c13cc04b00fd) (ReplayFast.packedGroup 6 0x5d40b281768397072c0b28b788353050c0d44bdd868200a20afd3ab02ca395c0af8e3e963f1d241208b1e929b1c844a648778fd214fc43b4bd1820e40fa5ded4f3270604a25d7c34b0771194e3298410975b1fb43f78bff27322ff25d5c6c504a21b225c7d5f9242105b60b68e229713398405b80591d1d1bbe5e8862f07a200ca2fec66f0d9a1b12215c10f085517e62fc86ef0bf92d9e35691e688772d9c21d463f882636b2255c2450c7d00d601a84aa970f309461387eb17a50af657a86d9057905960038165170a01640548f18970b02d400442bd857a35925c1c94128f92e06844812100152de682081691f8d2dd606b830496d7035c29e8ba696cf2d9c5c387dd17092d9e3f287e1175510ee5d78b890fd62eb2209c51d087610bc2094b65884a00740414b638e7212d25acc7a30f52507a298c27d0a610b062f782c08de3199c14087968b0b16143784b5784821ab44a5430b81d60c2a0d4c37b279e06a443388a0969710143cb4b39800e016479c84670a6645142018b4b229616b42228b391fce455445c4b39800e016479c84672a6a002c59c90b50a66451420183c51696452c2d684452bda199c222821b0ac21454086900d20cd2ce659c800696ab11142cd850f0a512d2e00380591e7251a405690b4967301640568f388a6709a412e9149169648840038b391d3654d400580591ece48748f784050a652d3612e9149169648840038b391d3654d400580591ece0fd48f785338cca111c1e285f1262a22f445a9333015a164c46f90e10a662d325a5cb4b04ba45225a5c00716723a6c134921d2a6a002c22380591ece119c11085eb169647bc30684052ce22fbc99986d7015a237c48190e1090a16cc5a6d46924312d2e8f783f5000e2ce474d8269243a54d4005844700b23d9c2339671266602b446f90e1090a51a42cb9219110216cc08689030f920ed436b94f6968f1edc57f8c10968705545ae4b39800e02a405a8d04966354d40054b2b85160022593c773003523869e58f228dfb238437e4b23815e3cca21cc353137900d621c803509611dd648b81ce8c371114a1a84848be71864298c2ab11c9146623084c50b4215da244c3f70886119402083c5055625e433488e5178638dc43a887910e6186c2f9933311c62504a8a84850d6a122429885670eea1462590c44b1bdd23e6ade809c81b723e405a80da92ff000c0c748f9889216b4201849d11da02d482b9273031d23b601d81690a2a547a470c287210512b627181090ba6172c0eb852f095921de1a485010e36577a42cc34710af0774a60412f8e3e138409788ed0eb91c563b993cf284e2b42389d36927691abe0f480d309f61fac9f6831929b91aa638f8487125d1a161c993268c7f0e4c60045a58e4e0c0a2a1c7331af10e0e2b98383025e1abc479897e8a4f0d144458885105a22a497981248a4b0e6440d8cbf12050d9e39a95d4829f053c1b343118e6a0d4418845238e3a140c3af44178f064e4c35043e5883e105c2cc849d0a85098e262841f082e10741fe85a10a46243c2ba86a92a8e098c1f2452387fa105c4709546871f0e3c0299458871f01b412c89a8865b119c2328e1685a321746c040658a9a12d202dcd3504ba34d4134832900b61a9c1958d3500b20b446ac84550e261c04307806510ba325468d8dbd056617bc5de40659ab234d402c867900ca0484316832d1929019603285a518cd01966ac805b1a6a016412e95350a7211a4032827b04d236a41c78c951a360accabb40658e2614e469a953508d21c0412e86110086356422a808327e609a403286851b522fba196c46902422c8a179c2832c3d016e6ac805b10ba11a469a953518ce097468d8283043249ec6d982f31b7a101c90742f380b2037631a8cd680b703746bb8b2b1a6a01643808715065a04842918b391876199c23385250b4a53ec63584d700b630fc17f818910ed016e18f8329065a0cac29382f3089a0f145c18c6f0a36171445c805b2666320446f96328b4b199c69a8b310b4a2c9a292c40510ae31d2291cd3504ba010c42994050e021c5425e87130cf21844654832b06520c7c1968d691a1e129c22a85f1181d037669a88f901ba371c6ca8deb10ba048463e80430a72214ca028db1197a378420cc3f71c99037669a805916622c84292927b10b2048442e8db9192a346c14180dd0bde335a06ec419195a0bfc291815d0932037220cc63f1aae333c20c8db690b334d402c88591b012c866ac80071a6a54d4234844d008650144298b310a722c846d48d0f021a118c1958329063e0cb46b88d690b3601a2590c7010e2a12f419684db08aa215c6588c03021a35742628b211c9a32ba292cd35166201646288c6718be30ec638885d0cce0a1459394fb10ae31ac2928c62967334d46c0812118cd23e647c862d1672319c29c8d9a96732ce42494b3184ba34d247cc4930c5a36e447c862d16722cc40d08715065a0f7c26d8d3500b20ca40e987130e02319c6d9825d2a6a13143088d1b08d217c45ba4b398c5a0294598cd3500b23252591c0a50925213630a884c9643372c2628dd49603080c04e456f90ba36f222ac4550ade09fc5808b230cf22c822b7c56f160311a45918455050200222b7cb010cf221742b78c6696032c8c22a8b010cf2217413e8d409647115412e8b230cf2217468d82832a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd1c11b40e3979a2fb43f7834715222a3ca368be101c62bf428081f50eba1d8438e863517e257641a68239019a039c07b824304da0b4c093935f0629038e5e6834717da1fbc078408597fa2f345f687ef068e09e4042946d17c102165fe8bed179a1fbc13c959709ce2f9c11d8afd0e420d1c0718085019a03b41828b41110a07bc599408586b2044c042813e81c72ff45e68bed04762bf43f782792b2e139c5f3885b0e420d1c1488885115207dc071429185a618d4548830304420d64adb896a81c72f343f7834707462f341b88bc505f60dbc11d8afd0fde02841ac80e284f32ff45e68bed04762bf43f7834712ce4dbc13c8b4103de215c18a83a316de0dbc1b98371021e2ed45e282fb01422eb41228359103a342419d427997fa0d1c4b3936f0fde07dca6083a316de0dc40a78bc484771fbc1a385012bd207d44b28967105a4dbc11bd2f3025908be9b78312837b15549a240f1a8da2a0c5f0408581422f340eb8a91151e0cf45c9853f17fa0d1c0428bed0fde08dc5e080f1042a084418a88ab12be51b45f08c97047208bc5f8871d0eba1d6c27386370c822f9c5fa8b0d037a4f9211bc7ef068e1c8418a88ab110e257c96d830528da1d745f880cd17c2139c39e934f17cd03c629f8bfd179a02145f687ef01e24f8c094c81d120503c629f8bfd179a02145f687ef15fa084c11d8902810b14fc5fe833d172602845e681d7010a2fc411b820703fa2bf45b7810706ea0d1c1cf88ab110e213c96d8bc1069a04a407894532b8a2ffa078c4fb17c21d042a780f08253033407a812909f62f8211bc321010a2f3429f8bfd068e0cf45c980a100b6075c5a0827900ee08dc1cf837317f62ed41738008846f08845f8834715222a3c45588a7115a22a4443895f113621f442f92db05222f0433c867d069a08bc11b8bfb17fe202c24695850e061db43c08bc504de006c5da8b6f048a1a12246cbf10e3a2f8474a85e90ebe12742518178864314fc5fe808517e21c7419e8b9301422f340eb848d1782123c3a0873b17c22ffc3f5867d062a22ac454895f123629b43d08afd0a820c82247c48d17820d34186448d810a2fc45e6853f17fa0d1c19e8b930142075c96d8223110a22a41cf837306ea2fec5da8b6f05ce07f41008b4115fa01dc0688e6913723f92042cbcd0a7e2ff41a380a103ae1cd4455888717d630ec5e08721060a033461f8085040e07f457e8b6f276a2f8439e854f0d2603c4a298bff0c162fea042cbcd0a7e2ff4050833d17261cd44558c3b178230fc3908347110e0c140668beb168201dc06b8be10e7a18340048533010a3a843ab89030b921b7425c89430a4a123c2469532987f19545fd4c3b8a7e2ff45e680a10e6a22ac4438beb069a57ea615c49717cd071e23281c697d7088411c89c717811cd61a381d7062a0e7c3ed87eb06e62fec5ff8bb50caa1a3c17386ea8a7f0cf429f873517262fac5ff867d0bca30ac34e800a9857204452b4beb86b6201c984453f867a02840eb853f27322fea29fcbed06b62e4c5e68bff0fda0c5445588a9110e246c29f8735a6922fc229fc7ed25b619f45e086ed0e6a14fc29d8b41011e2f8219ec33d17f52eb61898c1117d51e2e2739596867b0bb405080088643081c5a040a1979a0b4c16c82db176a2fec5c9832101421f6c5d68bed067a0d341ac835b17822bf45fe87eb0e422ffc34a878b110a25743db854d17c22dfc612c6350dd51e2e9da8ba6867b2f345fd82d9176a0b6c5c9832101420914169833d12ba22143c5826d044208d41188bf117821cac181478b8fb6197432a8bfd17e21fac38e8bff0d2a37145e0830304421edca3482a4867b2f345fd82d9176a0b6c5c9832101422eb45f687db05a60cf432e86550c962ff45fa87eb17fe151c5e2878b1b8a2f023c5c63517e21a542eb878b174f2f842a6932b2b091e2e38e875f03ae2dfc57e820704022d045b7814316ea035c5d388891116127448f88610bf605cc1108075053d0cf65e68bfb05b22ed416d8b93064202843ed82d314ae2ff43f58bff0d2a1baa190c33d0f15028605088ab12be221c5e682d9176a091416d8b9317f60b4c6128afd18560c94190834d06b62f045fe95e914da565c5f68be109de2f9c24b848b09ae083482882c6985730ec122826d046230aa61dc6350cba19545fe8bf10e3a1d6a612c2d9176a091416d8b9317f60b4c1ac8c25178204dc6814c2b9782309634b8bfd273219745ff826d0442169234bc85b138e18d4110826c81432f3416c8bb5048a0b6c5c98bfb05a6075c34b835901421e2e19f834717822ff4118865d18f51a5e5e682d9176a091416d8b9317f60b4c0eb8afd068a02866088bc5071a0b24163934706d206bc321878b05421a5c0504c1186e20e8a11dcbed17fa2f343f781d70a020d24410881d04762f04af4896726de0e8c1b8836b17890c4e16c8373074d08ee3f7873b06d62f141b88c11176a0b641d388ab12be51b43ae8be10e3a03d41378bf1062608ec5c94c119b8a0b9c5c98c0f85b60022220c04508812e5602c8f2495ab0814a0d48c186a60bac1db40f189de12e42458be681c70d0c5488a8f2b2e51b428084e717c22bf45f38ad50cee1d4c089848b01e2038c460833b172a47f2600c37307412fbe1a583b697d72f142a38bb482eb2b1c0ba886111412de646083f282ef) (ReplayFast.packedGroup 6 0x246e48d8a008877216454793a30d1e1a4430a8903086e109400e842d161a1b2c653843b1667020c284c5091d292c36212801d004a10b435f808315fb4c8c5be4ad195162a343ee8a90951f18d442c86e8950707d450d4a3f8e62183a4dcc637151526c61e683d10c5635fc6c88d970c322b724bad26705663dfa170c437084a1a8417088568ecb10dc212939f0eca1cc434d496b88222a22456c3cd115a25ac30c924101523dd24b5d253128702a47c1487d90fa2b82456c3cd1d523adc4568e069237284431d8a0c91b3109400e8083079a4ecc2ad48ad993e19a41598619062d228e9278eb3015230c243ecadf0fd629c242fca6515161fac546485990b200745c58e9490b3376c003485795d22b9c3f58a748f371e6c55f47a1886a00bc0fc918c8f372ba43f48ae68efb2bb43f28ae68ee316dc535475995da1f8457447358e6a13f42728aae8e6b2a2c2738a7e8e2b10d421695c10b291bb612486328d5f00745c583bc8d27153c07684b68d0326244d780d113f518c616f86c68c171d0425d4607815e3862301c0a71f39180638f87588bbf199480d45c3952a2a7c2a8c3cf079a140427389932b162a4a2a5c7370c110876227821c826704cc02f453fa9ea10048fb412b82120d24277812b0eb9149e19293c28a4b015c84243639d9639741b180b700b23a2a28fcbf32a8d0a3e8a7828f1d410f9e03985210455012628a8167009103162e283ca809b1814767804d1c260974aa8404d8c0a3b6c7598ecf0806553429286051db63acc7678403011230c463b86010c0e31d42f285271dca147c22b80712a9a0f1446e88db116e4c0c1ec83d5000212641f38ef50a7e3b0c1e68479009a52f421f8e4b018a198ca6d8eea8a7f18147678ef509323b6c75984030c0e0f7c56c959308223bac27082610a0e1da451f8bf687cf115c0388edb1d663b3c201822b1b5a3b0c208846104c20f9c3b484e11515149e76d8eb31d9e100caa6849d07aa4ccc46f85259712533caa38eea8973118c6d044ab96b63f0c811448f97564d9c362448da3660aa47c1446b8c5e18c42ef87cf08f61b2222fd5d101fd10f630782950c110cf69ec8901088e16cc3ca8681172d0c861e2844311b10c6634a88050f6d0c5e235949c85330d6425542918ef61cbc3f887b280fb155403e427986a60bc49e84247901a0d2c174966084870b5419f92db26ca300211dc7810f7108de86890cf0b5a43320faca310fd628ba0f7c71b27da1d7418c938482f31fcc166416d82f2328c0b68e9c82f358dc72a414f88aa1cf432984b50a960a62089c113021e1652094c82d0249049e9eb831481ef1c7c5bf40f18e361fa43ae40eb870e0b941df408589c6042418b407b810a049c03d8bff01e22fea03dc07b01d62f040938bfd179a0d1c3f5885b12ce4dbc07b8bc5029e26c45b740f78fd6216c4b3936f12ba246c4ad889b0e0e0d1c5ed872104f60dc43b9893f0746180c33381e305b237cc38a40a1846a183203dc63517fa03ac5e08721024e02142cb8bcd068e2fec0788bff0fd6240c09482d300f614bc2a785c30b922f84086800701422214417895d12ea565c3cd86ed09c21dc4223946681430c0c18293b50442033457e83592b6a31ec002815280f72f34094807b05b22ed203dcbcd01e22ffc3f5812905a618d43908347048a01ec5f8863717ea4d8435e9445178a0dc43b980a1158e050416482cb0726414423c940b0325028644f88a3110e25d418185eb0f3101ee1698691046a0a94050807b2a6e01440a940f18aa603c2075cbcd01d62fec07b812985da002207bc63505b22ed41a6823118f503ae093808517fa2f341a3812901ee2ffc38d87eb0eb625944b3882d26de340c07580f515fa2f8427d81f1046d04a65e68dc50a49049e0428bfd179a049c5ff8129178214943f5871b068e05e43ad834d03de00345f841ef8c6e2fd41768249048d05e63f5871b16820d1c4ae896712364dbc42b8b6f02f22bf4100810f087a2f842a094ef15a21db4ac48bc482f31fac1a3896726de215c5b78965105a07a43578be1092e2f9c45880cd1a0504a65fe8bcd024e2ffc3f5871b168202141a381790eb62f6c4b3936f10ae04a45b7417997fa02145a0812717fe2fec22a8bcd0fd61c6c1a3863503ea2dbc0bc8bf103de22144548235025208ec57e81e90a4d08ee1ac8c7b176a0b6460041ef860608840f7417997fa2f343f5871b010a0d1c31b8bf50ea2092411d81792b2d08ee3f5871b068e04a41828885115208ec57e86af09de30ac5f0423b821e0d6419d84ab06de2ed416c83a083eb18d45fe8b41024e2ffc5fd8bcd0fd61c6c1a388591156221c18183050442034457e81ef17e218dc5fa82ed06b256da0f7c6350d2218320bcc95d110a0c14094c0cd01a22bf41008128824f049c5fd412986b256d2093c08510161a545d38b4117fa2f3404280f717821c841a38b751116218406b86951016240c078852f05da00241ce817900ea0a8207bc69510161e3c13d859715222a3c39d87b30aa2002c3be845f000e111c2428dbf11b903c6405938881cf1a64a3040e383e2049a042c0e3172602145e08dc517fa2f345f687ef0251038e0738bfd010a2f04071896726de2f345f687ef02524f8c5a081ef05b60c52073c08517822fb45e68afd03ea2ff428080e312ce4dbc4b2882d0fde)) (q (ReplayFast.packedGroup 6 0x20c17783bc91a72cd432e88d305e22fc45b28b7c97e309dc00e82ef17e21edca0282a097e30bbc4818bf115d62cca5f8c425003a0824580808116f92f6e2c19362978b3ad41419160966b09dc59a8286975b0f441e68bac974f0ef44818425003a0204a0293c10f6e2cca59ac3d1079a4ebc57e82f10dc50a1e59a82eb04ee109400e8083050e283a59ac3bd166a2df4469cca711a5241e4838eb4966b09dc00e94050f6e2e345744287a3ee0a1c74a49ad959e19f457444ab895626b2599cb33166a2b143ee8ac2966b1f8c3f48af296672bbc57887df15812c06012842d1601267605a8e6c914b0e1c66d488d8e7212f242cc14321111d8e8d283fd23511a2e05a8e568c0b181457987e7158518163f687e1158917e63f687ef15dd17d65d38aef0fde2b0a284c4e1154909de3b189e904ed10e607f80d5201109de30287630a1210e448183cf04ee537c1ca93590ac62b9c1a387ef157e4bb42bf89f1155a042c4b082d180ca2a7213bc9030cf210e44ce860504ee0b443b1869507a214241e686cd25c217d432f8a8b15be21645f983e1155e284456983cf0d16219445288870bf24b6c26b8221148e0c944464859879a1d4c6bf83e1155d1a2e481867908722674302827705a21d8c34a83d10a120f3436692e10bea2bc43f38ac10cbe2a2c1bb824515be115442c8435084a0f3c015842d0d1617542e58bf303ae158c1f08aaf09ae1604082833113e60b3c3bec089035517d61e783470fca2b6c50a8ae30cbe1c742eb8a910bea2484488882f12ba4b6c5e2875f1496269427b895315450b4621b84250d3e2fc457342778c0a1d8c481868f0efa1d8c4ce8679079e1d3c3bd82d104ed18163b18605133a10e459a8b3314ee19e41e883cf079a29d4347865f276229bc5328a710e3a175c2fa891112ba2f144c7958b14d20f842759242978b0d242914b358c0a1d8c48cc69514e9019639c80648ec71424302899d087219e448183d1079a2f145ed88570d9a195432f93b110be21f43b18a77166a29bc53c8beb13061c8c2eb87e913be158c2fa8a6b123215fc9aa8a6907c2042c27584ca8ec7240c4ce8bdb178a1d8c5f88bf595e21f84577476390b214244ce89030c0a2f6c42b86cd0ec52fce1e691ea966b29dc53d8b3514e92fc63f587e515e61a5457642cd872e0b325f6c903174e1fac3f0958315e12fae4818a7914ee1f743f48a7b2b0629aa284c605133a21644818509179a2f6c54188d309192f6e21b84250cba195c34d448d891a0acc1558f4e8a132f6c4818859133a18142848425003a020c42c869523222f9e53a82d914592f860468f4e8a130094216829b0a122ccc5e289ff14221fbc3f28a07142a4bb40518b7c97b709944ce478da3220e7486d4605933a216421b8435084a0f3c1a98605178a0ee41de833306520e2c1c2878d04ee1a6c32f8265084a009414d8505040a54f25e6c437084a10b436686c70c8e1a6a5e2c437084a1a8432a81ba8c0b0d4c4ce88590c0a0ee2599c437084a197432b869e8c0b0994194833310b20e2c1de8387004a0e2421680a3178a18141e883cd086e10940158827066200741e7829b01024cf435584d72782081425b894f23dd181621b84250d3e18145998a0e978b0f441e686cd0d2a4ec45e28a0d142a27e4356848c978b0994599c425003a2cca5e0c35314e92ed63f48a6a974f1fac3f68ac0948726843f5898e933b10e48fa48d3804a234a3b1c395286110e631a8439133a1d8c1e883cd275e2b7a3b1c76314861a3c34a8455087218d442c8437084a0f44018801d005610b41e68b930e9e1dec4139373047a2e9c5d6c6bb0c552e9e212801d166628325c9c68f0d2a240c5c487e516fe2e4c5cb80c90dd12e5e1a98031003a091c11e8c7a97270f441e6862f17170c8c9984b8987a20f349d78ae296ff0f441e693af14e1290e4ce8763087218d44818a4315be21f457087dd15d62b8a555c3d1079a4ebc5644a4387a20f349d7499d8c6a0f441e6899d0c5e0c8c3b5499d8c6a4d7431a843912062b844ce8ae30fc223dc538499d88722b8431a8859133a4f6c538499da6d6290c3938903003a0f3c01783cd067e1fb455c93252a12267407f8a9b276a03544458ff9105a0e740428aab0ecb15fc26947638c6a10e41e883cd275e2b7221cc4390eca2dfc3b149b1846a09b23b1c9030c6a10e44d887630eca185442c8acf15ce29d43ab8353171636145c44b8b920610dc212842d0d422ba411a87dd2bf209b4576832f048a2c724d8c437085a302c4d84b898d32283c39b941f194e1e045b7ca2d04de29723b2c6350ec91d8e21c8635086e10943b1843916de2dfe31b8ae696df2dbc573476586b61d925b7c3990c6a240c1e787550eae1f9442b8acf15da1a643a7877b0b5636149de4b5b8e9e2d063bd941e965329dc31b8a6e887310e431a83cd14ae10444dc4b0d951e28e42d2c33f0b492bf66538aeb01912a3e56b8639151926e64dc8b29150926e631c89b8887703547f4443988762a3c9d1868f0d222164012842d266e2bf422a86bf087209847418d3b234e2df4059948f219510e64818025085a2c345778a1115e22db416d87df013a29dc560820308712c364818025085a09845868a1315e62db416d87e3013a29e4561820301d52c364818025085a1f743f587e9158a29ec5b68b0101d5) (q (ReplayFast.packedGroup 6 0x1b9e27c843b031610e42e788d3050e09dc4818031003a08f439586e70fde0f441e693af0aa6222455c863723e91cae27c818b0062007411e843b0872173c4698277120610d439585530aaa2b0454c82ed11d31e34a7c82a08e57062c00e84f9006210ec11e828704ee240c373c85705da1baa328c3d1247913e613b89030876234c2e7843909f247dc0c5823904620b543f58ad30cfa2842254c3d10e621944304443b8206240c52b843913d21d649d1818b0442173c29788d318ce1fb45228abf159e1cac2d2854f18fa12fc4458a9d155a2a24474848709be12a2185c031003a4e8c11e418b831657440c584390b9e234c14382771206109400e843b0fd613e41858bc489f313e4481443b831610e42e788d304ee240c21d84f98aa61cec9be88ea8877240c13b82870872062c2e788d310ae47dc57795991916062433e878d05da28420c5c4390b9e234c1438277120613e421d86e710ae47dc0c58aef0cfa266a0c5c43b09f21b9c46985cf120610e4143885704ee1fac52491450446062c50946e7887610e42e788d31206154c3738c63957e2a663f78ae68dcf240c21c843b11a6173c2a9855509f209dc37387ef148e4514111899b9422062e17682a503161e32373c90311d628f454a8ac129be288c22a874f0ef6507c38c827707a20f349d88ab904820f441e693b1157218dc19f899b12b62574491888529fe4b6c3538a0705da1b9a4cdc75f01ee13dc4cb806b150123ae4758ac50fca2b02475c7ef0fce2bc221dc9e90875193657687e7157d10ee27c864d149212fc546872b08720cfc2e7852f11a6240c4cd854f1542295c3ac8c7d1562121c26f84a911d620bc21d8d79276a268a4cdc435084a155c39993d315d1193627c87230872240c3f685cf0a5e234c1e68a570eb2291455f8c7d0a9e12fc5568a9d1512121c26f84a911d620bca70899f264a193492144f98872173c469828704ee240c1e8801d005e0f341488c8b18c62b5c52087ed0fc22b3c55b8adb276219742a7872918fa2b249928a99150a2aa44cd80ff09f1322e42b8b7b15ae1fac5694b7b8caa1832148c3d10aa60a445bd8889956e1fbc569429198c62adc3f3829115b51ca61e6865b082110e6143827712060f4421c87290c22183463187370caa215a394c5cf11a60a1c5378c8f0e5229e42a9855514d6299c9cc8a7709e647ba394c277191e47dc14389030cfa27fc3948a770fba1fa453d8a6b05da10e42e788d304ee46441528c7503163d8405590da8e53295c6474439850e322c53782770e5229e43918c8f23ee19f44ff843914ee08c4537822107a20f3451b89c727622224538891f0c6e324e2eb85fa88731ca464785cf086a109421c8c918aae321639993d288730a1c2e788d3003a00bc2a78a67190a4dac9928a370872263a647c28714e91ca664585cf0a5e234c14385530aaa29ac5338a75050e29bc1108c8f0e524d7453b47298e520a1c13b89030fc613cc53d877b175a1ecc538873b0c6e28dc37994f2991f0a1c5378729044209dc4818635273229dc3f184f314f61bcc3bd94f30f661cec51b4c8b8b9e234c143827712060f4464585530e6e1ecc53586090ef629ec3f18a750ca229da645c2871206322c9d1885699170a1c13b89030caa0f448fa86090e6229dc643c75723dd173e14382770b9e31443db8a78990b197453a4c8198fa29a22e7c277171a173a326c4bf0c9a2a241f08adc98fb0f3c1e6876498e3318c5078acf0cfa47da2e7c2770f6e31c446982871206173c16a822115de0d1c42b83d1079a08c411a93b114922b5c43e87210c6e175c2fd8921105e0c0a16ac90315de1f94579828710ae284c5f081f505aa09748c84be1872a1afc66345cf84ee109400e85cf178b2f1450945f9850a44ca2e7c90315de1f9457985f915860a1c42b8025085a0bb42e783950d7e0914ac1809d059d173e481828710ae0bb457787e515e617e45618025085a07d42e781fd264627d416c8be08b9f31d462689f50b06173a63ac025085a027499186bf2b050c2e42b830b1346109468182ed054a4cf40f890da98e3317c63344f981aa0f8480e443b84ee318c56b801d005e1ccc5508c6f134610ec22f80d5205217ac8138661204213e45464c6f8e662a841ad83cf079a1dacac584bf0c9a2ac45468ae109be0f849214c698e6612d221dc9a3003a00bc550845f0875318e1e88c6298cf0074017810314920d6c47d84bf15422a3463389a301fe035427c902098cf4c9432e8ae898c71cc43084c5f84ee1eda5e2c0830bcd234e5e288d298a309dc5c64c4d83c64d5a5e2c2871376240c012842d189a31444e887ef0fca27144ea89cd29be4bb405189b3178a26aa628c2871376313413b890318a227143f3829113a9314614389bb189a50544c2854d138200bc00e80fb086a10941e783cd0dea040c19289b509ae03544e184e3204131364818435084a00741e7802f13a6157c3f589d10a86040c3998c4581f212ea469c2770f6e2e344e9428791a60a1a61fcae715da1f745744bbd957e27c44cf8ae7153a2914083834309e603545de4c3b8fc62b9a615c739079e12ea5ffc903003a00bc07c81010416150c3cd4bc5811a3d822f3c5e717892ff621b842d070e41825fdc38b07752fde00e802500d92fce212801d0101234e4698bf185e20ef259ac425003a) (ReplayFast.packedGroup 6 0x3447ea8acb1116221443088a905aa0e7c0a08155035e339c0b945cf810e10ec6378d78850f062c0ae808708760c340fa8145050e09dc4818a79146e47dc3ca902301a2035c4c7854314cd13e63028a7b14f21f7c53544c78c9a29d221dcc5f010e1cbc186874d0316057421a8425003a00bc37a8081063e507c3c0815907c740240b28e94861b0514043818b02ba007401781010a8603e20b0c161010e062c0ae8277086a1094397877b16b61ec418f86f482c3021c0c5815d04ee10d421281610a86157c5c6818b02ba00740a2802f010e05842a18101084a10d42af8a491542035c811853d158612b416a416182c2062c0ae8087028a007401780f918a207d621a8425079e157c39984ba82c3062c0ae8145003a00bc07c89a314920344804415f95d21fb455f41458206021e0c58903028a057c186808702c217d4017815d086a05641e685cf23d647bc6b78583155e13140864161861a062c043890307c607d2043c30d02be021c0b0882f05f21cec5ad4087861a240c3f5815f010e0a1c1e68857175a21f421d86370c762b5c329885e8877021c8fa430d82be00bc0c5815d086a05140ac8087050e09dc48183d1079a29dc526874505ee0c3442b8a7923ee2eb438d87910fd221f453586d513be2fac1cb85890b061a9c35f8a690faa2a0c37d82410c1229bc59485d71296491c9308925098e24ba186c28714ee057c043890916b61cdc39d8a6f111a18dc5bf416182be062c0ae8903003a00bc0b0888d02021d5c39c8d8516b5057e017818b02ba10d40a28159050e240c21d8a7714f61f7453c830d02be13e449084aa89f30a1c21d815f146e29dc4818a7b0fba29e41e1818b02ba0074017854d0202234a0afc903050e10ec1868a7714f61f7453c816102bd0c36186818a8877240c043843b190e47d221dc90308720a1c1e183e38316057413b801d005e10ec3db414583160574143827712060074017814507860f8c21c878109f25614080882f153e1b9c52343e392060a1c0a283c30316057413b801d005e29dc53d87dd14f21e0427c9585146e040446987b6878723aca1e4145850e240c1e883cf26b605141e185f514ee2ed453c43c38316057413b8435084a1ce42ac87b6828b062c0ae84ad25d1021e0c5815d050e240c043860b14ee29e43ee87e914f629ac25692e903160574143860b1206021c53c8a770fd229ac3ee8a7b095a09dc42b91f7079a293436a89df17d6162435d8a6914e20f0c1e6908923d6001c0a283e107c6111ca8e46d590b22932305c18b02ba240c04385f5087212b4974818b02ba240c04385f5087212b41438857003a00942e795830daa1e3410095ae8b9f173c3f58a5f10b227ca2e7ca6110b227d2256c435005e05645ed815488732fd43f587e515e50d3e305855e810f18d40c5815d04ee240c21a802f0de6223417c873b09f205645ad8161010e1f94475830d0956173c2a689a5154613ec0699020861b05745f9408783160574212801d02be3714043415f850e240c17c873b16b629ec3f18a6b005e062c0ae843504ee13e40ac83cf079a12ac0af85cf0a9a17144c78a6709a60d2438f80d3095a29a20b0c27709f2062c14389030f6e0be439d8b5b005e057421a8159003a0c3453d8a4d0fc629ac2a680fb14d60574212933b21123a540a1816113be080486d430d85f21cec5ad802f02ba10d40ac8425003a1f944758a630a9a03ec1a7908910b20c3421c89f6911b062c0ae82871206007401783cd111a040407c87390cee24842a6899b0fde23ac525cabf13d31d3c3bd8455283d266e5348a6b09ce1f8c6c28d87168229ea490c18b02ba0074017810112231ce41e784b4911b062c14383cf105e28dc1a1872111a624444ae888516ea22345334911868653cc25b8a6701ee13844c788e9ab8229a2469c903050e062c48488e914f61f8c535854d11a5242622a8a7491d31dec3a7941f0e72234e3738a66905f240c1e787e5105e1ce425d482f84ee20bc3db42d582ba109400e82d4905f062c0ae8435084a1564804815d086a00bc3d992ed02aa4ba44178859146a035c528482f93b6035c4f147b39546035c52546f3831605741438903003a00bc53b81f518be10ee2a68a9f0876291c08086e781ae402221dc90303160a1c53b81f50a9a2a7c13b84f90876173c4d080d32011173e39d94d48877057400e802f087603ea27cc73b0f021eca21dc34f0e7607d40ae8435084a00bc0ac8a5f061a42240a189f3087308043c690db1212058474a42d5810212aa0fac15d086a109400e802f11d62b043a7877b15321154a0f87390e7615640808a9f148e14f406b902283170a1c13b8903086a00c400e88d30b9e10e40c5843b09f207d416a85530aaa23ac3bd86e715822a649bb823d04be23a2373c903050e234c2e78439031610ec27c81f505aa154c475877b0aaa18d4110852f068e1fbc55f8a950e3e4ddc444865f150213dc379875e85ab08842fa854f10ae18d41e883cd0caa197c9d8885f10fa0b544908911105e25743738a470b4a2bba373c7eb1542292427b94f285ab0b543f58aa115ae175c38f85fa85ab2b4c5778723192507d621d818b08720a1c13b890307a21b9c30486fb0e6e215c16a8bf519ba07d411a8a110e5709bc59d8a5e85ab09dc481843b0dce0f4430487370872062c3f5823505a9)))) (q (q (ReplayFast.packedGroup 6 0x19dc14381fc83eb057c48187bd187e0f441e693b11206057c3de8c3f010e0f3457081f515ae0f4c16a8a8c83eb057c57789030f7a30fc00e8025079a194c32a8ad109ee18ec0fe806c82bf240c0fa8351039a057c043881503b90d4657487df157d07d60af865d11ed057e3de80f3010e240c27c81cd14ea299c9d1872914de03de1e98a6481e7021c481839901e61ef43f084f908721d6439481cd27462a3455083d315ad03ce0798af31206057c2fa839915de0d1c07b8ad703ea0d3e42f8857061b0f3416ac65f08210ab6481885707a20f3411f863310fa197c12086e905ce2a0a0facaef010e240c1e783cd0c7a0f4c55081e912b6259c491935503ea560c4fa94e514c20ab43b28ab0855b1d14275810b207e09de48183d1079a08fc319887d04820f8454184cb0ac6260a0fac8570d4e1afc35d8a8310fa09044a541e98c7a1c741e685230ebe268c2758677156103de481839902be03cc57985f515de0d1c0f4890310ae0f441e693b110fa03dc1208be1150503de577890310be215c1e883cd276221f431d865501ee09dc550867703ea0a1e2758ab084ef18ec27b81fd879a570413b40f795de240c42f885707a20f349d8887d0c7619543a289a30a0607d455080f712ce07f413bc689156107f61e6857f0b124d8c4fa8bd114c107d632a83d10e7a183c110823912d229220f4c15f12060e6442b83cd0ca5057e9d180f3010e240c56b81e902be073455083d303e9073600e83cf005e150c39988fb039a0d4462241e981e607a40fac4bf151907a656b808707a6321455041e18cb65422047c73306a2023a0eec27703b904165488adb07a62a8a079c0f3020a240c0f08a5702bd0786079810514ae04144e681cd153a07849d18ace83c3021c1e981dd897e2a220e6c3cf0a9e31a20d5ca2707a6287a09fc9eb07a6278a092c3d1079a4ec4543410592061fac4e8810514be2cec21c4105820a240c1cc87eb024a04fc521417584de2a0a09fc90302ea04fa0c5c09d059505d6481843907322f8442b413f8bea081c4f98399004a10b454180a31899049617b839912061fac2fa8439027e04144f9837510ae0d140838125112205ce0a286bb0d7e21f41208a82828b08fc481885707a20f34319887d04822a0c1ca8cc6827f240c42b83d1079a1d243a5887d155e1aec319857f065e1f5a092c9030fd604144f9810703c20d141ba84390732215c43288ab073e0b4c09286bf13060b2c2b1877c824b0e6416c8a82820b240c21c85f50732215c3f583cd072e07f45f68bdb0b061624a6286bf14be2abc43e8c1b15062ec417b8241020a26841a281091122227c5638141021f31d40e6410592060e6442b85f50872160c1cb810f18ea074a079c9030fd60e6400e802f02ba0414066817310ae17d421c84ad01e6268418080fb25d207a452f8371027e27cc1cb8583298a049209fc3cf028605d429784b481e7057448181730bea10e4256839910ae03343f583cd027e27cc0ee818b06ea03cc33b8a47028a2abc17a833f0052297c3a5810b110622143c39363111e218c4548cdd0ac606ac1cf82ad1505062e0ee80cd153e4ba42a08a5f06e2050c0ba417382ba007401781730a86040c080417382ba00740178ce2824b21f4092874902ba240c2fa8439095a0e6442b80cd0fd60f441e7852f09664d6c52f82f706e2051407989a1068a07a40ba814313e62fb424b86bf155e2a0c084824102520c720a2c0cd02ba00740178a4701f20cfc014888311362c9c4f9813f872e08046b141258e92240c21c85f50732215c3f583cf096a4cac3a094d319ba291c5578a8305ea0cfc01483730482220c447810b13e60e5ca3f4105827e05cc0c589030fd612dc0828145148d041648185f508720e6442b87eb07a20f3c1e682f5067e00a44418125148619dc55784bb0e961bec66e8a8306e64ec41ac887d020a09044474125867e00a4445882d12061fac2fa8439079e07a425d94d3155e0424092418b82ba240c3f58435084a157c54f8541202105ce09f8173031619840ae81f5096e10941438a7d0a8214147164287810e4e8c32e8277959e0f4c54e418b827e040c0ae81f5096e021c1e684bf04ee40541fd8405205905ce09f810302ba07d425b8087079a05cc0c5903120960fec25f827792061fb45408a3914fa2a44992833f005231f44c8888b14fe07a441680848317057404383cd16a215040b48a9d15461ca42568a7d1f8a0fec7e64173827e05740fa84b7079a05cc5a8854102d22a7455186490cb612b463e8a9b14fa3f141f08a9282e705740fa9010827f04fc081815d12061fac04384250bea10e4256814502e62a7c2518505039505ce1e781618e8212f20a2c15d086a10941e7834e827f057448187eb0732021c21a842507a20f3c1e681450a5e15742af81f510ae10e452382f5067e1c9c0688a430cee2abc25d874b0df61cf466e8ad315060dcc9d8835910fa0904082888f1132220c4b6892b0b4a17c42f7879f12961dcc35394e314bd0416082810b027e08044f941459206058425b8a57028905863f58a4701ae12dc54f4145953a035c5224087920609dc0c5815d010e05840a2830d087607d48fb817315e61e5481184b70f6505ce13b80871206058421d82870eb212a40c5815d061a07d40a28435005e1f841bb8a4915ae0cfc2e789a303d2) (q (ReplayFast.packedGroup 6 0x28463e8a69021207345338207131e1c940eb8103146e0d0438980848213041c07980a1039a299c0898a7b18fa29a421a8425003a0094216802f1376157c2a0810902064c941008a37020218d404e808101ae3c3471680a719ae4002084c9bb14ce0074017898f01f6034c2719040820f02840898435084a041c0e682090abe0824017801d041603ec2128081086a080c0aa874d004a2d744ea838b27b631f4169811d00b64c42083c113086a0f3c21683cd020e0cc41c58389158a27dc2c884db0a8a2aca083c10701420d5c1dc4107820e0bac5b2410785d6041c05081030615041e21b842505e21a840508357022610d401795d102122cec083820503f6056c47d8435084a0074017811e820f044c21b842505e21a8405095d102122cec21a855d17fe041a08fc0ff0aae0652084c25b1429041e21a802f02b2096c5ae89ae8143044c4818435005e04a43f480a102120eac083811f0f36265c17782e903fe08145038a2302aa4d1c1378a54823f10d401782030412082c0aa899f134a0bbc174815f1312262c137898c820f240c050810905a6016c09682e1023e050c0a2810713e1047e0178025023e0eac1d8823f05e230fc3a7833b18fa04720a1c1290692028408489030e8a04b40a2879b187e27c410484ad25d2273452e814305ee1dcc1bd9658828b02841788108825b080c170410981e604a448187e914d604244c7812d149a028442b82ed05ce05d44ff412d822603cc53d890310ae075c3c3936329ca2f6c66e85630afe1aec4ef8a8314d221f4083837f048204b2084c90302521fa40798a6b022629ec0eb8201040e12b497480288143240c09487e903ae044c07980a110ae29ec535810907221e1c9b194e517b633742b1857f0d76277c5418a6910fa0dfc0858241025a263c10384ad288104b63a2834909de04b442593550992223a084c90302521fa407980a114d6044c53d88570e8a075c1e68a4d05ee05145f5858904021afc35d8a69131e2a0c43e810909de0d241bc824129460c720a2c0f30142293448181290fd229ac0eb89df0052081c4c7810706920dec3b989030fd203cc535811314f6215c3a28173113e25cc9e781451096256c0bb81a710be140c09641a78692240c3f48a6b0e36021c1fa8c7d120a29a43cf84ef0cf230943af4177869222c46404145820e0dec17b811301e629ec4818857111e051435f86bb15062c7c43e4029805e10d40ad80f313be29343b989bb0036050c44f88a1110e21840bb852f0a82299c0b9898f03ea28dc25b8343019a00a20b9c37b05ee044c0798a7b1206215c0b9957e8143240c09481a7092e02840d48b3281431d1408982030412082c4d589d5139a26dc4c2837b08760a1c17b8349020e1a9c35d89b3139602341208bd1056e24ac16b94ff135e272432a86910141125e0898435005e125c101820902aa057c4ea449792062cec59941a7920604a43f48435005e05740d384f709522ccc51e849702aa057a254c203095113de1c28bae89530574017843502aa4db20d3c90302521fa408981a714aa2974531820304160e2c4ee898d06920a1c50c843b0d76296c5d78a3505ea034458f888317b910ee105801d004a2a5a143c38b16021afc6d741a7805e057421a815905ee04a43a281d70226240c01282871666080c10589f7134a0dec0a18b270692041c450889d1056219c11f81a7011a22945194287920604a43f48025085a0e2c5d782870f3628f424b809d08764e0451144978686075c1e681ff0b12265c552810909de253221dc425003a057404089e7041e04dc1a84287884a00740ae808103ae0f3c01783cd0406082c58080f9274a0a1c1a889db130e0d0c0688bdd111620b4458876513c90d460a1808d1bfa059477e428782ba007401780f913b2262c50b814301a2386c77e80a71f7d04a608980f314ee2bc41c5812906960ee40798a7712060a1c10482e185e21e6a143c0f314ee044c578890313a22fcc143879b04062c0425689f325d2297c0a18f191c7a02345c082e114590a1e17782e914221cac5174129920603cc53b811315e2291c09481a995d61e6a0afc38b25cd044e07989030f7a057c5998c3f02261f7453b81a9148e2fc4094c1d70406082c10489f313422744083834101a200a4094888a83d328441378a5e8353057c079890302261f7453b87bd187e2ccc1a581a9137a07a448187dd14be28bc1de82ef04de28420f4c34b070a0eea0d4c9030fba10d401781d70406082c10489f302aa26844e8810703524db452f41a98ede0f3c1e681a90ac615cc2698aae8227240c0af87bd166603cc21a8425003a00bc53c81e9050e044c1a88203041202040aa855f13a610e607d8b5c86a3240c0af87bd187e2ccc0798a7903d20d2c4de8a3106a251bc9e0838505de29841378a1286a3240c0af87bd16660a1c21a84251569044e21a842d0416005408985d2850f07a4143830903ea2fda16ac437086a0ccc1c28b16850f240c3de815f03d207d461f81fd803a0094ad741f5879e254a0f4c15f15de03cc53c89030f7a30fc59983d1079a29241a1872103ea2a841a982f127622b840fe86350caa197c56b8ad103d2256c4ae8923110a2d5c518838701d6038410489a3060a03444e941fd9206057c3de8c3f07a20f349d88ae103ea2a84577801d004a0c24568863b00da) (ReplayFast.packedGroup 6 0x2b479b412999aa4c8a093c12705e203cc36f825d024e0bc407986dd0dae007421282ed01060b9c2168025264604a48a78b7b03ea0fd445190a700823bd45818ef3050a2c2a0fac01d084a020c1e681f510e223620faca851146429c5ce40f381e6006c53c41a98036044c5794129803a109409382ed01060b9c216802526460bc41e883cd27620c240368129123606a45bd86dd1206021c04b885e835304a421b84250d4626e40f7887d120504a621b842503521a8c0f780f3025107be1e681ef150a282c04b85e683df0f345d09581015207bc4388c05248107be36b8125214e22b2093c127079a0f440fa8635275e10dc212801d085a2b740f78ae7050e1a6c56786390bd217bc12e805922d2429c30c8e7b27fe18c40414287886e10941e881a90e6208d414341ef95d2006c3ed83cd07a207d431a93af15ba10dc212863b0c6e2a24567825d03dd049e1e683d103ea18d49d78437084a021c3ed825d15d22b740938ae70c7618dc5448acf03df01ac306860f133e1a8439e834905d62a740f78a74824f0f341e881f50c6a4ebc56e8ae904ba021c3ed82d3003a00bc0d48acf0c721c8c544806b09e2267c54e82ad05d6117c53a831103e20d1452280d5024d0ab621b84250d3631c457441ef89f607c40f742878d4218220fac26903e909de2f88b3883eb10dc21281f50d36002c13b81f5159e0b7c51683cd07a24ebc21684370d8e0094991828712e90a4e933828784ba2bda13bc1f5086e109434d801d010609dc13cc9ad141d09de7798059079a4a2493285d9254d07d621b842507a210b41e681f50fb603cc00d811314f22bcc17582e507161a8413b93af0c121b1c37d87d284ef10dc216825f0c8e178458e41f5a6922b9c13482d307a209dc17582df087a29d4516873f03e909de21b84250d421834328822126fe29120faca4506e60d1c5ec41e1852630b47cb80b31c2507661e887190e461c6c3088ad283a715cc08641bba896074a0d4c3d1147d069e1fc8de483370bfc8554177872a37da0bac38b05a905ce3ff8c7482c313cc2a84133818204ca0afc72d16e90556592805a8207100c08140178fbe005a0a7c80f1b3d05162999196828712442c2412d87161b0200dc78f0035047e223868280d3111c034410f8896547a084c25d11cd040e2218dba81d7113431340a3889a49b2042c4030cf500a61e883cd0a55006e4818085003600a40518b3304f21e6a070ca550143028450340a380360214075810906aa174c05182ef27a203841c48714814703ac00d808502120d5405183cd08222cd431a89350ca6044c0dd959115b6285433e81032ab9042607580a3020f007401283cd2b5e1042075c11315da006c042838b0776041c051811315da31f455680eb00360d544cf84ef1699041e0148ae68207335c7c040a38146006c042811315da0e2c0798bc1077503ae00d80850779028e014801b010a044c4818435079e0094216802f079a0d4c178827901d6149c1df8af115a20e241c289f70146056cb0084db156613ac0cd40a184de288a014c01b06ae02140898a5717f62bb200dc0f3010e00a453a93a314de006c1e98c8514cd006e0798029014229ac53a8129003610d42128a6503c2155c08f40a1805203cc05084bf14c9028607981cd14ce021c1e993a314dd00a648180f3010a29dc3f48a6b0052174a047c1a320b100a6079890314ee1fa4535801b146e0d0c39382f5022629ec04285630afe160c53489df0216028452687730052023c4c784ef0206217c083949914ce153c2ea41079206215c0798a7706861d140898a7b0e9e021c21a83cf005623bc47a88f3110a40fc4b289c7276a0ab4a7985ef14ce053c537410381e629dc27782f506860284526810311e62594a7986350c762dfa081c0f314ee13bc08587451206215c0898a7b010e132c1f083fb14e22ecc35d82768143042c0798a770e8a240c42b811314f60f441e7878726b6539466e86a70d762a0c43e837f0482224c18e892911e653fca4c8a6f0e7a299a047c0f3022629ec4818a770fd229ac2bf8a690b06277c0858563003628dc1a1874510ae0bd4014869314ce52644b088ef11ea18d4354903f175a185c43e402986be03cc4ef8a77021226ea00dc11301e629ec3a7890307a20f3c17c810314ee1fa4535808f13760284a0f935b0eda29340838a69021e158c2c189df0052006c08581d9113e263c47881f52932299a087c0f3022629ec042810314ee240c3f48a6b011e12b442b812d021e277a096c3cf07a2044c0798a7b01424d6c0818a7712061fa4535808f13760664084c1db0051041e1e783d1022603cc53d80a126b6040c53b89030fd229ac04789bb079a15fc2c492d913be00a40ec898e814303cc042810314ee240c3f48a6b011e10d421287411569023e481834f01e60284533808707a20f4c0478a6f0e7e03de11c860e81430f3c07a854f02c1023e079890310ae021c1e9865514dd02160798435084a0284083808514d629d4094808f0aba040c08f408f81e6041c0508a75274629bc043810926d6023c32d80f714cd042607980a1020e02145358a750252042408f4129a74629bc043835d0a86299c1e98a650cb61daa08fca3714ea0074017898f190a299c07f853b09ea0354820410981e6041c050808514ea10d42128c90810b044c079810714f6))) (q (ReplayFast.packedGroup 6 0x2dfc53b8a650c7603ba03dc1f715722b0403d8a8083e3075c53d8b8903ee07c40778ac5134a2044578863b03e701ac54840f182ee005c1e680f117121044093801d004a0f34548806d2b8221c455983e1234a3dd4057924081e3005c1e684112736006c3ff87f9002e0f441e693b1024e0074012806d00361f6c0f981f515be29c45148ab9068e13f4189938701e107d60fa8a7714d60ab631d848309fa4a3a0fac3cd00f62b04517848305b221c48d3407b879a18ec8dd82d91446570403d8a2083e7006c3ed83cd14ca28745458a8105b20dcc1a3871b074e22ac4af946d0eba29f433b873482ef005c22a8127004a10b49918245022605dc2168025013a4c8c00e83cd152201b45a782988227005c18440f381e607c40f98a6a81e7263c0fb899680f718ec24183e124dd005e03d81130036200440b86d30db2005c1c2865f06a619541e883cd2762049c0798daf055a006c36c81f504ca0a920fac385076e109400e80250102081403640f38226006c36c812701e5044e03d80170cbe195432e863507a20f349d8812715c22a345778ad702261f6c369881710022b0c57984fd0d4a256c4918b5714620914a22401780f60f441e693b1002e1b4c57e40178cbe01ec1a986550cba18d41e883cd2762115408987db102e20040fa801715c22a345778ad714c22b0c27e86a512b6248c4bb8b572afa2824518856913ea1e7455840178c6a197c32e865500f6044c40b880103ea1b6409382af075e0d4c40b876f004a10b415b812515162a1454082cf013a27846d78017143a25f44938b56859f00c400e8025005e33c40ff825310ee264215bc455004a10b40048007015e0adc991809d000606d41228d5b27e90ade1e688371ec10abe03d8353024e009421683b7122e054a0faca91158a120c00341138cbe01ec1a98455024e007400d811315e61d3c0fa93d0855b0074212808316fa55741328c171402282c5068a1513f2281c2f886ad090645d20fac38b071d03ce012842d2646245ca1886d30006021a03dc6550cba18d40938425003a009421680f30fb61b64369826500f6020c6858a0b142227fc38e83470eb6259c9b781f5048a08fe66a82ca83eb00742128083004a10b499189f916fa55742f881f480f703cc3698127004a10b403d81d9a646245ca18407b80f60ab411f826501e61b4c3ed865d024e0f3c1e682d905c2076419f8347068a291c5778a2f1342325c122939b059e0c4438a8a9f15e20cc44f984db155e137c1c141d980f60ab411f82d901e61b4c32e812705be01ec156823f05b203cc36987db0caa18d409381d915ae28c438e824527360b3c1c683110eb62bcc1b78a6113ea256c15b877712ee2ac42b9874683b3049c13282ad047e01ec16c82e101e61b4c36c87db0caa197432f863507a20f349d881d90eb6258c466830b05aa0c445148a2714420abc27583e10f7a207431a801d004a0f34ad7840b081a08042f896628623091465d42af8db211541e68a29144e28cc51087ff072e0f8451182af090617c4938430b8c6a03cc3ed82650cba1b640ec875b12b625dc09382ad047e01ec16c82e10da60c2c188939b0ffe2764511837503c63462188c2cb14650c2e03d82ad047e0b6407986d3024e22bc16589d90ae60adc51042e181e61b4c32f82cb143901ee156823f04ca03cc36986d90fb6195432e865f0c6a049c1708125151a2a2c542874903b20d1c2eb875b12b6259c9b7830b03ee078c0f581f1150227844df89910ffe1a4c18882d500f629f40568a7f0ede121c64488308623469c2f891c886170d1c18d831306de36bc50e42e1824e0f3417091a5236a0bfe20191b685c30ab411f826501e61b4c36c87db0cba18d41e883cd2762049c1708ae115be07641a3875b12ce4dbc17f82cb14510bfe56f834701e61f6c60042e1824e0b841f080f30fb6195432e863505fe0dcc185808d05aa27cc188831b868e0e9c455895f0eb61c6c38e8ad68623078c0f895c1130d0c2e1b987db155e2ac4554871b068e1d6c4ad896712464dbc5ab83a7156607dc3ff8aa485ff03cc36987db0cba18d409382b7155e2ac4510871b068e0914167875b06de451a17ad387074d08fe07986d90caa197c1e883cd2762049c5378a7114ca08fc17a83e1056e29a217ac3cd234a17c48de42e19e9e0fdc7a942d5879e0f34a17423f8cbe29941e883cd276229c407986d908aa049c1e78025085a08fc001809d122e0abc1f0942f14d10abe00e83cd1afe56ea11fc65514de0f441e693b114e2175c32f8a650cba29dc07986d30fb618d409382b714d213ac1f086a512b6248c9aa861d0c420abc11f831b1436132c9cd82cf072629ec2b989de856f007401295c12b5d0ab613280f30db2197c1e883cd27621154093801d004a0adc1568a7114ca0b54ad782e107c223a2170cf3d015e458a15bc01d004a10b4001809d122e3454add42ad855a099407986d30db21f6c32e865f024e0adc54582d505b20b7e1658a2e85ab0f3489b913507ee44ca15bc65d03b218d41a3875b12ce4dbc4b1891f0e0e195432f83d1079a4ec400e802503ea0b2c50b8a29144e28742eb85fb07a6287c64b806c855b099407986d30db21f6c32a865d0c6a0f441e693b1024e2b845778ad70bae0d1c38e875b12c6259c48f936f0bf6000c0fa82cb146107d616c8313226e) (q (ReplayFast.packedGroup 6 0x44c00b8437084a002c34d828703ea05d444a807b0036206c1ca837b0fb609141e883cf004a336ca18831d05aa1f1c38b873d03a505d60ba8113003601ec1228017024e10dc21283d1003a0f3c012842d06a60e1c136834f08d20d54040808302ee33c41db806d013a501499e82090cc2196413984b71a06206460587c70e850d3e03d8245024e0d4c1368387002e10dc212801d004a1a6c350865900da05dc14d417580f6091400b8127086e109400e8175046a020c350834f06a60d561ac955c869f109400b843702ea08d4350801d0106044c00d807b048a049c1bd955d04c20d3a0bac0170226006c1aa837b086e109434d822100f60914093842d06f20d74118817500520d6c916834f058d05d600d83d1079a206c361817486f71d343a7881a86f30f441e692e1044209141ae823105960d3c1ad817486bb1094018801d010608f4aae834d069d0d5621b8017084a1a6c03d8245024e0d4c1aa827306b3000c6c9834e86ab0d4c21b8017084a1a6c03d8245024e10b460593a5069f11a4012842d013a000c9f491b12b4a494218ec245086e00942168cdb2862302c14c4203844209e4118817483a72b9c556899f148a04ac54e41a995ce062e56e8637159d05d656e8a7515ce2b3c0c58a4481e31b14164407b802e2ba400b807b15da005c03d842d086e1b2418d8175050e074c5f384250d3606a43ed81270ede28b456e8acf04821ab407885d7236647a44be85e90c3d074e21b842d0d922bb4516842d004a4c8c0938add0d5a0c720bac07b0352005c21684370d920c6c40d817515d22bb43ed8a2d0ede2b7412086ad01e225f44938ae729fe2b3a0bac01715d201ec00b88190fb610b421b86c9024e074c194832f02ea1cfc5168aed06362b743b7835301e225ec4be888512be2b9c34b8a4483a71f6c1a9834f14660edc1e783cd0b8e080c26989d903a628821a7c42d086e1b2418d8add15ce2bb4120876f0d5a0e040788d7512fa0d241058203133e55fc4f8434986a60eda188cf5f21b2029474942878cae0a1a0d1d07d23963d4c8e281a30676276203dc017024e10dc1e8842d079a044c00d831110061ff403d86c7049218bc5e6824907a20f34317864f068a191c2168025264628b4567834915ce2afc12483d1079a18bc3278a8909fa0d1415491c086933ddc7cc85f104ca3cfa1a2cabf09062a22055c0ab014e396203dc0170226006c188880300f628b21a0ce87014a433203dc31b002e10b40129323024e0c741a08345015e01ea1a2c017157e049c56e834109062a242168025264610dc21283cd05563d447a786191eb6196434d8acf1eba17c41328f36868310b4012932306770acc1558f52863b109400e833b23963e6c05580a7011a444c769831d13e10cee7b88425003a02bc056808d015243644f88e93063b07ec040431b87a20f34376411d8e9e009401783cd08220c2ca2c806b0b0615fc08e4311802e2f9c03d430b802e0f3441186610821044e00b8ae880f7049c0044017822601ec00b8a8d06160c4455884ed09d6137c4d18aef2b722a82188c01d004a0c42185c07b151a0f441e693b115c2005c00e802506160f845588311ab8201b2185ca8d079a49e4547863b26922bba183ca6b144631344f341618b86058427d84f5158105864cb8161134104961838995024a264a183c307024a13a454a4307954a13d454941f1860e07c45528501155d0c1e4cb89a109ce2652170c435079e10b41e684d309ae046c2c8412b81aa04aa16fc2450f850ade1a183072b2d0abe1e783cd0236136a103c435005e056c678815884032bc42b48ac083eb1c9c38d8a4683e313bc2748ac0831718dc383412589c613744cb407b802e0f3420881f100f61ef400d801707a20f349d88127086a109400e8025005e049419383370e9a09b440e806d03160ab411a8083079208047b985c9040e2d0c0fa418b879a354c6d58dc11b220fdc05b82af04023402092c01700f607c4093818b056e0492167c8f926450ade1e6858e824b11541e883cd27620074012812514ca0adc0368299055d0ade3de8437085a1b2c50e82d916cd0abe3de83cf004a10b404e871513c24b6453f8573253e477c0578fb48317115400b807b024e009421682af024a0adc35386ad143a2fdc14c818a856f0074012806d00f607c409383d1079a4ec400b82af14ca0ddc00d87db29d225ec44287bd086e109400e8025085a0d6415b82cf26461b2c50e8f5f2396023405680a913c2436474981f901010b3e4c0936f00361f6c22a829913c2078c18a42b7824a0b6c16c8a01143a31ec110823504622c32157cc05079a21c41e69543248107c6089801d004a049c0368455085a07c41c38177274a02740ff83c9053107c6089801d004a049c00b807b0f7a01b41e883cd276210dc21693230d961b940f89305266e2df443886790036204c3b787db024a2a2c50e871b01e23a644bd41f1824e005c21680252646044c00e835300da006c40b832f02ee07c45be42ad93722aac543863d15bd07d64e889cb0c7626fa0f8c127003a00940368177086a109401783b715aa07fc7b98b910aba2d0a0bbc425003a2b5404040f18d5a540203dc01b002e0f3403d8813102e20045788ac5171210441568a9080f705dc00d801707a20f349d8812701e2075c0f887f90ffe4e6c079806b00f6) (ReplayFast.packedGroup 6 0x32076c0ed02ed082e5ac82a0831700341e7820b265e2d8c0c5407d95da1fdc03e418b81d20034084818a841703a4084800d02ee062e0c581e9901a2a720c5c109166a2a720bbc73901e903a6074800d02120f3c54e81758e72155425a407d953a2bb43bd807c81d3003440689030412042407487390e5e2a5454f87e315d62a8a074c00d101a240c22a820902122d6c07480f5152a2a8c096c7e30d562a7a07ac3cf0aaa12f2074c455001a2d6c406842d004a07ec04e82050412042400e83cf005e06249c480e9086a10b42c880f5048e2a544f18aa31406287c2b682f105ae05d2095c00d101e08242a9814f0d5e065a00bc3d1079a005c3154109886e0f4421683cd02121f6c095812d02ee0b943638269275d05de5fe8aa6825b0034096831b04160b7c51681e909321f6c0bb820b0eaa0c6c006812d06a6109400e82490102020c5d393c1077a08146788dc50d32075c0c58bbc849310b401282a726460c6c0068249141e0a8434c818b053609948f38fbb015e4aa2124c2d71ebe3a4c1888207011a01dc13789dd03f626da105c00d05d60b945078b6f040f1e0458941e995da1ab456e41d183d228ba0d1c6ab001905de00686ab15cd04ae08487db010e0034178939902ee04ac0d18ad307a62a2c32f86e30d2a28445cb8a2f03970b5c004417787a20f349d881090fb62bf4006810903960bc43ed849902ee068e32a868f0dc505de22a800d16b64e6417883530fb610d42128031003a0094216802f079a59841dc83bd02ee4c8c19883890346020c11e801526f603ec0c493c10f6e16440b081d90cbe2e4c0e8876703fe1f8c2ce89f7146602347d041ff94460b5c50341d9804a3dca0d1c1a30019072e006939905e21f6c24c8031003a1cdc39d8aeb02ee08f40d1c695174e0a820bbc02f086a0bc43ed835307720e241c2815b085a0094b30932317160ef4043801d04da56bc32f820b026e08140828b5f0fc6168c4e2412b87a20f349d88afc821304240068903101a203c3fb8437085a0d4c134812b0ea2092418d864f17fa1b241a283b706a6126400e8025085a0b1c04e93c503fe07ec6d38d8116be32c2095c1d9001a240c404880f0932109400e8025085a00bc132899902ee02747b281af03fe07ec157816101fe02045af81cb136a27444c289c30e4204aa0bbc265120607641d7800d0fee10b421b880d0d8a09a41a9880f084a00740bb8083123a081c13c9567086e36bc21a8425079e10b42ff869f0672500461e865903aa0d140d14177801a09944cc83af03ae09a41a986351012203c4068499084a007414d808102ee33c45de41d9801a240c3fb842d086e2034362826903b2099414388c106660ca45ac829c850f00344068425003a020c1e4956716b209e66858a0e83b3009421681d884632adc5608a3d0e3a0ada084c00d1206203440487f7084a0f4400e8025085a0f3400b862b02120ed41d688c105ca020c99181e104ba06a42d5854a82130034481880d101e20243fb823107660ebc1e683d1002e18ac4818499001a10d42168109035209e41438aed157e2b9c56e8acf09e618044ad892316ae28b46d78245278a000c6c842878e021c3c3dc94f902a909e6006867904f215bc5ac4279866e354c6e0826d016a4cdc63b4109801a0f4439b86090036183c0848b59047f08fc139cc3d191a31640548d42847f00942168239a8624c8a084c1092acd08c61e683d1001a20343fb80170c5620241e7823103520d4c39b86090036183c3d183c9277a0ca41db4231804a10b407789170691080e0578f4083a346dc8e8861923a905d60468f5882e32b9c2708aac824f000c741411d8076532a089d13320ca44ec4828fe481e30664045407b945e29dc62689f280370f4430793370c11005e21b801d00560094216802f079a2eac37786c4801b049c21b842d002e01ec1228113003604740b8822102ea0e1c006823503a200a43fe80f083a3006c3ed83d1079a2914573937f0c6a04469d7818a801b01ec0ba838702e2088408e800d0cf2044c00d87db048a005c093843707a210b41e68279050e07445228ae726fe271c31a88850c124cfc247895d0df21c0454e943904e629b4088899e83a309e4110801b1006006c3ed81d1148a4dfc57341d18cf2006c3ed83d10c6a4cfc5228abf15ce2a741a189c703a251b20bac17104420474006811300361f6c03d801707a20f340ba8279050e206c3618a4515ce2b749bf81f58c6a18ec4b5417582e20034089807b048a005c0938437085a08d40ba802903a61b1400b807b022600340b8817500361fec1ca837b0cf20914093801d03a60b1c00181f5068a36046ef41f582260c2c00d41d3804a10b411f417580360f441e6881b0d86080a0b8c171001a19e4089807b048a005c093843707a20074012842d02ea0a9413c89cf050e183432c86f904d601b414c809d03a60e1c4d483b683a70f4421b8679054a09e44e786f90036206c55d8185872a26a20bac00d0cf2049c212801d030905c60068679002e0f4438086111a1e59cc6ac411d801a005c08e843707a209e411c873f139d047617c800d0cf201ec0938425003a00941188d03074a0a9499e932f0a9202040b8806d023a0e1c5f7411d8226006c03d80171036208c1ca811d0b99003600b8437084a002c34d86a102ea0d340064175824e))))) (q (q (q (ReplayFast.packedGroup 6 0x76c0ec81e903cd07b616d8a0e83d307dc0d18a0e83cf005453a41db9a6a18b459641d9802a240c662820b0019062e0068ac1100a2afa095c0e1002a00343aa818b120604ac2498b5b1042068c0ec9379140d076606980e10316240c0958493002a1d540068b5b104207641e883cf0346079c0ed89fd0f020f2438b41db942a064c0a0843506be1ddc43481db113a52ba0f3c0e10316240c0958493002a1d540068b5b26f220820edc34712f6076c53183770e8e158c2b482af14a5076e4548c1083b3003400a81a326f227fa0e8c563055e041a0d1c00904fe39520c5c755002a00341e1818b16b61fbc484412b801a034c00a80f301da1d5409693e30fb604ac0fb8a67146e1c7c1a1959712ba22140cb80cd060904ae006801501e603b43aa812d27c629ac51e81e32b2e279c4ae896706d622149b78a55127e0b6c4e38a07157e088434a82a481c3034c00a800d0e321ce439b872f0e760384079815f025a04ac3ed87a9032e03340d181f7156e28f4118822104460a9450341a394de28dc15b822104460a944ff415f802a29dc0fb8ac08257240c070800d0e721cbc00a80f3025a04ac2db91cd01623b5a095c01514d60e7400440e1801a1cbc39c80e10256057c0b7c161025b170cae0812c82bf003439780e10256005448183c302be29ac55f94df14460b64867415f9206003439d8737002a009421687ef14ea29bc51b94df2646286c792808d13be0b3435386bb14e218dc12094f30a1653fa095c01512060f0c0068a7715822a64a6f8a2f05b243442d790ce81c3003439d872f0e72034c00e802f032e03fc09580e10b865704096814f95821374557412d89e61422095c00d0f521cec39b80150062007451b812d047a27ec16d8cd91ca50386879800d032e1ea439d872f0e6e0054018801d025629dc56980e1025a08f450882db216504b63d482a0825703343ed87192b2e0d0c9d340e18be2446a069c015001a007401780e101e6085406987db02561c6439c87370e5e1cec18087a902c205b44c289c1139227444da80d51faa3f842f882b6825704b400a80e101e60854249800d16b604ac17089d5086a10b42c589c30ad20432095c0d3002a03840798215092600341e483d1079e04aa096c0d3002a03840798215092600341e883cf138a05bc095c12b0e2d034e00a80e101e60854249800d1206034c535812d03162d6c9cc864c825b003439c872f0e76057a069c903002a038410a80f3001a007401780d3025a03ec0a7872f0e76068c1e1414f8fce124c006814f16b60d9c4ea8aa30f660742069c01501c20854079800d1222263c4dd801d005e03ec533853d01a63f6a0e8c53d1fb5068e00e802f02022a643f794df153e27445238a2f0a7a035c16c900082bf00541e1800d14d6271454a8ac1147a07ac1a3815f157e2214a6f88a914460b649c5418b802a003452583c282b31c7431b875a829f00540068a9913d20f0a084c74d0e9e0f0a070c0e1005e003421a9532820f29a42b48a7a81c301ac00a8031003a0094216802f00fa51544dd89c504a60f240fb84830926433416c80ab136623e4792407d801a00c400e8025005e04dcae0891116ba27044e282531386120c272924912aa4a2a00ac14f00fa00bc21a838502b200940708425003a0204084800d002a0c3c036818b0a9a041c54e418b922200740178439138100560a781a3070a0e24012842d122e0cc4212801d00fa0204084800d079e083c00a818b0e7220d20d1c07d029e00942168917084a00740408aba831700bc21a8159003a27044f1810114a20d449d28a1e829f0384006814f101e2a9a0a7c0e106920384084800d029e2a540c58aa3034607a41dc41a387660d5c48187e3153d062e03e814f16be04244e080e1001a00943fb93590772511c7b281b30346168a0a7c14f031607620d1c01d005e517a0c5c00d003a01f401783cd026e03e49358998829f30ac006412b886a00bc3c087a502b25152070c0e1075a0ed4460800d01c2203c1da87f7084a007403e8081021210d4216802f079a04ac4e28a95140e01dc72a81e703b6265c0a789e682570034070880d076a109400e807d010204ac4e6414f8cee162ca99842a825707b472a8077141d0386169800d00b6053c39c8b5b03160bbc174820701c22854519826f14c50386070800d12061f8c355800d03160bbc174820703a10386006818b05de0ba4103812b01c1062e09589030316068c61d8abe83170b4c02d800d029e1ce45ad8aec829f04240a78a9c82eb1cbc5ad412b82ea04aa0bbc00d00cb0f3c0324175801a0f3c032814f801a0bbc174820702122944501826f143d04b6488800c8257042400680e9879e0b4203ec00d003a0f3c01780e902ea0b4c096805b00fa154c0a7812b0d5e091ca37958d16c603fa03ec17505a604b402d807d01d200340848a950aaa1edc3578248825b01f40068109079e04b20bac07d01d2003408483cf077a04b64078175152901f6074800d021204b40bb807d077905de0bb812d0212003403ec80d00f905de00680e903160b4c02d81770493091c1a983ba848f10dc21a842507a200ac2168333070a0e24413886882ef04b4006810906a605dc1d6838b0f6e15545514177825a03a40068109079e0eec3fb8175154504b600683cf02ea00340848177025a240a0bbc10903d2) (q (ReplayFast.packedGroup 6 0x240c064809700f50326006801d084a01dc04186790d2a22540954097801a1e040ff8097148a29740fb833f0746229c4bb8aed2afa0b842b48aac812f07dc006801d084a01dc04180810632025c06480a1148d03263c081ff03ee0d1c9d4823a812f003400e842500ee020c18c878103fe1db41e78a5f146a06b4531959712b625dc3a385630ad24b64529407b920607dc006801d084a01dc0408015004a10b43dc94230e5e025c52380a114be0dac2a3809d00f605f49a640a1867e2bc4a6b88a712ee55f45048563040207644f94097801a1cbc38c8425003a01dc04080ed03ee0d1c0b7875d12ce4dbc04b81ff0745025e0fb800d084a007403b808101da0f441e6836b0a8e4ec40e5407782da034c03b807d88aa00345ad801507a2009421683cd05da0b9c9cc93b126460f0c06489030dba1b7c304825d00fa282c50889f9141a285431b86ad05264b4a03ec0c9079a179c04b90a7173a2b6c5648a270d5a3bd47698ef9127a39f203bc0a102da034c00a800d07a20f3439c87370e5e1cec03b8a7714ce29bc51b84f305da4ec44ff8a7104462ca44b44077801a1cec39787390e3202840b680d303ee01dc51d8a470fde0d1c279875d05ce259c1178a1680ef01dc03e816d01a6003439d801d0e7200bc07f86f908aa00540cb819504ce095ca48821280fb003439c801d005e1cec03b80ff014207dc39787370e3205b4069801500620094216821505da0b9c11e932300fa1fbc48186dd16321bf4340407d803a00bc07f833f13422a7c4e880d110a22daa03bc0a103ee003439d872f0e6e1ce40b680d300620074017815902020bb411e807d12061fbc4448a11153e2744111807701ae387a03ec03102da034c17682e7085a0094991800d0e6e1cec00e823d005e10d436e86df00d654cc0f7807d21cd0566006816d01a605641b5800d0e761cbc39b87390df6005421a8031003a0f3c21683cd05da08f459d83690b220f0c19884db120607a436e825a82b300343978737014205b4069815914b2297c17682e70fde27f41218a1882b30cfc38c8371014207dc06982d3073e22ac4438305019a10d4017918d03f2065a050c16d01a600540068a6b02b605640f589c506d6295417682e70141056600a8a6b02da034c00681bb147a056438c82ed05ce281c51183730325056600a8a6b067e1154169800d16b62b141bb839f1156221c0e081590316240a0e0c6950d1e281c96d8ab6837705b422a80d3002a003439d8b5b03761b7436d890326d60f0a0ddc16d001a1cec00a8a6b01a61edc0acc45516b62b141bb82d307a20f343ed86d70dbe2014304862b15822adc0ac8ab882b700540b680d3001a0094216809d02b606ec2a383068377003400a8a6b13ce0dd40f18211042603b49f18a95147a1cb40c982ed140d064e19f82d307a2064a0adc01514d6279c0f1815a83270e7c455888725b60c0c55b82210e6e2c520adc02f086a056c0c9945510d227120c9c01514d6279c1ba80d305a6003410882130f4203b49f180cd152a28f4396833f1a8a0c120b6c01514ea034c0b682d300b605d4481801502560034a118781032629720d6c2e11222294c26e8a508327034c0b682d300b605d455f81f7000e0c544538aed12ee55f42d0853282db05b40c980d305a6016c0ba8903001a0054662812b0ef64d140d68213026e2cec3d041ad801a0b4c02d8b5b0e7610d40cb886928960e449884193885a009404e801504222aea0b6c00d01a60b4c02d8b5b0e7605d44818015198a04ac3bd9345004a0e5c0b687d91262064c55d8025001a1dec1cb87d91262005421a802f186654cc0ea419385a6016c00e802f032607e407f81ad0329064e0dd819682db0e5c00680d305a6016c5ad873b02ea240c00a8cc502561dec9a2816d03b6064c0e0931083b7007401781f9036650920b6c01d005e04044e6816d03662d720bac015001a131c0ba815e825700540068cc516b1034e00a800d0256240c0698cc50347001c00480b5015e316c74a8e0516b2000a070c00d0e762912069c12b12060384069800d100a1fcc0d181db0416002211fc91104630584118423b81da04b4118d5970eba1c7c51d420b83ae00540068435079e10b4105836b0426164407692d905b607a2105c1ff05b60b645088a1513fa27e43bb8245068e0e8c0e988a70d4e57820acc34705ea05620ffc37706e2298a0f4ca11142a280c4eb8a05068e04ba0edd3790019072e21683cf086a164496c8347025a1d744ad896712ee4dbc0ed81cb062628ca0e5c34706ee15a40e587c515361ab450f41db862628820e5c569025e1f144f686ad13b1068e00693790256240c00683d10346072c34786550c11072e22a812b120600340e58b590d9e0ccc11f41cb8256240c0d1801513fe0384069800d0062007411d87b9149a1c0c685823d04de4f8c50d82131982091467a82c6834700544ff800d0062007439b873b0f5208f4685412b802a00343ed812b0786057c9c494df034627fc0e58a1a8347003400a83c302be537c0d187ef181e28420d1c1ff0011057e6318a7482571f6c00a800d0e5e4e649b884c681c30384095800d02be005422a8b5b03174e641e1415f802a00340af8b5b098d057e69a862d092636dc1ce87708257240c095800d031620140af81a326f228420ecc2af155d062e09589030316) (ReplayFast.packedGroup 6 0x1ec03e806306ee00a41a380170036003440587db079a297404b83a71156257c0fa885a812f07ac0f189cd06d627c203ec01b001a202c522407b80c60ddc01480170c2a006c006880710161f6c522834707a224fc5ec88ab0c6a06a444387370c1e08844e3402980360034403880b15cd005e00d800d100e202c5738063003600343fa880b0fb60f441e68add15da005c1bb863500f62914390885b12b625744b38977110a4dbc03e802905f60cac52e86330eee2892014c00d0036202c52287f50ea2018c3ed843707a20f3c2168b590e2e1cdc56792db141e025c0148a5c80fb018c00d800d0fea202c57683770fb61db43e086a7063501ee006801b10161fd400b863500c62bb41bb8751068e1f6c00a83d1079e0f3417c873b0e2e1db43d2807b12b6259c4bb936f0f820e8435392e117cd01ee3ad871f26562a7203bcdc503d9018e00d800d1016079a014c31b0a8e1b2200dc015001a00a4031890300fa201453b80150052018c481800d00361e943d58a6b086a0f441e7842d08aa1fcc38b8753280229a4083807a80c700a400a87db010e003403e845500ee0f0c5ad873914ce0f443bd937714de0f4c532873b146e29dc0b794df1436018c1e693b10cbe29c4594824129e6256c49194ff0d4e1b8203bc07700fb00a40f34077a7320032031c01b002a003421b842507a200ac21686790f5a240c0848895104d00a601480150212006c0068437084a0f44018801d005610b4031807701e60e740fb93e300b605d4413800901420bb403e8a070e6e08f412d40a180161f6c043800d084a254413b829080ef018c01487db010e0054084801b001a10dc21283d1005610b41e6807702ea209c00580a10012032486e80cd1caa254485a85f10521033615c8006819300349cc800b0fb6021c090801b086a00342aa94f9002a0f0c3bd9377111217a42f88ea104be39aa050c029002a003416c93990786537c51187ef145d01de00d800d0aaa10d402d849329f21ac4003406380521f6c00a800d00ee018c22a8493227a057a031c00d003610d421285590e7200540148b5b031605d2014c01b002a00341e883cf12061eac3d280630e2e00a42aa807719d20f2c25d407b89ce373a03bc1eb03ee2712031c01b001a1eb400e8155000e5014316402980362d7c48180770052003421a842d0ea60ce4199874d0e9e500403d80a1147a2a545628aa515820cfcacb812f12b6279c44d836b03f2295403181ce8143240c3a7874d0ea601dc014801b0a5e00340fb80a1068e08ec4b289130b7e170424180c900d629fa064c56903e5028621a842d28021d3c3a683330ea600bc5788aaf014215a41b592152a5633f203dc74d0ea604b40a785c280ef01dc03d87530e9a253c6b3407b80ee0054079800d00361e943d5843507a20f3c38b805b09260b4ca7c81a280ef00a400d800d0f5600741e7802f0aaa3112014c00d00361e943d5801507a20f3c17c87170ea60c9c3a695c5005203cc0f880770aaa085467b40778e9a1d4c0f88b5f031233da014c435084a4f8c9ca401b801a109400e80770106371400a801b001a00a453d807b0f6e1fcc53a407b802a006c006801d084a01dc48c80828053005400d801d084a01dc041800d0f7a00a434a84c71206032441040298f7a005400d8029149a28dc535800d0f6e1f6c03d897d12be0b8453480c90f1629da064c015001a0074212807701060c6453a407b8eee0df43de8a090e8e07444ef4029802a29ac006801d084a01dc0408025085a1e041b58547013a277c50d81e5011a3c940be836c8037003400e842500ee020c0408029147a0cfc03d890301922afc18c8ac10e42006c0de816f0eba25744b3888526de025c52a836b0a8e279c51181e30625025e19f893f06060b4c597401b805201ec481800d147a2afc3f98ac506ee007421280770106020418c8ac10e420cfc37d876d0f02295404b816f0036256c4ae8967113622149b793cf060a0e8c0a080cd03ae064204bc015001a03d407680cd01e630e203dc00d003a109403b80830fb64e2455f4029801a00742128077010600a43ed87e70fde4e2457687b515cd00a60fb800d003a109403b808112060324014877b0fe21fcc0de87b901c20cfc03d809706e20e8c455895f15ce08ec1184097801a240c3f98a5c80f700343f9801507221eea014c1f700ee003403d80970df61e040ff80d500522be405093a9003500a6068800d00f6035400e842500ee020c21b842d063205141698029048a1b140e940d1801a01ec06a801d084a01dc041801501a20c645f3814481ab0b84488812481a3003404b878103fe01ec0fb8af901420e8c455895f047d006e3ae95970ec21c7431a801b1481025e03d89030192003400e842500ee02040de87b90e321cbc04b80d081a709140e940d195f205840fb80d10a8e07fc1d388ab12be1d7405040d195f2034c06888aa81a70e9c18983771465034657c895f109e1d7454f8a471342035407140979206032400a942307a20f349d8890301920054006801d084a01dc041808128460b4c03d81bd0f721c64397800703fa1b9435380af15f2058407381f7086e10b4365854703fe025c06880a1948e028452f40d18eba256c4bb80d10c6e2b8c6248a5a81a32b6c6248a58812f025c0018f6c812f49742cd802521f249847b28f7e80f7))) (q (ReplayFast.packedGroup 6 0x76e7108e251a3a387a0ecce8304fa39b20e9c3fd07ee0ffc92a412980a204a20e8c3f707fa3ab20e6c4b30961072e24e85e907a9070633786cf0d8906f62f684a507a9053e22b86cf029d06ee7088c731bf106e66358e0d18da37e20d4c3df035106b62dc8ee88357110c2228eae83530ffc2ad41a39db2040c71741978cd225ba0c9c03f1c5d04ae289812a8317381ca678eb08307572c76b418180b23d120bec189033603120bcc29b121905de9e484d30a3a155a0bac1b9000903fe10f80fe82e714849fc4171a7b24b7a0afc15f1f5d05860b083d481a31864068416fa3b64cdc89d416d80b23c020b0d3d90cce14dc10d4095872e025209dc04b00de0604061878902761c241af94752a26085c019415f8006497a0adce39242e387a0acc0591e81053e337946282830fa423e943127c104fea0593e1099a0cd40e7412f8646041201ac68d006904b679d8059226504ae33688ce824b010c02895372a1d04460218dde82171014a39410980760282068c04f01a100360068a72820f00343424105801a093a07fc00d0c8103de0068dac81eb003442040f3801a57fa076c00d297903ae00693f081d3003498b40e7801a16c2071c00d087d00ce0068032819b199c9ee9419019903461598669062d03260648b3f01a1038605a80d581aa4342050c49d06c20282068c0c901a1036e72b80b52195035e0c78e53015e37fa06ace5301b6433a068cb851ca9032606490dc819b111c97a40c98192097486d80cd01920fdc59c8219050a348a066cb310191025e04b8f248193025c0a940a38552028a04bc059012d012647f8048812f025c31680cd0192021e006932108fe1334a52809f00de4cdc42081cf064a0ce4043826c819b002404b80430c5a033467790ef2206377c3828c1f07ea116c06990b901a2347488240cd812e033406480d3801a529422d8dad02a21412066c0cd183e436a066d05921c6145406640d1801a543c23f8043294a027c03792fb053a19bc3668c0b04d652d42f18684819b436c85a870507ee010422d850521c205740524097812e19e4064c00321b5028622283dc812f025cb1290dd0012116c97d806f01920284875866912f221d443c887b2666238c86d800d08860fdc02083212a2a121428684990b2e155c34687ad087e11f488040a18192116c97d827b0142033486d897910f619a4190851521c503364bc88790cd20f1c82c927301a20fdc06640d1a1ea53f487b40cd92f221e447182ab11ca1d242218489090a33e42cd8cfa8143116c282815d21fa448c1fb80410142416428a80a522390286282815d24e6152489480a11fc5032699b90b4817f010468840a5893a16b408740a18a1e166c59040978e0a43ea046c8dd10e625e2043c00d0cde116c6d686cd08fe01bc42080870826188c5b8948d1bce17f2043c00d0cde11fc03884570c7e210a03ec0591ef101ee8d680031eb101de0578e0c80cb100c242406388ae060a01bc03700c602d405390f100063ca2031c037219a25fc8654037814a02cc0588f530e0a469a018ce591cae394c05787051bfd00be01b816500f100ae0548f5080530174a5b8479054e21341f940258082387a00ec0bf0289006e1fb84031d79005e2878bc2802b189499a80ea801b00a400d8015001a1ca400e8025282a01b200ac077002a005c043890300f6018c01581050fca019454f402b80ee01ec00b8425003a003400d802b0aa6020401484550062009401792ed29be05cc5ad84ad0e764ba4080807d13c228741298351149d01f600d802902e60034a6f92ed00ee005c0438063011900ae03b807b0052005c043800d00fa2a7c015806480fb01dc03d8015002e021c48187e500fa018c082407d802a0d1c03b807b0052115400b801b001a1dec97694df02e62d6ca69939d00fa18d42e58563014201dc00b8087011b0f3409f8097011a235a04bc077002e06ac043407d80fa01ec00b8029001a1dec9ce845516b6006ca6992ed055a172c03b8015068e158c04b80a194fa29fcab089e0812f005c04383cd10e101f6014800d07a20f3435d8db502f101ee186802880cb2a2c1e98ad280c700a4006802b8e6e195401540158052005400680630e72299c00b80870e6e29bc1e9830d14c9018e01480630cbe0192031c065002a00a400b801b010e0034532865500c629ba032c309002a00ac5378017010e006c0068a6500c70f4c0328a66805700a400683d1134d00a600a8a75001a00a40318ae700f618d400b8903003a00ac012802f079a1f945768b5b063e0cac02d86ef05a607b44d881a880f718d41e883cd0e6e0442031c0170036003400e8025282a12fc0364029802a29d4006801b002e240c0318ae70fca2bb497689f106ea078c3bd8029148a0cfc03b8a9d18fa2ab40b8810b12c253cc2b189670faa4dbc1ca8be7073d01de0bb801a80c7005c043801b039a077400b93a28053005c481801b002a003417c873b16b629d457687e504662b9a00bc00d0036202c403801700f61cec050807700c600a41a387db00fa0ddc04b83a0814318541e8863501ee06a204bc8ab12be018c0148347001a006c40587db0eb61c7c074407780f6018c006801b101601da03ec01b001a1fd44058aec80f7006c00687f510162bb4006801b101601ec00a82d3085a10dc3fa80170c2a1b140698be680f7) (q (ReplayFast.packedGroup 6 0x1cc43b440558da2053c2e487ad076a022c41181d50e622c1437b402d88ee19bc3688c0b008a04dc0c4826704ae531c013802d0182015204ac16500e602f40548181019e066c85194fb012a553c01d840503620692067cf69012a00ec5df8405019e06967a081f11e2902f60b28181015202f45c2419b816a3d5a05ecbbf1ed202f420290a32c4e3c120c0cdd102cb05940d5807329f611dc0c08b7d1cd6066c7024181835619bc3678b7d030204343e486c50c2a39ac6938041108e17747094181834a060470041a588c6349c02088471c1a0284707419b9a4e55442339671015e4ccc745890311be48320c8c0af1c2106060578e6882cb3a54039816508ce38120b2d4fb1a4e3a7473582010a65046670f89ef1ce501ce00380131d2e004c0548f62805700aca1491b4805700ac70480af1d0900ae05a802a80a7118c2338f8a8027014c99b811908fe004c03983df008e0164079805107920602029c00702ca0f7c08c807300a610440924053823211fc0288917013a0594009809f00e201cc02981ff01ea05cc0e7405380260f7c06480b302ca02dc7418e6900e621bc2218959116a4be41ff811900a211fc04e819906c6064402281db0842509c746927300a50646009816507be01cc08c8051079211fc33c885d030310441674173864a09b20b2c0590233004c0a980132a6a2aea045c7cb075a53da009c00700264cdc039867910ba0464044847f00b2533ca068df903321d443a781c10116115c07b850d170a074c33c885d08c206ec6308c830b4e110c24288db11fa14640dc408b88fe19e442e8df9281a0664a678059266e317405a8d3b1a9e352c0458d4682574f7c25c4119823204ac5c2411982ca004c99b811882cb0024095c25d002504660578e04821f129c01f810e819f0a0c0d84053970a38ea009c01300a6116ca34933d0195014e003805300e6033a083c4112c05033e00480b51cd602d40d48e950173596c750405380b2004e0098006807b347c7554013807a064403995350da219bc00980a9089230c40e98052812b05a478c405385a6016c1ef84111ee6014c133809510fe2f9405c84c500fa0bcc7a040b99efa0bcc0c04013832254d47028073032254d401e86d10cde004c299409588f6302c12b931108f60afc0674055826e0114368819b041a041c04a9310802706a409b804505a6016c1ef86a708223dcc00c805500a6099c06194c702ba062400980b908f6302c98882bb019f11ac91640b99d6239dc9528ee31c9212740208515021d004e2308137078e004ca9484c50b42230c46388c51202243c46f80bd1886311c72384450a1e04ac2b092fd241a15d43358199034a393c3e0879312fa057405c8938817b04dc0228267018502e624f849b11a900f601e8073032254d40038c311c0a046479c8f6108920a0c08588bd10da0b02027c0b9009e3ce205cc1651e09013e14181b11ec100f60278073032254d41e380bd0172001c0548ea12af639ac7118e95007a17bc221810b117a22d44368825019e089a05cc04f08da01cca9a83c7000e02a40d48ea12af639ac7118e95007a110c4ac88b511764ccc412931911be02e40b98e9d241a240ca3c84a716e604320b9c45702fe05ca05ec04f00e60644a9a83c7000e02a40f78ea12af639ac74a8e3d007a110c05e883f12b106c62f7811d889e04720c8c07301e251a40f6800703a600247b48f6d03223ce2078c007170a25c4702407384ca01ca058cb85000d01ce13481b100e6034c359815280e706c403986cd07be19bc078847f18ae49cc0288c0b013a245c0df81ff034e02c406480b701663a0c7458e211d1a0fdc21040b1836201cc07886cd0cde11fc6058051122e02740df81a703fe49cc62b80b1219a44dc8d38e8723863ff48e28283295a4c6c63c40b1836201cc07886cd0cde11fc6058051122e02740df81a718ae02c411041a780a201140f240b1836203c40ff827124e6315c0f980b11cb23b340f581a71d9102c693980b104fe443c8868fd7018e442a0ffc4570a4203da078c1b103e60f7c5be81ff044608941178e031e6e3d5c1188f03008a04dc80685111eaa03c47ac423187ee462a117c22503e607da112cb7d04460f7c0f981ff0362382c79f8f531f260a2446b8f912c4e3c240228137201a14440788f9484470f7c0f981ff16fa559c13981b100e605fc07a82bd11ae001c1118b851c05088e22180b51c0238347088e19097201044f788dd1bf622dc6ee9238844343c40588eaa836306c41ef80070192082e05b800883ff2384a1d80b7019106c600381f30362116c99e946901963d8422d9469267a0fdc0ff8f688403010405041ff9e323d9c78285ad120907f665c80fc836319e4003885d03e61b3433781b108fe5034605955483ef02d470241b1970a38120bdc047026e48e40bd8511036208920fac0a91d2907ce13481ec83e3145405241ef8152388a0f6c847000d02ae055834083cb03aca2c41a18d9a19bc07181e50efe1e1434d86470d89021e021946900de01440758086811f068404740c3818605eca6340cb88b6032c07b41eb9e12034c71441e9833608320f3c39d0b6e2f4a0f2c52d0bc61254019404d8bca01341ec8041229d077603980c30065064668e8f60819711fc03880512a1e502c0218505058605440c894cf036a178c01984950195) (ReplayFast.packedGroup 6 0x236c71888b711fa013483f90d71c9506de031819b1cd5018e00380dd002606940cd81b700c606e40dd81bd01523ed20dec03b0892101408580a92666237cb1a8fa0837702a47db41b981523d12031c03b0892069c1e28449229e101425c88dd11b622dc81a8499037202a43348f412c22040c78a80631e0106e60548f4a836f06dc0548f7c836f1f6c22b81b912861efc05481b683731e0c3e8939317a906de7bf87db1ef21d5c9968c368357252435a41a5800e066c00981a51bd206dc7588e771dc601040d541b7834a032c0cd81b7037239d4020812b04d23b920dcc1b70026066c0d28de91cd601040508532836f3a540d2c013015206947be8fb71f5600ec23281ab81424f9a0d2c0a90196066c6e8803b034a3d0c0d3ccd702571014095810a834b00ec23181a181423d9a0cdd337032b097407840cb882a09c40658eaa804f3b4c0538f9a8027009c1328012831f11440e5412980b204a20c0c3fd0a3d0426201810880cb110c03240a1880602820bcc27d0be5042e221810a819b0a1406640f381e637e2029c46100a5039e3ed8b8c81b7114c47640a5961e35ca009c6790026036c46580a4819f0984a3a80e6813b014404e8071008e08b400640a5804e4cdc0138047014a036c00980cf02f2319469f80b51b3905e62088dde819f029406d80ce80cf019c438924082a3084c10a8151032905ce3018ed48293166c7784139829216a489340db804e4cdc06d40f781ee001a06dc0a5004e11dc02b8125008e001c00480f1016a02dc06d8e54822f045c01940f781ee102420291ee824b1d4c30940f7a43a100c8fa40e5815e07da06dc2fd1bf102ae05580d781ae063c05b8b1a81a702548d740b988ee034c3e780b881a70e5c1c986c8819711240d540b988ee1b141f58594814b09740134097a23e166c5b04087898215d2013c007004e014402c847f011201c4009867910ba02e4052845b01a6010c0438505294a543c09c80f70196061c1618097260205cc0a180e129a20a641ad83530c520fcc2be8587043e541ca7b803301ca253c8bb9139217a079c8bf4097812e02dc89a40a5804e0494052867910ba01c498094fb00a2016423f80da814b02e40928027002602944ce867902f202d473a8e392c3614546278c5329f6453c2028443078a4c0442e805108fe533ca06948f264639dc0cc84630b3622045aa88dd11b619ac3368901116e23f40de85770af239cc1ad83530982130c3de83e50c520fcc418878f2a0e25b45eb879882f302d462b961a824b004c01380b9014a02d473740a58cf2217402c91351cd253ec8a7812522661014052805929f63434028847f00e2036ea0680db2645029602c91330076419489d81690a2a029489c412580b2315c83740b98cf22174013805100b211fc03880b908b6034c02180870a0a5294a8780f701960b0c99e8139024a0fd40bc80f503024c040b98143053209b41ad80e10c520fcc2be821f0c2a00cc072894f033602dc88c419b8082110c2ee4181811202dc04b417980b2116c04380cb267a436c0b7c0b701e904e6a8782c300b2021c065847f099a010c069845b00a201c433786cd1816069c59e81a081c31dd404e40db8456050c07040b98172009c05a80f48173036c0138e9529f603d469380b881eb016400440e188ae19bc31483f3104e541c14d938c81b7004c01380db01c2032206dc0db0cf221740138059002603d40b7844302f202d423f940d0332533c02c91b920f634fc09c8d2d1ff505e6009802702de110c33c885d00b23194742930d1d86347cb0e416f80b23aa405a91a481b7009c939817901b6009c0b78181016e53ec62b805910dd0606020844302164ccc46f80b70166101422180592c0e3a320b7c0db02de009a0bcc0db004e016405b80b31d0505be00980e1816e01640598e8481b7009c0ff8c5700b2036c06494fb00b205e420280e102dd05e673080b510dd05be72e8d1d1ca502ae055943b11c1044e202961c804f009c089953502a505960598f24829f01140ee413d9cee59c47754119849a0fca089c027157503d6141827d1d09033e009802a80cf550c438924680bf02b40644027804e116c282815d267a51a4359953500de19bc33c805f29f64a8c286800700ce453c8a28405019e05bc0578f42819f033c10185ad093a043c30d84671e01033e89c85ad0225019e0458009019e019c2218403015e58747d640cf808202bc7b380bd8806029204ac40508064742045c00900e702bc7b0405f800e009ca9a8013001202bc7b14055814e3cfa027cf931aae3c22013c027000d00b67098e011c0e384470c80410bde110c20293970971009e0138b85004e017c039809507ce19e442e802d177e55cc027402780be025403994fb1c2638347008e07080a17bc2219671117a20a4013817928f63862013c07329f6017c7098e011c0e110c20296712666237c04a83e70cf221740138055120612e4708405f80e6025402f817929f62df40548d272aa2110c23380af127639a448180412086042a02fc0730cf2217404a802729f6119c05481f501163a82013c6d108ee19bc07a813d004e02f409a81b700bd02f66059310811701cca7d8d270cf2217404a802d07ce015404581191ced022e221804102164ccc46f8903097212142dc93e680ab1b440a785c90f5a0ed402a8823064a)))) (q (q (ReplayFast.packedGroup 6 0x111c23181971c7e145c05d8528832f05fc29081af12ae58e400284230a8e19fa0abd3011afd013e00881df000e012c008810d009e02dc05a80311d7217241528b9b01771684756404f85160a34736404b8176001c0018011009e012a05dcae5000e02ec0088003016e51a479240bb800e000c05d80d6818f4f7c03240bb95ca001c008810d1206000c2e480b51c1a16840ce40a5816a3832033c5a1032d013ea3488c8809702dc59140118016031c8f880c7000e013c086859b0022012c03380b7015e032479380bb0b9a0fd455e81c080cf004400380af021a031c04d8f6115f60994287846300ce220446e821b078e47aa033c1d300cd00460868007018e013c00880a5016e02bc06481651e4d02962cd860d016e02940ab4011800e02bc063809b021a013c008819b02ca47ac037804300a203ac2878463078e20f41e383fd033e456c1628bc324b1066e28784631e76199c0d394fb03360b2c2468a2b1785069e7ba83c71ef20ff40e1419f87ea0ff46c3838e8023010c287809b08c618340cf81a7296e02ec15383f5110223744398010834f1834ac081a6833f143c231819f22ae491c2f581a7959a20ea0cfc50f08c60f1c0e9883c83370594a7d8f8281b70a0406d40c7818e000c584413b815e3da206dc667193632641e284630bd2357c5a5883b126600fc2868517263e3c3409d8f1e818f001c08680c704ca02142878003078a026c23180db2a95031e0638003000e043423180af1e863e7c2d08403277e01920b4c5f10cca13fa063c007021a000c042850f08c602bc0638f4082af17346104155854e069a063c5f1008211341e2819e809f001c0278401021a031c05a8eaf1d520f1c287846303a220f2063c007021a000c05a80af02a9013e086804f016a02bc063800302ab2f240428e0c818f02d405b803108c62df4757859b15f639b414580c7081e1834aba829f173d031e23c89571c7e4b940cc850f2b4e580c48588551c49013e200810d00ae031c0cd8155000602ac0278e71029f010408ec5f10f4d013e0538f3f1f2617c40278f7307ea348c08e821702d2053c78d415582aa015c755924b1b062df48ac803708f24b9401c8957122e06640da909b02d2572441c8833052e21b497c924f2a7e17aca5340c780ae10040e580030156031c705815708e2073c1328ece839f143c1e280db8bd220ea063c28d014e3e4c7c880c7093a16647b9817b07ea036c78d41cb9d562df457d803680c3017423c8d7b196659ec03041c18cce070a0dec1a908123b0a049c5a10b52396a008c28104360044049419d85020a845cd4101a7ca067408041bb89b20c9443f41b7898a2c1c60e84fb1805048e9778122834f199cb33419f8cce4a4444b419da69603e2036c05100d9031e78480c71f25066e145828d1ce1065e2018be882cb010c20780ba813b11fca5292fb099a4c8404e81ce810f0a6c34e4075821a001c03a80b7010e116c03785a7005a1f6c00980c902ca1efc0cb847908621e0c3e8878501c5065e016807505a6054a0b2c02d002643aa047c0af1e69021e03a802d002602dc23185a70192023c34580b51cca021c0328e5a811f0b4c06b407580120164a9a8075005a1f6c0098be30f7e39542e985a70fb6023a048ce07015a395a047cc29036e1f5c1cb81e316ed01d6016801300ea023c02c81970166118c2d380c9010e0194867408788f201743df84630b4e021a047c075005a016405990ca810f236c043809111fa0a9c30a94830af60fca03ac08f005a066c0b280b300ea035c01d87bf08ae11242d387db0152067414a81a71e41067600984170861059601680b30ad5023e2d3802d0fb6004c2e881bb0f7e30a40db87d70bee1f449c9898306620cbc1b78397178e1c343858c2717762ddc17b808f2906032426d86330736067c0ce8c1518462b1c3a582412cad023e2d387bf18520e5c5bb878500ea4f340478164837700b400981bb00b2065a0ddc02d0337004c0599070832f02cc86c402d805a0432085c2ab0099023633482ab168a2e0a016c007033606ec221810b011a1efc0168013037a51a405a801b0972238c4a3846f032d06f616985a708de017423c9323054e021c24283f519a1021e23c805d0b4e11bc3df88e311b602444a388fd0c2a51f41f9841f010d06ee0cd810b28d202d474a41ab87ee0bfa0bac7d7130605d20cdc08d0b4e1efc3ed80130b9606dc61483992726542c5c3408d800e042c01680130cf221740d591f9037651a40208443025602d416987db18fe3bd4046819a837701042318013245606e60509220835702d48a993371d4906960208ee701423b7a0cdce3313de3b7a085c0f5005902360c4813704d655540029661041900b60168006809b19a40d58978805b04340269469005a118c0cd81a5015e3d841e284431e72005c7b4402d809a51a4026802d00263dc42d380af08b646cc8ee8f5f0d664cf48438433200d01360168013009a042c0d280b5015e023470341b7985250ac5e9408d88863834201808d2c6906960168008821700b40cd810b1e6e02d4700410b805a066c05780a91cd101360268f5f00c702d470b404d815202bc749402daa6a001c0318013034a066c0db82691d2a010422187db005a01347778eeb080a042c99988df2c6a3b62026c0410886169c0958ef51a4e3b6c25c810311ba) (q (ReplayFast.packedGroup 6 0x844a2383651625021e0338001005a533c043933701e1021e00380af00ce000401694cf0026021c22d933d1ee23da47b18f051ec202e61fb9046810f001c05780b50002019c01694cf00262df41968e01010e383204cc1bd03523af203bc46708c63842033c0090016001c000807728d21f6c03387b70132039c05780b9299e3de413282611efe1dac3ab8c3481731f6c0b4409980ee51a400087db00ce1edc0038705015e06dc13282610ed630d404c8f9f0eae3eb204cc0010fb602bca3481b7022e16cc61385cb0502015c23a812528d202bc0db82650fb609843b58c35034e2fe429c806f01322ea40b8849d0eae304c7dd84b7267a033c2138429017105c67d185e9046a30ba08bc8d724d62fe2033c007000201dca3487db00ce02bc08b8073095e05a208bc06728d2026c3ed8117299e05a649685cb0fb6039c3db8c26822f51a47bd8f751ef216cc3ca846107fa05c2033d46901361c14057819b022e015c0b4806729f6103c7b984b717be0f047a082e31f4d019e57b806710921e5449b82b52666453c0c78f4082d3015c1fa81a708063dcca7d8f411f3e3c2c0b48fa6822f235c08b841d08c2597c79e4117822e3e1c79e80eb1f11045e0dd8f9f1e8616e408b41bb8b66121408b88dd1e82127419e4171890a05c446e414f829e3cf20dbc7951ed1066e1458f3880ef01dc0044117888e11841fb91552bd5007e2238c57003e38fa03bc07701cb581474a40778e0a039400340018002240a033cfad2c3a3d0a000c1ed00ee019c22d933d0002171ca348007299e3d8425b811680cf00042e3807728d2001ca67806703da06dc25b819a836f000403b81ed28d2019c25b8001299e01dc2e3806728d2001c08bc1171ed1066e7bd8f0703363de208bc1171ecd06ae2218f631eda3dc405f8f38833b074c0ce41a7880610147d1419d9eea10147c641678b5a128428a81670c35045e1e081168337128408bc5ad181101de00094cf01e1008e1f68023022d019e2e38043267a04dc0c388532806083c03f8d310539005e01f84070f2d000600880130002116c35993370a0a4cf4a34800700ce005c058962b00ee400200bc4b7002e00220c9c2cb048a35ea0bbd62b00ef01dc8264017888a043c0bb84650322005c28a91ef22920f145e14017a13a41b485483c5002d06462d684a1181208248288bcf05960b645dc4177821a47e491090950b36100c482410f8902402480780eb1fcd019e004801100262454003800108b614140ae9469267a4cdc3598067007201dc058c10d243227bc8f84039888a043428780b1007247ac03c91fe8073143c22283c700722f0c8a240b1a01606747f34079807e028203bd02320923fbc7e483c508862cda033c10d23f248ac90390190073166c28783f7021d009601c828900f100060048025016200440098679000e2174000845700ce3ae47588ead0b921eb42d08b7d033e3aa426281771829019e0868443078a19e442e80771d4a3a6c20189ef2a8e310471a88db057a17240bf80671c36103cb0882631c4d01de221867910ba062403b84032a8e237445b81cf120501de63682bd1dc1000605880110026001c33c885d004a000475b8eb11d5a3abc5be819f1d520ff413181a6800302c40088013000e37a401280011db23b8c050804104ca39da000c3c5019602c40088013000e37a433c885d004a000403b819f003603f475289ef1c5a389c13181c281fb3b5ca288e2a80ef004c0658001039601da000c3c51bd219e442e813701fa067cb018265003606ec33081910b42019446d9303032600040208ad91cdd064e2d0806511ba22dc05095151d7e12640db419184ca3b5c76f80171ce503f603b8403035503ae02080a0810f01040508bc8804b002405880110026001c0128eb91d623ab475985a108122df407e84570b921eb40758be90cfe0f8c2088b5325ca2bec0fd8087171e207a07ecead1d66102475885a11d6e37a40658eaf01fa334c0b5850f1d52186c23c89570955009600380b10022004c0c88025021a349c2218e9b03263bec77b954702d6237476388b715f659c473f41939a4e110c2e480eb13de551c0338e3111ba104445b8afb2ce2387a012cde9004a3b647788ee301fa064c05040259bd2066c012960301fa10447748afb0142010473f40259a4e334c25b89ef17be38b420880a115f600920cdcd271dc23b5c07e88812a7238aa0c8c0b1000e00440098de9033607040c88d27088601dc2d0848511ba22dc45c955f039f1eb42e481891ba60f6c6b241c18162001c0c880110162001c00981c0839727bcaaf41c180ee349c0d5c1ab1792110caa38dc311b506ae0578e16834f0f1c0e1419fa60255e20cec3c7178504061fa8cd110e103ae2e487ad174a01440388045026e580c0c483cb01d6104457a8d65041e0ebc1d984790286176c5bc40fd80a201c402281372c0603ac208930108f252dc9728917048a06d41d493f50ef2414407e81011ada4b741f9419b8c0e3b52069cff9009e19cc83c40bb8b4201a2027c09501a610248d4404b830e04dc2208944806306ac3b14011801200440258031120e4944a3495a48063012c0088007009e00c422c9469016e02bc99080c91e4e11e404e813e8063013c003804b0022043405b80b516fa00c475c80b515f63aa40e88c6101e63adc33283c70b92) (ReplayFast.packedGroup 6 0x3b4c23982dd0a6221d430a886b260e3b3c20786d92b3e11d401e401f80ae000422a94cf000652dc0cf847925ca004c22b8335010e32cc2e487ad07e613540a1848b0aad005605a801b00ae005c000845504fe0054001819f08f24b940098457010e32cc2e487ad00ce0fcc0a1821c802b006c02b801728d2000400f80150042103c36c817300aa113ca348027067619a4053897910f221cc41c8941004a51f47ca8f7301ce1a1a010c27f00aa086401380a712f2578c7cb401f80260154016955a8037005ca3480010042006cb0281d91d5639b475483c708c22db4057818b003e3adc155804d0f7e3ae436c85c90a7e0a7c5e185170ae2159c71f81af16d1007e75583c7002614fc8fb8ead03a2007c0b1401b8042005ca3480012c0a00cca678003017e004c36c8915007a110c00d802b007219a415581a328fa579c25c4039807238ca01ece711d9a3b4c0528ed48067045c00b402d8076113c08e4021802e000404385c928d20084b028eab1cda3aa475983c708c205e45b680af1d6e065c0c580131c7e14fc8fb8ba12d11008600b94692c0a0084a678003002600cc221802c8043001c01080af0026384c70a893d1c0100e676f89ef1ddd00b67508e971d4a00b473540339d9a3aac7388ed31d7600f476785ef02463b22015cef11c6a27bc7704021888602bc0158e011c2600b470b4015a8d2009caad80a70cca3e4479f965f002a0fd446b84a300ae3dcc7844017804247c40108049002e000422a8033266e09846ad948f04ca1b92019c0210092005ca6780070066004c22d8845209e14140ae8101007100ce0108049002e533c0218007000200cc3728165017e413c14e807f02ba00e601c91f88067190ca678051008601bc0008455058a11fc04f94a52a1e06d435e80df011a09d4a2c841107e64f9426a80330e22087a046cd8d02ae32ac6c38ccd08c60ff40b3406d80a256bc208806c8043012400b8643299e001c0018c1f0026116c422850502ba040401080b102ed0086a67810f007e22cc01c81b8802f001c0578f61000e02bc7b480070092005c009933708b64cf4057810f007e3d9c7b884650141005e5728f610092008402b804300de000400b840f04ca56bc12c864b026a567c1f8847523fa4f9438880fe802f2b94003809b0092008402b800108aa021c3728477024a02e40468fad02be3e7c333828101b6005c7d58f0d0b8e04dc0c38d32811b02e4010805700021b9423b81250092001c57280870016069c0468f6d022a3c12046c04300de115499e8187084e01fc06787cd011902e6024800715ca069c04d80df01e6066c05c810701f903ce7dc961d1e9102e6ac081a70cce597c27f8f0080f30104b2f841d0141008605c80790092001c00080210026116c36c933d027602bc7b183f71ee23c1482389028043001c09d807904ca0082046c10b1ecd008603c8049000e0004572802111ae023479e8fd91f1d0236230808d007e0682010c043026e061cad7802101f603e40798149083a118479e965f1f1d05260c381370932110c5a4834b042a165c24288dd116e54540208f3881e7110c1fb814f1f1d01e603c80b980e6001a03cc049000e02e493f807900264cdc0794079809201e400380b924fe03f40578107807e057c3788fac81fb02bc78640b98092001c05c8013266e03cc057819c81e702bc0d540b98092001c03c88712822023401f9417014222f4057954b0b26357c7d2408d815e3c1203cc411009501260038079009202d4757404981e2000422a8049296e067c972808d00260402046c47900a201c422e86e50d7a1ae41f981432545012603c80f10112032c0038001017202d40c58ea90a1e012400986d91d6e023475c4049878e02240c5850f0b36000405f8e2523ee012475b81d1038d0126044818b18ae007c71f80491d5902e603c80f10112032c0038001017258140c58eb71d520ac475940b980a2022403880cb002611fc22e91f726461ae4071850d016a31840c58ea91d6603cc23183c7174220ea03cc0f10006004c08080f10006004c0038079000202e405f86d9016a38b47738ed702063ba205cc0f10006004ca67800700f258ac06580b900ce02d4771814b1dcd02e608380f080f303c40018013020203c4a6780030026001cb028de90196000403c80bf0db205d40a481690172006c2e584b701fa27bc24e8c0d1c6902e67788e2f01723b020b4cec51dde1064719407981e2533c0018013000e58146f480cb1a3e1044b018ea5029638bc03c8ed8829703f44f78e3102d6389a0a4c5b30291042e042810c8203064ca5b40df8086052a05fc051008a04dcad740a58f7e042a043c6eb00261ba2033c00300260402031c0df031d00b61fd80be800300240338013000200b4a678007010e51a416585c5015e018c05285b905562eea043c001000e021c033802d299e004c0b4845b266e141499e82cb096e02bc0b8848d1e0e3dec7bc84a1177105c625b80af02e205ec7cf81031e1905ee165810f094e0aac5dc41719f623e9c0c88f1082d300040038067005a533c00980cb02d205c4b028b6d08ca0f140578e0f1c1a16cc20181030cd237ec294817b0a2a37f20b8c16908ca533c2b180b5015e062c7008e0f01d638320b4d4cf015e018a043c00900ce000401694cf010e045ea3480f081cf17140bf81b31bae))) (q (ReplayFast.packedGroup 6 0x948aa931507aa021c73a40118022003c38280f1001e2e74382800300ee349c2238017003a019c0f0401d888e024c1258e50802f349c2238017090a237447188b710524c541ec914f1ce600fc70f8137031232dc32287571cfd005e2d0802c8023003c0018eeb127a39da007c003001e007400f82d30002111c05b80af019243cc04d90f71e4e015c23c94b725ca1684aa3819911ba238c9ec8947004643d400b84c100520fcc87e86bd00221f6c02e40238192111c22c9321013a013487e401f85a6000405b90f3013643dc87c90b708c602ea00ec00f05a6000405b8e56801f000c00e8e95003e015c2238023000204e48d690cb009e00e48d585cd090a143c05688e311b63d3c4a388fd296e4b9423c81990b3e130401483f323661af40074023803e097429991f500b2008c23184671ef9008e011840900d22ce2011c5ad0b42496a00fd469088e4c84997801f235a432c06991a8803f51a4052401d8006111c00e802300b2007c029805b1ef63df47bf807d1eea143caa183c72a36551a02dd1eb088e47bc0c0810c8047104402d8447010646b469d91a9234a05ac0c091b302223d3a00fd4690192016412e8053015602c405695430b7601fa00ec4471d063ab47548eb100b206047034003800602dc00e800880070074011801f00c6000c000808b014602bc1328f2b080601e2045c00121a2099400240638002022c03180b71cae05940644063811611f4000862d1d0634ec588401f803a02f400180230416000405180cd003e000407780af00c63caa00fc00121a2025400f90cf1e4643540c78467018d02f600e8009016e000486d40799e5601e479040058002433c85980051e45028e0008bb68107000404180c8813743e420490f2810702dc8d7407f80d23cea00ec25d04d2028c0418023013602fc00e8b390082010c03f815d0a66028420d80bc803b2bdc169827b167214cc00e85ad262a22f4999859311be047a067cf6d015a439a066c403080a446205cc0b921c502fe8718059017302b47b4409b8c1a028c57b8083004602e404d84b70a6616b424e8c070b8e2d1a04dc04b0136104205cc0a30046452c49e9226814f11d402b812505a6016c99482130b1a0eac2689310813711d402b812505a6016c04d40a384ba09a404180a7014502c687980ad00f902ae7bf80ad21f1029e8f780f70b5a029c59c806923e9029e02c84671ec1028e01191f0813704dc0c3932903d1021e24e8e728107026c12e80231d2a020c05194fb1d3a0a8c0438b9d0c1a1edc57f825b1745028e1348dc881073a54011825d1d3a14cc02c832d00eb02840208e6a804701d401180a7014601bc22c80e90cc6010c990932f010609ec0558003016253ec0778b4b007e02e477f80b71e0502e605680af1fa102c606480b7015a3c0c78b85651ea902ae10590da8147028c053c02300ea02c4037804308b24c84997808304f6029405380ad00b20b4c78281450aca3c62053c0e90cc60324a7d90e7169600fc7e940a580b2029c86d402380ea008c05580a4811f02dc04740ab8282054a052c075004602aa051c075014a01d405140ab8146029600180aa8147395c036c0d7016e049a033c405015a01b47008e0d038a0192011c05900ea029402b8475016201bc0219321265e1164134808312a2008c13d83f500ce3dc405690ea80cf016405180671ec1028e57b85df01460b8c01f8fce80cf02b487c8067216d024602c8090814b029462580b180ea026a052c0750192016404d80a7014a1164021808304f6016459c82e307ee02b47b140a7815a3d82052c0ad1ee1028e67f89372666111c1ec82e3015a00fc0b6409b80b21bfa03ac00104ba026c05194fb00021714a34860d010e3a545ce825b054600b403a8b9881370004134800104ba51a40528eb31a4e026c8a740a3813e028c00040a5814a51a449e8e94814b51a473540a3a8d2372204fc2690001026e77a828f05c500ce74d8ea500663a5202fc00100bd02360c185ad0359021e36b83b50f92171ca7b405180a219d423e81c9047101d62dc890280db02b42dd8e0c80cf0acc0664025804a166c952405da1ea306487f4055916e110c1e285e902c1013623292e508f20174070811b0052563c4a383f52bdd005e00b88808093332471584a71dad00f633294b319fd00d60c6803521bd009e28d845708fa01c4071867126024b9402e8cb3039a009c1f9403988ce118c03d40338206240a016cedb127a39ca006c05d08f24b94070811b02320032015c17f0b8a06cca8293bb040e0842013c51b099e160407687af0aad009695285a11dad008602e847925ca52dc6bd8917037e0534097401f8a5e16d411b401b866a11e402e930100e20b24191825107e64f940824017a76e118c2cd92fc802b01d4481400f957a003a002c46701d50006004801728d2039400a8265002e00cc00184570026005457d80470002115404385c90f5a0954208806d2c0604a42178af50aae08140fc9481268220740c28004802b005ca3480e50036005ca348001003e0054010956d000251a400f8021004a009c207832d0056385c33482ab2ca625e42988e1510e6185436c89412b3e3864a3e84751c2100ae000801f28d202bc0104027aada110c05781131c25009600994fb2ada02bc709893d1c2900867388e0b043209f40518ed10026) (q (ReplayFast.packedGroup 6 0x16405980010006004c05a90d8801b000c002800900263dc2005c009001603d405b8059000201c4001867910ba004c68380c91cca11e4021845b0a0a0504010813e8017002400280030026385ca9a8001011e3d7a004c009016a002405b800905a60004064800b001a01c4023800300260144030400d800a000c99b8dfe8017002c004800d05a60004064847900ae110c001867910ba004ca5b891719a20fd400880430282006a008ce612c3a3942006c00b088600241698001000a3cc40d3961d1e41002e00480b500120b4c05b8001000a000c33c885d002603246758f271cae01c40a0804308b60044006802101010026005800880234cdc001400b801602cc00b400f800654d40028e0480170014001867910ba004c0058001009e004406490d51e4611e400780d5008605049f084cd0035003e00280011e46032400790b3002a011c03880030cf22174009802700c1005600280011e46433c008800300263f444f7805121a5003e00280010022110c79180c9219e000c00985ef2ce24ccca5b88df054e551c86981411ca60a0c71b400b801e002c12e80032a6a001402c81a71862110c1e28465002a38340ac8f9f2ce222d499988df2c320a0c3348535036100560019535000a01642328015000a38040758e0e802b04247b4400b801600145ca400b84ba001402c8f67003a011409b8059000a069c00180170076099c0c480190822007c22194c70186030400a80230b2e586446e88b7206a40ac24c800a8047062409b80590796083c1d581d4803f171428d80a6802b000c09b8189196e0bb417580c50029006609b804503120064a63401d802e000ca9a800500b2069c6188443003a3c04b38933311be58d4aa38f131e1e428c5e5401d8006115c2218059000a051c4f788bf2826428c017802b0219005e0019535000a0164702400f80b23d84002c00500064cdc0448194800b02b40548004801704dc0fe4005908e001400580032a6a395c2218e511cbe119c0498e5b0806019446e88b72ce209a4730400b800209a42338003000254d4005800f002e00940658d27090a237446d88b7027a00746e18e74803b0104016400b800209a400180012a6a004c0058eb71cfa3bbc77a8443008204ac00f8efa8017003c2218003000254d42338d270046002c00f801d0f7e12e447186690566568a00fc003000254d416983b50b920f2c00f8e228017000c00095351a4e110c775800b056633843d686dd076a172413d963f0261008e00180012a6a349c22183c50cf2217462a8e771ce627bcaa3866911b6584471c949302b5007669384431dee3b84b2896708017349c2218eeb1db23bc41149670800b119c00180130016015c23a801d081e0fbc04f80310052008ca9a804b0082001488e80a1224500160019535009618542338089006614c400240338a624342014c615005100c6005801d013e11d402b840f0a4a134409280030cf2217422b851b006201bc02180e3006a4faa018c01d013e3952014c003002643f485b8e572a6a14c486540239ca2396c0758e5c803b002c00e80031caa54d40448152803b119c00180012a6a00740078d270196015c23a81250cf221740118041005204dc994813326220eac1098597090a237445b802dace20f5c76d849d1dc900a60208003000254d40658467096e01241eb933311be12142cb808d0dba0ed45ef806b02a2029a011c003000254d473a80751ce50076000805708ea04940be8003000254d47118003000254d42e2801300661eb436e8507076a0362005c00b0191005e0018013034a39f2005c00104d2002a007c001000654d474a400b8002000ca9a800f00163a5a007c001000654d40098ea48017000400195350132034475040038016000c0598003002e007401b8003002e0074382800f0b7a3caa00ec1210001005e00b80b50005005e00180b3001e004401180008023432c02c8f26801f02a4001c00304ca003a001c003002e0004008800f003a00b401480b7019205947938f2d1e5e02147954029805a00740018017000200440078039027201ec01480310e0a01047ab80a11ea900c62238f4f2356059428791a5078e00c48d9950f0bf20552018c165234a0f1c28781c702ca00c2016c011002e077a014c12d0e0a3cda00ec02d002e003c01f802929f600740568001009a119c05783c50002111c85990d10be22cac287803c803b02b4007802929f6005c000801d009b02bc86c401d8022005c016803f08ce000400e804b815e42ca00ec3c50002111c2f88b2b007a145c00e403f815a02240008073219500b600180172a9100a600b805e804701647b0401180221c14078801784d2003a008c00f013e395c036809f0121003e001800f0022005c382800102a500769909058802f007400b8705019d007600b8705088e101400e895108b204342318097090a237402a80b8803b24f459c4017821a005c12e846328d2111c57b914f244e143c00e9015009634941fa827b1a5500761e288d10d6d005e086946905a6005c6948145010a27bc8084017880a0434231801d026e061c69282eb042a2ce42cb8016803b0434a3482d3003a007e4f78144803b1014231801d0b36021400b8fec803b10142318fef2082168400b4011801e1c14078825d0021005e223824a8023003c5ce8705000601dc2238d270022) (ReplayFast.packedGroup 2 0x7000a02cc004800b00b20004001400b800a02cc002800d00160012006c0dd0011002e05a800a800b00340b78004801b001402c80010012000e064840f0006004c6684005800a003c0eb8152800b001400780011e49002e00280011e450026004800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41753 : (runProg 6 (evenMask 217) (s41753,get4 s41753 0) p41753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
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
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h56 h68 h84 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41753 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3299,Z7232,(R u1 Z3 1)⟩,⟨Z810,Z4332,(R (R Z7700 u30 30) u94 94),Z810⟩,⟨Z1826,Z5789,Z1826,Z1826⟩,⟨Z2574,Z6887,Z2574,Z2574⟩⟩,⟨⟨(R Z295 u72 72),Z3545,Z7337,(R Z295 u72 72)⟩,⟨(R u21 Z1099 21),Z4564,Z7784,(R u21 Z1099 21)⟩,⟨(R u8 Z2018 8),Z6098,(R u8 Z2018 8),(R u8 Z2018 8)⟩,⟨(R Z2775 u56 56),(R (R Z6971 u30 30) u94 94),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z510,Z3743,(R Z7454 u108 108),Z510⟩,⟨Z1307,Z5022,Z1307,Z1307⟩,⟨Z2242,Z6336,Z2242,Z2242⟩,⟨(R u121 Z2934 121),Z7039,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z702,Z3886,Z7552,Z702⟩,⟨(R u27 Z1571 27),(R Z5427 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2415,(R (R Z6538 u98 98) u104 104),Z2415,Z2415⟩,⟨(R u121 Z3138 121),(R Z7134 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3315,(R (R Z7250 u98 98) u108 108),(R u65 Z25 65)⟩,⟨Z883,Z4392,(R (R (R Z7716 u30 30) u94 94) u108 108),Z883⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z5839 u56 56),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2618,Z6905,Z2618,Z2618⟩⟩,⟨⟨(R Z350 u72 72),Z3595,(R Z7362 u104 104),(R Z350 u72 72)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4616,(R Z7809 u104 104),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2130,Z6178,Z2130,Z2130⟩,⟨Z2803,(R (R Z6988 u30 30) u94 94),Z2803,Z2803⟩⟩,⟨⟨Z569,Z3783,Z7476,Z569⟩,⟨(R u91 Z1379 91),Z5093,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z6378,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2950 57),Z7068,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z733,Z4112,(R (R Z7641 u30 30) u94 94),Z733⟩,⟨(R Z1628 u30 30),Z5496,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2440,(R Z6576 u108 108),Z2440,Z2440⟩,⟨(R Z3184 u30 30),(R Z7153 u108 108),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,(R Z7272 u108 108),(R u1 Z45 1)⟩,⟨(R u27 Z954 27),Z4448,(R (R Z7733 u98 98) u104 104),(R u27 Z954 27)⟩,⟨Z1905,Z6036,Z1905,Z1905⟩,⟨(R (R Z2670 u20 20) u56 56),Z6923,(R (R Z2670 u20 20) u56 56),(R (R Z2670 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3642,Z7406,(R u65 Z434 65)⟩,⟨Z1184,Z4664,Z7833,Z1184⟩,⟨Z2170,Z6240,Z2170,Z2170⟩,⟨Z2845,Z7004,Z2845,Z2845⟩⟩,⟨⟨Z618,Z3820,Z7509,Z618⟩,⟨(R u27 Z1397 27),Z5156,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2348,(R Z6462 u104 104),Z2348,Z2348⟩,⟨(R u121 Z2982 121),(R Z7088 u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z763,Z4156,(R (R Z7660 u104 104) u108 108),Z763⟩,⟨(R Z1658 u94 94),Z5616,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2461,(R Z6616 u104 104),Z2461,Z2461⟩,⟨Z3233,(R (R Z7177 u30 30) u94 94),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,Z7304,(R u65 Z130 65)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z4508,(R Z7759 u98 98),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u37 Z1959 37),(R Z6064 u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u84 Z2693 84),Z6942,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z488,Z3692,(R (R (R Z7437 u30 30) u94 94) u108 108),Z488⟩,⟨Z1229,Z4704,Z1229,Z1229⟩,⟨Z2226,Z6294,Z2226,Z2226⟩,⟨(R Z2906 u104 104),(R Z7021 u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z673,Z3861,(R Z7528 u98 98),Z673⟩,⟨(R u21 Z1461 21),(R Z5189 u56 56),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2381,(R (R (R Z6502 u30 30) u94 94) u104 104),Z2381,Z2381⟩,⟨Z3077,(R (R (R Z7118 u30 30) u94 94) u98 98),Z3077,Z3077⟩⟩,⟨⟨Z783,Z4216,Z7679,Z783⟩,⟨Z1773,Z5760,Z1773,Z1773⟩,⟨(R u121 Z2529 121),Z6666,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3268,Z7199,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3303,(R (R (R Z7238 u30 30) u94 94) u98 98),(R u1 Z9 1)⟩,⟨Z819,Z4346,(R (R Z7704 u30 30) u94 94),Z819⟩,⟨Z1835,(R Z5798 u56 56),Z1835,Z1835⟩,⟨(R Z2588 u98 98),Z6892,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z300,Z3568,(R (R (R Z7343 u30 30) u94 94) u98 98),Z300⟩,⟨Z1107,(R Z4576 u56 56),Z7791,Z1107⟩,⟨(R u57 Z2070 57),Z6121,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2779 u56 56),(R Z6975 u108 108),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3750,Z7459,(R u27 Z522 27)⟩,⟨Z1347,Z5033,Z1347,Z1347⟩,⟨Z2248,Z6348,Z2248,Z2248⟩,⟨(R u121 Z2938 121),(R Z7045 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z710,Z4064,Z7558,Z710⟩,⟨(R u91 Z1585 91),Z5463,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2427,(R Z6546 u98 98),Z2427,Z2427⟩,⟨(R u121 Z3149 121),Z7139,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3326,(R Z7254 u98 98),(R u65 Z29 65)⟩,⟨Z908,Z4404,(R (R Z7720 u30 30) u94 94),Z908⟩,⟨(R u101 Z1892 101),(R Z5849 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2632,(R Z6909 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u8 Z357 8),Z3615,(R Z7378 u108 108),(R u8 Z357 8)⟩,⟨(R u21 Z1151 21),Z4628,(R Z7813 u104 104),(R u21 Z1151 21)⟩,⟨Z2138,(R (R Z6190 u30 30) u94 94),Z2138,Z2138⟩,⟨Z2817,(R Z6992 u98 98),Z2817,Z2817⟩⟩,⟨⟨Z588,Z3789,Z7481,Z588⟩,⟨(R u91 Z1383 91),Z5099,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),Z6386,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2954 57),(R Z7074 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z747,Z4123,(R (R Z7645 u98 98) u108 108),Z747⟩,⟨(R Z1632 u30 30),(R Z5504 u56 56),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2444,Z6586,Z2444,Z2444⟩,⟨Z3195,(R Z7157 u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3420,Z7278,(R u65 Z66 65)⟩,⟨(R u91 (R u84 Z971 84) 91),Z4464,(R (R (R Z7741 u98 98) u104 104) u108 108),(R u91 (R u84 Z971 84) 91)⟩,⟨(R u37 Z1909 37),Z6040,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2678,Z6927,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z450 65),Z3649,(R (R Z7423 u30 30) u94 94),(R u65 Z450 65)⟩,⟨(R Z1196 u85 85),Z4676,Z7837,(R Z1196 u85 85)⟩,⟨Z2193,(R (R Z6252 u30 30) u94 94),Z2193,Z2193⟩,⟨Z2856,(R (R Z7009 u104 104) u108 108),Z2856,Z2856⟩⟩,⟨⟨(R Z643 u5 5),Z3825,(R (R (R Z7515 u30 30) u94 94) u108 108),(R Z643 u5 5)⟩,⟨(R u27 Z1404 27),Z5162,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2355,Z6470,Z2355,Z2355⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7092,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z770,Z4168,(R Z7664 u104 104),Z770⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5710,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2477,(R Z6624 u104 104),Z2477,Z2477⟩,⟨Z3245,Z7182,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3488,(R Z7310 u98 98),(R u84 (R u68 Z183 68) 84)⟩,⟨(R u84 (R u68 Z1034 68) 84),Z4524,(R (R Z7769 u104 104) u108 108),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u37 Z1969 37),(R Z6072 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6947,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z496,Z3713,(R (R Z7441 u30 30) u94 94),Z496⟩,⟨Z1236,(R Z4716 u56 56),Z1236,Z1236⟩,⟨Z2230,(R (R Z6308 u30 30) u94 94),Z2230,Z2230⟩,⟨(R Z2910 u104 104),Z7026,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z680,Z3866,Z7536,Z680⟩,⟨(R (R Z1495 u85 85) u94 94),Z5215,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2388,(R (R Z6510 u30 30) u94 94),Z2388,Z2388⟩,⟨(R Z3102 u108 108),(R (R Z7122 u30 30) u94 94),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z789,Z4230,Z7685,Z789⟩,⟨Z1788,(R Z5770 u56 56),Z1788,Z1788⟩,⟨Z2553,Z6680,Z2553,Z2553⟩,⟨Z3276,(R Z7205 u98 98),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3307,(R (R Z7242 u30 30) u94 94),(R u1 Z17 1)⟩,⟨(R Z827 u72 72),Z4360,(R (R (R Z7708 u30 30) u94 94) u104 104),(R Z827 u72 72)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5805,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2592 u98 98),Z6896,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u8 Z310 8),Z3574,(R (R Z7349 u30 30) u94 94),(R u8 Z310 8)⟩,⟨(R Z1121 u30 30),Z4588,(R (R Z7800 u104 104) u108 108),(R Z1121 u30 30)⟩,⟨(R u121 Z2102 121),(R Z6130 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2792,Z6979,Z2792,Z2792⟩⟩,⟨⟨(R u91 Z546 91),Z3756,(R Z7464 u104 104),(R u91 Z546 91)⟩,⟨Z1357,(R Z5047 u56 56),Z1357,Z1357⟩,⟨(R u37 Z2281 37),(R (R Z6360 u30 30) u94 94),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2942 121),Z7051,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z720 u94 94),Z4084,(R (R (R Z7633 u30 30) u94 94) u98 98),(R Z720 u94 94)⟩,⟨(R u91 Z1592 91),(R Z5469 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2432,(R Z6556 u98 98),Z2432,Z2432⟩,⟨Z3160,(R (R Z7145 u104 104) u108 108),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,Z7259,(R u65 Z33 65)⟩,⟨(R u84 Z920 84),Z4416,(R (R Z7724 u30 30) u94 94),(R u84 Z920 84)⟩,⟨(R u101 Z1896 101),(R Z5863 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2645,Z6913,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z367 8),Z3619,Z7395,(R u8 Z367 8)⟩,⟨Z1158,Z4644,(R Z7821 u108 108),Z1158⟩,⟨Z2150,Z6210,Z2150,Z2150⟩,⟨(R Z2827 u56 56),(R Z6996 u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z592,Z3799,(R (R Z7501 u30 30) u94 94),Z592⟩,⟨(R u91 Z1388 91),Z5108,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2330,Z6394,Z2330,Z2330⟩,⟨(R u121 Z2974 121),Z7078,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z753,Z4134,(R Z7649 u98 98),Z753⟩,⟨Z1649,Z5529,Z1649,Z1649⟩,⟨Z2448,Z6594,Z2448,Z2448⟩,⟨Z3205,Z7161,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3437,Z7288,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z980 91),Z4480,(R (R Z7745 u98 98) u104 104),(R u91 Z980 91)⟩,⟨(R u37 Z1913 37),Z6046,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2684,Z6932,Z2684,Z2684⟩⟩,⟨⟨Z471,Z3663,Z7428,Z471⟩,⟨(R Z1200 u85 85),Z4682,Z7846,(R Z1200 u85 85)⟩,⟨Z2214,Z6270,Z2214,Z2214⟩,⟨Z2889,(R Z7013 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z648,Z3837,(R (R Z7519 u30 30) u94 94),Z648⟩,⟨(R u91 Z1424 91),Z5171,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2369,Z6478,Z2369,Z2369⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7109,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z774,Z4180,(R Z7669 u108 108),Z774⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5732,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2485 u104 104),(R Z6642 u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3258,Z7190,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3517,Z7315,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1051 21),Z4536,(R Z7773 u104 104),(R u21 Z1051 21)⟩,⟨(R u37 Z1973 37),Z6082,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2732 101),(R Z6951 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z500,Z3719,(R (R Z7445 u98 98) u104 104),Z500⟩,⟨(R u84 Z1245 84),Z4728,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2234,(R Z6318 u104 104),Z2234,Z2234⟩,⟨(R u57 Z2917 57),Z7030,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z689,Z3875,(R Z7542 u104 104),Z689⟩,⟨(R u27 Z1554 27),Z5278,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2398,(R (R Z6518 u30 30) u94 94),Z2398,Z2398⟩,⟨(R u57 Z3111 57),(R (R Z7126 u30 30) u94 94),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4240 u56 56),(R (R (R Z7691 u30 30) u94 94) u98 98),(R u8 Z794 8)⟩,⟨Z1815,Z5778,Z1815,Z1815⟩,⟨Z2560,Z6692,Z2560,Z2560⟩,⟨Z3291,Z7210,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3311,(R (R Z7246 u30 30) u94 94),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4376,(R (R (R Z7712 u30 30) u94 94) u108 108),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1878 37),(R Z5824 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2600,Z6900,Z2600,Z2600⟩⟩,⟨⟨Z346,Z3579,(R Z7353 u98 98),Z346⟩,⟨Z1140,Z4600,(R Z7804 u104 104),Z1140⟩,⟨Z2117,Z6146,Z2117,Z2117⟩,⟨Z2797,(R (R (R Z6984 u30 30) u94 94) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z555 91),Z3775,(R Z7470 u108 108),(R u91 Z555 91)⟩,⟨(R u27 Z1372 27),Z5071,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2299,Z6368,Z2299,Z2299⟩,⟨Z2946,(R (R Z7057 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z724,Z4098,(R (R Z7637 u30 30) u94 94),Z724⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨Z2436,(R Z6566 u98 98),Z2436,Z2436⟩,⟨(R Z3180 u30 30),(R Z7149 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,(R Z7266 u104 104),(R u1 Z41 1)⟩,⟨(R u84 Z924 84),Z4432,(R (R Z7729 u30 30) u94 94),(R u84 Z924 84)⟩,⟨(R u101 Z1901 101),(R Z5871 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2650,Z6918,Z2650,Z2650⟩⟩,⟨⟨Z406,Z3635,Z7402,Z406⟩,⟨Z1180,Z4656,(R Z7826 u108 108),Z1180⟩,⟨(R Z2166 u108 108),Z6222,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2836,(R Z7000 u98 98),Z2836,Z2836⟩⟩,⟨⟨Z603,Z3814,(R Z7505 u108 108),Z603⟩,⟨(R u91 Z1392 91),Z5114,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2339,(R Z6454 u98 98),Z2339,Z2339⟩,⟨(R u121 Z2978 121),(R (R Z7084 u30 30) u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z758,Z4147,Z7655,Z758⟩,⟨(R Z1654 u94 94),(R Z5555 u56 56),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2452,(R Z6610 u104 104),Z2452,Z2452⟩,⟨(R Z3209 u94 94),Z7167,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3446,(R (R Z7296 u30 30) u94 94),(R u65 Z125 65)⟩,⟨(R u84 (R u68 Z1025 68) 84),Z4492,(R (R Z7752 u98 98) u108 108),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u101 Z1940 101),Z6056,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u84 Z2689 84),(R Z6938 u104 104),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨Z481,Z3670,Z7432,Z481⟩,⟨(R u8 Z1209 8),Z4690,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2221 u108 108),Z6278,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2896,(R Z7017 u108 108),Z2896,Z2896⟩⟩,⟨⟨Z669,Z3854,(R (R Z7523 u98 98) u104 104),Z669⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5177,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2377,(R (R (R Z6494 u30 30) u94 94) u98 98),Z2377,Z2377⟩,⟨Z3073,Z7113,Z3073,Z3073⟩⟩,⟨⟨Z778,Z4200,Z7674,Z778⟩,⟨Z1735,(R Z5748 u56 56),Z1735,Z1735⟩,⟨Z2511,Z6658,Z2511,Z2511⟩,⟨Z3263,(R Z7195 u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3524,(R Z7333 u98 98),(R Z272 u5 5)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4548,(R Z7778 u108 108),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1997 101),Z6090,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2753,Z6955,Z2753,Z2753⟩⟩,⟨⟨Z506,Z3727,(R Z7449 u98 98),Z506⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4988,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2238,Z6325,Z2238,Z2238⟩,⟨(R u121 Z2930 121),Z7034,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z697 u30 30),Z3881,(R Z7547 u108 108),(R Z697 u30 30)⟩,⟨(R u27 Z1564 27),Z5296,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2406,(R (R Z6530 u30 30) u94 94),Z2406,Z2406⟩,⟨(R u57 Z3124 57),(R (R Z7130 u98 98) u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z804,Z4316,(R (R (R Z7695 u30 30) u94 94) u98 98),Z804⟩,⟨Z1820,(R Z5784 u56 56),Z1820,Z1820⟩,⟨Z2564,Z6704,Z2564,Z2564⟩,⟨Z3295,(R Z7228 u98 98),Z3295,Z3295⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3300,Z7233,(R u1 Z5 1)⟩,⟨Z813,Z4336,(R (R Z7701 u30 30) u94 94),Z813⟩,⟨Z1829,(R Z5792 u56 56),Z1829,Z1829⟩,⟨Z2578,Z6889,Z2578,Z2578⟩⟩,⟨⟨(R Z296 u72 72),Z3563,Z7338,(R Z296 u72 72)⟩,⟨(R u21 Z1101 21),Z4566,Z7787,(R u21 Z1101 21)⟩,⟨(R u8 Z2029 8),Z6100,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z2776 u56 56),(R Z6972 u98 98),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z511,Z3745,Z7455,Z511⟩,⟨(R Z1329 u30 30),Z5026,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2243,Z6338,Z2243,Z2243⟩,⟨(R u121 Z2935 121),Z7041,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z704,Z3951,Z7553,Z704⟩,⟨(R u27 Z1572 27),Z5458,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2418,(R (R Z6540 u98 98) u104 104),Z2418,Z2418⟩,⟨(R u121 Z3142 121),(R Z7135 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3316,(R Z7251 u98 98),(R u65 Z26 65)⟩,⟨Z901,Z4396,(R (R (R Z7717 u30 30) u94 94) u108 108),Z901⟩,⟨(R u101 Z1889 101),(R Z5843 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2621,(R (R Z6906 u30 30) u94 94),Z2621,Z2621⟩⟩,⟨⟨Z352,Z3596,(R Z7363 u108 108),Z352⟩,⟨(R (R Z1146 u85 85) u94 94),Z4620,(R Z7810 u104 104),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2132,Z6180,Z2132,Z2132⟩,⟨Z2804,(R (R Z6989 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨Z578,Z3784,Z7477,Z578⟩,⟨(R u91 Z1380 91),Z5095,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),Z6380,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2951 57),Z7070,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z739,Z4116,(R (R Z7642 u30 30) u94 94),Z739⟩,⟨(R Z1629 u30 30),Z5497,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2441,Z6578,Z2441,Z2441⟩,⟨Z3186,(R Z7154 u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3415,(R Z7273 u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 (R u84 Z964 84) 91),Z4452,(R (R Z7734 u98 98) u108 108),(R u91 (R u84 Z964 84) 91)⟩,⟨(R u37 Z1906 37),Z6037,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R (R Z2672 u20 20) u56 56),(R Z6924 u104 104),(R (R Z2672 u20 20) u56 56),(R (R Z2672 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3644,Z7407,(R u65 Z437 65)⟩,⟨Z1193,Z4668,Z7834,Z1193⟩,⟨Z2171,Z6246,Z2171,Z2171⟩,⟨Z2850,Z7005,Z2850,Z2850⟩⟩,⟨⟨Z621,Z3822,Z7510,Z621⟩,⟨(R u27 Z1398 27),Z5158,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2350,(R Z6464 u104 104),Z2350,Z2350⟩,⟨Z2998,Z7089,Z2998,Z2998⟩⟩,⟨⟨Z764,Z4160,(R Z7661 u104 104),Z764⟩,⟨Z1659,Z5667,Z1659,Z1659⟩,⟨Z2464,(R Z6618 u104 104),Z2464,Z2464⟩,⟨Z3234,(R Z7178 u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3460,Z7305,(R u84 (R u68 Z175 68) 84)⟩,⟨(R u84 Z1030 84),Z4512,(R Z7761 u98 98),(R u84 Z1030 84)⟩,⟨(R u37 Z1960 37),Z6066,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2700,Z6943,Z2700,Z2700⟩⟩,⟨⟨Z489,Z3694,(R (R Z7438 u30 30) u94 94),Z489⟩,⟨Z1231,Z4708,Z1231,Z1231⟩,⟨Z2227,Z6296,Z2227,Z2227⟩,⟨Z2907,Z7022,Z2907,Z2907⟩⟩,⟨⟨Z675,Z3862,(R Z7531 u104 104),Z675⟩,⟨(R Z1470 u30 30),Z5190,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2382,(R (R (R Z6503 u30 30) u94 94) u104 104),Z2382,Z2382⟩,⟨(R Z3099 u108 108),(R (R Z7119 u30 30) u94 94),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u8 Z785 8),Z4220,Z7680,(R u8 Z785 8)⟩,⟨Z1782,Z5763,Z1782,Z1782⟩,⟨(R u121 Z2532 121),Z6670,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3270,Z7200,Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3304,(R (R Z7239 u30 30) u94 94),(R u1 Z10 1)⟩,⟨Z822,Z4348,(R (R (R (R Z7705 u30 30) u94 94) u104 104) u108 108),Z822⟩,⟨(R Z1842 u4 4),Z5799,(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2589,(R Z6893 u104 104),Z2589,Z2589⟩⟩,⟨⟨(R u8 Z306 8),Z3569,(R (R (R Z7345 u30 30) u94 94) u104 104),(R u8 Z306 8)⟩,⟨Z1108,Z4580,(R (R Z7797 u104 104) u108 108),Z1108⟩,⟨(R u121 Z2093 121),Z6122,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2781,Z6976,Z2781,Z2781⟩⟩,⟨⟨(R u27 Z531 27),Z3752,(R (R Z7461 u104 104) u108 108),(R u27 Z531 27)⟩,⟨(R Z1354 u94 94),(R Z5038 u56 56),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2249,Z6354,Z2249,Z2249⟩,⟨(R u121 Z2939 121),(R Z7046 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z712,Z4068,Z7561,Z712⟩,⟨(R u91 Z1586 91),Z5465,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2429,(R Z6550 u98 98),Z2429,Z2429⟩,⟨(R u121 Z3150 121),Z7140,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,(R Z7255 u98 98),(R u65 Z30 65)⟩,⟨(R Z909 u20 20),(R Z4407 u56 56),(R (R Z7721 u30 30) u94 94),(R Z909 u20 20)⟩,⟨(R u101 Z1893 101),(R Z5853 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2641,(R Z6910 u108 108),Z2641,Z2641⟩⟩,⟨⟨(R u8 Z361 8),Z3616,Z7385,(R u8 Z361 8)⟩,⟨(R u21 Z1152 21),Z4632,(R Z7815 u104 104),(R u21 Z1152 21)⟩,⟨Z2139,(R Z6196 u98 98),Z2139,Z2139⟩,⟨Z2821,(R (R Z6993 u98 98) u104 104),Z2821,Z2821⟩⟩,⟨⟨(R Z589 u4 4),Z3792,Z7483,(R Z589 u4 4)⟩,⟨(R u91 Z1384 91),Z5100,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),Z6388,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2955 57),(R Z7075 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z749,Z4124,(R Z7646 u98 98),Z749⟩,⟨Z1640,Z5506,Z1640,Z1640⟩,⟨Z2445,Z6588,Z2445,Z2445⟩,⟨Z3196,Z7158,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,Z7279,(R u65 Z67 65)⟩,⟨(R u91 Z973 91),Z4468,(R (R Z7742 u98 98) u104 104),(R u91 Z973 91)⟩,⟨(R u37 Z1910 37),Z6042,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u84 Z2680 84),Z6928,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨Z455,Z3651,(R Z7424 u98 98),Z455⟩,⟨(R Z1197 u85 85),(R Z4678 u56 56),Z7840,(R Z1197 u85 85)⟩,⟨Z2195,(R Z6254 u98 98),Z2195,Z2195⟩,⟨Z2858,(R Z7010 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R Z644 u5 5),Z3830,(R (R Z7516 u30 30) u94 94),(R Z644 u5 5)⟩,⟨(R u91 Z1421 91),Z5163,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2366,Z6472,Z2366,Z2366⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7093,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z771,Z4172,(R Z7665 u104 104),Z771⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5712,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6630 u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3246,Z7183,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3491,(R Z7312 u104 104),(R u84 (R u68 Z187 68) 84)⟩,⟨(R u84 (R u68 Z1035 68) 84),Z4528,(R Z7770 u104 104),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u37 Z1970 37),(R Z6074 u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6948 u30 30) u94 94),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z497,Z3715,(R (R Z7442 u30 30) u94 94),Z497⟩,⟨(R u84 Z1238 84),(R Z4718 u56 56),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2231,(R Z6312 u98 98),Z2231,Z2231⟩,⟨(R Z2911 u104 104),Z7027,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z682,Z3868,(R (R Z7539 u104 104) u108 108),Z682⟩,⟨(R Z1496 u94 94),Z5272,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2389,(R (R Z6512 u30 30) u94 94),Z2389,Z2389⟩,⟨(R Z3103 u108 108),(R (R Z7123 u30 30) u94 94),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u8 Z791 8),Z4232,(R (R (R Z7688 u30 30) u94 94) u98 98),(R u8 Z791 8)⟩,⟨Z1799,Z5772,Z1799,Z1799⟩,⟨Z2554,Z6682,Z2554,Z2554⟩,⟨Z3277,(R Z7207 u104 104),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3308,(R (R Z7243 u30 30) u94 94),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z828 u72 72),Z4364,(R (R (R Z7709 u30 30) u94 94) u104 104),(R Z828 u72 72)⟩,⟨(R u37 Z1873 37),(R Z5812 u56 56),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2593 u98 98),Z6897,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z319,Z3575,(R (R Z7350 u30 30) u94 94),Z319⟩,⟨Z1133,Z4592,(R (R Z7801 u104 104) u108 108),Z1133⟩,⟨(R u121 Z2106 121),Z6134,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2793,Z6980,Z2793,Z2793⟩⟩,⟨⟨(R u91 Z548 91),Z3762,(R Z7466 u104 104),(R u91 Z548 91)⟩,⟨(R Z1358 u94 94),Z5065,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u37 Z2284 37),(R Z6362 u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2943 121),Z7052,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z721 u94 94),Z4088,(R (R Z7634 u30 30) u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1596 91),Z5472,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2433,(R Z6560 u98 98),Z2433,Z2433⟩,⟨Z3166,(R Z7146 u104 104),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,Z7262,(R u65 Z34 65)⟩,⟨(R u84 Z921 84),Z4420,(R (R Z7725 u30 30) u94 94),(R u84 Z921 84)⟩,⟨(R u101 Z1897 101),(R Z5865 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2646,Z6915,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z368 8),Z3620,Z7399,(R u8 Z368 8)⟩,⟨(R u21 Z1164 21),Z4648,(R Z7822 u108 108),(R u21 Z1164 21)⟩,⟨Z2162,Z6216,Z2162,Z2162⟩,⟨(R Z2829 u56 56),(R Z6997 u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u68 Z593 68),Z3810,(R Z7502 u98 98),(R u68 Z593 68)⟩,⟨(R u91 Z1389 91),Z5109,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2332,Z6396,Z2332,Z2332⟩,⟨(R u121 Z2975 121),Z7079,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z754,Z4136,(R Z7650 u98 98),Z754⟩,⟨Z1651,Z5546,Z1651,Z1651⟩,⟨Z2449,(R (R Z6602 u104 104) u108 108),Z2449,Z2449⟩,⟨(R Z3206 u94 94),Z7162,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3441,Z7290,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u84 Z1016 84),Z4484,(R (R Z7746 u98 98) u104 104),(R u84 Z1016 84)⟩,⟨(R u37 Z1914 37),Z6047,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2685,Z6934,Z2685,Z2685⟩⟩,⟨⟨Z472,Z3665,Z7429,Z472⟩,⟨Z1201,Z4684,Z7849,Z1201⟩,⟨(R Z2217 u108 108),Z6272,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2890,(R Z7014 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z665,Z3839,(R (R Z7520 u30 30) u94 94),Z665⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5174 u56 56),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2371,Z6480,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7110 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z775,Z4184,(R Z7670 u108 108),Z775⟩,⟨Z1726,(R Z5734 u56 56),Z1726,Z1726⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6644 u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3259,(R (R Z7191 u30 30) u94 94),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3519,Z7316,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4539 u56 56),(R Z7774 u104 104),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1974 37),Z6084,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2734 101),(R Z6952 u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z501,Z3722,(R (R Z7446 u98 98) u108 108),Z501⟩,⟨(R Z1251 u72 72),Z4732,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2235,(R Z6320 u104 104),Z2235,Z2235⟩,⟨(R u57 Z2926 57),Z7031,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z692 u30 30),Z3876,(R Z7543 u104 104),(R Z692 u30 30)⟩,⟨(R u27 Z1558 27),Z5283,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2401,(R (R Z6522 u30 30) u94 94),Z2401,Z2401⟩,⟨(R u57 Z3112 57),(R (R Z7127 u30 30) u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4244,(R (R (R Z7692 u30 30) u94 94) u98 98),(R u8 Z795 8)⟩,⟨Z1817,(R Z5779 u56 56),Z1817,Z1817⟩,⟨Z2561,Z6694,Z2561,Z2561⟩,⟨Z3292,Z7211,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3312,(R (R Z7247 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4380,(R (R (R Z7713 u30 30) u94 94) u108 108),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 Z1879 37),Z5829,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2606,Z6901,Z2606,Z2606⟩⟩,⟨⟨(R Z347 u72 72),Z3589,(R (R Z7354 u98 98) u104 104),(R Z347 u72 72)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4604,(R Z7805 u104 104),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2118,Z6148,Z2118,Z2118⟩,⟨Z2800,(R (R (R Z6985 u30 30) u94 94) u108 108),Z2800,Z2800⟩⟩,⟨⟨(R u91 Z557 91),Z3776,(R Z7471 u108 108),(R u91 Z557 91)⟩,⟨(R u27 Z1374 27),Z5072,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2304 101),(R Z6370 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2947 57),(R Z7060 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z726,Z4100,(R (R Z7638 u30 30) u94 94),Z726⟩,⟨Z1625,(R Z5490 u56 56),Z1625,Z1625⟩,⟨Z2437,(R Z6570 u104 104),Z2437,Z2437⟩,⟨(R Z3181 u30 30),(R Z7150 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,(R Z7267 u104 104),(R u1 Z42 1)⟩,⟨Z927,Z4436,(R (R Z7730 u30 30) u94 94),Z927⟩,⟨(R u101 Z1902 101),Z6030,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2655,Z6920,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z408 1),Z3637,(R Z7403 u104 104),(R u1 Z408 1)⟩,⟨Z1181,(R Z4658 u56 56),(R Z7827 u108 108),Z1181⟩,⟨(R (R Z2167 u98 98) u108 108),Z6224,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2837,(R Z7001 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u68 Z605 68),Z3816,Z7506,(R u68 Z605 68)⟩,⟨(R u91 Z1393 91),Z5148,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2341,(R Z6456 u98 98),Z2341,Z2341⟩,⟨(R u121 Z2979 121),(R Z7085 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z759,Z4148,Z7656,Z759⟩,⟨(R Z1655 u94 94),(R Z5568 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2453,(R Z6613 u104 104),Z2453,Z2453⟩,⟨(R Z3210 u94 94),Z7168,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3447,(R Z7297 u98 98),(R u65 Z126 65)⟩,⟨(R u84 Z1026 84),Z4496,(R Z7754 u98 98),(R u84 Z1026 84)⟩,⟨(R u101 Z1941 101),(R (R Z6058 u30 30) u94 94),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2690,(R Z6939 u108 108),Z2690,Z2690⟩⟩,⟨⟨Z484,Z3689,(R (R (R Z7434 u30 30) u94 94) u98 98),Z484⟩,⟨(R u8 Z1215 8),Z4692,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2222,Z6280,Z2222,Z2222⟩,⟨Z2898,(R Z7018 u108 108),Z2898,Z2898⟩⟩,⟨⟨Z670,Z3858,(R (R Z7524 u98 98) u108 108),Z670⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5179 u56 56),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2378,(R (R (R Z6496 u30 30) u94 94) u98 98),Z2378,Z2378⟩,⟨Z3074,Z7114,Z3074,Z3074⟩⟩,⟨⟨(R u8 Z779 8),Z4204,Z7675,(R u8 Z779 8)⟩,⟨Z1736,(R Z5749 u56 56),Z1736,Z1736⟩,⟨(R u121 Z2516 121),Z6660,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3264,Z7196,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z290,Z3525,Z7334,Z290⟩,⟨Z1095,Z4552,(R Z7779 u108 108),Z1095⟩,⟨(R u101 Z1998 101),Z6092,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2758,Z6956,Z2758,Z2758⟩⟩,⟨⟨Z507,Z3729,(R Z7450 u98 98),Z507⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5008 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2239,Z6329,Z2239,Z2239⟩,⟨(R u121 Z2931 121),Z7036,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z698,Z3882,(R Z7548 u108 108),Z698⟩,⟨(R u27 Z1565 27),(R Z5303 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2407,(R (R Z6532 u30 30) u94 94),Z2407,Z2407⟩,⟨(R u121 Z3132 121),(R Z7131 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z806,Z4320,(R (R (R Z7696 u30 30) u94 94) u98 98),Z806⟩,⟨Z1821,(R Z5785 u56 56),Z1821,Z1821⟩,⟨Z2565,Z6884,Z2565,Z2565⟩,⟨Z3296,Z7229,Z3296,Z3296⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3301,Z7235,(R u1 Z6 1)⟩,⟨Z815,Z4340,(R (R Z7702 u30 30) u94 94),Z815⟩,⟨Z1830,Z5793,Z1830,Z1830⟩,⟨Z2580,(R (R Z6890 u30 30) u94 94),Z2580,Z2580⟩⟩,⟨⟨(R Z297 u72 72),Z3564,Z7340,(R Z297 u72 72)⟩,⟨(R u21 Z1102 21),Z4568,Z7788,(R u21 Z1102 21)⟩,⟨(R Z2032 u56 56),Z6102,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R Z2777 u56 56),Z6973,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z512,Z3746,Z7457,Z512⟩,⟨(R Z1330 u30 30),Z5029,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2244,Z6340,Z2244,Z2244⟩,⟨(R u121 Z2936 121),(R (R Z7042 u30 30) u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z706,Z4052,Z7554,Z706⟩,⟨(R u91 Z1580 91),Z5461,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2421,(R (R Z6542 u98 98) u108 108),Z2421,Z2421⟩,⟨(R u121 Z3143 121),(R Z7137 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3317,(R Z7252 u98 98),(R u65 Z27 65)⟩,⟨(R Z906 u20 20),Z4398,(R (R Z7718 u30 30) u94 94),(R Z906 u20 20)⟩,⟨(R u101 Z1890 101),(R Z5847 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2626,(R Z6907 u98 98),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z355 8),Z3613,(R Z7373 u104 104),(R u8 Z355 8)⟩,⟨(R Z1147 u94 94),Z4624,(R Z7811 u104 104),(R Z1147 u94 94)⟩,⟨Z2134,Z6186,Z2134,Z2134⟩,⟨Z2805,(R (R Z6990 u30 30) u94 94),Z2805,Z2805⟩⟩,⟨⟨(R Z586 u4 4),Z3786,Z7479,(R Z586 u4 4)⟩,⟨(R u91 Z1381 91),Z5096,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),Z6382,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2952 57),(R (R Z7071 u30 30) u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z744,Z4120,(R Z7643 u98 98),Z744⟩,⟨(R Z1630 u30 30),Z5500,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2442,Z6582,Z2442,Z2442⟩,⟨Z3187,(R Z7155 u108 108),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3417,(R Z7275 u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 (R u84 Z967 84) 91),(R Z4456 u56 56),(R Z7736 u98 98),(R u91 (R u84 Z967 84) 91)⟩,⟨(R u37 Z1907 37),Z6038,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R (R Z2673 u20 20) u56 56),(R Z6925 u108 108),(R (R Z2673 u20 20) u56 56),(R (R Z2673 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3645,Z7408,(R u65 Z441 65)⟩,⟨Z1194,Z4672,Z7835,Z1194⟩,⟨Z2175,Z6248,Z2175,Z2175⟩,⟨Z2853,Z7007,Z2853,Z2853⟩⟩,⟨⟨Z628,Z3823,(R (R (R Z7512 u30 30) u94 94) u98 98),Z628⟩,⟨(R u27 Z1400 27),Z5159,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2351,(R Z6466 u108 108),Z2351,Z2351⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7090,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z765,Z4164,(R Z7662 u104 104),Z765⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5671,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2465,(R Z6620 u104 104),Z2465,Z2465⟩,⟨Z3236,Z7179,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3463,Z7308,(R u84 (R u68 Z177 68) 84)⟩,⟨(R u84 (R u68 Z1031 68) 84),Z4516,(R Z7763 u98 98),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u37 Z1961 37),Z6068,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2703 37),Z6944,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z492,Z3696,(R (R Z7439 u30 30) u94 94),Z492⟩,⟨(R u84 Z1232 84),(R Z4710 u56 56),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2228,Z6304,Z2228,Z2228⟩,⟨(R Z2908 u104 104),Z7023,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z676,Z3863,Z7533,Z676⟩,⟨Z1489,Z5191,Z1489,Z1489⟩,⟨Z2383,(R (R (R Z6504 u30 30) u94 94) u104 104),Z2383,Z2383⟩,⟨Z3100,(R (R (R Z7120 u30 30) u94 94) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u8 Z786 8),Z4224,Z7682,(R u8 Z786 8)⟩,⟨Z1786,(R Z5764 u56 56),Z1786,Z1786⟩,⟨Z2541,Z6674,Z2541,Z2541⟩,⟨Z3271,Z7203,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3305,(R (R (R Z7240 u30 30) u94 94) u104 104),(R u1 Z15 1)⟩,⟨(R Z824 u72 72),Z4352,(R (R (R Z7706 u30 30) u94 94) u104 104),(R Z824 u72 72)⟩,⟨(R Z1843 u4 4),Z5801,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R Z2590 u98 98),(R Z6894 u108 108),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u8 Z308 8),Z3570,(R (R Z7347 u30 30) u94 94),(R u8 Z308 8)⟩,⟨Z1111,Z4584,(R (R Z7798 u104 104) u108 108),Z1111⟩,⟨(R u121 Z2096 121),Z6124,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2788,Z6977,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z541 91),Z3753,(R Z7462 u104 104),(R u91 Z541 91)⟩,⟨(R Z1355 u94 94),Z5039,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2276,Z6356,Z2276,Z2276⟩,⟨(R u121 Z2940 121),Z7047,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z715,Z4076,Z7562,Z715⟩,⟨(R u91 Z1590 91),Z5467,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2430,(R Z6552 u98 98),Z2430,Z2430⟩,⟨Z3155,Z7141,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,(R Z7257 u104 104),(R u65 Z31 65)⟩,⟨(R u84 Z910 84),(R Z4408 u56 56),(R (R Z7722 u30 30) u94 94),(R u84 Z910 84)⟩,⟨(R u101 Z1894 101),(R Z5857 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2642,Z6911,Z2642,Z2642⟩⟩,⟨⟨(R u8 Z362 8),Z3617,Z7388,(R u8 Z362 8)⟩,⟨Z1154,(R Z4636 u56 56),(R Z7818 u108 108),Z1154⟩,⟨Z2140,(R Z6202 u104 104),Z2140,Z2140⟩,⟨Z2824,(R (R Z6994 u98 98) u108 108),Z2824,Z2824⟩⟩,⟨⟨(R Z590 u4 4),Z3793,Z7484,(R Z590 u4 4)⟩,⟨(R u91 Z1385 91),Z5101,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,Z6390,Z2325,Z2325⟩,⟨(R u57 Z2956 57),Z7076,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z751,Z4130,(R Z7647 u98 98),Z751⟩,⟨Z1641,Z5507,Z1641,Z1641⟩,⟨Z2446,Z6590,Z2446,Z2446⟩,⟨Z3198,Z7159,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,Z7281,(R u65 Z69 65)⟩,⟨(R u91 Z977 91),Z4472,(R (R Z7743 u98 98) u104 104),(R u91 Z977 91)⟩,⟨(R u37 Z1911 37),Z6044,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u84 Z2682 84),Z6930,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z459,Z3656,(R Z7426 u104 104),Z459⟩,⟨(R Z1198 u85 85),(R Z4679 u56 56),Z7843,(R Z1198 u85 85)⟩,⟨Z2196,(R Z6256 u98 98),Z2196,Z2196⟩,⟨Z2886,(R Z7011 u104 104),Z2886,Z2886⟩⟩,⟨⟨Z645,Z3833,(R (R Z7517 u30 30) u94 94),Z645⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5164,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2367,Z6474,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7107 u30 30) u94 94),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z772,(R Z4176 u56 56),(R Z7667 u108 108),Z772⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5716,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6632 u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3247,Z7184,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3495,(R Z7313 u108 108),(R (R u68 Z189 68) u72 72)⟩,⟨(R u84 Z1037 84),Z4530,(R Z7771 u104 104),(R u84 Z1037 84)⟩,⟨(R u37 Z1971 37),(R Z6076 u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6949 u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z498,Z3716,(R (R Z7443 u30 30) u94 94),Z498⟩,⟨(R u84 Z1240 84),(R Z4720 u56 56),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2232,Z6314,Z2232,Z2232⟩,⟨(R u57 Z2915 57),Z7028,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z684,Z3873,(R Z7540 u104 104),Z684⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5273 u56 56),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2392,(R (R Z6514 u30 30) u94 94),Z2392,Z2392⟩,⟨Z3105,(R (R Z7124 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u8 Z792 8),Z4236,(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104),(R u8 Z792 8)⟩,⟨Z1813,Z5773,Z1813,Z1813⟩,⟨Z2555,Z6688,Z2555,Z2555⟩,⟨Z3280,(R Z7208 u108 108),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3309,(R (R Z7244 u30 30) u94 94),(R u65 Z19 65)⟩,⟨(R Z829 u72 72),Z4368,(R (R (R Z7710 u30 30) u94 94) u104 104),(R Z829 u72 72)⟩,⟨(R u37 Z1875 37),(R Z5819 u56 56),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2594,Z6898,Z2594,Z2594⟩⟩,⟨⟨(R Z326 u5 5),Z3577,(R (R Z7351 u30 30) u94 94),(R Z326 u5 5)⟩,⟨Z1134,Z4596,(R (R Z7802 u104 104) u108 108),Z1134⟩,⟨(R u121 Z2109 121),(R Z6138 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2794,(R (R (R Z6982 u30 30) u94 94) u98 98),Z2794,Z2794⟩⟩,⟨⟨(R u91 Z550 91),Z3763,(R Z7468 u108 108),(R u91 Z550 91)⟩,⟨(R u27 Z1363 27),Z5066,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2285 37),(R Z6364 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2944 121),Z7054,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z722 u94 94),Z4092,(R (R (R Z7635 u30 30) u94 94) u104 104),(R Z722 u94 94)⟩,⟨(R u91 Z1597 91),Z5482,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2434,(R Z6562 u98 98),Z2434,Z2434⟩,⟨Z3172,(R Z7147 u104 104),Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z7263,Z35⟩,⟨(R u84 Z922 84),Z4424,(R (R Z7726 u30 30) u94 94),(R u84 Z922 84)⟩,⟨(R u101 Z1898 101),(R Z5869 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2647,Z6916,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z369 8),Z3632,(R (R Z7400 u30 30) u94 94),(R u8 Z369 8)⟩,⟨Z1167,Z4650,(R Z7824 u108 108),Z1167⟩,⟨(R (R Z2164 u98 98) u108 108),Z6218,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z2830 u56 56),(R Z6998 u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u68 Z596 68),Z3811,Z7503,(R u68 Z596 68)⟩,⟨(R u91 Z1390 91),Z5112,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2333,(R (R Z6450 u30 30) u94 94),Z2333,Z2333⟩,⟨(R u121 Z2976 121),Z7080,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z755,Z4140,(R Z7652 u104 104),Z755⟩,⟨Z1652,Z5550,Z1652,Z1652⟩,⟨Z2450,(R (R Z6604 u104 104) u108 108),Z2450,Z2450⟩,⟨(R Z3207 u94 94),Z7163,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3443,Z7293,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z4488,(R (R Z7750 u98 98) u108 108),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u37 Z1915 37),Z6048,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u84 Z2686 84),(R (R Z6935 u30 30) u94 94),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨Z475,Z3666,Z7430,Z475⟩,⟨Z1203,Z4686,Z1203,Z1203⟩,⟨(R Z2219 u108 108),Z6274,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2892,(R Z7015 u104 104),Z2892,Z2892⟩⟩,⟨⟨Z666,Z3840,(R (R Z7521 u30 30) u94 94),Z666⟩,⟨(R u91 Z1426 91),Z5175,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,Z6482,Z2374,Z2374⟩,⟨Z3052,(R Z7111 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z776,Z4188,(R Z7671 u108 108),Z776⟩,⟨Z1733,(R Z5743 u56 56),Z1733,Z1733⟩,⟨(R (R Z2487 u104 104) u108 108),Z6654,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3260,(R Z7192 u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z247,Z3521,Z7317,Z247⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4540 u56 56),(R Z7776 u108 108),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1995 101),Z6086,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2738 101),Z6953,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z504,Z3724,(R Z7447 u98 98),Z504⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4912,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2236,(R Z6322 u108 108),Z2236,Z2236⟩,⟨(R u57 Z2928 57),Z7032,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z694 u30 30),Z3879,(R Z7544 u104 104),(R Z694 u30 30)⟩,⟨(R u27 Z1559 27),Z5286,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2403,(R (R Z6525 u30 30) u94 94),Z2403,Z2403⟩,⟨(R u57 Z3117 57),(R Z7128 u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z796,Z4248,(R (R (R Z7693 u30 30) u94 94) u98 98),Z796⟩,⟨Z1818,Z5782,Z1818,Z1818⟩,⟨Z2562,Z6696,Z2562,Z2562⟩,⟨Z3293,Z7212,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3313,(R Z7248 u98 98),(R u65 Z23 65)⟩,⟨(R u65 Z859 65),Z4384,(R (R (R Z7714 u30 30) u94 94) u108 108),(R u65 Z859 65)⟩,⟨(R u37 Z1880 37),(R Z5832 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2615,Z6902,Z2615,Z2615⟩⟩,⟨⟨(R Z348 u72 72),Z3591,(R (R Z7355 u98 98) u108 108),(R Z348 u72 72)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z4608 u56 56),(R Z7807 u104 104),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2128,Z6154,Z2128,Z2128⟩,⟨Z2801,(R (R Z6986 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z560,Z3778,(R Z7472 u108 108),Z560⟩,⟨(R u27 Z1377 27),Z5088,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),(R Z6372 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2948 57),(R Z7061 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z728,Z4104,(R (R Z7639 u30 30) u94 94),Z728⟩,⟨Z1626,Z5494,Z1626,Z1626⟩,⟨Z2438,(R Z6572 u104 104),Z2438,Z2438⟩,⟨(R Z3182 u30 30),(R Z7151 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,(R Z7268 u104 104),(R u1 Z43 1)⟩,⟨Z934,Z4444,(R (R Z7731 u30 30) u94 94),Z934⟩,⟨(R u101 Z1903 101),Z6032,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2661,(R (R Z6921 u30 30) u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z411 1),Z3639,(R Z7404 u108 108),(R u1 Z411 1)⟩,⟨Z1182,(R Z4659 u56 56),(R Z7828 u108 108),Z1182⟩,⟨(R Z2168 u98 98),Z6226,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2839,(R Z7002 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u68 Z608 68),Z3817,Z7507,(R u68 Z608 68)⟩,⟨Z1394,Z5149,Z1394,Z1394⟩,⟨Z2342,Z6458,Z2342,Z2342⟩,⟨(R u121 Z2980 121),Z7086,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z760,Z4150,Z7657,Z760⟩,⟨(R Z1656 u94 94),(R Z5573 u56 56),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2455,(R Z6614 u104 104),Z2455,Z2455⟩,⟨Z3211,Z7174,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3449,(R Z7300 u108 108),(R u65 Z127 65)⟩,⟨(R u84 (R u68 Z1027 68) 84),(R Z4500 u56 56),(R Z7755 u98 98),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z6060 u30 30) u94 94),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u84 Z2691 84),Z6940,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z485,Z3690,(R (R Z7435 u30 30) u94 94),Z485⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4696 u56 56),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2224,Z6282,Z2224,Z2224⟩,⟨Z2900,(R Z7019 u108 108),Z2900,Z2900⟩⟩,⟨⟨Z671,Z3859,(R Z7526 u98 98),Z671⟩,⟨(R u91 Z1430 91),(R Z5187 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2379,(R (R Z6498 u30 30) u94 94),Z2379,Z2379⟩,⟨Z3075,Z7115,Z3075,Z3075⟩⟩,⟨⟨Z780,Z4208,Z7676,Z780⟩,⟨Z1737,Z5755,Z1737,Z1737⟩,⟨(R u121 Z2523 121),Z6662,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3265,Z7197,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z293,Z3531,(R Z7335 u104 104),Z293⟩,⟨(R u21 Z1096 21),Z4556,(R Z7780 u108 108),(R u21 Z1096 21)⟩,⟨(R u101 Z1999 101),Z6094,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2771,Z6957,Z2771,Z2771⟩⟩,⟨⟨Z508,Z3739,(R Z7451 u98 98),Z508⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5020,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2240,Z6332,Z2240,Z2240⟩,⟨(R u121 Z2932 121),Z7037,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z699,Z3883,(R Z7549 u108 108),Z699⟩,⟨(R u27 Z1566 27),(R Z5308 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2412,(R Z6534 u98 98),Z2412,Z2412⟩,⟨(R u121 Z3136 121),(R Z7132 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z807,Z4324,(R (R (R Z7697 u30 30) u94 94) u104 104),Z807⟩,⟨Z1823,Z5787,Z1823,Z1823⟩,⟨Z2567,Z6885,Z2567,Z2567⟩,⟨Z3297,(R Z7230 u104 104),Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3302,Z7236,(R u1 Z7 1)⟩,⟨Z816,Z4344,(R (R Z7703 u30 30) u94 94),Z816⟩,⟨Z1832,Z5796,Z1832,Z1832⟩,⟨Z2585,(R Z6891 u98 98),Z2585,Z2585⟩⟩,⟨⟨Z298,Z3566,Z7341,Z298⟩,⟨(R u21 Z1105 21),Z4572,Z7789,(R u21 Z1105 21)⟩,⟨(R u57 Z2067 57),Z6114,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2778,(R Z6974 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u27 Z518 27),Z3749,Z7458,(R u27 Z518 27)⟩,⟨Z1331,(R Z5032 u56 56),Z1331,Z1331⟩,⟨Z2245,Z6344,Z2245,Z2245⟩,⟨(R u121 Z2937 121),(R Z7043 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z708,Z4056,Z7557,Z708⟩,⟨(R u91 Z1584 91),Z5462,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2424,(R (R Z6544 u98 98) u108 108),Z2424,Z2424⟩,⟨(R u121 Z3144 121),(R Z7138 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3321,(R Z7253 u98 98),(R u65 Z28 65)⟩,⟨(R Z907 u20 20),Z4400,(R (R Z7719 u30 30) u94 94),(R Z907 u20 20)⟩,⟨(R u101 Z1891 101),(R Z5848 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2630,Z6908,Z2630,Z2630⟩⟩,⟨⟨(R u8 Z356 8),Z3614,(R Z7377 u108 108),(R u8 Z356 8)⟩,⟨Z1148,Z4626,(R Z7812 u104 104),Z1148⟩,⟨Z2135,Z6188,Z2135,Z2135⟩,⟨Z2806,(R (R Z6991 u30 30) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R Z587 u4 4),Z3787,Z7480,(R Z587 u4 4)⟩,⟨(R u91 Z1382 91),(R Z5098 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),Z6384,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2953 57),(R Z7072 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z745,Z4122,(R (R Z7644 u98 98) u104 104),Z745⟩,⟨Z1631,(R Z5503 u56 56),Z1631,Z1631⟩,⟨Z2443,Z6584,Z2443,Z2443⟩,⟨Z3192,(R Z7156 u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3418,(R Z7276 u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 (R u84 Z970 84) 91),Z4460,(R Z7737 u98 98),(R u91 (R u84 Z970 84) 91)⟩,⟨(R u37 Z1908 37),Z6039,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u84 Z2677 84),Z6926,(R u84 Z2677 84),(R u84 Z2677 84)⟩⟩,⟨⟨(R u65 Z443 65),Z3647,Z7409,(R u65 Z443 65)⟩,⟨(R Z1195 u85 85),Z4674,Z7836,(R Z1195 u85 85)⟩,⟨Z2181,(R (R Z6250 u30 30) u94 94),Z2181,Z2181⟩,⟨Z2855,Z7008,Z2855,Z2855⟩⟩,⟨⟨(R Z640 u5 5),Z3824,(R (R (R Z7514 u30 30) u94 94) u104 104),(R Z640 u5 5)⟩,⟨(R u27 Z1401 27),(R Z5161 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2354,(R Z6468 u108 108),Z2354,Z2354⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7091,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z768,Z4166,(R Z7663 u104 104),Z768⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5689 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2471,(R Z6622 u104 104),Z2471,Z2471⟩,⟨Z3239,(R Z7181 u108 108),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3465,(R (R Z7309 u30 30) u94 94),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u84 (R u68 Z1032 68) 84),Z4520,(R Z7764 u98 98),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u37 Z1962 37),(R Z6070 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6945,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z495,Z3708,(R (R Z7440 u30 30) u94 94),Z495⟩,⟨(R u84 Z1234 84),(R Z4712 u56 56),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2229,(R (R Z6306 u30 30) u94 94),Z2229,Z2229⟩,⟨(R Z2909 u104 104),Z7025,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z678,Z3864,Z7535,Z678⟩,⟨(R (R Z1494 u85 85) u94 94),Z5192,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2385,(R (R (R Z6508 u30 30) u94 94) u108 108),Z2385,Z2385⟩,⟨(R Z3101 u108 108),(R (R (R Z7121 u30 30) u94 94) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u8 Z788 8),Z4228,Z7683,(R u8 Z788 8)⟩,⟨Z1787,Z5767,Z1787,Z1787⟩,⟨Z2544,Z6676,Z2544,Z2544⟩,⟨Z3274,(R (R Z7204 u30 30) u94 94),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3306,(R (R (R Z7241 u30 30) u94 94) u108 108),(R u1 Z16 1)⟩,⟨(R Z825 u72 72),(R Z4356 u56 56),(R (R (R Z7707 u30 30) u94 94) u104 104),(R Z825 u72 72)⟩,⟨(R u68 Z1854 68),(R Z5803 u56 56),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2591 u98 98),Z6895,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u8 Z309 8),Z3572,(R (R Z7348 u30 30) u94 94),(R u8 Z309 8)⟩,⟨Z1114,Z4586,(R (R Z7799 u104 104) u108 108),Z1114⟩,⟨(R u121 Z2100 121),(R (R Z6126 u30 30) u94 94),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2790,Z6978,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z544 91),Z3754,(R Z7463 u104 104),(R u91 Z544 91)⟩,⟨(R Z1356 u94 94),(R Z5043 u56 56),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u37 Z2278 37),(R (R Z6358 u30 30) u94 94),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2941 121),Z7048,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z718 u94 94),Z4080,Z7564,(R Z718 u94 94)⟩,⟨(R u91 Z1591 91),Z5468,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2431,(R Z6554 u98 98),Z2431,Z2431⟩,⟨Z3158,Z7142,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,(R Z7258 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z911 84),Z4412,(R (R Z7723 u30 30) u94 94),(R u84 Z911 84)⟩,⟨(R u101 Z1895 101),(R Z5858 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2644,Z6912,Z2644,Z2644⟩⟩,⟨⟨(R u8 Z363 8),Z3618,Z7389,(R u8 Z363 8)⟩,⟨Z1155,Z4640,(R Z7820 u108 108),Z1155⟩,⟨Z2143,(R Z6206 u108 108),Z2143,Z2143⟩,⟨Z2826,(R Z6995 u98 98),Z2826,Z2826⟩⟩,⟨⟨(R Z591 u4 4),Z3795,Z7486,(R Z591 u4 4)⟩,⟨(R u91 Z1387 91),Z5106,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,Z6392,Z2329,Z2329⟩,⟨(R u121 Z2973 121),Z7077,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z752,Z4132,(R Z7648 u98 98),Z752⟩,⟨Z1642,Z5508,Z1642,Z1642⟩,⟨Z2447,Z6592,Z2447,Z2447⟩,⟨Z3201,Z7160,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,Z7285,(R u1 Z101 1)⟩,⟨(R u91 Z979 91),Z4476,(R (R Z7744 u98 98) u104 104),(R u91 Z979 91)⟩,⟨(R u37 Z1912 37),Z6045,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u84 Z2683 84),Z6931,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z465,Z3661,(R Z7427 u108 108),Z465⟩,⟨Z1199,(R Z4680 u56 56),Z7844,Z1199⟩,⟨Z2207,(R Z6262 u104 104),Z2207,Z2207⟩,⟨Z2887,(R Z7012 u104 104),Z2887,Z2887⟩⟩,⟨⟨Z647,Z3835,(R (R Z7518 u30 30) u94 94),Z647⟩,⟨(R u91 Z1423 91),Z5165,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2368,Z6476,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7108 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z773,Z4178,(R Z7668 u108 108),Z773⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5721 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2484 u108 108),(R Z6636 u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3257,Z7188,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3496,Z7314,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1044 21),Z4532,(R Z7772 u104 104),(R u21 Z1044 21)⟩,⟨(R u37 Z1972 37),Z6078,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2729 101),Z6950,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z499,Z3718,(R Z7444 u98 98),Z499⟩,⟨Z1242,Z4724,Z1242,Z1242⟩,⟨Z2233,Z6316,Z2233,Z2233⟩,⟨(R u57 Z2916 57),Z7029,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z686,Z3874,(R Z7541 u104 104),Z686⟩,⟨Z1553,Z5276,Z1553,Z1553⟩,⟨Z2394,(R (R Z6516 u30 30) u94 94),Z2394,Z2394⟩,⟨(R u57 Z3106 57),(R (R Z7125 u30 30) u94 94),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z793,(R Z4239 u56 56),(R (R (R (R Z7690 u30 30) u94 94) u98 98) u108 108),Z793⟩,⟨Z1814,(R Z5775 u56 56),Z1814,Z1814⟩,⟨Z2557,Z6690,Z2557,Z2557⟩,⟨Z3283,Z7209,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3310,(R (R Z7245 u30 30) u94 94),(R u65 Z20 65)⟩,⟨Z830,Z4372,(R (R (R Z7711 u30 30) u94 94) u104 104),Z830⟩,⟨(R u37 Z1876 37),Z5820,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2598,Z6899,Z2598,Z2598⟩⟩,⟨⟨Z345,Z3578,(R (R Z7352 u30 30) u94 94),Z345⟩,⟨Z1137,Z4598,(R Z7803 u104 104),Z1137⟩,⟨Z2112,(R Z6140 u104 104),Z2112,Z2112⟩,⟨Z2795,(R (R Z6983 u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u91 Z554 91),Z3773,(R Z7469 u108 108),(R u91 Z554 91)⟩,⟨(R u27 Z1365 27),Z5070,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2291 37),Z6366,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2945 121),Z7056,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z723 u94 94),Z4096,(R (R (R Z7636 u30 30) u94 94) u108 108),(R Z723 u94 94)⟩,⟨(R u91 Z1598 91),(R Z5484 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2435,(R Z6564 u98 98),Z2435,Z2435⟩,⟨Z3175,(R Z7148 u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3376,(R (R Z7265 u104 104) u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z923 84),Z4428,(R (R Z7727 u30 30) u94 94),(R u84 Z923 84)⟩,⟨(R u101 Z1899 101),(R Z5870 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2649,Z6917,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z373 8),Z3633,(R Z7401 u98 98),(R u8 Z373 8)⟩,⟨Z1173,Z4652,(R Z7825 u108 108),Z1173⟩,⟨(R (R Z2165 u98 98) u108 108),Z6220,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R Z2831 u56 56),(R Z6999 u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u68 Z602 68),Z3813,(R Z7504 u104 104),(R u68 Z602 68)⟩,⟨(R u91 Z1391 91),Z5113,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2335,(R (R Z6452 u30 30) u94 94),Z2335,Z2335⟩,⟨(R u121 Z2977 121),Z7083,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z757,Z4144,(R Z7653 u108 108),Z757⟩,⟨(R Z1653 u94 94),Z5552,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2451,(R Z6606 u104 104),Z2451,Z2451⟩,⟨(R Z3208 u94 94),Z7165,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3445,Z7295,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u84 (R u68 Z1021 68) 84),Z4490,(R (R Z7751 u98 98) u108 108),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u101 Z1939 101),Z6054,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u84 Z2688 84),(R Z6936 u98 98),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z478,Z3668,Z7431,Z478⟩,⟨(R u8 Z1204 8),Z4688,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2220 u108 108),Z6276,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2894,(R Z7016 u108 108),Z2894,Z2894⟩⟩,⟨⟨Z668,Z3841,(R Z7522 u98 98),Z668⟩,⟨(R u91 Z1427 91),Z5176,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2376,Z6484,Z2376,Z2376⟩,⟨Z3069,Z7112,Z3069,Z3069⟩⟩,⟨⟨Z777,Z4196,Z7673,Z777⟩,⟨Z1734,(R Z5747 u56 56),Z1734,Z1734⟩,⟨(R u57 Z2490 57),Z6656,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3262,(R Z7194 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3522,(R (R Z7332 u30 30) u94 94),(R u8 Z261 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4544,(R Z7777 u108 108),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1996 101),Z6088,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2740 101),Z6954,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z505,Z3726,(R Z7448 u98 98),Z505⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4960,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2237,(R Z6324 u108 108),Z2237,Z2237⟩,⟨(R u57 Z2929 57),Z7033,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z695 u30 30),Z3880,(R Z7546 u108 108),(R Z695 u30 30)⟩,⟨(R u27 Z1560 27),(R Z5294 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2404,(R (R Z6526 u30 30) u94 94),Z2404,Z2404⟩,⟨(R u57 Z3118 57),(R (R Z7129 u98 98) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4252,(R (R (R Z7694 u30 30) u94 94) u98 98),(R u8 Z797 8)⟩,⟨Z1819,(R Z5783 u56 56),Z1819,Z1819⟩,⟨Z2563,Z6702,Z2563,Z2563⟩,⟨Z3294,(R (R Z7227 u30 30) u94 94),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3314,(R (R Z7249 u98 98) u104 104),(R u65 Z24 65)⟩,⟨(R Z878 u85 85),Z4388,(R (R (R Z7715 u30 30) u94 94) u108 108),(R Z878 u85 85)⟩,⟨(R u37 Z1885 37),(R Z5834 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2616,Z6903,Z2616,Z2616⟩⟩,⟨⟨(R Z349 u72 72),Z3593,(R Z7358 u98 98),(R Z349 u72 72)⟩,⟨(R Z1144 u85 85),Z4612,(R Z7808 u104 104),(R Z1144 u85 85)⟩,⟨Z2129,Z6158,Z2129,Z2129⟩,⟨Z2802,(R (R Z6987 u30 30) u94 94),Z2802,Z2802⟩⟩,⟨⟨Z565,Z3780,Z7474,Z565⟩,⟨(R u91 Z1378 91),Z5090,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),(R Z6376 u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2949 57),Z7062,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z731,(R Z4108 u56 56),(R (R Z7640 u30 30) u94 94),Z731⟩,⟨(R Z1627 u30 30),(R Z5495 u56 56),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2439,(R Z6574 u108 108),Z2439,Z2439⟩,⟨(R Z3183 u30 30),(R Z7152 u108 108),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R Z7270 u104 104),(R u1 Z44 1)⟩,⟨Z936,Z4446,(R (R Z7732 u30 30) u94 94),Z936⟩,⟨(R u101 Z1904 101),Z6034,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2668 u56 56),(R Z6922 u98 98),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3641,Z7405,(R u1 Z415 1)⟩,⟨Z1183,(R Z4660 u56 56),(R Z7830 u108 108),Z1183⟩,⟨(R (R Z2169 u98 98) u108 108),Z6238,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2841,Z7003,Z2841,Z2841⟩⟩,⟨⟨(R Z614 u108 108),Z3818,Z7508,(R Z614 u108 108)⟩,⟨(R u27 Z1395 27),(R Z5153 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,Z6460,Z2345,Z2345⟩,⟨(R u121 Z2981 121),(R Z7087 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z761,Z4152,Z7658,Z761⟩,⟨Z1657,(R Z5577 u56 56),Z1657,Z1657⟩,⟨Z2458,(R Z6615 u104 104),Z2458,Z2458⟩,⟨Z3219,Z7176,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,Z7303,(R u65 Z129 65)⟩,⟨(R u84 Z1028 84),Z4504,(R Z7756 u98 98),(R u84 Z1028 84)⟩,⟨Z1958,(R Z6062 u98 98),Z1958,Z1958⟩,⟨(R u84 Z2692 84),Z6941,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨Z486,Z3691,(R (R (R Z7436 u30 30) u94 94) u104 104),Z486⟩,⟨(R u84 Z1228 84),Z4700,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2225,Z6284,Z2225,Z2225⟩,⟨Z2903,(R Z7020 u108 108),Z2903,Z2903⟩⟩,⟨⟨Z672,Z3860,(R Z7527 u98 98),Z672⟩,⟨Z1447,(R Z5188 u56 56),Z1447,Z1447⟩,⟨Z2380,(R (R (R Z6501 u30 30) u94 94) u104 104),Z2380,Z2380⟩,⟨Z3076,Z7116,Z3076,Z3076⟩⟩,⟨⟨(R u8 Z782 8),Z4212,Z7678,(R u8 Z782 8)⟩,⟨Z1765,(R Z5757 u56 56),Z1765,Z1765⟩,⟨(R u121 Z2525 121),Z6664,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3267,Z7198,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3539,(R Z7336 u108 108),(R Z294 u72 72)⟩,⟨(R u21 Z1098 21),Z4560,Z7783,(R u21 Z1098 21)⟩,⟨(R u101 Z2000 101),Z6096,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2774 u56 56),Z6958,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z509,Z3742,(R Z7452 u98 98),Z509⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5021,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2241,Z6334,Z2241,Z2241⟩,⟨(R u121 Z2933 121),Z7038,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z701,Z3885,(R Z7551 u108 108),Z701⟩,⟨(R u27 Z1570 27),Z5425,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2414,(R Z6536 u98 98),Z2414,Z2414⟩,⟨(R u121 Z3137 121),(R Z7133 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z809,Z4328,(R (R (R Z7698 u30 30) u94 94) u108 108),Z809⟩,⟨Z1824,Z5788,Z1824,Z1824⟩,⟨Z2568,Z6886,Z2568,Z2568⟩,⟨Z3298,(R Z7231 u108 108),Z3298,Z3298⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41753 ok41753)
