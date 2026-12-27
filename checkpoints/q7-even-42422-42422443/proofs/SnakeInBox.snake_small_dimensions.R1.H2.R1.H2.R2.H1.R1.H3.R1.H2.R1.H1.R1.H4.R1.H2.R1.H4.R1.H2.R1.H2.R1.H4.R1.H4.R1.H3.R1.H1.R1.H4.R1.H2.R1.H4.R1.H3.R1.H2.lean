import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s23173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827139937992756) (lf 57349) (lf 57349)) (node (lf 1071953480082833550) (lf 936847140595564592) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430052505) (lf 8191291226307494019142) (lf 14430052505) (lf 14430052505)) (lf 17249050869)) (node (node (lf 1220629) (lf 1144040762276560998) (lf 1220629) (lf 1220629)) (node (lf 9076653869361316282518) (lf 8781370833098833657870) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15101206689) (lf 3211535)) (node (node (lf 1319069) (lf 8855464068462118993960) (lf 1319069) (lf 1319069)) (node (lf 12953460897) (lf 7674737328758622568468) (lf 12953460897) (lf 12953460897)) (lf 59930565189677) (lf 3260747)) (node (node (lf 99517413531813) (lf 806225706689396750) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679557) (lf 9445624766435030515744) (lf 1679557) (lf 1679557)) (lf 141303419347153) (lf 1008913529116033048))) (node (node (node (lf 1597603) (lf 900827140743299136) (lf 1597603) (lf 1597603)) (node (lf 91882494649641645491191848) (lf 1062957276212330564) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 1794139) (lf 9445881521099733975230)) (node (node (lf 5838725143) (lf 7084261378811794538524) (lf 5838725143) (lf 5838725143)) (node (lf 1531963) (lf 7305793436785970806798) (lf 1531963) (lf 1531963)) (lf 134706081079461) (lf 3244315)) (node (node (lf 122606218076303) (lf 8412526041208705155118) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953940559313576148996) (lf 9445453626350655242266) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8855504637150434525356) (lf 3293533)) (node (node (lf 11745419427) (lf 1153019920428040206) (lf 11745419427) (lf 11745419427)) (node (lf 14027448463) (lf 9445525689442251440164) (lf 14027448463) (lf 14027448463)) (lf 2056439) (lf 1008913529384468508))) (node (node (node (lf 13490266247) (lf 1117002671837872200) (lf 13490266247) (lf 13490266247)) (node (lf 1482931) (lf 1153035865829670992) (lf 1482931) (lf 1482931)) (lf 1567320846489042972) (lf 70926889590849)) (node (node (lf 10805780629) (lf 8486285987109820284958) (lf 10805780629) (lf 10805780629)) (node (lf 864793395117523100) (lf 8781650056275731136526) (lf 864793395117523100) (lf 864793395117523100)) (lf 1108012517094375590) (lf 3178801)) (node (node (lf 2214830105) (lf 8855464071760653877294) (lf 2214830105) (lf 2214830105)) (node (lf 44535120453701) (lf 8191291202118238208026) (lf 44535120453701) (lf 44535120453701)) (lf 132507192058031) (lf 3211631)) (node (node (lf 1342130966965354530) (lf 1112518860668239898) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1008921229322191048) (lf 7674728336952530599984) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 7852564533) (lf 1116999920575774750))) (node (node (node (lf 95668115988614) (lf 1144031966183538774) (lf 95668115988614) (lf 95668115988614)) (node (lf 516119) (lf 8781316789903305113614) (lf 516119) (lf 516119)) (lf 6510338129) (lf 141303956250817)) (node (node (lf 981886983952629915) (lf 6862972514117985091624) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 9445453623052120358932) (lf 12819325087) (lf 12819325087)) (lf 8121000009) (lf 3506497)) (node (node (lf 1008911880453079192) (lf 9150611991234194735176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 745539) (lf 7305703374689027883040) (lf 745539) (lf 745539)) (lf 8657969261) (lf 3416479)) (node (node (lf 1433647) (lf 1153019921635999776) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 9445732861622180626480) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2039929) (lf 1080971124496269356)))) (node (node (node (node (lf 155655) (lf 1080971125033140276) (lf 155655) (lf 155655)) (node (lf 1450033) (lf 1062947930162167856) (lf 1450033) (lf 1450033)) (node (lf 15101239449) (lf 8707863110767084290118) (lf 15101239449) (lf 15101239449)) (lf 2089087)) (node (node (lf 83418980732527781374738436) (lf 1135043458626453624) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639541) (lf 7305649321597894688782) (lf 8120639541) (lf 8120639541)) (lf 6913040483) (lf 3440913)) (node (node (lf 52229017165851) (lf 9150666016837537234984) (lf 52229017165851) (lf 52229017165851)) (node (lf 9445602264933327044768) (lf 8781587009179482718228) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 68727060930605) (lf 3211601)) (node (node (lf 1026915284316102818) (lf 806234502782550030) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 6376005711) (lf 9445669802431304302624) (lf 6376005711) (lf 6376005711)) (lf 1153054011731837104) (lf 1116999920173121560))) (node (node (node (lf 4630814725) (lf 1026927930309902400) (lf 4630814725) (lf 4630814725)) (node (lf 132503030849705) (lf 1153029268759904324) (lf 132503030849705) (lf 132503030849705)) (lf 16846151899) (lf 70927023841401)) (node (node (lf 10671546503) (lf 8412490002516081475612) (lf 10671546503) (lf 10671546503)) (node (lf 12953542829) (lf 8781532962685419290638) (lf 12953542829) (lf 12953542829)) (lf 1062975421309026468) (lf 3440927)) (node (node (lf 7010483411371519295630) (lf 8412580084404233699374) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1026937276696404162) (lf 8707601877799440515098) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 62129856929895) (lf 3342687)) (node (node (lf 8486285992611741450374) (lf 806241100255068180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040845519) (lf 8707745998485074772004) (lf 16040845519) (lf 16040845519)) (lf 2056403) (lf 1116999920441557020))) (node (node (node (lf 13423149190) (lf 1008922877850550356) (lf 13423149190) (lf 13423149190)) (node (lf 1482805) (lf 1112519965682810988) (lf 1482805) (lf 1482805)) (lf 69825498701911) (lf 70926621089889)) (node (node (lf 12416458905) (lf 8412580075608140677150) (lf 12416458905) (lf 12416458905)) (node (lf 4362592303) (lf 5903651739295679725588) (lf 4362592303) (lf 4362592303)) (lf 8121016421) (lf 3506485)) (node (node (lf 6510092321) (lf 8855473078959908634670) (lf 6510092321) (lf 6510092321)) (node (lf 13490512069) (lf 8707863086577828479002) (lf 13490512069) (lf 13490512069)) (lf 8855513644349823500462) (lf 3342703)) (node (node (lf 7315234853) (lf 882803943993278496) (lf 7315234853) (lf 7315234853)) (node (lf 1080987069898653896) (lf 9445615768031868780592) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16712114357) (lf 954870334661230632))) (node (node (node (lf 927837191354310790) (lf 1117015865977405536) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515687) (lf 6493947546356924235790) (lf 1515687) (lf 1515687)) (lf 53332689952801) (lf 9482770506747171569856)) (node (node (lf 18143888236565) (lf 8412499016312405999656) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325151) (lf 8707601874500905631764) (lf 17114325151) (lf 17114325151)) (lf 8121098281) (lf 3195205)) (node (node (lf 11208532131) (lf 9372026963314640552008) (lf 11208532131) (lf 11208532131)) (node (lf 1695949) (lf 8781442900588476366880) (lf 1695949) (lf 1695949)) (lf 70926084186161) (lf 3383707)) (node (node (lf 3154436111) (lf 1112496871106445348) (lf 3154436111) (lf 3154436111)) (node (lf 12618104422856248573974) (lf 7674737355146901635140) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1153058410315284664) (lf 878304193596047406)))) (node (node (node (node (lf 548883) (lf 900827140340645946) (lf 548883) (lf 548883)) (node (lf 3288719401) (lf 1153019922709741616) (lf 3288719401) (lf 3288719401)) (node (lf 16711950537) (lf 8781650092559614853200) (lf 16711950537) (lf 16711950537)) (lf 141304358985967)) (node (node (lf 810733705035423890) (lf 8412426949922274918424) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8120639513) (lf 8781388847497343172622) (lf 8120639513) (lf 8120639513)) (lf 1876069) (lf 3375385)) (node (node (lf 86441664369572614550765582) (lf 9150368781461153497132) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1614019) (lf 6051252716781923729434) (lf 1614019) (lf 1614019)) (lf 13429788193594314407980) (lf 3359063)) (node (node (lf 1368103) (lf 891811142040076302) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 8781713116566119088160) (lf 7449731143) (lf 7449731143)) (lf 1153054011597390000) (lf 878294296783290396))) (node (node (node (lf 1237127) (lf 1135014321366990912) (lf 1237127) (lf 1237127)) (node (lf 132504104607917) (lf 1062958375723958342) (lf 132504104607917) (lf 132504104607917)) (lf 8389402715) (lf 70927023808625)) (node (node (lf 1261025489527685140) (lf 8264925057125391384604) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953493677) (lf 8707754993589701623822) (lf 12953493677) (lf 12953493677)) (lf 1892455) (lf 3326245)) (node (node (lf 8191210140627843072142) (lf 8486403089496225153070) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98530627489893313900199942) (lf 8191147086930162090010) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856897071) (lf 3309929)) (node (node (lf 11879653543) (lf 806232304564568090) (lf 11879653543) (lf 11879653543)) (node (lf 6510223433) (lf 8191291207615796346916) (lf 6510223433) (lf 6510223433)) (lf 1728691) (lf 878307491057238046))) (node (node (node (lf 1671324) (lf 1117009268907638868) (lf 1671324) (lf 1671324)) (node (lf 12416622757) (lf 5903624714399380570126) (lf 12416622757) (lf 12416622757)) (lf 105785658228184424664121374) (lf 141304358969585)) (node (node (lf 32437673631771) (lf 8486511167091189219358) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 6051252713483388846100) (lf 4228341791) (lf 4228341791)) (lf 7584145481) (lf 3424567)) (node (node (lf 123705863954585) (lf 9298239976024551850036) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646791) (lf 7231862355198526914592) (lf 1646791) (lf 1646791)) (lf 7584211053) (lf 3252619)) (node (node (lf 130304007577765) (lf 936847139521822752) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 8781541988576371720240) (lf 14295916691) (lf 14295916691)) (lf 991351) (lf 1080971124227833896))) (node (node (node (lf 5436219425) (lf 1080989262411497539) (lf 5436219425) (lf 5436219425)) (node (lf 1466535) (lf 9445426598155821203470) (lf 1466535) (lf 1466535)) (lf 12987084341976450596896) (lf 3162371)) (node (node (lf 88521223397525) (lf 9371729708147047514152) (lf 88521223397525) (lf 88521223397525)) (node (lf 11806208975238511067168) (lf 8191147083631627206676) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 7449976939) (lf 3342661)) (node (node (lf 55528894308389) (lf 8855473106447699329120) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695939) (lf 8191237162221244547104) (lf 1695939) (lf 1695939)) (lf 7583965233) (lf 3539327)) (node (node (lf 131403519221927) (lf 1112511164757819428) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798001593970114710) (lf 8191291225207982391364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114816731) (lf 1008913530592428078)))) (node (node (node (node (lf 1335431) (lf 1035935129162006586) (lf 1335431) (lf 1335431)) (node (lf 35737416605737) (lf 936856486645727300) (lf 35737416605737) (lf 35737416605737)) (node (lf 1117015867253227720) (lf 9445804936808404729936) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304358887615)) (node (node (lf 954862087519273109) (lf 8486529178191163850776) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12953526441) (lf 8191147080333092323342) (lf 12953526441) (lf 12953526441)) (lf 6778560549) (lf 3490073)) (node (node (lf 105014166282383) (lf 8486403088396713525292) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 7674566195271317061658) (lf 1613893) (lf 1613893)) (lf 139104396091621) (lf 3539287)) (node (node (lf 11342766243) (lf 999897533097164814) (lf 11342766243) (lf 11342766243)) (node (lf 7449731087) (lf 7305703376888051138596) (lf 7449731087) (lf 7449731087)) (lf 2023669) (lf 878304192388087836))) (node (node (node (lf 11208351879) (lf 1008916280780783688) (lf 11208351879) (lf 11208351879)) (node (lf 1080969475564880040) (lf 1062963873282097232) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 8389402653) (lf 70927023743041)) (node (node (lf 1261038684137005076) (lf 8264916051025648255006) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 16980123821) (lf 8707800029585975410702) (lf 16980123821) (lf 16980123821)) (lf 131407143526599) (lf 3260715)) (node (node (lf 35736342749209) (lf 9371846805035894243374) (lf 35736342749209) (lf 35736342749209)) (node (lf 8486430125394151096454) (lf 8191237158922709663770) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 110620845065368920025317422) (lf 3260781)) (node (node (lf 828759099802173604) (lf 882803943590625306) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 132506252353743) (lf 8707863092075386617892) (lf 132506252353743) (lf 132506252353743)) (lf 8121131093) (lf 1008913529518686238))) (node (node (node (lf 1171471) (lf 1026938375871692886) (lf 1171471) (lf 1171471)) (node (lf 16443154597) (lf 7305577264003856629774) (lf 16443154597) (lf 16443154597)) (lf 9371954918371161194702) (lf 141304358904001)) (node (node (lf 102815008792731) (lf 9298185920734395400222) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575599) (lf 7674566191972782178324) (lf 12953575599) (lf 12953575599)) (lf 6912811049) (lf 3350935)) (node (node (lf 123708011454617) (lf 9372026958916594040896) (lf 123708011454617) (lf 123708011454617)) (node (lf 1712329) (lf 8707601881097975398432) (lf 1712329) (lf 1712329)) (lf 7584211025) (lf 3506553)) (node (node (lf 1417381) (lf 1062947929088426016) (lf 1417381) (lf 1417381)) (node (lf 12544308434414017740820) (lf 8781587024572645507120) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2040055) (lf 900827139401121836))) (node (node (node (lf 1812111379) (lf 1144039662764933220) (lf 1812111379) (lf 1812111379)) (node (lf 2023615) (lf 7305631307199385174030) (lf 2023615) (lf 2023615)) (lf 141302345490641) (lf 3514795)) (node (node (lf 10537361557) (lf 9150485872852442087464) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664302850080) (lf 7305793440084505690132) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 16040943843) (lf 3293511)) (node (node (lf 95119098552483) (lf 9150666049822886068324) (lf 95119098552483) (lf 95119098552483)) (node (lf 1053962173398220994) (lf 7674737335355692335136) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 132507192107185) (lf 878307490654584856)) (node (node (lf 131403384938639) (lf 882803945067020336) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101255881) (lf 8707863109667572662340) (lf 15101255881) (lf 15101255881)) (lf 8658067565) (lf 1116999921649516590))))) (node (node (node (node (node (lf 155653) (lf 1008913530995081268) (lf 155653) (lf 155653)) (node (lf 1071961176731410574) (lf 1112503468981616688) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16711868569) (lf 8707800060372300988486) (lf 16711868569) (lf 16711868569)) (lf 17249050861)) (node (node (lf 29139004497941) (lf 1117024662070427760) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 9445453619753585475598) (lf 4362543157) (lf 4362543157)) (lf 17248821409) (lf 3244303)) (node (node (lf 1286293) (lf 9150611973642008690728) (lf 1286293) (lf 1286293)) (node (lf 17248559281) (lf 8707754996888236507156) (lf 17248559281) (lf 17248559281)) (lf 68726792478765) (lf 3293515)) (node (node (lf 125905692598437) (lf 806229005224329230) (lf 125905692598437) (lf 125905692598437)) (node (lf 1941709) (lf 8191291205416773091360) (lf 1941709) (lf 1941709)) (lf 141303419347121) (lf 1026927927625547800))) (node (node (node (lf 106663500726406) (lf 954870336271843392) (lf 106663500726406) (lf 106663500726406)) (node (lf 97318524526761) (lf 1112518863486812228) (lf 97318524526761) (lf 97318524526761)) (lf 778331) (lf 9445881518900173848766)) (node (node (lf 10671562903) (lf 8264852999531353325596) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909018) (lf 7674728318260832927758) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 134705543946405) (lf 3277083)) (node (node (lf 122608365592731) (lf 8486313017503677579310) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953940565910645915652) (lf 6493992588950267789338) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9298240007368015970476) (lf 3342685)) (node (node (lf 15503515811) (lf 806232304161914900) (lf 15503515811) (lf 15503515811)) (node (lf 14966972615) (lf 7305793448880598712356) (lf 14966972615) (lf 14966972615)) (lf 2023651) (lf 1026927927893983260))) (node (node (node (lf 13490266265) (lf 1135017070347386952) (lf 13490266265) (lf 13490266265)) (node (lf 1532083) (lf 1062971569863491678) (lf 1532083) (lf 1532083)) (lf 1567320846086340636) (lf 70926889525345)) (node (node (lf 10805780629) (lf 8855220868584682405918) (lf 10805780629) (lf 10805780629)) (node (lf 1135012671697354924) (lf 9445732842930482954254) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 1108016365720617126) (lf 3375413)) (node (node (lf 4362346521) (lf 9150611976940543574062) (lf 4362346521) (lf 4362346521)) (node (lf 4899528773) (lf 8707800036183045177370) (lf 4899528773) (lf 4899528773)) (lf 140203907735727) (lf 3244399)) (node (node (lf 1417261) (lf 806234503990509600) (lf 1417261) (lf 1417261)) (node (lf 1080978823360118984) (lf 8191237171017337569328) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 7852433461) (lf 1135014319085289502))) (node (node (node (lf 113260302033030) (lf 1026943873429831776) (lf 113260302033030) (lf 113260302033030)) (node (lf 93696104730989123072213014) (lf 9445399576558056931342) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8657838175) (lf 141303956119745)) (node (node (lf 981886983818403986) (lf 7084333443002902364200) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325179) (lf 7231862348601457147924) (lf 17114325179) (lf 17114325179)) (lf 8120999977) (lf 3522881)) (node (node (lf 1008911880453062808) (lf 8855473093253559795784) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 876611) (lf 7674638256163890004000) (lf 876611) (lf 876611)) (lf 7584194641) (lf 3441021)) (node (node (lf 3288719375) (lf 806241101328810020) (lf 3288719375) (lf 3288719375)) (node (lf 1761367) (lf 8781713125362212110384) (lf 1761367) (lf 1761367)) (lf 13872528070710259515448) (lf 1116999921515298860)))) (node (node (node (node (lf 286727) (lf 1116999922052169780) (lf 286727) (lf 286727)) (node (lf 35737416622125) (lf 1112518862144634928) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711852233) (lf 8781650087062056714310) (lf 16711852233) (lf 16711852233)) (lf 70927023726687)) (node (node (lf 83418980840616371454885892) (lf 1144050657881211000) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543145) (lf 7674584203072756809742) (lf 4362543145) (lf 4362543145)) (lf 15504023779) (lf 3457297)) (node (node (lf 52229017165839) (lf 7379481350381815316524) (lf 52229017165839) (lf 52229017165839)) (node (lf 1597507) (lf 9445669795834234535956) (lf 1597507) (lf 1597507)) (lf 68726792429613) (lf 3244369)) (node (node (lf 1026919682362613922) (lf 806241099852414990) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7449747535) (lf 8707863089876363362336) (lf 7449747535) (lf 7449747535)) (lf 1085498367919390896) (lf 1135014318682636312))) (node (node (node (lf 1105927) (lf 1035935129564659776) (lf 1105927) (lf 1105927)) (node (lf 132504104607919) (lf 1153057307447263300) (lf 132504104607919) (lf 132504104607919)) (lf 14967070875) (lf 70927023841393)) (node (node (lf 14429708439) (lf 8855211860285916020764) (lf 14429708439) (lf 14429708439)) (node (lf 12953542813) (lf 9445615749340171108366) (lf 12953542813) (lf 12953542813)) (lf 1099004218327990436) (lf 3178789)) (node (node (lf 8191075032088930599054) (lf 8486367060699206123566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 8781388854094412939290) (lf 1630279) (lf 1630279)) (lf 69826572574827) (lf 3514795)) (node (node (lf 1384489) (lf 1112485874916261908) (lf 1384489) (lf 1384489)) (node (lf 14966972559) (lf 8781532974780047196196) (lf 14966972559) (lf 14966972559)) (lf 2056371) (lf 1135014318951071772))) (node (node (node (lf 109962438312070) (lf 1026937276360065108) (lf 109962438312070) (lf 109962438312070)) (node (lf 11363716797751741530148) (lf 1153051258992459884) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 69825498701855) (lf 70926621089857)) (node (node (lf 1319065) (lf 8265096195010743402526) (lf 1319065) (lf 1319065)) (node (lf 4362592287) (lf 6493947549655459119124) (lf 4362592287) (lf 4362592287)) (lf 6913040457) (lf 3522869)) (node (node (lf 88521357631641) (lf 9150620984139798331438) (lf 88521357631641) (lf 88521357631641)) (node (lf 13490512069) (lf 8781650062872800903194) (lf 13490512069) (lf 13490512069)) (lf 9372026984762365821102) (lf 3482023)) (node (node (lf 59926672416805) (lf 1112496870838009888) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 7674737344151785357360) (lf 5839167571) (lf 5839167571)) (lf 16980549845) (lf 1008913530189774888))) (node (node (node (lf 3288604687) (lf 1135030264486920288) (lf 3288604687) (lf 3288604687)) (node (lf 1515671) (lf 7231817309306648477710) (lf 1515671) (lf 1515671)) (lf 8657838161) (lf 9482770506746634698944)) (node (node (lf 2214830107) (lf 8486285992607378423848) (lf 2214830107) (lf 2214830107)) (node (lf 9371810785588751483038) (lf 8781388850795878055956) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 7583899689) (lf 3227973)) (node (node (lf 1017911383462019235) (lf 8855464092651374805076) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1679555) (lf 9445525687243228184608) (lf 1679555) (lf 1679555)) (lf 62129722499121) (lf 3408255)) (node (node (lf 7449468943) (lf 891811143516471332) (lf 7449468943) (lf 7449468943)) (node (lf 14430134471) (lf 8191246189211708604484) (lf 14430134471) (lf 14430134471)) (lf 2056315) (lf 878307492130979886)))) (node (node (node (node (lf 548899) (lf 954870335869190202) (lf 548899) (lf 548899)) (node (lf 62125695688745) (lf 1153057306105086000) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101141145) (lf 9445732879214366670928) (lf 15101141145) (lf 15101141145)) (lf 141304358985951)) (node (node (lf 954848893111279762) (lf 6420223625954293252120) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12953526453) (lf 7231916388498450808846) (lf 12953526453) (lf 12953526453)) (lf 6778806341) (lf 3408153)) (node (node (lf 88521357615247) (lf 8855247897879028072492) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630403) (lf 6493974574551758274586) (lf 1630403) (lf 1630403)) (lf 13429788191944845590572) (lf 3408215)) (node (node (lf 3154452519) (lf 1112497969141694478) (lf 3154452519) (lf 3154452519)) (node (lf 5302181903) (lf 9445795903220870905888) (lf 5302181903) (lf 5302181903)) (lf 958547) (lf 878296495806578716))) (node (node (node (lf 1368199) (lf 1144021520621748288) (lf 1368199) (lf 1368199)) (node (lf 132504104607913) (lf 1153030368271532102) (lf 132504104607913) (lf 132504104607913)) (lf 8389353557) (lf 70927023808609)) (node (node (lf 10330428900450345598996) (lf 8855464061865049227292) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953493661) (lf 8781541969884674048014) (lf 12953493661) (lf 12953493661)) (lf 6913024039) (lf 3162411)) (node (node (lf 8191210140077751713934) (lf 8855337970971087274030) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217785703672605851654) (lf 8707655920994969059354) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826572574767) (lf 3178861)) (node (node (lf 11879653541) (lf 1112477079225761818) (lf 11879653541) (lf 11879653541)) (node (lf 7583965257) (lf 8707800041680603316260) (lf 7583965257) (lf 7583965257)) (lf 9224480056518695862450) (lf 900827138461597726))) (node (node (node (lf 1671340) (lf 1135023667417153620) (lf 1671340) (lf 1671340)) (node (lf 12416622741) (lf 6051198666989325418510) (lf 12416622741) (lf 12416622741)) (lf 140202833862871) (lf 141304358969569)) (node (node (lf 50031738707987) (lf 8855446048566051340318) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228243487) (lf 6493974571253223391252) (lf 4228243487) (lf 4228243487)) (lf 7584145449) (lf 3506487)) (node (node (lf 123708011454623) (lf 8486529200181396406336) (lf 123708011454623) (lf 123708011454623)) (node (lf 14027399365) (lf 7305649331493499338784) (lf 14027399365) (lf 14027399365)) (lf 70926084202605) (lf 3375481)) (node (node (lf 1450157) (lf 1112503467907874848) (lf 1450157) (lf 1450157)) (node (lf 14430134419) (lf 9445624775231123537968) (lf 14430134419) (lf 14430134419)) (lf 1040503) (lf 1116999921246863400))) (node (node (node (lf 149536802865166) (lf 1080989267981631588) (lf 149536802865166) (lf 149536802865166)) (node (lf 1466519) (lf 6051252710184853962766) (lf 1466519) (lf 1466519)) (lf 15101321425) (lf 3318163)) (node (node (lf 10805813403) (lf 8412616109902717845544) (lf 10805813403) (lf 10805813403)) (node (lf 11806492703664705568800) (lf 8707655917696434176020) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 893035) (lf 3162439)) (node (node (lf 55528894341157) (lf 9150666047623862812768) (lf 55528894341157) (lf 55528894341157)) (node (lf 1794255) (lf 8707745996286051516448) (lf 1794255) (lf 1794255)) (lf 70926083956785) (lf 878287699444989976)) (node (node (lf 105015240155279) (lf 1062947929356861476) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150857) (lf 8707800059272789360708) (lf 14430150857) (lf 14430150857)) (lf 17114816699) (lf 1026927929101942830)))) (node (node (node (node (lf 1597575) (lf 1080971125435793466) (lf 1597575) (lf 1597575)) (node (lf 4362477613) (lf 1112503470323793988) (lf 4362477613) (lf 4362477613)) (node (lf 1008923978503880856) (lf 8781713150650979549278) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304358756543)) (node (node (lf 1237015) (lf 8855464059666025971736) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 8707655914397899292686) (lf 16711688377) (lf 16711688377)) (lf 59930162274341) (lf 3522841)) (node (node (lf 122606352326799) (lf 8855464070661142249516) (lf 122606352326799) (lf 122606352326799)) (node (lf 55531042054213) (lf 8191075029336124031002) (lf 55531042054213) (lf 55531042054213)) (lf 132507057823917) (lf 3178845)) (node (node (lf 11745435815) (lf 1062947927880466446) (lf 11745435815) (lf 11745435815)) (node (lf 14027448519) (lf 7674638258362913259556) (lf 14027448519) (lf 14027448519)) (lf 2056437) (lf 878307490923020316))) (node (node (node (lf 13355835527) (lf 1026930679290298440) (lf 13355835527) (lf 13355835527)) (node (lf 1080969475564863656) (lf 1112518864292118608) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 8389304349) (lf 70927023611969)) (node (node (lf 10268893333) (lf 8412490003615593103390) (lf 10268893333) (lf 10268893333)) (node (lf 12148121757) (lf 8781587005880947834894) (lf 12148121757) (lf 12148121757)) (lf 131407143297191) (lf 3309867)) (node (node (lf 53328528793625) (lf 8412724199592309817390) (lf 53328528793625) (lf 53328528793625)) (node (lf 8486466154191170060422) (lf 8707745992987516633114) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 110621361578709332567638062) (lf 3309933)) (node (node (lf 3959808045) (lf 1112496870435356698) (lf 3959808045) (lf 3959808045)) (node (lf 132505178579145) (lf 8781713118765142343716) (lf 132505178579145) (lf 132505178579145)) (lf 8389566565) (lf 1026927928028200990))) (node (node (node (lf 3154370575) (lf 1080981571400237142) (lf 3154370575) (lf 3154370575)) (node (lf 9002839869819446395028) (lf 7674512145478718750734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8265145767599913156766) (lf 141304358772929)) (node (node (lf 120407194837147) (lf 8855473070163815612446) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575583) (lf 8191075026037589147668) (lf 12953575583) (lf 12953575583)) (lf 8121098341) (lf 3375425)) (node (node (lf 864779649745649816) (lf 8412670170690432434248) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 647235) (lf 8781388857392947822624) (lf 647235) (lf 647235)) (lf 7584210993) (lf 3539321)) (node (node (lf 15906218149) (lf 1112518861070893088) (lf 15906218149) (lf 15906218149)) (node (lf 14295916741) (lf 9445669811227397324848) (lf 14295916741) (lf 14295916741)) (lf 2089207) (lf 954870334929666092))) (node (node (node (lf 10134659219) (lf 1080990367493259366) (lf 10134659219) (lf 10134659219)) (node (lf 1368215) (lf 7674566188674247294990) (lf 1368215) (lf 1368215)) (lf 123710025113761) (lf 3547567)) (node (node (lf 1286299) (lf 8412670153098246389800) (lf 1286299) (lf 1286299)) (node (lf 17248559295) (lf 7674728321559367811092) (lf 17248559295) (lf 17248559295)) (lf 16846282987) (lf 3162443)) (node (node (lf 99517145063587) (lf 9298240002412830916708) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027432133) (lf 8191246169420499304480) (lf 14027432133) (lf 14027432133)) (lf 141303419363537) (lf 900827138058944536)) (node (node (lf 131404458745999) (lf 1112496871911751728) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711950551) (lf 8781650085962545086532) (lf 16711950551) (lf 16711950551)) (lf 14020102025499227619436) (lf 1135014320159031342))))) (node (node (node (node (node (lf 286725) (lf 1026927929504596020) (lf 286725) (lf 286725)) (node (lf 8781505959783715618958) (lf 999897535378866224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101239497) (lf 8781587036667273412678) (lf 15101239497) (lf 15101239497)) (lf 16980549869)) (node (node (lf 46731190542357) (lf 1135039060579942512) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639465) (lf 6493992582353198022670) (lf 3825639465) (lf 3825639465)) (lf 141302345375905) (lf 3260687)) (node (node (lf 1302559) (lf 8855473075661373751336) (lf 1302559) (lf 1302559)) (node (lf 17248559265) (lf 8191291198819703324692) (lf 17248559265) (lf 17248559265)) (lf 68727060930661) (lf 3342667)) (node (node (lf 125906229469349) (lf 806232303759261710) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695823) (lf 8707800039481580060704) (lf 1695823) (lf 1695823)) (lf 132507057660081) (lf 1035935126880305176))) (node (node (node (lf 2483200005) (lf 963877535526600768) (lf 2483200005) (lf 2483200005)) (node (lf 132503030849709) (lf 1071964475467087940) (lf 132503030849709) (lf 132503030849709)) (lf 745499) (lf 9408965512754617893054)) (node (node (lf 10671546515) (lf 8412426952121298173980) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 8191237152325639897102) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1099008066820260036) (lf 3293467)) (node (node (lf 122606218043535) (lf 9150422825756193669166) (lf 122606218043535) (lf 122606218043535)) (node (lf 954875284611965122) (lf 7231862351899992031258) (lf 954875284611965122) (lf 954875284611965122)) (lf 9298226494919463764140) (lf 3211615)) (node (node (lf 11745419399) (lf 806234503185203220) (lf 11745419399) (lf 11745419399)) (node (lf 16040714439) (lf 7674728330355460833316) (lf 16040714439) (lf 16040714439)) (lf 2023603) (lf 1035935127148740636))) (node (node (node (lf 11275534470) (lf 1144024269602144328) (lf 11275534470) (lf 11275534470)) (node (lf 1466531) (lf 1112518865231642718) (lf 1466531) (lf 1466531)) (lf 1567320846488993820) (lf 70926889525313)) (node (node (lf 12416393365) (lf 9371729702649489375262) (lf 12416393365) (lf 12416393365)) (node (lf 1135012671697354908) (lf 8781713106670514438158) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 9076870067985174806694) (lf 3391797)) (node (node (lf 6509830169) (lf 9298185929530488422446) (lf 6509830169) (lf 6509830169)) (node (lf 5436416071) (lf 8781587012478017601562) (lf 5436416071) (lf 5436416071)) (lf 140203773452463) (lf 3285391)) (node (node (lf 3288703013) (lf 806241101060374560) (lf 3288703013) (lf 3288703013)) (node (lf 1080987069898670284) (lf 8707746005082144538672) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16712114405) (lf 878307491728326696))) (node (node (node (lf 113261375774854) (lf 1035951072684589152) (lf 113261375774854) (lf 113261375774854)) (node (lf 1515699) (lf 5903651735997144842254) (lf 1515699) (lf 1515699)) (lf 6510338081) (lf 141303419248833)) (node (node (lf 981886983952621714) (lf 7379481348182792060968) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819226783) (lf 7674584206371291693076) (lf 12819226783) (lf 12819226783)) (lf 6778593321) (lf 3547567)) (node (node (lf 1335331) (lf 9150620998433449492552) (lf 1335331) (lf 1335331)) (node (lf 876635) (lf 8191147090228696973344) (lf 876635) (lf 876635)) (lf 7584194609) (lf 3539325)) (node (node (lf 7449485359) (lf 1112485875990003748) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672278) (lf 9445795912016963928112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249018101) (lf 1135014320024813612)))) (node (node (node (node (lf 548871) (lf 1135014320561684532) (lf 548871) (lf 548871)) (node (lf 3288719405) (lf 1071955129416925232) (lf 3288719405) (lf 3288719405)) (node (lf 14295834777) (lf 8781713137456840015942) (lf 14295834777) (lf 14295834777)) (lf 115457138711704186634747966)) (node (node (lf 83418980840616371656237060) (lf 1144052856904466556) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362543129) (lf 8191093037137563779086) (lf 4362543129) (lf 4362543129)) (lf 15772459235) (lf 3490065)) (node (node (lf 17044242358287) (lf 8412499018511429255212) (lf 17044242358287) (lf 17044242358287)) (node (lf 565315) (lf 8707863083279293595668) (lf 565315) (lf 565315)) (lf 13429788193594314408036) (lf 3293521)) (node (node (lf 1026919682631049378) (lf 1112485874513608718) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436465167) (lf 8781650066171335786528) (lf 5436465167) (lf 5436465167)) (lf 9445818464107209818288) (lf 1144021517937393688))) (node (node (node (lf 4764852231) (lf 1080971125838446656) (lf 4764852231) (lf 4764852231)) (node (lf 106114751766697) (lf 936857586157355078) (lf 106114751766697) (lf 106114751766697)) (lf 16846119067) (lf 70927023841377)) (node (node (lf 14429642887) (lf 9297933718055750565916) (lf 14429642887) (lf 14429642887)) (node (lf 12550840493) (lf 7674737325460087685134) (lf 12550840493) (lf 12550840493)) (lf 9003074083391570215076) (lf 3227941)) (node (node (lf 8191210140627843104918) (lf 8265042160611307880494) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687899719) (lf 7231916395095520575514) (lf 56630687899719) (lf 56630687899719)) (lf 62129856929839) (lf 3539297)) (node (node (lf 3288670245) (lf 1062947928283119636) (lf 3288670245) (lf 3288670245)) (node (lf 16040714383) (lf 7674737337554715590692) (lf 16040714383) (lf 16040714383)) (lf 1859795) (lf 1144021518205829148))) (node (node (node (lf 13423149208) (lf 1035944475614822484) (lf 13423149208) (lf 13423149208)) (node (lf 11363716797751741530132) (lf 1153057310131617900) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 69825364451359) (lf 70926620958785)) (node (node (lf 1515673) (lf 8412670147600688250910) (lf 1515673) (lf 1515673)) (node (lf 8523358271) (lf 7231817312605183361044) (lf 8523358271) (lf 8523358271)) (lf 6913040425) (lf 3359031)) (node (node (lf 106113677910173) (lf 9298194936729743179822) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027399367) (lf 8781713113267584204826) (lf 14027399367) (lf 14027399367)) (lf 9372022478413690945710) (lf 3391859)) (node (node (lf 11879686309) (lf 891811143248035872) (lf 11879686309) (lf 11879686309)) (node (lf 14430150867) (lf 8191246178216592326704) (lf 14430150867) (lf 14430150867)) (lf 16443547861) (lf 1026927928699289640))) (node (node (node (lf 5436088335) (lf 1144037463741677664) (lf 5436088335) (lf 5436088335)) (node (lf 2023609) (lf 7674539167076483022862) (lf 2023609) (lf 2023609)) (lf 6510223393) (lf 9482770504547611443392)) (node (node (lf 1946378261) (lf 9150368779262130241576) (lf 1946378261) (lf 1946378261)) (node (lf 1581121) (lf 7231916391796985692180) (lf 1581121) (lf 1581121)) (lf 8120770601) (lf 3260741)) (node (node (lf 1351717) (lf 9150621006130030886998) (lf 1351717) (lf 1351717)) (node (lf 1794253) (lf 7305793446681575456800) (lf 1794253) (lf 1794253)) (lf 8657969233) (lf 3441023)) (node (node (lf 91277957943850287122137102) (lf 1112497970618089508) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14967038151) (lf 8707755023276515573828) (lf 14967038151) (lf 14967038151)) (lf 8523849851) (lf 900827139535339566)))) (node (node (node (node (lf 9518817198302440767492) (lf 1008913531397734458) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4362477615) (lf 891820490371940420) (lf 4362477615) (lf 4362477615)) (node (lf 16711950489) (lf 8781713142954398154832) (lf 16711950489) (lf 16711950489)) (lf 141304358985919)) (node (node (lf 954862087250813074) (lf 8855211858086892765208) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416622761) (lf 7305703364793423233038) (lf 12416622761) (lf 12416622761)) (lf 7315693637) (lf 3424537)) (node (node (lf 122606352326811) (lf 7379562415175108132908) (lf 122606352326811) (lf 122606352326811)) (node (lf 1728707) (lf 7231844337501482516506) (lf 1728707) (lf 1728707)) (lf 13429788193594314358828) (lf 3424599)) (node (node (lf 6912548903) (lf 936847138313863182) (lf 6912548903) (lf 6912548903)) (node (lf 7449862223) (lf 9445804910420125663264) (lf 7449862223) (lf 7449862223)) (lf 958515) (lf 783712101566103580))) (node (node (node (lf 1630343) (lf 954873085252239432) (lf 1630343) (lf 1630343)) (node (lf 864788446912544936) (lf 999913478498795600) (lf 864788446912544936) (lf 864788446912544936)) (lf 6107602973) (lf 70927023808577)) (node (node (lf 1261038683667218452) (lf 8855473069064303984668) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16980123829) (lf 9445624756539425865742) (lf 16980123829) (lf 16980123829)) (lf 7449927751) (lf 3195179)) (node (node (lf 1318945) (lf 9150485876150976970798) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093634) (lf 9445525683944693301274) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 69826438291503) (lf 3195245)) (node (node (lf 12416524453) (lf 806241100657721370) (lf 12416524453) (lf 12416524453)) (node (lf 7584096337) (lf 8781587017975575740452) (lf 7584096337) (lf 7584096337)) (lf 2007157) (lf 954870333990141982))) (node (node (node (lf 13691617436) (lf 1144030866671910996) (lf 13691617436) (lf 13691617436)) (node (lf 101716973625493) (lf 6493920524759159963662) (lf 101716973625493) (lf 101716973625493)) (lf 140202833862815) (lf 141304358969537)) (node (node (lf 10404368998033204142098) (lf 9371954882630858309662) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523341871) (lf 7231844334202947633172) (lf 8523341871) (lf 8523341871)) (lf 8121016393) (lf 3522871)) (node (node (lf 123705863938201) (lf 8855464081656258527296) (lf 123705863938201) (lf 123705863938201)) (node (lf 14027399365) (lf 7674584212968361459744) (lf 14027399365) (lf 14027399365)) (lf 62129856946257) (lf 3424633)) (node (node (lf 15906250925) (lf 999887084515123232) (lf 15906250925) (lf 15906250925)) (node (lf 1744981) (lf 8191291214212866113584) (lf 1744981) (lf 1744981)) (lf 974951) (lf 1135014319756378152))) (node (node (node (lf 149538950348814) (lf 1117018065000661092) (lf 149538950348814) (lf 149538950348814)) (node (lf 1564839) (lf 6493974567954688507918) (lf 1564839) (lf 1564839)) (lf 17248821471) (lf 3326211)) (node (node (lf 10805813403) (lf 8486403086197690269736) (lf 10805813403) (lf 10805813403)) (node (lf 11806492703664705503264) (lf 8781442893991406600212) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 909419) (lf 3211591)) (node (node (lf 88255274378863047984037892) (lf 8855473108646722584676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1794243) (lf 8781532972581023940640) (lf 1794243) (lf 1794243)) (lf 141303419363565) (lf 878288798956634136)) (node (node (lf 131404458762415) (lf 1112518861339328548) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711868629) (lf 8781587035567761784900) (lf 16711868629) (lf 16711868629)) (lf 9372081034554964132026) (lf 1035935128356700206)))) (node (node (node (node (lf 1335443) (lf 1116999922454822970) (lf 1335443) (lf 1335443)) (node (lf 4362477609) (lf 999906881429028932) (lf 4362477609) (lf 4362477609)) (lf 1117015867253129368) (lf 9445881521099734106334)) (node (node (lf 2080579607) (lf 8855473066865280729112) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 8781442890692871716878) (lf 12416524441) (lf 12416524441)) (lf 130307497681061) (lf 3162395)) (node (node (lf 87421577519247) (lf 9298239971626505338924) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940565910847266882) (lf 8707583863400931000346) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 139104396091565) (lf 3195229)) (node (node (lf 11342766215) (lf 1112518859862933518) (lf 11342766215) (lf 11342766215)) (node (lf 14966989007) (lf 8191147092427720228900) (lf 14966989007) (lf 14966989007)) (lf 2007267) (lf 900827138327379996))) (node (node (node (lf 13355901063) (lf 1035937878545055816) (lf 13355901063) (lf 13355901063)) (node (lf 434227) (lf 1071971072536854608) (lf 434227) (lf 434227)) (lf 1567320846489043028) (lf 70926889590897)) (node (node (lf 10805780631) (lf 8264925058224903012382) (lf 10805780631) (lf 10805780631)) (node (lf 16980025517) (lf 9445669792535699652622) (lf 16980025517) (lf 16980025517)) (lf 1108016365720846534) (lf 3326251)) (node (node (lf 4362346527) (lf 8486511175887282241582) (lf 4362346527) (lf 4362346527)) (node (lf 8486466157489704943750) (lf 8781532969282489057306) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192090799) (lf 3342701)) (node (node (lf 1342130966160048162) (lf 936847139119169562) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 132506252353737) (lf 9445795905419894161444) (lf 132506252353737) (lf 132506252353737)) (lf 8389566549) (lf 1035935127282958366))) (node (node (node (lf 9961593105864873598982) (lf 1117010368419266646) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 516153) (lf 8191020979543525720078) (lf 516153) (lf 516153)) (lf 9371954918371161129118) (lf 141304224751857)) (node (node (lf 837756402579759250) (lf 6420241649148895789096) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114341567) (lf 8707583860102396117012) (lf 17114341567) (lf 17114341567)) (lf 7584129097) (lf 3408193)) (node (node (lf 1008894837821505688) (lf 8486529204579442917448) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 745551) (lf 9445471644047699640352) (lf 745551) (lf 745551)) (lf 70926084202545) (lf 3187075)) (node (node (lf 15906218149) (lf 1071955128343183392) (lf 15906218149) (lf 15906218149)) (node (lf 16443416773) (lf 8707863098672456384560) (lf 16443416773) (lf 16443416773)) (lf 2023655) (lf 1008913530458210348))) (node (node (node (lf 10403094675) (lf 1117019164512288870) (lf 10403094675) (lf 10403094675)) (node (lf 2023591) (lf 8191075022739054264334) (lf 2023591) (lf 2023591)) (lf 141302345490593) (lf 3383707)) (node (node (lf 10805813397) (lf 8855446054063609479208) (lf 10805813397) (lf 10805813397)) (node (lf 141300197744801) (lf 8707745989688981749780) (lf 141300197744801) (lf 141300197744801)) (lf 1941613) (lf 3195211)) (node (node (lf 125905424130211) (lf 9150666050922397696102) (lf 125905424130211) (lf 125905424130211)) (node (lf 15906513101) (lf 8707755003485306273824) (lf 15906513101) (lf 15906513101)) (lf 141303419363505) (lf 954870333587488792)) (node (node (lf 855780697969049742) (lf 891811144321777712) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15101255833) (lf 8781713136357328388164) (lf 15101255833) (lf 15101255833)) (lf 17249050875) (lf 1144021519413788718))))) (node (node (node (node (node (lf 548869) (lf 1035935128759353396) (lf 548869) (lf 548869)) (node (lf 1071961176664227982) (lf 1112511165563125808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711950549) (lf 9445669823322025230406) (lf 16711950549) (lf 16711950549)) (lf 1153060609606975724)) (node (node (lf 46732801155093) (lf 1144046259834699888) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 7231862345302922264590) (lf 3825639449) (lf 3825639449)) (lf 1153045214564843680) (lf 3326223)) (node (node (lf 18144022454287) (lf 9150620980841263448104) (lf 18144022454287) (lf 18144022454287)) (node (lf 141300197695649) (lf 8707800032884510294036) (lf 141300197695649) (lf 141300197695649)) (lf 62129722662957) (lf 3178833)) (node (node (lf 810742502202319010) (lf 1112477078420455438) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5436465223) (lf 8781587015776552484896) (lf 5436465223) (lf 5436465223)) (lf 141303419117745) (lf 1080971123154092056))) (node (node (node (lf 4630683653) (lf 1008913531800387648) (lf 4630683653) (lf 4630683653)) (node (lf 106114751783081) (lf 1112519962998456388) (lf 106114751783081) (lf 106114751783081)) (lf 6376087579) (lf 2105473)) (node (node (lf 14429642899) (lf 8855148809891132719132) (lf 14429642899) (lf 14429642899)) (node (lf 12953542837) (lf 8707745986390446866446) (lf 12953542837) (lf 12953542837)) (lf 1099008066820260004) (lf 3326235)) (node (node (lf 122608365592719) (lf 7379562416274619760686) (lf 122608365592719) (lf 122608365592719)) (node (lf 1026932878649893058) (lf 7674584209669826576410) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1957999) (lf 3318163)) (node (node (lf 15503581351) (lf 1112479277846396948) (lf 15503581351) (lf 15503581351)) (node (lf 13893165199) (lf 8191237164420267802660) (lf 13893165199) (lf 13893165199)) (lf 2056419) (lf 1080971123422527516))) (node (node (node (lf 13423018118) (lf 963886881576763476) (lf 13423018118) (lf 13423018118)) (node (lf 1466515) (lf 1071986465699643500) (lf 1466515) (lf 1466515)) (lf 1826911) (lf 70926889394241)) (node (node (lf 1253525) (lf 8412526032412612132894) (lf 1253525) (lf 1253525)) (node (lf 4362592315) (lf 9445795893325266255886) (lf 4362592315) (lf 4362592315)) (lf 7584145509) (lf 3424565)) (node (node (lf 53330676293657) (lf 9371972905825460846638) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436416069) (lf 9445669799132769419290) (lf 5436416069) (lf 5436416069)) (lf 9372026984762366017742) (lf 3309935)) (node (node (lf 7315267629) (lf 1112485875721568288) (lf 7315267629) (lf 7315267629)) (node (lf 1080987069898670280) (lf 8781532981377116962864) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16712114389) (lf 900827139132686376))) (node (node (node (lf 113261375897743) (lf 1080987068958376032) (lf 113261375897743) (lf 113261375897743)) (node (lf 1564857) (lf 6051225688587089690638) (lf 1564857) (lf 1564857)) (lf 70925010329681) (lf 9482770506747171700928)) (node (node (lf 1286173) (lf 7822203205952626606120) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 8191093040436098662420) (lf 17114325167) (lf 17114325167)) (lf 8121098313) (lf 3178821)) (node (node (lf 303139) (lf 9150666034429723279432) (lf 303139) (lf 303139)) (node (lf 1486246157188972610) (lf 8707655924293503942688) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 70926084186193) (lf 3359103)) (node (node (lf 61026184060943) (lf 882803944261713956) (lf 61026184060943) (lf 61026184060943)) (node (lf 12618104419007622332438) (lf 9445804919216218685488) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17249018041) (lf 1144021519279570988)))) (node (node (node (node (lf 286739) (lf 878307492936286266) (lf 286739) (lf 286739)) (node (lf 35737416622121) (lf 1112519961656279088) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711852185) (lf 8707863116264642429008) (lf 16711852185) (lf 16711852185)) (lf 115457138711704186634616894)) (node (node (lf 117108525670547) (lf 5829873772398985314328) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120705081) (lf 8707601871202370748430) (lf 8120705081) (lf 8120705081)) (lf 15504007331) (lf 3277077)) (node (node (lf 52228882915343) (lf 8486285994806401679404) (lf 52228882915343) (lf 52228882915343)) (node (lf 581699) (lf 8781713109969049321492) (lf 581699) (lf 581699)) (lf 13429734148749317144620) (lf 3490133)) (node (node (lf 1026919682631073957) (lf 882803942785318926) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 6375989319) (lf 9445732852826087604256) (lf 6375989319) (lf 6375989319)) (lf 1153054011731607728) (lf 878288799225069596))) (node (node (node (lf 1171591) (lf 1116999922857476160) (lf 1171591) (lf 1171591)) (node (lf 132503030833321) (lf 1112503470458011718) (lf 132503030833321) (lf 132503030833321)) (lf 1126021967331868826) (lf 70927023841345)) (node (node (lf 1253401) (lf 7084333436405832597532) (lf 1253401) (lf 1253401)) (node (lf 12550774941) (lf 8191246159524894654478) (lf 12550774941) (lf 12550774941)) (lf 1099008066820014244) (lf 3309861)) (node (node (lf 8191210140627843104910) (lf 8412616113201252728878) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 98531217821735768226848834) (lf 7674638252865355120666) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 69826572574823) (lf 3178857)) (node (node (lf 11342766245) (lf 1112518860265586708) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 8707755005684329529380) (lf 1712209) (lf 1712209)) (lf 1859763) (lf 878297595452440606))) (node (node (node (lf 1409180) (lf 1080980471888609364) (lf 1409180) (lf 1409180)) (node (lf 93091568007182266614972436) (lf 5682263785514463297550) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 105784551419033653416149022) (lf 70926084087873)) (node (node (lf 1269787) (lf 8412724190796216795166) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 7674539170375017906196) (lf 4228341807) (lf 4228341807)) (lf 8121098343) (lf 3408183)) (node (node (lf 123705863954589) (lf 9371981913024715604014) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027399367) (lf 6493992592248802672672) (lf 14027399367) (lf 14027399367)) (lf 1974385) (lf 3539315)) (node (node (lf 11879686309) (lf 1112497970349654048) (lf 11879686309) (lf 11879686309)) (node (lf 14698586323) (lf 8707755012281399296048) (lf 14698586323) (lf 14698586323)) (lf 16443547829) (lf 1035935127954047016))) (node (node (node (lf 5436219407) (lf 1035953271707844708) (lf 5436219407) (lf 5436219407)) (node (lf 1564851) (lf 8707556835206096961550) (lf 1564851) (lf 1564851)) (lf 8657838113) (lf 9482761497348356702400)) (node (node (lf 2214830101) (lf 9297942731852075089960) (lf 2214830101) (lf 2214830101)) (node (lf 70922862469153) (lf 7674638249566820237332) (lf 70922862469153) (lf 70922862469153)) (lf 13282160192310947151912) (lf 3293509)) (node (node (lf 55528357437477) (lf 8855464099248444571744) (lf 55528357437477) (lf 55528357437477)) (node (lf 1925325) (lf 7674728328156437577760) (lf 1925325) (lf 1925325)) (lf 8657969201) (lf 3506559)) (node (node (lf 97318524477583) (lf 936847139790258212) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430036119) (lf 8781541999571487998020) (lf 14430036119) (lf 14430036119)) (lf 8389615675) (lf 954870335063883822)))) (node (node (node (node (lf 1204359) (lf 1026927929907249210) (lf 1204359) (lf 1204359)) (node (lf 7583703087) (lf 1112497972765573188) (lf 7583703087) (lf 7583703087)) (node (lf 16711753881) (lf 9445795929609149972560) (lf 16711753881) (lf 16711753881)) (lf 141304358887647)) (node (node (lf 954862087519248530) (lf 8412580072309605793816) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711622837) (lf 7674638246268285353998) (lf 16711622837) (lf 16711622837)) (lf 7315693605) (lf 3473689)) (node (node (lf 88521357582479) (lf 8412616112101741101100) (lf 88521357582479) (lf 88521357582479)) (node (lf 1859779) (lf 7305631313796454940698) (lf 1859779) (lf 1859779)) (lf 132507057873069) (lf 3490135)) (node (node (lf 6912598055) (lf 1112503466699915278) (lf 6912598055) (lf 6912598055)) (node (lf 6375989263) (lf 7231916400593078714404) (lf 6375989263) (lf 6375989263)) (lf 111830139851395718072385586) (lf 878297595318222876))) (node (node (node (lf 10134610055) (lf 963880284506996808) (lf 10134610055) (lf 10134610055)) (node (lf 1080961229026328744) (lf 1112511167710609488) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8389402709) (lf 70927023743073)) (node (node (lf 1261038684137005078) (lf 9298239962830412316700) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12953428125) (lf 8191291195521168441358) (lf 12953428125) (lf 12953428125)) (lf 6912794663) (lf 3244331)) (node (node (lf 2214846489) (lf 9298059828740921819182) (lf 2214846489) (lf 2214846489)) (node (lf 7896134315035445444742) (lf 7674728324857902694426) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 110621361578709332567834702) (lf 3244397)) (node (node (lf 12416589993) (lf 1112485875318915098) (lf 12416589993) (lf 12416589993)) (node (lf 12396716473473078771784) (lf 9445669804630327558180) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 8389599349) (lf 1008893184392585246))) (node (node (node (lf 13691617436) (lf 1008923977362178134) (lf 13691617436) (lf 13691617436)) (node (lf 12148056213) (lf 7231790287708884205582) (lf 12148056213) (lf 12148056213)) (lf 140202699579551) (lf 141304358904033)) (node (node (lf 87421711769747) (lf 9150611968144450551838) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575611) (lf 7305631310497920057364) (lf 12953575611) (lf 12953575611)) (lf 8121016361) (lf 3440955)) (node (node (lf 123708011454621) (lf 8855473088855513284672) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646789) (lf 8191093047033168429088) (lf 1646789) (lf 1646789)) (lf 62129856946225) (lf 3449251)) (node (node (lf 15906250925) (lf 999887086193197088) (lf 15906250925) (lf 15906250925)) (node (lf 5704818709) (lf 8707800048277673082928) (lf 5704818709) (lf 5704818709)) (lf 974935) (lf 1144021519011135528))) (node (node (node (lf 1204243) (lf 1135032463510175844) (lf 1204243) (lf 1204243)) (node (lf 1564823) (lf 7231844330904412749838) (lf 1564823) (lf 1564823)) (lf 15101321377) (lf 3416479)) (node (node (lf 10537361557) (lf 8855337967672552390696) (lf 10537361557) (lf 10537361557)) (node (lf 96718788228421268019740704) (lf 9445525680646158417940) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16040960235) (lf 3227975)) (node (node (lf 88255274414894044026257412) (lf 9150621013826612281444) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925315) (lf 9445615759235775758368) (lf 1925315) (lf 1925315)) (lf 132507192107217) (lf 878297595049787416)) (node (node (lf 131403519221903) (lf 1071955128611618852) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150809) (lf 9445669822222513602628) (lf 14430150809) (lf 14430150809)) (lf 2072701) (lf 1080971124630487086)))) (node (node (node (node (lf 1597587) (lf 1135014320964337722) (lf 1597587) (lf 1597587)) (node (lf 7583834161) (lf 1112511166905303108) (lf 7583834161) (lf 7583834161)) (lf 1117015867118911640) (lf 9445881521099734106302)) (node (node (lf 5838675991) (lf 9298239960631389061144) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 9445525677347623534606) (lf 16711622825) (lf 16711622825)) (lf 125909316706469) (lf 3195163)) (node (node (lf 105014032031887) (lf 7379508373079091216430) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953868501719538221060) (lf 8781370839695903424538) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9298240007368016167116) (lf 3277149)) (node (node (lf 15503532199) (lf 1071955127135223822) (lf 15503532199) (lf 15503532199)) (node (lf 16040730831) (lf 8707655926492527198244) (lf 16040730831) (lf 16040730831)) (lf 2007219) (lf 954870333855924252))) (node (node (node (lf 13356032135) (lf 1080973874818842696) (lf 13356032135) (lf 13356032135)) (node (lf 483379) (lf 1112519963803762768) (lf 483379) (lf 483379)) (lf 1567305452923551772) (lf 70926889590881)) (node (node (lf 1253527) (lf 8412499010814847860766) (lf 1253527) (lf 1253527)) (node (lf 16979959965) (lf 8707863079980758712334) (lf 16979959965) (lf 16979959965)) (lf 1108016365720846502) (lf 3440943)) (node (node (lf 6509830175) (lf 8486529190285791756334) (lf 6509830175) (lf 6509830175)) (node (lf 1646665) (lf 7674737332057157451802) (lf 1646665) (lf 1646665)) (lf 140203907735783) (lf 3162479)) (node (node (lf 1342130966965370924) (lf 1062947928685772826) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8855446076609906966728) (lf 7305793455477668479024) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8389566517) (lf 1080971123556745246))) (node (node (node (lf 96217938911367) (lf 1135024766928781398) (lf 96217938911367) (lf 96217938911367)) (node (lf 466967) (lf 8707529813608332689422) (lf 466967) (lf 466967)) (lf 1843297) (lf 141303956250849)) (node (node (lf 981871590655615122) (lf 6641611585233067819048) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325103) (lf 8781370836397368541204) (lf 12819325103) (lf 12819325103)) (lf 7584129065) (lf 3440961)) (node (node (lf 1008911880453079196) (lf 8855464086054305038408) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 876623) (lf 7231916398394055458848) (lf 876623) (lf 876623)) (lf 62129856716849) (lf 3219847)) (node (node (lf 1941677) (lf 1112519960582537248) (lf 1941677) (lf 1941677)) (node (lf 14295802005) (lf 8781650074967428808752) (lf 14295802005) (lf 14295802005)) (lf 2023639) (lf 1026927928967725100))) (node (node (node (lf 7748434236364146507923) (lf 1135033563021803622) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023575) (lf 8707583856803861233678) (lf 2023575) (lf 2023575)) (lf 17248821457) (lf 3162383)) (node (node (lf 10805813397) (lf 8486529186987256873000) (lf 10805813397) (lf 10805813397)) (node (lf 12953526433) (lf 8781532965983954173972) (lf 12953526433) (lf 12953526433)) (lf 68727060930667) (lf 3244363)) (node (node (lf 125905692565667) (lf 9372026979807314968678) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712333) (lf 8781541979780278698016) (lf 1712333) (lf 1712333)) (lf 132507191877809) (lf 963877532842246168)) (node (node (lf 1071961176731410598) (lf 1112497971423395888) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16711868617) (lf 9445795923012080205892) (lf 16711868617) (lf 16711868617)) (lf 16980599021) (lf 878307492533633076))))))
set_option maxRecDepth 524288 in
private def p23173 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14268ac1eb0379344e21187049a230d5c0264d0f893e128c2d94d0d87ae0c8a669c7270a71309601a834b00910046617842501aa00443684c23896a0cca605c3330a721d8639386f88ebf06cc022475d83ee01923abc3a5066d1d4627881e70a751d3e0de874d801601723a5c1b1036e0a0239fc3a70076018a339c30d0ce51cc60178c228e570e7c669471787461cc218fc30d063d0c8e1868322863b0c3418e4321861a0c821f2c5d707c91b962eb8c248bc717442f143e78bae0f9a307c5d30c1d18362e9860c865f0c3c1974333861e0cca125c23d0495093e11e824e86630c3c19846d9870e302a34dc6e50d3519d63ab8674802b1b6400a46bd8db21af2358c6d90d611a9e36c86a68d0f1b6434346fb8ebe1bea387c72b0e2d1c0e395870e8d1b1cac346468b8e961a2a380c7610e991bde3a886f68da31d7436846718eba19c237fc75d0e7d165e3a7859686cf1c041b346fd8dfe0d9a37dc6fd06cd1b4e38183668da31bec1b342638da6098a33ac6d104c5005633a80148ce319c400a4ca38bba328a62ec5dd18b90cf6189833c866b0c4c19a461d8bb61872152c243054918962ed86248c3f176c30f432586220c92311c5db0c4501fe123807e898317742604c1f8bba307a262c5dd098912f62ee84bc983b177460e44c38bba130a19dc31306750cde189833686530c44194416b848a05aa1f8c5df07e133f61d68cfc897f169425f4d0b8742332a4b6c5d112d930861888c209a1300d40608d0786a2011a682c25501211d1e0f782808e4f1c9c3a34d03806200cc1404d0189e214ea67fc3211887318c28746cf84c6165c62186ce99fb00e40fc8064879f0f3c2174cfb823a0a0267cc6bb0d491b5613186e50da91a7e3af869e99d30c441bd83248e8b0dec674432786220c9a38fc71f0e8a1bb2674c35307811ace67486b299ef00bc0224cf588de1102679c0fd01860572678c3cd0b6533be0da80c500891d363a6859699db0c441c08357064933ae07b807d012d332600c81888e6b1c7438446eb824233221afc7350ebe1c221adc35f06b6315c24a87330e6e1d743a886b30dd606f400283208d3b1a74674c75d0dcd1c563ab871499cf00bc0244ce586f213ec27c85b298170e2c1c48c0a99c70d641e34ce1862e16ca66fc0d5001e06f266ac0f319aa014266ec02f00c9336e066804499b3118c2204cd798b21cca66ac36d01bd334e2428cb699a303040234ccf86fe0142666c1c318511c763af871c999700bc0314cc980fa10ac06f4cc78bbe176c22c4cc5892a12645dd44bf84e216bc25f46738ce60c82351c077012518063a286a28bfb17f430085b2998700d41a58338860f1cec39042fd85fa0c1c1404cc186d632fe1238245004532f633785430cd132ee08b811905011cee393873a99730e0402b4c778bb60b8c63b46218bb6188265bc57b078932d612980c501211c16382836699671ba43844cb18ebe1cd263dcc7b0499106e20e841b0ca2171c2f442a385ba196418440d1847e03441514769847e0a8a3b3c7690ecd32be213810f01a91d9603c80d48dd31d7c37446e38dc61b943b24cad818e011a363c7570d8d32ae043824c83d307a463a4ca9833607f413381b8994f0b940fe4ca582aa011a651c19f0981328616c819b044e07f264fc35907813276065804699370b9c2a1819b040d326617385488bd3176414f85e88d9717642f4467b8cf61b2a126c23d0499325e0768b14992b323405a4c7d8bba31f2649c2430be60a92648c6df0eab1d5c3aa4c8f816e323633c87589917150c100412f8a36062a095c12b04ee04ba362cb1506862c5a33bc6c50cee1a4c05a4c898cf61b8a366c0cb00891a563ab86948cfb098c366867d190f1a4405b4c858bb2171463e82690bd1320e2ec85c9052e17a2640c2030d2131fe63c869298fb122c2604c7b8dba31e63b086c498ef17cc3104c758cfa1b341314c3784c630dc3484c738b560a0236dc6db05e11a6620a8411009519e633c869898e3090c2ed85f30b65096e120825a8e2317e45e242038ed21c42100c20104ea080a637c0890dda1a3e3a2868e98db169c253459d85920bdc1318c370db512be2ee81a3091e12fa254c4a90b3a12ba635c07d01bd31a62e684a498cf03f4028473187da0cda339c6ef09de19cc3984c6583ba0e0c0294c638e6e1afe3a886ea87d3175c1f441ed83da098c35f87570da10ce6189833898c30e040294c5f839e014a62ec19f0985308e03180650092011c05582e5053a308a62dc56518ad31663ae86b298af12542874c558e8a1c7a629c30d09360c82628c30d093600a419046bb8ce61aea627c0c101211abe37785218e4e1aba27bc57709ee148235ac75f0d6930ae61586b4989b10ac1bc4c4b89ea07940de4c49805206b424c8174988f01240238c45853a06e2621c7610e9931061bf83c28de71d743794c3f8032012261ec5570a1d30ee279850e9873098c3618c378ed21b3261ac1b3009130ce1be857718630e7c1e14919896a246233fc75d0cfd02f605e8280985f1d7434e4c2d8d3e30ae3af868098530dfc02946ad8ea21ab2613c3a100c90f2624b850e878f0f1c1b483c8984b0f2c1f24c238bba067c140417d82fa008a610c381064d15162ed8545183f069c2624c1d833e12fa4b6c5d50bae25b2492c2c7059224920bcc1790045) (q (ReplayFast.packedGroup 6 0x13d468a86bd8a721af43a44e67896212d45f68e6587360d3c731c0350671398624584bc9cbb397472fce5116e5397672c8bf3045e08a40368aa719ba396e1b480529cb308bc6144e57805e309a72ac46108c62fcc2c38bfe9ca700bc0db81b1197601820e0c6bb0381394608081d3009d393e080804e9c9b06bc0b48186894301ec05d8094893b128424e85b28dab08fc16886d49c970dfc62f4e3f88e638fa724c35907360ff412f40d5884a03ac06a4e4786be143a722c02f19ba36fc7104e2d87c638b2721c02919fd385618f871f087935e623f83c692cb30e46ff425f86fe385205cc28712c902c605c825f016100f601e8d788d9f0e04192448989121b3a720c03b074e0cda71fc39d07810cc61c983309c7b16e42f14e3b88aa0ba43114e399c722a1c24a8a8e9c73126424b8aa69c6f1744148809d0ce938d60cb81ec9c6712541a38320991b17943374967991a02da4b0c0a7004519ee05280228b2f19ec2cb48f3805a0e4c02e44eb89d623ca456c8ab115214144564909871a2a5247cc5dd0bb6151a47bc495092e279a275c8f711f213ac26e890291f323dc48484e512f123de27384ed09c22402479c8f311ee257c271896691ef137c274896091e723dc47c84db11e538c61cf857b077d38be278838b0da138b6082845a9c5700d464e4e298dd2356a713c42307121bea199c02d066502a605480a3008d3896023804903363112711c3a1005e33746df83591c43011c024819b1b21387e1d08c9e9c3b182c2284e1b873a327a198c02d066138661a587309a8b10946a24e178e3e110a70ac34f0781384e2418e11860a058a391c6a70e45383e18f871f087d383627981c09a47348c66e4d9d87063672705c3ad19b91d76017875c8cef19dc1274e099906061a396c19b037111c605b84710d361cb2703c09f050e02cc3488693040631e41f285930499381621580e09c07008c65f81a10501183604e813b016d0b5616a860c83f707ec08c80669acb00ec6b24e018bda18326ffc5bd051a32aa6fec5f916e50ff601a833707fa011a646cc8d0bc537ee29f86229bf30b2c1794965810e02ca47ac96511f223d426488f292cb259427184d712b925964b284cd12c137de320828f0bc632441794df586fa0efa66cc42319b137ce23083b6886310c42864de981e637a26d0c6d10e661442635cda118d537c608d81609bdf10ac6f6c0f718d537ae0f981ef017937a608a815c9a8f0ea46a34de798aa10f2078c0f1022a31aa6f2c6d10e0d349603c84251a49378e0e4856309e6125c39ec50f19ca1ac6358873c99cb059c0ba4c53884a1bea624c31319c91ace01486b318a51abe014849918921abc1904cff861a12542b28cfe9bc310ac0984cd399a61b4a6b4c1e10a91113e6b4844e9bbb072c6ee4ddf818e33da6eec4f11ba2365266fc4f30e0a1a9c35e8cde9bb70e046954dd98d5e05d262dc1c718b535ae1c88d6a9baf1d1c6eac12500c5374e27981c70a1e374639d86d29b9f00a424d83229b9b0f546decdbd1aa9372e01a8351195936be6d780031b19372637b86fc9b8f0fbc19b4dc581ee01426e1c33f0099370627986fa9b7f332c1728cdc824f0eac0938cca9b7b1c6c6ddc4f30da133961d28ce4837b13cc0e381bc9b73078c6dbc4f3037936d61a887309b5f36bc18f4731874e00d43984db3806a0c4c1a887169b630f5c6ad8daf8e3e35526d6c5f908de11126d5c27b03fd36a6665810501a9369e24a8cfe802b059c00a4da580f235fa6d1c5f305c6187a6d0c2e101c5356e0138d5a9b3f0eac0908cca9b3b075c0294d9b8aa2143a615c1eb185501de03b82a101c536661a483249b2f0e0462f4d95893630f26c9c281018a33da61ec4f11879364606680bf0501336e3a58cda9b1f160c2914d8d884a35fc2328d8b985e347262dc4f318b536261ca86d08e630cdc39883388e8f018c3a380649b0f0d5c6c14d85805e1d7a3a3c2e50e8d360e0178c349b030f546aac4651aa9025e03e80e2801f01dc0078097049205da6bfc1091afb109c06a4d7b89ea06f267dc3ad00c5047e08f8cfa9af300fc1404d77870601426bac19b03fd35ce231843c9ae30a640dc4d6f82360eac6654d6d875a33f465d8cca8ebb0eb43ae4d1589ea059c68a4d6b89ea1bea6b4c6fb0e4935461c88d509acf0eb46654d65874e01926b1c3431ab9308e1c88c229ac30d5c0234d5f80160cca6aec4990641356e1eb831e9ab3018c01b82809aaf18041b343dd87b60f742d94d55884610fa05ec0c90179354624c83431aa1354e37986e69aa30c8425a86e70de60cca695c3df1a55353e1ab83269a7734ec6a24d4d839e013a6a5c49b02ce144c66b81bc9a37009c68d4d4987a201fa698c0271a611bc61a58035008d005600a86f09a8f185c22c4d4580f203b406a4d43814a02a40114c2b80ba30ac0de4d418b9a0f8269fc5f90ad2145269ec3d7004e140c28084430e3e343269dc69d1a1934e600b80469a6f059c0de4d358b9a0f842d684ac9a671b9c21286d09a6312546864c4d87523132697c3251a5b17342534d2b86ae0c92694c03500450fb61f683349a4f1ad427981e30df6004c0de4d2589e6059c00a87049a470da40284d218196013268fc7050d7a00540de802b03c2018268ccd190379347638d843e9a37143c6318d0c9a331af43824d178702) (ReplayFast.packedGroup 6 0x36fc0388a091ac62e7c7878f0d014a049408e8bdd1666356c579817b09420f5418f80031b1905ee0bd818100463c461b580529e1f01146c880bb848209142cf85af094a062a03dc0bb00f6024a786c1b5035e0a02785c0a30501308e3798c229e1312d44b14f0783863c16081804e9e0713cc0e48d369dff125427981c71dfe00146214f0189e2310a77fcc5b19ae06f277ec38908d20eda77dc2df03fd33be0178cef023d3b3e27a8ece9deb115c3344255836a09526eac3131baa36d219ec3a70679300660085dd0bbe0cfc017833b1dea3be61a18a2e9deb177c2ee833f005e0cec1a089cf00e227fa109c1cb0e7613cc1098c3b838e30ea3b2c0e90ec9084e35d852119ca084c69b4ee9884a3ba2600cc011dea00bc65f83131def0d0c5164ef586823bcc4fe807113993bce0178313197d3bc62798ce50d62144a777c7210e7634fa776c4f10aae3682775c1d9009d3ba6075843e9dcf01f41b5836d004637b40b4811e9dcb30bc6d24edf976a2ec45938b551dbe2b9222ec61708ea117276ec1cb09e63b726eec30d1bb93b8e7438d1d8846119407783d71a393b8671787069dbb3b747694edf89e23b6212ac255030d36560f281c71b293b7666b8d369db71cec2894ed9884e355c6d24ed581de3b5276bc07d01f2024276ac3d71aa9113e2118465089d36566bd8cd71b293b4e24d81cb0a1d3b3e0f2853898033b3c1c283a707560d1c18683431796300c6008565092a3b462118dd29d9f0cfc7224ecd81f6013a6eac02f197d00de01b8dd49d9736c45d8433d8bba177c01d833c823307cc08c80609d9319ec026469d9ab61a746a24cf7818233da763c38b070e2dfa5c7c46108d62e3a762cb5b09323b0e0b38dd88cf706dc6b281f303de1cfc1d383130eba00bc65f8eaf067a1774257867a9af7059c6bd4ec1871615641db4ebf884e1b426c4c42309ea362275ecd85019a375a75dc42508462d026ebc3ab005e375a75cc2470486038a75bc0a501460242090c3ab0242018a75ac1b5008933460178cd09d67166c2d384aa9d633abc19e4d5999763562757c5df01560a0233dc02f0cf61d2a0bbc6b70d5a05da756c0bb19ed37660148dd88dbb18b436e4677850e19da69dc0271a75349e0e38d2685e7190417943fd86a20ff26a8c0291aa136360758d8c9a7b0d9469e47518aae1d426b1c0291ac534360138d0c9d370e0c74d4e21859a3882199c3930665097e1cd825e83f70eb40fd4c4398860c82755c5c50bd13aa61a18c229d4f028c0984ea585b2081270ec4631c391c5e1898716993332642a34c1d89163072751c34b064d3a862b2850e9b2b072c6ca4e9f871615646b18e9d99660eda6d8c0ef1b613a6e0ef80529d33040c0284e979a16395c74ac2e503fd32760178c9c9d2712d43394e9187360cda747c34118a13a3635686b699c30c546704da581d23692375c0f70dd53a2e38e8cb1087e0d942874e898afe30c2743c30f08460e3c3684e8588aa1882741c353184103c621580f09bb337641904e81884636226d3c30d1b4d39fe1a28c229b3713c46cd4e7d86aa0dec6184df1873a37c273dc02f1a161d2472b4e3d852238f273cc09f016d39be3aa85e28dc70b7c0fe42f3851e16dc2f782f30dc617ea3b4c5ef0ed139ae17386229c4318bc2f6860e9c3f19e43064d25804a349236ec5ed059a1b0c63c87670dba183c23282f29bef16dc6fb432387aa0c8a70dc2950b9e061412d4d4b83c208e2301c5830c06148a65ec1c909ea07ac6a546fd8d7e1bf2616c11301e63354028801706d2018a3a4c2e51c410ee60d3820480cf32f45fe874900ce2f14667837f01ce0ee470f8e6b01e62bf459d80791cde00bc01a8aa717da079c6168e1b17f130b60878caf185a23ca737c7491c3e0d6464e4e1f87721d241bf8067178a2dcc0358e1f154d0ee63a48067178a288451183bd077239bc5b9806b154e00bc0318e571b7e339c02380a903360a741404cbd8e92019c5e28cbd154e39de0358b731ceb04046674e6f89021d2265ec749073e28845118cbd077a391265ec74906fe387a3a4c067178a153c5108a2317e639bc3a4806f00e22a9c5b983ad005e33f40fd8e0b1ce235bc6b680bd16762fe402380450b221094230833f053e0a641db8483197a058c38485f701ce1c742204749871a0e1c553874917d939ce6a28afc9ce3044c6b34e6f80ce162a625c167189539b61f784bb050139ae1bf8c669cd307640294e5f83b2015a72ac481078137c623d83c09bd70dfc71f4749944236d21f6c07116e5019e033874917e639541a28bec87470e8c1f64d21806a01220fbc06d16e5019e3a48bf31bd6019c38687270e1234843a48bf30a9e1d745fe81f709ea397c5f68d6503c237c429c4e5f89ea0c3c6b58e27084a2fe46cf8b3a9cbb00b461140678e922fcc0338deb954e01b472f40678e922fcc0fb8e5d0a9e2884511806716e600bc02283b708d22fe41d580cd017e1d1a033c74917e607dc2a783b71442288c22f80671bd6399e0178d230296018272ac3511a4107de1c5838d070e2ff455381f717d937c625a835117d907de0fb8d649a4339743a48bf31be234845b94de59bca0eda6f8c06d19ce2a9a033c0671caa2fe2033c11b1be20eac11580668e931d241128c288e9315fc5fe8e670a9e395c55383991c9630a45d481c303d6))) (q (ReplayFast.packedGroup 6 0x2f546d281e1072a13c41868551084636c46698aef096a09dc1d38bca889b0eac6658105005e28046ae80451b3e2cbc34e80c715dd05ee70581e102f61acc5cd417b9ace2d8c017890517aa113405180a5008a05ec6d88aef02060242226cbd516c611346d88aee920b0eb46df8cfd140200bc6ae8d910089047e08e8c01120a047a717cbb51a0b31440148e2e920b3b846d789051a0a0c346918cdd070a0da40298e99038603ec2798e431dbd2c8e0f286ae920b34146d2427784ee36fc59189049dc30eac6828cdc9d8b084c37746b38d663c0a717c6ef0936084a6d7ce0b1a0b078435748b59e1a3c3a357c5651dfd14de0628d0489430aec0c5411f823a300451c8db5023d07e66d88c0e823f047c5d98179838a04960b386ae823f300c5c2811f182a162c2ad84b5024a303c6d88b07018e377c62e889d0282040c45a412594720eac6cf8d5d19962d0c6ef81050d3a2c1a08fca39170a00bc18c83ad1ace33f46df8f0f036a3574786811f181e02945a1817b024a36c4583412589423adc1ea80e71b5d04766008dd5024a07e40bc8537023a2d3a6d5c4251c5d14de628802909361bbc35d853716d215542788c430386013c029836901f6040c6658dab16251a26082869c8a6f382c197c1e11e0504766008dd5024a07e40bc8b61070e00bc02c8563092a04745b4858b09e212d403986890d2a3b145b28ee1018e2b4c0138e330dde1b9c35f87270de61c2c29b832f08920eda770c04503563174339889d004e02c2762c9c50756367c6ae8ccb1626377c6d5c1050d3a2b4a08ec495138a00bc18c830d075a359c67e8dbf1e1e3c346ae84f3014a04745b2817b16263afc3738e33063a009c1ea84a115a5255e77083b6920b00bc6df890503fe03dc1388ee700a109de13b8daa85b71bbc39d851482f315ac0fc8179018e0b6c4ab802f1a46018408280fb09e62b2c568869d16210b6e16d8da599ba36061b48e6882f307e42b5802f008a05e46778957035633741b4805303863b146bfc1e51dfd250674e8c5082f300bc022856b19de162c0bc82db83c215ac77f4179835e06d40178cdd00c20da41b88053197e05e40c180a505020b6c24a8941042a2552677c56b12ae382a226c3ad1ace33f422689049733126c7804b2384d207fa565c0290936072c621435b848209140c541f980e207e44b9835b0ac6031c4b9871d0e121ba41868e33004e2bc42798e2692e70e1c1c48bcc86b7158c03881f906b61c7438487070dd231445ce8b9912c713cc743435b8e3a1c24658869f0dd20d6a47ec1d91e090d6e24a8321063a000c01383d511fa0d6c1b48053038613cc62b48fd848e090404a89a88e3b11b41db435b999604146df802f008a06d40d7811f1e1a02940bd809501aa2b2a0fcc3ab19ba0d6c066856303f2066c38e81b883f30d6c67384170826031c1d58ccb020a33740938d9f03f226d434e89a883f336440fc81a70b1611b44b888fd09ae25ca1adc3ab19ba078401780450ac6258c1c389fd1aba2e640e4835a92c70eac66e802f008a066c66581051b3e0c6438e84a903720a6424a8897076e1c2434f86e918a238cc4b18b22912f05240a2889692c7000c06a495783c23bfa482cdbf025a332a38ec02f1aba330473441259baa3004092444d805e33bc07b8cc100a104de5dd8b29084a35aa092c1250dde1afc29087270e1604dc5b38b7d0ae20e1c1db844d08c22e2a226cb7d13b200bc1d5812719ba113402281ab1aba2d640148499038a3392226c9d91b2207e45c884b51d9d04de09286bf0e1604dc6658d67075601c45ee8be30ab23bf209bc1250d7e1c2c3778521026e01c45048bdd08d23b045f1844d075a33f40d58dbf1c8a010c38e81b9173e09ac014849902ce04b40ba88db83863b3238eca090dda31543738c2f005e06d4786811f014a2ccc0bd8da515e6024404a80e71b0111366ef8db115e504de08281250dde1c9c09b81ab1b3e14840388a09166635745cf80290932059c0ba8f070d3a2bca09bc3ab19ba0784093802f026e07e40388bcf17c60e1c2ac84b509ea14e209bc0451b2201c45044125805e0c340928ccb1ace01841c283ab0b16078409b8b6716fa2e445c58571096a3c5462e819b11b607fc27a82e719a611344bf41379996359c2c583ab0e3a31740388bcf17c6156425a896311b6010c09b889c8e3b162c6ef807117c62f74579855908d2009c7898320824b00bc09289d916ce2df42b88d63070e2d646bf8b910b1612d44828b8b1e2a06bc62e81b5023e258c58e80430e3a029478682db05ca255c10a89488e3b05ec38e87411d9d3c566ef8d5b15b924165be8b91096a162c6b18b5913b200bc1d581271aba337472280451bbe105c56e890503fd35fe5be8d6316b20e1c4ec802f06320eb467e8dbf1e1e36440da8d5d1e1a047c5c580a5163a05ec38e87091be51c76213871d1ab62b74048809501ce0f54230843e824b04940388bce9abb0eac09380371e1925f60148d5c824b04940388d63173e2f8c25a85591412162c4be8bdd08d23bf438487070d3e1bcc754800100120c8478981b5035e317408f89631666010c6bf814111393c4e0178ce7008a104c20b88fd09c625ca4beca09005e0c641d58127006e33747228f0d008a377c787841715e624160d3897d004e24142718320824b00bc18c83ad19fa) (q (ReplayFast.packedGroup 6 0xa41b480530e3b070c6b541f99b3a00bc3ae81f903de07cc58684c30e3a05b418c84a9170a300c51d84b50932011444c82270286254a38ec1f903de07cc0b680290e3a2922604c3ab006d1c761c5855912fa1afc385871c961b00bc189833d1d5a32fc6c84a499b3a00bc3ae8ec3008a3ab40d58c7283f336740178d2300ca359407383ab14922c1c0fc8b84949300a45248029160636c474f8c0896072e2c23083d70846383a524cb0d1606292456e4d7f805207246bf49c180522702770ce9d12f93a7e2368e9e9dbf10240264ec98e163b02756c3511d9129262348e9e948f291c5248280947728e451d8d909b273ab46c94ed793b2276c1404c7396b212645c88c7316f93b0e4ed89d91b2131ce2ac8e928b4316846394eb585760252748c68f1a0b06cc664818f0ebe092468246a387aa1a8a738c6f70d6d0d3e01a834f1d210efe1cd83be81671a6c05949939322264c2d94e6d820e0352721c2dd0a9538be1ac83c2921b243402d88ba9be70c0c11d4dd9848209140c34daf8b0e35e2690c34f1a41369e23983c6877f0d341df42538482094a6d2c4751a8d36061a38ef69aff126c7818d6d9d1a33926b5c4f1092a15446214d69893626da233c467076d358e24a85149abb0e5c368411f8bf2047a046c6ed0d1e02326a5c019008d34ee01a833a8c0f16a43034d339a66356a682c0af011933d627885530a1933be27885510a190dce1b9836d07850b6e24d82db18a1047e2a9811e99a717642ed866c8cd70e94337866b0bce186401e83371cda0ce2600c4f302252e6627885550a1d2c8e0d58d4a878b0dc41b583c4941f17e467a49df84ae3b5a4dfccb31d8126ae278855118ad094612882808e7f0d0c6024293879a0fc2129c293050104760d5811b89323762089c5631b4d001608e8a0f000903262128d3a80bf094c04c4005800a2e6408e80c9185a2cbc02f811a800b001439f8b990192017c0898425137e0c345cd8bd9179631444d586e6937f2c8c71741139696047202fcd67000b2e6408e80c90226001402f8b2e82372d14278855715962d2c593405f82262d2c6828b26800b047408d8b9901920c3402f8b4b000a2f545cd8bd9072a26fa002c425020a1a7408d89df01fa013c0e18425061a38bc278855715962ec41ca8e8103ca3bb43738cdf1a3210ec002831e93bf2c145728b09072a377202fcb99023a0324082869d19fa382c0f0805f019632740228c0119a632ec14a829913be1abc5774cd38d5e280a600c6af14012e66064811d185a2d0c2128b990e7e31740f08d670192300c60a839117ae0c342ad84b51801317601780609733032408e8c2d168610945eb830d020a046c34e8c0f160e03f402781c3173230541ca88fd12e22eca5ccc11d019230b45a181050d3a2c1c51d8a3919fa32ec06180ff1939032608e8a0f01911c8e09b87231a892d261838514941f0cfc64e49c18aaa2e624dfc42709e2283a397c6bb037913be6ad871f026d07ee07e8162826f10941eb80ed087d032608e80c9026e07ec0178d6f019630b464e804506a206ac4b98563061a27045e68563061a2cc45ef8dab092a12d439784ee826f07ec1868be31ade2f7464e846108460d447608137179d07ee4df8d6f193a0d444b981fb08c2108c5a48709181b158c1db4b49861a37020fdcd67020a39c46b78a07140a2cc434e81fa937f282c504802f0196359c7388d6d193a01140828b3305320a5434e89df15e5032606489bf181a35bc6168c9d06a21b642b58b48981b0c346b78c9d0ae20d446048c0d13fe362438349bf9b5e26fa5a5c1d91c9d03260648daf185a35bc2b5838716930c344e08a4d084a2c8c5a54a4d861a290e24a8dd29383108c4bfc27713fd07ee6b38117005e07ec0658045035632746b78f0d1ada0a6414a89df15ce00a46f1497183ca13d40b38d188193290c4df858b065600bc0658045137e31742b880c90bb6292425a846112e225fc241860b149903260178571065631740648cbf148e12d443d41379ad61c22064c571185a00bc18689ff0e121ba46b18137019206bc65d8d81199526fe0178c2d1ace04144df80cb008a06ac51f8b4913ea270434e88fd135d26fe4df8cc10d3a319c4d64b499ace045c08281fb005e032c0228c9d185a35b4786829505322ca44ef869d15d1277e07e89de94870e1c5218571061a35bc60d8c2d096a2d2421281e5180313d46694a4399fa07ec18c802f1ade032c6b38a451486011408b88b503562ee451fc499038a3b0a507c6fd18a127fe1c48df285ff3a746ad40c981923ad207fc0ff05fe094c4efc163080a02621afc35f0a2926de1908c630a2526ae27883910da1241627883910df511362a78d68865f0b7431142779b821c220bdc4f3038e144208fc4f10a21025e07b8096823b300408e811f147605ec51f8b23140505ee5018daf1475047e08e833d0bb6177c600811f1416271c4ff838702f6283c2aa84f104ee2794628802909361afc621870b03863bf41db8053140e117c1b4836d08b109de13e827903fe36920bdca0b1c16359c0f0810502f61acc4f2417b83b2013c08180fb13561a744db411f823e15ac67780711afe277a08fc07113b50476600830d023a047c5eb817b17b213c413b8b9b18a21b9c1978e8117a90cbe62886ef0d760eac1978cdc84ef2d8c0bd8bd9089a) (ReplayFast.packedGroup 6 0x4943a189ad133601bc4d7ce51141126b64ba8124935704944ba8a20934f09041238c4e93471bcc19949938706319a4bcc245048207740c34975820235da480c03700090b06121824103a60b02180c38101e60142160c301058122d62df86dd8dba092a0f9c1e503e51c760d689ea83e7078c4cf41258e3a08241d781f30e8e01c403789c9139a26141a0802f000a330463280531386070c092489d8b5e167c122824103b212940c6475d81f603720f9c71d00e207cc38e802f00de261238ec71d12022274036875d065627223aec901113a01b438e8d9d13b21d1c4e6889713860e3474783410dda31540e9831d009e268c1eb875d01ce22d41b28442920300dc38e48b5861a03ec69989b0913b1c742d785ab0b3e16c46ce88970e8e266c4c489930656263c1a08e8f0dde14840e4849b005213cc3598ce51886078460d489987be1b3a44bc1cf0e95037613782730486091c06e8de11d711d7612182410bee17e44f0830305851d2e0d98dd88e8f091412383131a511d0e01781f28e7f00d4656471d875e1cfc4fc8e9b000a1c7239fc245048e0c44011802f0e3b262c03689c486531ccc38d850f087e12441ea83288e1b119460940019ad626ac0008c230e651c1e1a089c08ce7389c38489fe8b4711b44df8d5a867b17e467a41219aae3512074ce8717e102f61d08c40806f1d7401b80bd1b0604840748357144d048605e8d85019602f46c3812083df13c41c885390e821d0c35a86f71abe36da090c0e9006e04846ce8a22824303a401b84f5067a285c1c8830f139602f46c1833f005e226450d855508da0edc38487071c4e36ac50f8121137503a60f780bd036603a445a80bc83df361c05e40e99bb2074405d40bd817a03a43ae803703de289a2ccc357193903a607481ef817a168c2cc8d9d0702129c6a740e99ca202f401b80e914360cf450b839113d236745118555039207bc50f83ab19ba07841d3c4b50d7907be01b8a1b1b3a288c4e5833d142e0e442348345036103a605e80371cae27a42ec85a30b3217742558d9d1852288c11182250ce502f619580bd01d200dc3ae8bef074e35946df81ef1619130e358850e836307240d840e9865603a20d8c4f3092e158c72383b681d302f401b875d01d20c7457f40e98eba00dc05e8bab18e62fd40748e5116e903a63ae803702ce36745fe81c9061e00bc1c381b117f60eac0908cdd00c62cf40f0810501d2109466f41b1870e13cc1878ed9167a108c68c81e101f6348a05ec1b1017907ce1888cbe836300bc6608a3a817b0c7405e41279d7e1c1c4ff411986ae32b205ec02f024e04640d880bd008906c6017811903621d2a093ce2303e6367401b812706562ea2093c1f3006e00bc2788551065636d45d28b5117460d14187871d024e2e9a0f9ce231b3a00dc0f9832b1b6a2fa45f684f50ab2125c1958037005e2fa457c8b6d039200942878de30e7606ac3868ce7008a0cfc0668efd1bae2faa0f9c1f30657074c63041f39b3a00dc017873f17e6019c5b98a4909ea0d142ac84b507220cac3ae81e103de07cc29c84c31b221c9c44e870d028a3b0239fc4b506563674254802f0aa2125c524802f0eba07bc0f984c31b2225d411480448023004438d467b86ae19ea35ec4f50d7a35ea344c3551cf519ee6c880468ce7125c2a8890112ea135c4bc40bd817a07bc7334037806e0c760e98f0483f3072467241b788660c7201bc0371b0a353462f83690ce6052c665403783f206dc01b875d0cf631cc5da467b8eba07e40db80371b3a2eec575867b09e6009c089467b8386013c029836901f6332c3448b2a836f0cfc6c18ce70cf63a7c1a38343175900de7288036836306c40db802f023209cc13f8e531ab2088c72d4037913207e46ce80370ce62ecc5aa8ae5004e1cfc5938d6b0386014c1b4868919951cfe6cf8eca806f07e4186802f0e7e13c42aa8673006e2b444d289a70e3a049c573471d9dfa389c3844673805e317c6c18d8506d20db466089f318be0da46c28ccb014636fc6a680fb025900de0138555071600bc38e83ab006e33740f08db30ce6339c0228413080238cc6b586ef03861c9c0298d0106da182422c467399ba00bc0d581b70446014c66084950e8e19cc25a89ec8e3b367418c84a9004e155401789ad008a3ab40d589af0e3a014c1b4849519ba38cc11386bf112e3b224d7c4951d262d4a4d6c027061a00bc06680bf0e3a014c1b48cc11c661d1c3738d8913e11c76013871c8e7f07e46ce873f15d226bc4d688b598be36141b48cdd1b7e07bc6c8473f83f23674017873f1a9a317c6c18d8506d20db46608ccb19ba36fc0f788b513e73af42098cc6916b028c073802706322c0c45a8db114891cfe6ce802f16b227d44f98db11772049e1d58037024e2d320fcce51005e1d740fc8b0f067e012433d83471d3e1cfa587cb0f18e7074c6144b0f80522c3c24d8c510dde1cec29084f30d66072467281e10a1e306e0d5854f03a608da5a6ccdb1bad2c3e0fc8d9d005e1d745c88c15161e25f43768c5508da3b5409b8c1b02422d320fcc02f03f20cfc0248c731d3f30a41118e5698e700bc0fc833f009219ec0d880471b0231cc0f98d91068e3be2639c02f149301941b48a3b83a6014a4a9c3470686300a0fcc1f9113330a472b822306b2339a0fcc1f9113233740f086b29133)))) (q (q (ReplayFast.packedGroup 6 0xba405586210b520fc2613c2d3013a31d2069c0d31c192dae5b58b6497df2fbc15185890b220e7c2a64c238856025a609c31106d6148c2564bef85b208ac1844be785ba1882046c0271a1a0f5c04648a381d6228a566cacd192e2b52566c0eb01de2b325f2ce25184d2f8615882b3009d06be0028bc482d306bc0b44bdb800a27ec50d8071139510661a184ee80ff029c03f83d108312f4e66480488a4b0dac1bb852497930564332830881a30b440684ba18f46008a483ce4906b2241a5b5c46508c22d8a4bbcb8316ca01bc53e4907898223d2129c1fd19f607fa0d2c2d9034a094a0b4c169031112be69d8337074a12ba481c5f50b6523fe2488ba116d523d647a88ff09961394270890691ff23fc26a84d9120523fe47f84ed12ed2e8627184db0fa12dae3e9888309be21d20cec523094901860308bc70aaa2f02030c56b0aae2fd201cc03900c106660ce8198967b032c6884b35884a32bc2308d8a964f36ac3998b9889ff0a7c0dc443d884611841eb8d5b0dce1bb435f8e8718aa1c2c21e84ff13fd2bde06580351a0d11166678c2901ce070c5a48444953f0d0c6d84a138a8607fa508c5f919b126ee7548e711a2901560e18d3d01ce01520ccc1990045070627981c0919316041df48c5861a3622461c3591af1230627a8c2a8b5b0d6457345a78b3631b2217c5ad0b4e10ba3a4c319091d1cfe0148d688d6324a402d88c88ab307ac46288c10a5e230a247c48f16b212645b9448f892a125c5a841a38346123c0b5411d820635da08cc1f90d6230ea078c0f118462f6a078c749075e15645f0811d15ee03c454f86eb000a2cd439f8bd302322c9a39fc0f11baa2a7a078c06d16d615645f0811d15ee03c459a873f17a6046447e8ba08e7f15646d98be08ab3047457b873f16d615646848bd28e7f26ec54f873f167926ee2ac8dd517a51cfe2ac8bd3069a047439f8af68ab3047457b8c1b0ab21d265e48381023a3a6457b455997b6108c3a48be7071e047457b83410ab22a7c0368b6b01fa31046bb870917ca15544ff455997b6047457b8559000a03dc6328b3502322e823a4c423023a2bdc60d8c13023a2bdc5088a1317b626ec5b5806d153e0eb46b38e0b005e36fc67e85590e92364c07b8043166a358408c8bc917de2e824ddc709023a2bdc07e89bb1aee2f245f283410ac627fa620c30f18812fbe5ed8a1f17dd304e6098a9f023a2bdc1c7830f18462f6c0368b6b01fa31066bb8dc117c9308e08e8c1b15ed304e08e8af71826306e1bf8e989827047457b81030ab335dc0028d17179104762ac811d13922f225f5c3531c7d15665b5811d17920e042ac83531c7e1b3c5f083d517d626fc59a4beb823a2f245c7c0fb1a2d15665f5858f17b604745e48ced06ae30845868be70ab22f4c7308b8e97df01b454f4beb97b604745e48b6b1422284c0368a9f1777359c705802f19fa0b9433d4bb9875a39125c7c3451e112d360e48d14967b01b45ed411d967a2f6c667810102392c9e6328ba0823b04745f08b3d17b62dac7248b271b612cf608e8be1167a2dac1a38db0967b04745f08461171e2cf41a08e2b17a52cf608e8be108460f5c013830d1ab6383c5a686e6823b2cf45b5811d1ab61bb462a8bab17b601b42368a9f026e367c59a4bab86b237aa08ec33f023a37ac5ed4b3d967a2ee45ed811d17552ee61bf8df0975711dc0658d3916562cd408a8cd4967b0cfc23b80cb16792e3e19f8d5b0dce0f5c013830d169a108c19f8e0f08c20d645ed4b4d8846039c0288ccf07062f6c5f283891b752cf65958de916692cae34e81050202057208ec34102392c9e1a18bd28dfb00b4692411d9b662f4a08cc387061e109408c8a9f00da04745e48e9b17ca166674784f30df904764e48b6a823310941c3830f0b322dac236802f023a2f2463081c31d362f9408c8af7004a01e427981670e0a347c35381051a89047601783af06820014277838315ee014c0e180c7008a059c08e4599875e16645e48975000927260808d1685f317341f085ad18d10bd60cd89c884bb0be412e82f4961f19444f04b0d806a0d2c378804907ee307469d4b03869600d402540018686000257cc46d171d0bce16382f28e633bcc398475187321d42575c1c518950b0608082c095cf0dfc74445c380fa31aa052c5c301491a263a1868894931d0c70c49d1824a274251cc9ab1471003e001800e948b11fc7184a2783063482510c1e3072e043c6938cdf0d02003402e4a1f98ca240250bce8b0e11228e08388a293eb13c46e88c3c93e70e7c65b43c7878e146c61049f18b0211fc6fa449f893e0f724e0c3530d9d1bee1bd89c0836f1254278830d19621ba437d81b719dd27b64f68bff0ade2f124f6c5650ac22f223b0ce5d0ec214e24f4c36d06d223cc71683308a73154425a84f1072214e2250c4a1031127862a182e70c3d276616c82e502c127261728eae8e5b08a439649c386a60f7c67449c186a6395217ec19b05f926fe03c8d8c891b0c9c19285cd091a129a4d7c3a90a9a152430b85908917122c1ee49719d4634b46cc424f81f6397a06bc1c512e102961438087049d023e05280d7011e352222ec06505ca018a1e9c3a908b9029e1e980a700fd26b60928a18935704944d5806f12ea26ba4d5c12512ea26b44d583af1202266a4d3c0fd134d26ee1c08c66935b) (q (ReplayFast.packedGroup 6 0xd541e18373073a28140b388c1020a043c07289b4860327f41878245141a05bc0e18a01024a26ac1808c4b136a124459341f3817616bc2cf827104ca06e425581f309d5091605d82451cfa28044e48124848b02ec4fc824514020e7c253c37f1c5d0916014874713fa05bc0e1812513560d04279849b136e17e408085f70b4a03c20f9c59f04ca27c4365416f985205bc504849702da167c2d784a7017628042b181c9123505be27e89ab18522802097c15300c502ee0b781f3025e02ec0e181c71852393c0928a0083e702ec0e18c29147105be0b781f309fa26ac2d4416f825e02ec28e84fd135605bc0e28a0082df14744ba82650a3a16041378577025e02ec0e1827103fe12fc0b681b90486090418482c30a3205bc12285fa82df09042d8816f02e6237a122c51d0aee04bc138826f0489147609780bb0a3a0714504451d839202ea097c12f03e7333405d412f9b3a04bc05d8a3903e60b0409241f3839227ba097c0bb03861d2a05dc12f006e15fc614857f017604bc25f8e6504ca167c2c386cb04de16ac30f858503e60894118851d1336292c51884b503d624ac4a7863512951476097857f017612fc732859f0b0a07cc2d7865d0d8e129c74181eb0a391b1e44b812e8cbb04bc11782250afe02ec25f85870b0a225c2d7859f094e3a0c47b85b184ca167c36588e91286135c49f457f8afe07cc097854f132a0e643a38897145a27bc1d3c1eb074d16a663289ee8aff04bc0f9889707771d1c4d584fd0b5e167c2538c4b13560ebc47b8b990e661cdc37986bf0a3a0eec50a8d8118a227aa1ddc02d1cfd07ce05d81f3147a0494160812e83e704bc05d859f04ca16142c386cb03e6225c25f85af0b3e129c2bf41f39cb204be05d812f04de07cc138824486b7125c08c424583fe395a0f9c0bb0bf602ec0f9824513160eec138826f040a04bc2a78a0d141213c425f8e6513fa19743b0853911d613943a08cb10a1d09160f9898b017628341cc83bb025e153c25f85fb048a278c1ad851b1bb1091650686bd1cca19720f9c27104de02ec102812f0b3e099413985b103e61b1c1228a470b021b2c1ac85a8848b02ec09783bb0b6207cc138826f040a333c6148245096a23ac10e82b712550916363812f0b6239941dd826f017616ac518858112f2187c51989eb0e3a0912363c0bb025e0eec2d88e650d8e07cc138826f040a13f42c486dd199e1bec080806b13991bee25a876111d613b410e894b0cc224aa36ec27104de081436e81d918511b7627e85af0b3e129c4fb81ad092e23a2363c12f0b6239941dd827104de02ec102899103e602ec4cf84b511d6243c0d6898906b6124428d899b0a721d046588c3c8b6302ec25f43bb825e099413881b90b620eec734465d941a12d44fe45b184e202ec13782050b6217ee0f98a0d03d6262a2d8c26504e206e405d84bf025e167c2d885890cba1b1c48589351262060c2fd46c78d8e1b7426a89110306250a36ec90f030624fa363c4cb09c2252a32ec16d04860904330865d0ca2197c16181830df61b1c26589231256253c4a6893d0506170436e46c79252251449d89470d8e248237dc91f124e24e449b892d0d8f0a0c45a45b18b0217a42d4c5a90b62242c49a851b0bf7132449745b189961354488851b128516a6498890f1296146c270893e8b1b28344fc8a09000227f228ec98f00022642097c0bb025e09c4132858b18ca06e2097c58d0a3a02ec097858a8b4b090c12083050589163605d858c8a3b02ec28e858d8b1a280228ec0bb0a3a16364d584fd0b15147605d858b017628f42c680bb097e13f4313827104de090c12081e503fe237c47088dd11d6147428d88ef11d216ec2f784cb099217ec47288ed0ec6198420b840b0d8e238c4498dff11cd163605d85ab04e209bc30f858d09fa26ac51e8a01148207fc0f2824511ba076c4f742458176153c138826f03ca2bac0ff88dd11e2316428e86c111de18bc110412f89fa26ac1228241035606b44f7812f030d15fe1ac88f481773a6c2bf80bb14720e7c2bd85a50b521d122d2ca4b04ca167c3658747147208242d78271098209bc2d28273048e12942d88ed7061201ac177899b1cae00bc7018829105e132441545b19cea28e205dc57f0412153c2d7859f04e2099405d839f0af60dfc3658359078216a4252889d0372241a2d4c359185216bc2cf8e8319da129c0c18ede824f135443a40bb8e8e26942d4806f017624043a18c2d1ade28544dc8a1d09e60c3c1c38345024d02ee3a385af0b3e16c44c88387068a1bec25289a7131e26041f0849507ae212c4ad8cbf008202ec47d81ad13111bee3a38991061e0c046258c4f130516a63a38a2d061e1bec2d48995072626a41808c4b137a313e24889e7884a374a4d4ca191b021aba4d2c12513a201ac4ca86fb92021d0c50c457f93521bec2bf859f0b5e225c2538a39112e1d1c2a789a51bb613cc4f389a7092a36040928c43005227ba4d2c4f30e8e312c4f384951b02310462180291349312e1ab8c2093cf28644f38a29142a0e1c1a2846b0361310624a8d1a98570b044d646fb9352153c504859106fe30ac4fc84951d321bea37ec30f07261bf2615c37f0b5e167c7418e69094d26a62a7857d0af6280409289c9024a28244fc89a7092a1bee4d484f31a3518861cf86fa8b53078c4ca445788ae) (ReplayFast.packedGroup 6 0x2882290c37f078109ce0cd82728a2f0d4425c8e62866b177c2ee8334864309ac133813081273ad404941d78afe29d429084910a2e0c4453b81d714fe16140ec83208b0b15fc53a852103ae29fc1888a7706d60c5402b810314a20f5c0e38d410fb515fe1b58a3a8aef11ac277452186d6148451d8a748a430c4453b81d714fe145c2908a7318a21bbc0148577042514862bf8a7503b214822bfc36b18bd15de0eb85768a43075c53f81c70afd075e78881dd14e6075c28b8a75062205e453b44f79d36161428b84f714e60c4453b8a7f18a21bbc39d852109e6072428745218a9e0c4453b851709ee29cc53f8c510dde14842c28029042607e43598b2314e90c8653980291d8a0c822c2c31114ee13dc24c8a728ab3006c02444f78ab23c4428b81dd14fe073c53a831114ee085435741db89ee076c292457f862229dc24a87de87df0d0c1f745598ab229fc1888a7706d60c5c24a882918d212a44118e5f02060f5c528457794fe0c4424a8a768ab3077c1888a77062a261c4c284f7023a149452883d71a82208a28ec4111041145e1888a7706260d0c53c44f78bfe181467044bf884617e46b9449f81f6074c65c4445893233921f7c4f3038e33fa1e1cad319da0f5c5af43bf884635721ddc461084637921cdc5f9169228421a6c9630e350ce60378a7e83ff11740ff43019842127c3674235867208d458981c7038a0c0458e433987762c6419c8445097e0eec58c83c3069a2c7c27b855906722c5411a8b1303ba14721a6c3ef14ca0d3458b83930ab208d4589855b1cba12d437c87271d9d0d361dd8b1906fa0d3471f83bb16320e6c1a689f116420df41df83130ab20fbc532823516262c6c2bb8b1f03ce182c2bf8585121624e428b861d0be20de22c2c3ef046a08022bfc9331cd625a22bbc3bb16320d341be83bf0ab20f0c19c8b150aee13dc4af849903b62c422acc3bb16320ce422243ef86720eec58c83a10ab20cfc3628e410076342c6d983ef0adf1174096455986722c5411a8b1318ca14760bc8b1089ef0df427b43c387762c641ac83c2897f2c7419c8b1507762c6411a8b130d5e07840f18e5714c90f0e19c83bb16320f0c222ce490d890f0e1dd8b1906721114254837d097e0e6c1e1851b185112fe19c844509520eec58c8c33162e12fc5328393088a2c4411a8b13163e14662ad84ea897f2c5c1dd8b1906721114254837d07420f0c619851b163e398448c4445867211143628339162a0eec58c8235162626cc4d88e7b14ca319458e84bb83c61aba222c3bb1632289c614433987762c641a984bb0a9e1b3c1ea8c2109220ce458b83bb163226cc4d88e7b1852299428d8b1d097e2c4428c8b1f073e15ec3a28b2108be17e42224519872608d42758b12897f0eec58c837b1cd112ee6108339162e0eec58c8235162626cc4d88e7b1cfa299458f8e610402156c25a81e712910ce61dd8e49163100fe01f84bb06710efe1dd8b19046a2c4c2a7856f077e11fc59043bb846a2c4c25f8b1500de29945248b17070e0eec5888571136626c42758bbb163d13ae25a81e50d7912fe11a8b1307762c440d68347147d0eee1dd8b1508630e0473441ef896a07940f743bb846a2c4c1d78a1f07750f662118d3f0bf2118c6f38738877701bc532423598e62c6411a834706562c5211ac32b18e62c6401b8a651b3a2c742b182351622125c18e8ac9071a2c54186897d0dde1b9c35f873b0e160edc1dd81c3009e039c69e84310da10eee6398b191b3a2c7411a8b11162a0c74564802518010dce01a8351186908d60d98c73163200dc532838d1b3a073c58e8d9718be2c5447e8ac9004e158c1a38e330dce1afc33f86f30e160edc4ff845f08d62c6c5908db306062c5c11a81e113d10c066328b1085cb08f41658c3904950b0663f8caa85370a6c36542978b720f2c380427385ca3c2a125c5bf049509c61e5808707b1096e0528c7f01710916387876e840f172414b825a815b02b44b040b5813e0f2c04383e7190202d20b7c4f507221c12094c4f107321c12020c273048a04a40b78037112e36743a38a390082070c6c083bb132a27bc0f586b2808304a429382710b5e1d1c262827302de367451c81f30b3e225c256826f006e081c12280bb00a608dc660804111ee36044af895d0a6224ba122c24504e731cc0b7424583e609ca094c12903e60914139cc2b02dd04a60b78129048a367451c4245848a091e05d82468253091405d8129048f0d646d3412989fa05bc01b81f30b5e167c1378273048e04944e88995112e12b44f7849b03921d7409489bd020e0c02122c245048f0b040b7424582de09144e885ad13b909160b78125048a31cc51a424584e605bc01b826f026204940f985af0b3e0914085824718e6225c6ce84ad13de28e424d81c90603074c45d424783e605bc51285ad135909160b78037132a16b44cf41f3865605be0f98a01024a05bc5a589e283e702ec2d785ab04e209bc13981f3138a1d1c121839d07420e7c5028131131628343128205098a042c2ac424386fe02ec71741f3890202ec671416f8e8e0914506816f038627f412189f903e6280438389aa83e7090c122816f038605b412383a10b1a0d640f94247848627e41228a0d13fa05bc0e1898b005a26ea121c245141a27f41c8816f038602ec12182470e86262c016830106f6))) (q (ReplayFast.packedGroup 6 0x142c44246c191fe1b0246fc317062200842548259894a09640c3463391be18cc436862910d518ce319863f1119237e444888b0c5a21a2097c01b06e204ba46ec5cb07c1236618b83130a82307a46bc83100fe0c4c325882d190a190c4158827065a0fec41248cd919a223431d886a919b191c317886c918f0b8c649464d8c8e1934444489391262224326886a8223016408848c1911618bc44448bf80fe224c320862f1c76222a45ac07f106220bc314863f106638ec41345a58b4a07ac0f28a92913b1fac10f87f6912f016c54948938c82191c434449d8f1219043bc41db8bea12740ed489185ce35d23edc83d19461f1a3ebc53f09791f4e18b83131102328c3eb47cf862e0c4c4158ca30f891e9e18b831310de328c3e6476f90fa136c4374763905e1d7e264882884971c04400828304951c0643b84cb1085049e380812710751c0626587008ebb20d4265884a8e9705340284749810e2b8a3a1c2550fd51cf61888313178e12d45df46f98df21f52393c41300891c7618b8311004238242e284aa8e0f105c02247018992210237dc02119063aac0c3457f8afe220c43d84d70fa11b7636e887e8df31f1432087d28dbb21f4320882a8d97222426b87d48d8f36443af46c59042210432088428c97192c44288830c8220b2324c64910d221ac31e88668cdb1eac3d3863d0f51192633688850c922222336c6430c7e220a31cc66d0c721914446466d910e18bc442464b8c9620c431e882e8c97192c3228888844f0a64113465d8036011a2bfc317062219743e784df09d221bc2bf887c8cbb0c5c18884cf09a6131c3e987cd0aff17140e8419f833e131203fc36b00a6074c03f857f1d3618145c4866d01e200140358abc80ff19b46148c731d3607643628311095203c410f821d0cba0c44439807f0f991b163558c2903b23a6c3368311095220a432ec4950cb91b0643987cd09d221d2336c57f06222fdc614866d03a603c2336c3110c0a2ddc336806b155519b62bf831117ee28ac5148e228aff19b42bf80f08d7b2ddc036803715551ac61bb83710d5f177413c827d0bb607f42a646ab86d6014c15b80508cdb01c4355860506222ddc3368c6502f22d72355c209075e1814188807116ee001403781d68cdb1814188831317020d045bb465d89322ef230fc2230a91187671e8291013e323a302c36b020201422ffc1c91de117ee04f8291192a178a246c36f091917c607a81151c09179e0f588f28b6300b475445af8846118c70a44678712119a2d4c11318fa151a2d2cbc703c62aa22cfc8eb18fa23a20e8c4ab03a212922c3c391181509ce14e827285470a6411982a289772e145b784bb14f514de2e284a484ab1fec32087f8803b095400e853684c316dc6fb85e304c2323a2bdcc7b04b9148604e82cb18e913ae2db863f0bc5089e16c82270611111633085e88837027c05c44198716255a190c09f04b50bae10a82c905ed0a4e2798de484bf175c131870f07d108862ea8197184d044e2a381a70a95043630b857d1a8e0ffc33640a9805213cc0e4811280ff153c254807f073e02fc1108ccd035639d41ac8c291c920dfc6678bab07823a6415b80fb08be043465480a904be0bac24a829309e616ba175cbaf15d21064594429383c61abc1a1806b16a5097e254825f052612542d44293852601ac3a442938d620854497806b06862df212fce3905d616a43558a7f157e29bc7728a5e844315ec1cf8ccd035602ec2a783590442097c014810d0b0d097e54289e51c8908860788e7504be2d9c5cf84990441097e66681ab0a9e39d412f829285d700a46724293892a2d3c27984c30889097e24a80f1044301646548e7506b230a41bf8ccf17560f0415b82bf01521ac40a1813d1122236420a864111ad02fe03380bf0442392466780fb02061692110ce7500d6392466780fb0206167a05fc359017e043471c40bf80ce01fc2bd839f199a0d6405f810d805e2f9205fc35915562a4c27980bf0a4211cc7248aa51d0e2a8205fc7331a7d01fe2548ccd0356153c73a858908fe17c4100807f017e2a1c5548a77152638e457581e518b224ec0a48220817f01fc03385f1040216242548ccd0a9e02fc12f8bab0219097e73a8b5f16ea0e647248b5109d62db2086c47f1cea0d6466680a9121a333c15b810d0d6102fe73a848f092e01ac5cb407f8be212a466681ab017e097c5d5807e84bf38e45478ac5153600a46b68aea80ff01fc73a8749093201ac5cf407f8be208042c4847f0c4e02ec73a8359185239241bf8ccf078202a403f40bf8952153c2c4847f04be02fc2f88e7506b237ac054c321037202a413a8130817f12542f882010b1211fc3138ccd017639d41ac890d1c920dfc6678e3f078201fe74c82bb055e0afc15b80fb06e201fc17586690bb2179c0dc8d030322011c20786b1017e0a0c463805b124102fe05f810d827a052446740bf846a02fc45f88cd042a0f0a05fcdf90596043c08686df13aa275c33a407f8ca20a4c05f80cd00fe06640dc42939a96106c20f80ad0525097e2f88ccd0356097c2d845f19cae066c74b45b189e6315c39b86ad088a2a240008a90888b00a422245af9a36294a2d4c029023116365a78b670b1a2b4a2d2cb97177e2bb437e8b2c8b3f2db45a88ad50b1b1bf411a4587953613cc24d873c84431b041104585884e) (q (ReplayFast.packedGroup 6 0x1fc322806706ee0dc41898e3b0822089464280bf0a910896112883f0f8e20ec29f84cd10790896201853f044a0c6c3e684d910dd08963ae884c841f019c755841102e6116c2cd85e882e7211443c831b10a904e603f864700ce0c5c18988cd0fe2115c16488570bae04e47558c830bd2328c43188030b8e219411e82831092065c18d8839082e1e0404f8964827301fc15f8171119901a60c6811100fe191c03488cd057e1fc43dc813902e305c443180bf817e083a0b8c7cb0fae13344324139859201fc3238067062e0c4c7558c830bd2328c43188030b8e219411e8283109217540cb831b1072105c112878080d3063408882ed00ce0c5c1898139082201a40e1820f0a4a101c0b88c8319461054152850b058605cc18d895310aa11cc63b41738fda1ecc41e88010ef617540cb828302e6027417242a590961fcc3dd886f100a1e0c16485d5032e08f414182259bfe027461c4171831a05c4088420f9d561c7209cc11100fe191418b83150c721fdc3df840707f60b24427885b0bae08944398eab0b8a1f4420a8c710516064c1078787103604e411f85210db5089603f864500ce0c6c10cc411107d01a60c6811100ce008400d801f082201a43c9879d017e2e8418d84070f3d01a60c681110822086403440bf8a3602fa034c01b044a012400d837100d20bb40338eab080e08a427b87f306361fba114c7bb06361ed2112c01b06e201a417687ed09ee1eca10cc18d0222104400d8ca4829f0c5c18987da822301fc32082ed00360dc43d4864b0416053c3e08111103a17cc4f0806905da1d0c10582e30be60a9407a84f68223053c03f820b05da192c3208111093a086414582830df2202c15d87e3045206ec3a1421980fe12b411f82ed0f82192c25082190fc6089400d837104e3018c100421980fe082c4498e6b08a6217405082ed06260c5c2a286dd04e20b2c32582290df2065410c86750dbe04f417844a1912605543e082ed00360dc425044ad912605543e0820b05da192c00d83710a8612863a1806909ed044611f82ed00fe1904449820b04e2053c3e082cb0c960a3404e81110cea06460c4853f0a861b740cb87428313064403f864b062e0c4c26286dd032e06543a186f905ce0622138c07f0c960c5c18985d50bae1b7442e853f098a114c13a8622822301fc320814f0f82027409c828d0596082c176864b0d521b7c178820904e2150c7358201088e0442138c2ed042a1d0a0a7c07f0416224c176864b0c820c4c174814f117e239422a84571bf6150c40e885d0dba25b43a18925047e065c2508789051a027c33a86d70ed2033c138812a894301fc176864b1126082c22a82e9014609c4098445b85d23a12201c8730636213a1f0c8cd106620c43168826857f0afc442864f10d50afe322864710cd0966204877884ab0dd400f80e311ca037a105c8c10c8218d4446418d81ce239a0c5c4e310ed02fe18b83110a6d025620a865c80cf239c04a86ab00ce0afc41840678d563a6c03f8311017e12a441485f900ce20b426384df0f9d02fe05f807f1d3617dc355864b105e18fc413862910661f5c41584d709aa1be441081b3077a164205fc3111d360c5c29b8e9b017e320c3558021105212840c681ab045e1f3c2c884cb06b2208205fcc830d5620b474d8311004227b40e686fb031902564738095017e0c4403f8e9b0316074c388418b80fe3a6c18882ef020237f20b8c01b0d3102fe03f86451d360c4405f820b02e2062c3f0887311e2142c4768808841701fc2fb86ab1d360c4432581718bf2019a05fce9b004202fc46f84a0817f008405f8eab11e902fe03f86410bee1aac74d83110c961f8c460822904aa082c0d98710812b239c15f809511ce02fc0ec807f111218d444686ab0c961f940b8822904aa06ec40f80fb118d08a61738543031308a46ba41719d360c5c188802104b2062205fc36b00a601fc4448635111a193443586ab0c96006c1b88171045e02fc1738543033638ec0318204817f01fc355864b02e208bc4448635111a1934435831100360dc412a80bf029e01943e18215112d02fe1178e9b062209c410a8a9316be01b405f8bc082e301fc4448635111a193443586ab0c963a6c0b8878b02aa09c41f0825509ee1f0c17483f58146115409843e1844a150c2c4427180360dc403180650a8638ea0b8c0af11d1025647388ef1e220aec04a880d02e217a474d818b10ee0c4400f85c710a60f843c582710126021c24b8afc87c30c5c18984171946210c265887e82e3203474d818b10ee17043ea817107c201fc1ba831106e21054435840308c611bc5d38b510296116a1f0c311062a1e2c13883f50b8e0f8442f8081013e19da138c78b0622007c42980930e91062e18b83110959025674d8317062214dc0b6802110ee320c406818b0b820254435840710a610543c580a50d921c0c1fd827110bd025603f83170626193c31d8885111a17a4651822f0b36171c43f8b0f0ff6025420b8700812b214c4068311003e1e2c04a8087042a2bb247acc83031912b62e284ac91e3040c10348ef857e239a476c31100ce2ea40b987e0857f0afc78844f7827a016c27b48eb9106221c314888491d3006c02242d985b2390a3efc5050fbd239e1b5805084b7027412d48e588aa31da3ebc31706261f5a471c7d51086139443b48e190e6) (ReplayFast.packedGroup 6 0x20cc18b83150be631c46d189e10a7e1d0c36e82d3032e098c38784c90dca20a42e68822817f01a4010883300fe20bc31f882708a6209422a87b10142111c05b87ff05121744325823d0812208c37287130e320a5c36a87d709661b7205bcc8300d201fc3258021106602dc2e787d70ec61b7205bc5db04823384325882f0fae1b743b183111d66061426b86f8812b1f5c0a3404b8096320c034804b0d5601fc04a88270c8620b40598135014902ce05f882900ce103c411831b082e2082052c7ff00fe190c41680bf1052019c3bc80a510460c6c41083ff104a126419040a5817e20a42e3840b0bd2208427287c4812b01a4355804b07f6209404a8407104605543bc85bd026a320c3ff82870582106a04ac6ab00d2012c203882308761e6a025c07f00960254052864904623c42052c15711cd0256025807f012a18fc0108069062e0c443258833104e029445a845b0a7e15e42cd86dd094a1d7a052c069012a01fc31f8827014a1de4059880f047e0a440108833009608242e881350f62027416880d103120b4404e823f052217441318679016d034632585270a8614fc3a186dd00b638d2059c02100d2034441940a580fe025431f8069104e0084419815102aa095446380a4809701fc04a863f004201a40258833104e02cc068c47718ed02ce03f80950c7e01a40258827004220cc32585d1026a0c4c407823f016622d422b81510a8614fc41287790e861b7404f8291059e065c33e40b380d2012c407807f012a18fc41381350f6202940aa80b30ef102de14880b68167027414885d1190e0274168823f004201a4419807f0c9631d40c485430a7e1d0c11086dc814b01a43d8880f0bde01fc31f88270f36034436b843b10460964168823f004201a4419807f0c96064471b404b80fe025431f801b06e2063402580a50c6619243d0814d00c6322c40a87f103760adc3ee40a58ba2008403f831102a6055c0ac878f0f5a19b43cc877305a202cc052823f05220274293853f0f2e1e9402d819703da083410884c90f261e443d1851b0223060c254404b80420dd400f811102a6055c06f804b0f59044615587a081670cbc23d858e814b0b7409781590036150c102819b00890256034809480970b746494021809601a403f80210c520256355882e804301a44188be1009601fc30486330042214c202801b0812011a010c0a5101a01a4418807f0096182404a88eb0c66044401080b28223029443f804b0d9502ce034883100fe012c304809511d602ec319837706ea0c5414c8233037205b40598bef061209e416b81da816704d40a981590f86096c3c5402186ee0dc41348275004208cc0cd83090a9a12042c7402184ea09a4010801b035208ac5e48044814b012c444807f0c1218cc18b801b0626328c3ea84ed0e4e210a04ac6310c562222025c60900fe04e402580a5080e02cc0b88111101a019c18983fb0822105442f88430f160c6c1438877190a025443f41718482064a088c07f0c56012c05284070166019c189880907f6104420a885b107e1e1c2018287190a025443d40b390a618ac42740a5814a18ac3168866814b221431b886a809701fc02580a5082e1044205878b07fe21ac641885310be2034224809f010e0a1c372871908de02ca052c0bf00960444421404b817e02ec09c860900fe18b402588630326105405f88050822101c4258783050e20ec1fd8859032a1e9c04ac32d0169012e2f6807f0c5a174c03385bb0096105c208840b0f020ffc641884910ae0294401404b80fe18b409c801b02e20254424840f0b8e11140254195803606ac02541718bda01fc31685d300ce0c6c0b88838832717641bb83750b92338415385f482e3019c18d85bb082a320c1fd877b100220dc052c3cb047a12642498597014904e6304806900ce01fc41883e10c56101c4168823017302fc208882906362082034c06700fe0bb403486090c5e0f8410586390822101c05f884310a60c6c43b406985da02e4034813902e215620b9c64b032a064c36e88d90e8505c6444807f0d8a0c5c1898ca3028f135436e413980d202e4444828f0ba201fc44982ed0c9622343eb841307f2101436e878b10be214c04f83cb028602dc348820307ce1b9422384b718ee207c11f82c718e902e6034831301723aac64280bf0faa21fc2698884817301a4033807f10ee02e409c82be817301a443b8067017221ac09cc41110860c6c2038852817301a444687d710fe1754641880d047a0a0c08888430816214c09c85e907fe105c2cd885f0f162c3c04f81470ff602e41648197186d04e643b84cd0fa9044643b8067067e0c6c42985c70bd2238a034c07f0c8e063408880690272233415f89e10b3617a40b8413980d206340888067080e04e4107841111b205cc1fd82e70a86278471d86230b3617ac2f98447082a17a410c82290596097c3e4884d0efa211c112881284bf0c6c3e6886f0f06216440b82258516065404f832d047e097a10cc7c7106a20ec3bd8837102220f414581950b7a027c2eb83cb047e0b1c244420f827201fc32280670806086209cc07f0c8a0c5c18a83131d5617146428415017e18e442787d10f0e21ec1fd8c710b7a0a2c2ea819510b6206c04f823f058e31d43618cab19062022034c18d022201fc03380690272101c10782250c72104405f8172844b))))) (q (q (q (ReplayFast.packedGroup 6 0x14c2ba8b67092a044443c41ed86220c4c05d81ab0fa6066c0ed8043067e20cc10d87e703da075c0378b79096a2e1c2ba84ba83db0ddc1ba8317062a120c0b18669055e17642f2890283b7006c422804706ee0dd418b83150996135443c888b0b8a17642d98d9105be17d20dac1ab0fa60ddc00d83710ffa153410a81db108a011c39e83470369076e3fe804b0c4e010c3c6828d03a20bac44586df07fe1a5473c886082af012c31386510cae326c0ab804303b620bc3bc88270b6e0a442f187590cf239e4306882503261ec20edc04b0c4e074443487f90f120854164828d05ee1b7c34a8e790c1a21740c987c083a3012c313828f0b6e178c3ad8c8905d609843bb41579936012c32b8651062e0c4c65180670036011c025862702ae074443e882b0fea219414782eb192213aa0e8c1d109aa20ba0e8c4d510d21fe41d88215036b032c5b141578096189c41087ed10820854164828f0b6e0bdc73786de8143012c05d806700360dc4032819b03a202840ed815706e2006c031806503560c4c3e988451c4a011c0da827305ea218464e832d139d076e0d581db10661f4c422814910da197c26a888a83b70dc400d806300ca02ec2ed865704e60752050c06703a20dc400d80650336055c05041d583aa050c0a2882683ab1de40a487808143010c025862710661e340a1828d0142197c1fc888b10c206ee2db81ba8143012c33480a110d907461b8801b00ca018c0258627017606ac14c86610cca196417a886d0fa6222c43085b709aa2114021878d052205140ddc09f12cd069e0cd8efa833b2f0424d8bd6832b2a4c1a08a96832701a418a831301560fc423a8ef482b301b4542415583fe0192034c069009620c2049c04b00422232033c36b02b2019c117805280cf05640d5837706d60c5c18883131946055403381b3032a064c021809310fe1dbc43e87850c7a0742049c20906ee0dac18b8311099e131c444878910ea012c25484ab0c4e148c2da85cd0b9e08b4428880b033a20ba033c15903660ddc1b5815902de147c0aa806700a60c4c18b8ca3035606540c9841708160824116801f0126081c0dd81a710ed06ee263849509321e144268807010e2ba20d3c04b0c4e1e0c4258829100a16f40cec143051a069a0aac06706260c5c0ac8ca306ee0dac1b8887b02aa220c0b7851f10e6125424c81b3175e12d4662861f00a505be1bb836b062e0c440b785c5030606720aac8850096189c189831702b2328c43d837706d60c4426a84c9107e21cc0d981ba80cf0c4c18b815919460ddc1b5831100ce189c0d98155110a21ec0ea888309aa132441f88730377010c25487870a460a4411681bb10590756189831702b2328c0aa887b110a06cc03386270412007c0b78873099616ec41f804308161e1c4278f11045a024c416820702860a3440481a7810e15ea0aac15903660c4c18b8ca303560dac0ca81930086069c26784c702aa05bc205805310961e0c1bb831106e2007c11180930a921fcc1038531100a021c57f415580ce0ddc1b5831110ea055425441a782b20c4c18b8ca3036606ac0ca81930086019c313837706d60c4443f8785034e1dbc43e81d189520a44291822d105606ee0a18260834f05641898317194606cc0d58195032621fc033837706d605bc28f87a70a0a05cc1888bf308220ed4432419589a2139c26e887d02de1e9a0c9c83d099e131c420816f107506460c887e50fbe1f820c8c8e10a12141c43b418d890a0f120c5c01b0e0e01220b8c505182905660b88159003601240228413081a06263e584370f9105ce23f83c482e30dac62f815900960c5c188801b062605c40b9857d0b0612f4254886f09ae136443a8707107505ce0ac804b02e20ddc1b5831102e60624254816f0afe148a0c4c87309a621ba0b9c15900960ddc18b831106e20c4c26084bd034e152c11c86550d823674254417186ee0c5c1b8831309c6133427284df02e223fc43d84c1097a069c2a58655047105c618b801b062615f425e883d0e0e21f20acc31706261f540ac8877099a137c43f8885097a15f405a415982b222241bb836b062e0c442e2817103a212946c786fa82e30564444816f8b8a0c5c18884aa82b31f540ac817102de0c4c2be8e6102e505c6010888d0faa05c43eb817389ae21fa0b8c7d502df13a4442415983161f520abc2e7142502a61a380a882ab07543014153861e05ba0a8c035095d05361be88c8828f0e9428b413986f62faa01fc3a5007d012e2fb804a825f334c33540ff878e318205fc3470b4502e61878904816f030c07f40b5809601a4059c6ab1061029618b83131945012e355804a8143102c04ac43710a9012e034804b00fe02544138643105a02cc3bc80b7028a029204ac04b00d202dc3ff851d00d202541fd8825080e208c033831b10523aac46b87c5082a0a1405a8778812b101c41180b900cd012e034882f00fe012c01088330c9618fc41380a1017e025436240d1821e08d205fc3bd090d0286034807f105e18fc41380b70ffe0a242df823d004220cc223845308aa20943d880a101a2203c2f780bf0ef204bc36281470dca04e20a3c069105e0a243898c79195604e62028822825f01a4417823d0512034440780a10ba201fc09787190daa05cc26a87ce825f0284033834307d103460508069105e174403f864b0042) (q (ReplayFast.packedGroup 6 0x208a04fc82d013e11545b183b5104d026e03380410096176c0108317062a0284416804b0356026c54c8173152e11a441386530f9e133c417409b8096189c02d87b1015604c409588250136028c2eb81d50ef2194c0a08111105e1e6c2db813301b21d4c407823f059e07a2021c0950042021c302807f0096019c0b983710036019418981270086051454a806d17950516188819500da0d0c5e04043824e050c1b8801b00ca0ddc0218a97014a15240f58bd880870dc400d806506ee01b40528549153a0514021883f0a6220f20a2c7870a621e12093c371003601941bb83170626075c0f58b6919461522050c6130b6611d4646409f88f20f1204ac021010e18141b8801b00ca019c18987eb013e2d8409e8149024e025204fc7eb0042021c302807f00ce028404f813d0292049e3d784550fe102861b8801b00ca025404fc31116be1fdc025817316c60d041da87ed0fe2010c32981d10ff102560a1813d0eee3a9c3d74087913a085410b882c80ff0dc400d80650042019c44287fb0d5601a403f8087031a1fec442821706ee0dc4052854910fe14c45ec4087876a120c435407f906201a43138021110a085c033831309ee1f0c03f817316c60ecc1da884310d60fe432984550086217c44481310f16027c26d827b024e21dc63e887e80ff050c0a4878b07ea21aa010c0950142052c04a80a100fe217c010808711120c5c1898ca310fe019c04f86ab00d220c431381270ff6150c04f812711221fea093c143052217540cb821505d6167436f85950eaa04ca043c4110816105c328886b10a61e2c0348c8305360514406859b010e2f9c2238e068043025403f885f014202ec18b8315111a0084313812710620b340ab88890bb2104420584170bca21ac429878b0b66112404f85eb0dca091430741579062223401086270bc20a3c33484050826214c3c58e3d013e050c6474127812a2234010807f10be0284332866110d62224093814b80861e2a093c4490042189c0a282911cf2027c348869b04061d6c1f28593026501fe050809508020ffc1fc83f30f1622244358853028a049c406814b0c6601fc71e86690eb219e4058808505661eaa0a5c095014210043c583ff11120a441f9885307f221ac0a586270cb238f40c987591c3e1f0a0a5c09501420ffc1fc84010f160fcc429886b028a049c406831300d2115c15182b302b9049e44485b90522021c058869318f20932050c09510860c5c1898ca310fe02ec033836b06e202841e0886b0762052c196885f0bbe049a0a5c313145e055a050c09510860c5c1898ca310fe006c023841509aa222204ac04b012a11fc05040ab862a0c4c05583f082670a442f1411185220a3441740a1812a0dac1b88c9e812b012c18b8313194602ec033837706ea0c541b880950c121aac08880430296028409a84830cd205840b1829f081617941ff85b308b217d417080d90266026c0ed81a7036a38843b686950e2a1b943be828d1cf104ce00d83710b4204cc0cd8064836b209c21b882281430c4c08880430d56025402583171946019c0da865f07f210140dd80a103da2092050c5ed0096189c18b831319460b340a1813d0f0a1e243ba828f0b6e178c3a98767014238043bb852703363a520f6c04b0c4e06ac3e7882f0ef2208c2db85fb0102021c3ff8e1b0ec506ee025862703da06ec41787790c3a208a0ddc2cd037607fc6fb87888377012c31388510efa0a3c0dd41ff87960b340258627051a027c73c86910d361d9c101875b1c020f9c71e84b510f907b602586270efe2174412828d04c106d60a583130222010c35580950c12012c18b8ca30176019c1bb8375062a0dc433481d5053e102c2f283ff0b6611642fa81b5034e076e42b8437108d069e0ea85ed0096189c224882710ca1e04166828d1cf21a443b380a11c021fc429381a6836b0c4400d837112ee2dc4032800518ca1cb20a5c6ab012a1824025806704da09f42ec81b90cd2120c1888c650b162f6c3584111862e0c4c65181ab00ce0dac0a5826d04fa17640dc8111029f060c029414b81760c5c1898ca3012a1aac0d5806700360dc40da814f0296149c29a87ed0cba09cc138414b8036011c04a86ab00ce02ec18b8313194606d441082cd0096189c700876b18f218241bb836b00360dc414e81db03da01942a687ed153a2f6402d806d0f662da40a5805083db1dc4644804b0c4e02ec13987b3027a09720edc1ab029e086c10a87d90fda1cb40b681830302092a0dac3110036011c0ab8343068a049c5e080cb10562dbc09e82150f7a09cc3fa415780360c4c023837102ae0d1c0658bcb16f201ac7228aac82af0c441898be9177e01c40658b6c824f006c023831106860d1425a8bc117ea032c5dc8b6f00d62a8a088c1270f4e20f4270887c814314d416a4095809606ac05086610cca1964445886d0fa604440ab80430f1a0a4427587590cf239e443083f30129055e26a8844822306ac3e9814502221e32050c04b062e0c4c65181ab0142055c328865703aa010c0da87cf105e135441041b58292219443484d51071055e0d588330fa605240a1886d0f1a197c445811189aa010c42240a18142012c18b8313194602ec0d5806702ae20cc3e981b50336076c02181ed0222066c02580670906329c0b0411183561f4c1b5831106262d7c5b084b516d2) (ReplayFast.packedGroup 6 0x76447e80b5009d051653a834118ca05e4539414183c63b72099c34109dd04c60098363098605d2093ca7714a22a0c1a0857682230f5c21f4061806e018470581e11ace04141d68dbf005e044468b80e7070231840e18cfd1bb63a6c73480fb046a1094093813115ae2d4c6a28cf91e0504c6187838719bd049e09289db0cf504460308e0b03c2359c0828125075e3a6c0028b7316da2d7c4e5856b038e13cc187838717720cfc1dd8b711b3e08d42128cdf0da2379439984390a21034e21184610881018603080d31d8e04445b08b7f18c215ac0ec8b5315d631643998497187504461878d1718c204445b4812701f608d2093c1c3164e076424b8b4e8223049c2b58110824f15ac1878d1701ce31840e184f3024e08d46cf8b8d084611841dd8e87067e0ca2093c4251ba6076424b8b5a80c30ebc06984fd000a2db45af806116ea04460e3834503dd034e76381111d362df45c8830f16ce345c21880d282230ebc74d890116e5037e74d8b6681a72d6406b80fb01a502d607d80b514a1036630b85a881a7109411a40b59a6608d2059cd2f064d02ae2168c48814b173467840a3869e399474189c1183a0fdc581409f89e6059c62886ef0dce1aec36880d30ce1026e1c08a0713922d947348e9918c2345c74d8b9d15e2070c07d8bdd004a2cc40b384f3084a01e43448a4917aa2f344b9830f1a3e0d9c082860101a90256210842500fe2cc2049c06d1531021e5e18005153101fe03e809701be170c09880a3055a0242034c37b06a62912033c0330351019601a83a506a20cda025c0fb1aed007e132826f003d00866e78c631da5007e02082090611006e477801b003e0124022804b082610340c4801f003601240228417081a104c05a80210d5619a43eb806510a2135c42640658d56012c033843700c9019e00f801b008a012420b8413009610dc43440658042007c00d80450092104c20b80b50cd21f5c26b88648097007c00d80450092104c00f801b008a032c43586ab1062052400f87d5043a006c022804900ce0c445af840d018e214c1eb8ad280431aac034801f00360124022818b0041010e0028a9c8043104c337401f803e0dac734401f80fe007c0cd806709fe026c1358065010e0b0c00f80210086012c33382e70cde066c033801b06e207f4031845501290196010806509fa0c4404984a90321026e00f819b00ce06e2043c065003e066c0108067052a021c0c081b8810f0ddc18b8191030a173c6094065810e010c025801f03360084033836b003601941358267053e0a54333866f04a61154029809581260b1407d81010259019600f819b00ce01940dc409386d60abc028408780ca01fe00f819b00ce35c2032c36b029e0084021804b0136021c1bb836b0a3e024c00f819b00ce0dc403f8065014a0a7c64c809503f9019602583170626199c2a28064810f17642ed866680ff0c5c1898c1f03360c441008005012a2ff45f9807f053e021a03fc55f00fd026e1bb802106d6147c049801f0336019c188829901363a940028a230129026e14c837700420dac28f8093003e066c033837111f2328404aca390622006c1b88063000a32ec5e283ed17e5024e021804b004205ca032c065010f049c43d406582221dba021c021110a010c10f80b280870194010801f03360ddc18b83710626010c260854680870c4c18b801f0a8a21fc1738067008200841b8837700ca23e4442819b008601a411382991ab207f2021c041062e0c5430885b30bca010a03fc00500c22f12032c01f062e0c4c60f887f00422214032816f0085019600f83170626307c43f80210156221200fc02106ee0dc400f854b00fe05140b780d906ee00841b5814502de147c1b8801f0a9601fc0338065010e024c44388810ffa050443c40938042007c1b883770a9601fc0a2816f00ca021c1b5851f00ce0c4404a809310f621cc29a8bc7092a2f8a049c06700420dc41bb801f0a9601fc0a2816f06d6147c0328087012a024c2998be30ac605cc5ec40958fee1fd43f9852f026501961bb836b0a3e024c1b8854b003601940338663078a025404d87f70fe21fd43f9852f076a05c204dc3c506e2006c0328067013621ec29a809e812b0dc41bb854b110e21b404a87fc828b007c04980210d56199a0a0c531026714145f14127910613244394111898e133c43a40d9910a21fc055c4c710ed010e2678888803f010c16e80690156194c22f861b0c320b8c00f837505d203941b8801b00ca0084033808701b204443f587f70ff61fe43d787e9027a158c179411186261b6403f801f06ea0394188830b0b4a044402d8a99153a2a5453484f5068204242138de50a62155443f882b10fa0bcc40c411180fe1efc3de84cf0f8103660438371003601940b98b2f17b22a5c5ea810f01421eba055c5db008609bc18b831505ba01a430a85b300423232021c6ab008502860f581e5152d027e1b580a117b22aec035805b013e2e1a050c0a1153a01c418281d681430dac037806d00b62da404fc74b0f7d026e1b8801b00ca019c1b58217012a21942988bd9153a01b402d8b690e961ee204ac217076a2f640f58a9680ff0c5c189819e808701fc025837100360194010806706d60c4418980870c0a0254021882d0136075c5b08b5f00b61ec404f812b02e62d8c1a083b51042209c6e284050786))) (q (ReplayFast.packedGroup 6 0x8409b80050026023c0378ac708c2120c2548e390ae225ba09bc00500262ae409b806b170904de009809b96962ecc57b895302f1004e09b809b011e053c5a58012829f01c403780151baa29da009c09b00de04dc0478021084615ac1c484a9029e05446b2873103c20cfc4ff87090d6a004a0a8c4a91c7205420a7c4230ad60e240a78ba3092e05464388dd2829f108c1c4830f068a25fa09bc09b004215ac211830d0712290a056c41f015a107204dc08f0042026c09b8b4b029e2a8c01781d91cd223f4027836915f603ec6658cdd03722cdc08281e1003635140b2872f0d49053e0358b6e826f2e9421184a90aca125c4388dd3072a0e3c1cb8bf517d22a8c1a8813681370014010809b0396054204dc1a70042001404d814f1515026e2118397013606420d3caf70042108c00281cb155a0e3c0d341cb88460e5c0d3c565149905462b28495038e13cc68d88fd14b5053e24d80290aca07c204dc49b00520c3404d40ad879a02b2047c093011e27240c94013838e37040098db681a727fc39a80d2811f023c4e48b85007201ac55c412f806a0f441e681510045046e2fe812e811f27242b2808f01270e046cc8ea318c230940a78b0c811f00841ab8c21092200e4049839700d607341878ed080730d5c6108ced18c2345c0178ce71ac2060c6228e250236023c01c414f8306069a04dc4f304261b4a049c42318421244556830f071e374a010c021029e2f740498087178601b45b280a916962e72049c021029e27245b2809b0125053e01081ff00de081402dc05b17f2001455f405b80b62a940548b4b029d016e0028c2d16722d2c2b584a904062e9c43881cb164e2fec02d8e0a840b27240ff405b83c2016a101c497092a2e9a05ac03507ee029c05a8b0283ff00840ff807112ed07fe002802103fe01c45b841ff804229240c9402183fe081c6078bd517e212540028ab7073213c42b28203176212a410280211bba040421a88b284072f541018ab6840f303c5ea84311762072c24b8d9b0e66316457542039696080a0ffcc1103fe27245ea8b83146e28d41ab8bb900d62ada0ffcbd503fe2d2c102cbd517e2001455b820380d62e0a0ffcc0f17e212542b28bb103fb00a40f8c1ad023107be6598d0c82fb05f45ce4137806e04da0f4c1c703d107b60e28518814b177c052405b8392016a0a6c47f029907a62ab81ee83cb155420c41db9d3626ba0ebc1c70b09073600a8b78803307c400c40ad815a0fc201dc03b0399044e16c811283ab075457c846308de2e0a084c109154a2dc40838b388213034453b810914d500f61d2803f066a00f20eacaf90e1a2e220e8c46d16d500f601e8dc7050107361d2806308ba02ec1d28d6519fa15047584113822607f42a541bb81de06a20dcc56f00c506be01a8351035d06d66e58a54835f00fc62341a99a1a1c7c08841a786961bc4612803f188900660d980190d8d069623184230331067e0658e1283330f5c0138e0e816f33dc66880b70371065e235856d076d064e038801483232e6c0358b54831b2bbc0358ad883170f5c52d40d1821603420c4c42f013d061603e8022830338a437a417d806e2a320baca871ab6294a0b9c1af153505c66308357167a060c610416f88da00520b0c03714a503661d480d880630ea40b04019803200c40d2818682c310a427d809e82bb13e41ee4157806e367c5e1414f974e2404546414b94ce2404592414983a63b320a2caa7006e2f12062cac512022ff203dca8f12022ea202fc07b0502031402f4137805e38947054127839a37ca04ac02d0129006e00d8d42815b006c056411b80360662086c01b197d037e00d8c4c816b006c0be409f80360de2011c01b0045016e2798f0319ae016a04ac1eb09ea161a030c97d02361b9c26989a2802b02541958015012a36745be8061071a2db418681d3063a013c56b80fb046a10942798d3306ce0ec462a813680b7158c1e44015812a0cac030809503a6013c07d823500a60db40738d9d063a0c3c1c68015016a027c56a842509e6370403c87050d021bd43538d45195e016c5b88345061e04344f484750d79027e0d9830f071a0d0421280df061e13cc04f810d15c20c0c2be823a821b0e342b3846b1bc9027e56f81eb013d02d6187838d16e62b741a08d3302661a7427a846b08c204145c88b9307a62e2a00ac02d002a02d45a886fd15a902d6016830f071a0d0405a80df89e634ca05ac07315a100561878b7315ba2d641a08d5b004e01e400a409f8ec22b7a039c0290392027a030c0950412018453c80730d1a1b841958a770682367453f8387061e08240e9831d009e014c52880e701f60db46ad82350dce049c69981331b5610f431383031a7a117c5408a7d04ba043448a4095816a025406f806f1a2e31841c081df1cd23a6407d858c81bf02d404a806114ea3a6c53f856b1a2e0e041c3830f1cd203ec5398235092e279a05ac06116c201bc53c409580c202d406f80b500de2d7c1a0802d070e0c3c04a8ad31ab61b9c37983330962356c37786bb004e13cc699823501f6013c02881c303b20da41b78b4f093634547818c43089a2da204ac341070e0c3c47e8103169e013c0148e8f03861bbc37386bb09e6027c0b386d11d0e08d470680950542308a06fc06f01bd02d653b814514fe29d42b58341070e0c3c2798acb14e6) (q (ReplayFast.packedGroup 6 0xe46d980b51ca205bc00a81490ac601b45358aa1084a0c3c05840b580720e1c1c68aa081572b4c0368a5480f701b455040398072046c1d7832b008e049403d8e9b012600540388a0b17762a6a01cc32b01260ebc1958047002a01c408d832b015600e454a40ab875e0cac02380151a2e039c63081c306ae33b461083d5092211b41c38563068a285c1db40a5874a330c25c8035069602e43ab838118421b3c25180a5025e02ac44c80b4823701b41d7832b008e024c00a41158afa049a03dc07b013700dc01c407b9d36045403d8015075e0cac023407b822a11b4195807100da345c03d8a9b153a2a54278830f01361c2462980fb14d104561a58c21161a1b3a07ec1c10ddd03a64628d1c819703dc6e2804f06da01fa061c3af071a0e2404340c1884a36ea05cc5df026d02de1d7854f0ace008203dc38d00f502c61a2829281370d14760409986921b3c6108381074600c4245409580f2009c21280eb03523434064813b18dd023e06389de803b095c00e8ded0b86393475b8280810b126c6e780850dde0d9476d40859c2e373a041c1ad092e009469b8e8d03f10116786804481030e1c484407b87162a7203ac4b506860252023c047029e3a6c2c8405b835a0d6a023c9751392016c03d804700ea2f140b98b4b071a2e7c57b8bcf068225f435f870b032d01ee5a5804700b601ec03a8b970e22159c57b8bbf061e0e1c72781c309e6059c288873318b23a1c3688e0d1786109415085f1165901ee5a5890100ea011c2b3805b00f62a14235808115ee2a5203dc075071a01d402d8e4f03862bdc0238495015a020a02dcb4b008e01d402d807b15ee2fb41c3806f154e30b4017834516761b340cb87090d3e04040288d2306d2066c66580b7020a39ca03dcb4b00b601d402389010ae62bdc0378ab100f60e1c1a0846b1dc1016e5a5804700ea02140378573011e32746b7833f00b6119c3848cb10bf205ea047caf70ae62a8423585f9070e023c1db8709196205ea047caf7068a2a82042c90100de023c57b857301720212047c1c31c9d021624a85f91a7e045439b82db01321afc0ba40838ace17e41af819681030e1c1a08e9d1d1d01d6023807517ae2f042fc8b4b1c9e2e6c0e1819d005213cc2ff873f0a2606ac19f8737009a1afc0608d0d15dd01d603a809b17e501d6023856915ee032c0428be90bf201d457d81011c9e070c04184f302f6058c399847701d101d604280470bf2032c2b4813501022d2c04c8ba5113e05ec05887330d2e31643458f0303c601d2042c0cb15ee011c2b48627120203f45a581011c9e125425480c3010a023c0c5896a810b070c2b48627092a12a406188b3113617dc04782b90a2a25ac0ad89550e66021408282150cfe23cc58040fd808e2d2c04c80c38ad217e408a409981fa013c06582bd0572026404880c3080a34e208ac495095225ea089c73b1ac503d66dd873302f5020e07a82b9056a22544558083122503d644f891d116e020c1588950811f23742e58606808f27240a780f1011e011c6b78af7019611dc6f4806f15562ad4538834101ea2cac53140f59ade11dc0658de914e2109457b8ab5070e2aac18680f118ce0e0c563856b148503ce01383ee81730d141a38aa0811f011c04780f112ea11f40798aef169604044e4830517362f0405c815f033a2cbc08280c881e711f406080fd1c21023e4ba8047029e272460b8bf701e62c2c1eb80271696023c5db40f39ade2af460b80c116962edc0f18d7f0d6606ac6e140cd8052023a05cc11501ea057a023c975004100f61a18d5b1aa63972019c68711e5008601e8013004203c40198b67008e2f5c03680391535011e5eb806d02e500ce0198bd7178a011c57b8bce808f11840238b3302662bcc07e819e808f03cc0cf403d8172008401e81cb0026024c01c801500da0e2468b80e7152a108c18780468173072c009803d004200e45b18a9701262f2c18783970846345c07380479b9a33b2021c06d152500f605c8dd50042004c0e580b902261184211804101e2011c0368a93131a372c01e8a55017e010a023c041138e2d7c186803d16d20d1c0f2403d806a0d4402380cd074a01940a3803d07fa0fac17d811a8227108c5b18bc108ca372c57780ef092a06a205cc0210846004c02080b908c2044c0028bbf061e050c5e38bbf061e02b40f2414393f62ee419f84f30ac619ca089c1cb0172005401083890846004c0368a93152a06541868db114aa23f42cc8a848173072c009802117822f2c0028b63152e042c1c784650846044c5ec84f101723b8c340872515de05c4479845102062cbc095853302a1044e5b18a97021611940788171165e04ac075872315de031c0818051111e228c1b4836f0286228432d811282e32d8c07d804f00a20db4279807f1dc62bba019c1710065072e009814f01e106c60d88b96837313cc33940ad868a0d1c5df40338126120c0658b3d06ae35846a5803309fe02b20a7c101033d030e06181fa826f177419d411780de29da047c49b1d8a373a009c08f0042004c09b8bff17e611841c4807100de2dcc5538c2d167600bc5118bf314722bdc065848317da1b341a28571076e1c2434f811715fa35140828c5d1ace27646ba41178906032c07e8cf31a46058c08b82fc826f00140098137029e069e038833882a303ac453414f9696) (ReplayFast.packedGroup 6 0x52408a813702be10946e881a2807f009c62f836f1a9a039c0e78023007e125405383d71a1a13cc37786ed0e761a3c0d18d05016e15f406c40a79a9a039c24a81b3029204545a5806587260c3468686e700ca030411a40659a1a1bb462a83d7017236b408b403f836605245a58059025600d408a848703aa125446782f907ae232a011c20f004606ba01ac19101a1008e1a8803f028e05ac032803500460524053420f9c92083a108c49507b1083e1b980471b6607dc106818d09e60c3424a8d0d0dde1b9c39d83bf18b605120fbc1f702f908360d8806b034d02a623280a88417059c6dc42078a9e15a40104073861a03e403980b0840b17e42d74203892a125c05a41db8ac20e6a0d1c5f90ac214320d0c06b0339039621581a303b6068465386e301c9020e0e3808280c313cc24a80290392059c0308c4283f31bf407c413196c22d3c0fc8b5e8127050c0d880ad1b2a05f4049813083ff06c42ab8ddb02fa050447e80ac83eb373c37786bb1699061668181848323041c0fa401181d6041c0088ee8826302b40d88191039901fe07b807e814b1d1c05240138412004a003c007026107ee183833c83f300b46a840d181a2065a0fbc06b033d07d6085811a83db0e440f641f180d602fa0c8c3990aa207241d34005800a06420f7c0051d750636002818c8143001405041e5800a11c20e8c0051829072e0028b86838300144e941bb800a265a0dcc005176506d60028c02836300145c241ab800a2c1a0d3c00517ad067e0028bc0833b00145ec4199800a280a0cbc005170506560028bf2832700145f4418b800a2fc20bec00516dd05d60028aa282e7001457d4171800a28620b7c0051435058e0028b0482c30014584415f800a2c2a0adc00515b105660028aee82af00145fa4151800a30420a5c005183105160028bd4828700145b1413b800a2cda09bc005159d04ce0028a6c825f00145a14127800a2d1208dc0051681045e0028b468213001459f40f9800a2cba069c005180903160028b00818700145d640bf800a2f2a05bc005180d02d60028ba4816300145cd40ad800a2d52055c00515c902560028bb4810f001452d4081800a2aea03dc00514f501d60028ab680e30014545406f800a2652036c0051559010e0028ab88073001454b40198ab601d200ac005008e2d8a002ce9b075e00140218901002a082402381a6802b0ebc0218901000a005403d8043075e2404036800500de0ebc0218901000a01b4038837315620d041c3801508da073c4ce81b3135600e405f82ff018a153c11b8019047501b6036801480e300541d7804312020014038807b80da2a6a038c015075e010c4808005007201b4037814907ae29bc71c809480df0c7452f401580de0ebc0218901000a074c0a4831d1ca2013c11a8add14fe0054073807907ae36cc59a8b8a80df00141d7804716cd010e01c8005075e010c104804707d9010e01c8005028a07dc00280391ca22f1200ec0f90039001600283af0086240403d80b70156021c037834700da3bf438486e91c66009c1a38071036a0202037c0050086021c05583af00f602dc48083af008e0d1c03789ff0e121ba46ad88fd14a101be24a8347075e011c00a806f1b9627fc0f78ad28157021c1c4807b016e0ebc4808347015611a4036894100e22a12055c34707120ebc023846112822d3c0378a72810f0ebc480807b015601b41d7803900e2021a055c3af008e25da054c423037501ee72883af120202a403d8d4d01ce0d1c18e80ab02360dcc00a40a99ca20ebc48080a9015a0c741c483470ac611844a08ad100da294a056c3470ac6009c71986bf0e1627fa054ce51041202a40be806d16ad02ae52e806d15b501ee1a38563061a06e2021c04300f637541d78209008e02aa03dc3af0412011c0c94043800a00e41d780b500f6011c05b8bc316be030c021842300720ebc0238b5f177e02b4187810880f7158c03d401983ea006203dc37301a600dc0588e51002a01ec1878423068a042613b8efc81a700dc728811680873754021407b806e00e403d8014816b00e41d7812701a62d7c06181d100da2a4c6ea80ad0169034e0938039095200dc058811708c2074c0a4831d00a604ac084836901a600d41a883fd066e22e446787b707c61404227848e81a700e45668563095200540368aa11c72295c535830f068a22ec0698ed8824f0ebc092ce51008d034e28180d2822f00e45b8806d154902c601c8389071a2a92055c071022d00161d780b1008e049c09280051b6600540388039015a020604083af008e00542368563076e1c243748d5b11fa02aa092c127075e02c40238db3002a158c03883af008e36cc00a8125088e00e44fd80ad177e05bc1c383b700da1c24549869f0756055c6df8ccb18122cb478681051a8a377c57641178072045a093c3af0162049c0028db3068e0ebc023801500e202041d7804702de00542b183b70e121ba46288158824f00e41d780b1008e36cc00a812700e202b2093c3af008e36cc00a8071075e011c0b78039177e0e1c05ac039036102c605880b5063a36cc6a680e71ca200540b7806d02920d1c1868037023629645278563070e1094149411b88da356c0cc86bf06ba1c2c60640b5816236cc72880150152125401c83af02920c7403680b5029602e61eb8094816b01b40b040b1806e)))) (q (q (ReplayFast.packedGroup 6 0x2c1ab819e8023056400a800f01f201e473686a50d763a6c5a681a6801f0014007812702920014011400f800a003c0088c6503a10046002801702c201e4076802b02a232bc3538397001e13cc06080111b2e075c0ce402b800a005c0b080cb01be072c6d980d3061e0e4c2798060802f23f4007c02b002e04940028095010a074424d83190056003c0a8810f019e01640e5812b01d6040c25488a4810b0014015899301b900ae002809502c203b403c802b02a232bc35086bf010a055c24c8d0c810b001404281d11b3a008e01180d6810b00140b0807901da02540158151195e30bc38d8a11029633b41ea8d55029e072a015c00502c2109406580df0396041c3b286a10d7e00a4008832b034100a624d8d0c801f003c00bcddb0021003e00280950052037c24d80cb0396072400b8127020e040c01586b70132003a015c005012a0724105831d0339003e35b86b90d5a180400780d4802f037c00280950392059c014849b0856005c04b8ceb054209240bb8e0c802f037c00280950392059c21583d5002e0f7c04b8157054203f46e7401787aa037c0028095039213cc06581cb09fa058407780fb171e055c06680850936346c0ce85f70a9e074c69a88ac801710ac0058681002e00ac6d981eb000a01ac06188f3029202fa061c0ef03d60164082813d01f60524070804f04020aa4457402b873207ac00586810056032c0a4818c805737bc082805d005632b200bc00b0e8207ac06f80cb1b6614e40e6400b91b603ec06f8cb103d61ad478180e509e20e642158db7037e002c15080e301c2005c082871700ba1a0c37b8eeb016a3aa406140e58702308424880e5187a127c12780b081cb070c07d8cb881bf032c74d81b11b6606d407280df025d039600281d1084a041c01940df9d36032c0d8806b0292069a055c0ab021103760e5806b1b3a067206cc17d046a0c3462940d78342072a068c1b70de9032e73a812481930824011403383d600cc0a940c78846387205bc00516fd02ce1ac8dae8043162c01040ab9b66046a008c01102ad029e75483430301026635f8322811f1094187839101ad001600289c9002101462798da0800b01440088139000a00440e0805113a202640e6802d07260c3c1c080311d3606c41ab80ab1a560c0411a815b1a4a02b2002c0b300220d5c0288db31d36023c1c088990062063403581f303320c0405380048167023c0288011070201ac0f9819901570d5c06f832500620572052ceef1b590146052801100a20d4c1bd839f1d3639a4246818901650296028809181f6333a028c0111bb6014474d8011028e0e04052897080a33a6c0088381011e02440c6805101ce39a400280a70286065c05581b0814f01ac0d381f9017d02465c78010811f0cac00840739d360652011ce75008d00460088e750022029c0234011816e029c0fb8e9b0022029c5d5820d0046023c6d98073028602b42b2814080e701ac05f8393005a0d0c039402391fa008a047c02300b2023c03e80f701ba031c0488def024610ac03e80f701c60ea465a82ad00ae0dbc07286af0309023e047802281830c3468940119d36004405bc37f1d32008a055c1d704690046053820d015600d41868011002a065c11a8397084e13cc0e381e31a4e3464340874c802300440358144802302ac01a8023018e0c34081842308ca0e5c279806b0e0a03e435380eb00221a8c6be40ab8046016406540a7863a008e74d802280ab17e42b081a300aa145201fc47f13e5008e011803f014e02ac05b8e77178902de011803f015602dc05383591cea2db45af830f07260dfc5d58a450aca2dc45bb84231bfa03d205bc0a706b20dfc5d58a45016e01ac5df40b7999e039c18780b700d62f0a05bc4f300d6108c1df80f10e36283a055c023007e16b4053c0a7008e07da053c0a71ca205f2053c19503260c3c1c9817309e601840a4813a807f00fc2d680a701562bcc73a806b15b902ae1bf8ccf1852070c07383591cea2eac5228c310a9e02dc0358adb01562b8205bc0f115e202ae24a839a814f00fc01185ad014e333c073837f06b239d45d58a45016e2df45c580ab172502de0358bcf153e2f72053c03f004616b405383d71852070c66780e706fe0e7c1ac8e75175629141e0845f016e03045bd8211170103060138495068633fc1b281a8816f03c45b08b6501570d0c0d240a787ae30a40e18ccf01ce0dfc1ac8a451862153c03580f10bf236b4089872080a713cc6dd87330a1900fe01f8047041a011c0c680470046029c0298015015602b2029c0a700a602fc06180ab87ae0332029c0a700a501de24d80b880a7014c035802d004e0c34058849b0dfa07240b38d0d01f21bbc373842b01f61aec33880771c19029e02380a7039a03cc00a40a783e201ac1c9830d09e6018407c806583b23b32030c425020e0482029c06b028a13cc771403f804600fc02981ab037212640a48e51014d014e02980c500c202aa029c4a9016e12540a481d31ca2013c02980e706da01940e680b90211019668686e70de60d0c19883e31b4a0192030c34300c102de24a80590292074c728812b006a013c45d80e71a1a032469e86e702363a1c084403f804635340e780e7007e06ac01383d712a60c7c376868f1a0a12440a48b4b014f04bc05c81b0807f0c34011803f018a0e4c24a84f30366) (q (ReplayFast.packedGroup 6 0xa400c800d008e01ec099800f06ae00aa007c005026600a40118019001a011c03d800f005705d405c88fd010d003e0028133084a3a6c0218019001a011c03d8039037601bc676889907020f6c68783d5001e36cc018806d01020c3c1c889f48053001401180191d36010c00680390aca01c425481ad06ae226404380250231008e002800d0072312c0ba8023067e00a40bc807080530014625817500323a6c021800d00721594023807b03b223f404380ef0172005c0998d3d01f622a2011c005189605d400c8e9b0086003401c8565008e01ec0118db300da0d0c0bc807111fa0764043891701de34f400b4023800a3a6c0218c4b02ea006400680390aca01d401181fd00e1008e002800d008e01ec47e80a9010d00660028e9b0086124424a8c4b02e9005e0e38d1a801b001400680711b3a010c00b831d06560524043817500ee04ca006c0050366365c6a681cf02ea039c006833f17a630fc0268491030e02bc18e8249011a021a006c0051a9a039c6cb8175039e005c18e80fb010e00340998d5b004e02e437684911d21005e0028e5100f5003e0028075010e26fc099400d800a021c1eb8174801302ec1d084a6800b0024639800d00d600245d58029000a2f0c004800f002d0016014800d00460014078800906a6308424886cf07aa270c57880ef00323a6c5ee401983f636b2002c029001200cc00280179c922f32002c033005200145e1800f805a00a40118399003235445ee8c65173900160198005001211fc0148023001a0d4c6108491027e005c6308bdd0386366c399867f0bcd00160048bab0056002423f802917ba001400b8bc2800b0034014802b17ba00f4004814d179a160423f8023000a04d402c803502562cc4083800f11a614b42958529117a235446882e7077100f6077811d15e1003e0118425001d00d6014800900562f740a68bcd005a008c002805903d6080423f88b101ee029c578402b805200cc01586a7006a2cc40488008806b00a4006800906fe109408387651d322bc2019cbab001100ae004847f175600a4011800d026a0164015812b1662109408387b7025100ae0148023000a003402c802b15e203bc07d820103d622c2015c0290046003409a800906fe01644e180f71786015c186807f084204a2014c00d00d6002461481c300b20014100800d021611942238023073213d40f5802908fe03c406387250e521ad4343874e805304d445e80910255008e004837f00460014014802b1d322bd2015c02900460014004800d17562f7c0158bc71c922a7c5e8402b999e039c7248bd119da0f540158e9b17c500ae1a68d54805331cc004402380d6003200cc34301a23aa200bc35301fd00360028009185239d4006801703be2e4200bc00d001239d4724802b16fa00b40148017014e00640114029801a00247248e7500562df4016802906b230a400280591d0627040198e4b02fe060c5b382011cc2013403381e709ea12d42ad840f0b3e161c276894a806700340048e75005630a401981d316cd00ce006802b001239d47248b5903da2df2015c00903be30a2014c00d001239d47248c29005600a40ef8b7c805700241ac84911842005c0068e75185200145c881dd09322d6a014c02d00120d642488c21002e003473a8e491852029c00c802303ba3674098402396ce0c7456e4017801a00246148e751c9200145b68b7316ea07746ce8b5103da2d7a006c009001a0d642488c2109fa39d41bf8e69091d00360048e7506b22eac724800506fe008c059847f1af20f042a78385001a005c5c68ed116d100360048ccf01ce30a40e1830d06c60c3c006836116da143c5bd80b716c22704399873903ce0f5433f86ff18aa017429d844b087d008e0048ccf01ce30a40e18023002e0c3c5bd8b810aa60e6a011cccf01ce30a40e18b8d03b62e5200bc4f1001230a40e18d9b0e661bfc7408b7b03d614e2008c5811185003e18783991b9216c2005c307023d00260058e510016008c004832b02f9002600780090046037c2788011002e08d42128399061a1b443738d308047005c0088009088e002c00783990656037c278802300c202ac01e813a80470c341878db30325004600480170022003c0ad8137084a041c6d980330189002600b80110046056c09b8163006a002c00783991b3a0cac0d5817309e2030434386a71cda00240f5805c8047005c01a800b001e0e640f584f500460cac0148d450c021a1402e800d00c100a608d80e90275008e00b803503de08d46a286a70016003c6ce832b036205f41868128802f05240054011863a002e00580170021002e27e800b01920042005c01100d6002c0ff800e8023002c007839900b2028427a811d11fa069c6ed80b10392067c0b381f5061a32f42198d188017002c008801780d6011c74d81b08023002c008804702da13f4007806b01250046023800b00d6004405680650469004600784f100160e64067842500d6056c05680ed00f20764630817d01b20c3401383d70e820d9c3a8868f0c023154044808b1a8a32bc0888443013a0a1c31681e48017003c0ac800b0162076400880fb020203e40a1842500f239b43538e9b034e04a41868c61033d004677580b0801705640078399000a016400a80ef002203ec02580a10402069c279816703921e545a68d190d6e108c35f81450052) (ReplayFast.packedGroup 5 0x345d58e75199e00740e18e4909e200041ca800b007a01d41878ed90055002e006801d038613c400588c30a9e3102005c00d175639d466780e7003a070c0228017001601ea022c00d1c9200740e18bab01d2000602b800100bd00ee0e9801c805703ec0434023801a0d5461084910d9e0f540068bab1386008c006809118e6021404589bf00b9008e0068ccf01ce00740e18c3d0e661ce462c8c551aaa2bac015401d9852003200bc05b142201ea003c135001a3a6c480800680270f7c00b40078136000e00180b5003a000c05a801702fa001c0b98097005e0eb41ea816f02e22ee46df81d9009e03ec206813b008a01e46048d8d0315001e00188fd0169000e00181730152067c003807309e6025c70581e10105001e0b68022800702a400b83d502fa04740ca8103033e07140b6809701561a9439080030316081c2118465097e3ba4009813b00fa008c10181ad000e374c1c78193196a00ea001c09707561bac09d842501d606540cf8097001e000c6d440ab823a06540cf8167012e1aec57581bd02ae078470540a9806e025a002c0051331029e0028ab081430014553409d800a2a6a04cc00514fd025e0028174812b00145314093800a297a046c00514b9022e0028a54811300145594087800a29aa042c00514d102060028a5880ff0014529407b800a2a0a03bc00514e901d60028a7680e3001452b406f800a2982036c005158101ae0028a8080cf001403d4065800a2aaa030c0051551017e0028aae80bb001454c405b800a29f202cc00500e9015e0028aa48097001455f4047800a2b0a021c005152900f60028aa08073001453c4035800a2ad2019c005158900c60028a8e805b0014539402b800a2a32014c0051341006e002899e803300144c24017801a005c74d8900802f33b40068037003237540c98157002e006c05a402382ae02d40068dd5032600dc00dc1ed033d006600b8ced001a3a6c48080b5032a382c0f084f3006e067c0b783ad1b7e33f4017810d0032020c0b940198206017a00bc00d005e04346768037143e31940b78195033e006401183ad1ace382c6df810503c2076447e81c7009e005c0b980fb003604ec0b28d4519f236da011cced003900666768491003200760068a1f02ae00dc0cf8c65032a05bc017810d1cd20da46ea8e4503260cfc0f4401999da003401b8a1f033e31940ca8d67020a13cc0e381d911fa013c0b980fb02763514352873b1d41005e786816904a2063a007c56500b500360028e9b0086003401c8017038e003a00bc0050052076400c8e9b0086003401c8565037601bc07d824f19720db42798175003a005c043400f800a))) (q (q (ReplayFast.packedGroup 4 0x36c403d820501310006011800b1d360044037800101250046008806100020282008c00d06b2108c1bf8e49199e004407381110e3623141868423006602241c78dba8017002c011800d00160d4c0468069008e006c02d80ef1d361b3c5738e8300960f5402e8491038e0292005c017001a002c05180891d36000405340199c92003200bc01700170064005401b8c42003200cc00d073e3a0c1bd8e9b06a600743a28409009a060c24685a7013e02441e74017802e002a008c45f00220f0200bc3d5001a0dec734800d199e039c73a84231d360e3c187801700d636f401940179d360004018832b03da0272005c9c1001900261d0809e800b091c002839f0485001605d8ce304de16ac312848108fe0024002801b003200a430580bb0082007c177800a8023008473a8021073e0e8400b8011004700ac036401180420e84011846500f6004401083a108ca0264010839f07421194000806a8043005c092802100b211940334021802e3a6c01183ad006e0082015ce9b0002012a011c01708c6008c1d0846f1cea016a011c0170c4e04940ea401787560e74006400b8aba2562000c001001a333c724801d03b202440808c73004600e403b8235011e00b2000c00d06fe007401d80010016076474c807f1b2a022a005c001001a333c08180708003) (ReplayFast.packedGroup 3 0x200ec9010001006e72b80008033002c2c44017805e0002008c063000100361d08000801700dc000c00d183600345d5800b0022015c00c803d071e0c3c000800d06fe00fc0328e9b014217e4211800d073e129c00e854f03860142008c01900020044046805f0686356c377873b1d36012c24a800d06fe00fc02a80468023108c0088081071e3a6c049800d06fe00fc04a85f91d36024c18684950ac2014a008c00d06fe3a6c1eb8011014e005c19f8d5b1b621bb401c8c550e5612fc01a40179d36029c1eb800d06fe2b9c5228043006a17e42b484bf0e421cec0bd4011804e00341bf8e9b1cea0d64522834307ae)) (q (ReplayFast.packedGroup 2 0x6c00083590042004400f803f004638fc13f812d01b60022000c00d002e006c1ac800103360052004c0091d3614f400c4015802e0122001c1250005002e005815a8027001c00a400b824a002c009800280173a6c00e400180160554000400980120002011c0bd0001005600580148043388c000401f88ba) (ReplayFast.packedGroup 1 0x3a6c000801d0006000400284311392001c00580ad004a003c0094007800a000406581b0800b001c000c0cb06fe00340028ccf002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23173 : (runProg 6 (evenMask 217) (s23173,get4 s23173 0) p23173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h52 h68 h70 h85 h94 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s23173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4432,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1197 u85 85),Z6462,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2258 108),Z7771,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u94 Z3197 94)⟩,⟨⟨Z459,Z4708,Z459,Z459⟩,⟨(R u91 Z1393 91),Z7080,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u108 Z2479 108),Z3384⟩,⟨⟨(R u94 (R u70 Z711 70) 94),Z5404,(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R u94 Z1646 94),Z7257,(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2760,Z3666⟩,⟨⟨Z920,Z6102,Z920,Z920⟩,⟨(R u101 (R u70 Z1938 70) 101),Z7460,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,Z2899,Z4096⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4516,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1223,Z6558,Z1223,Z1223⟩,Z2276,Z3260⟩,⟨⟨(R u27 Z531 27),Z5062,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1447,Z7128,Z1447,Z1447⟩,Z2585,Z3445⟩,⟨⟨Z765,Z5515,Z765,Z765⟩,⟨(R Z1735 u38 38),Z7306,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2802,Z3747⟩,⟨⟨(R u91 Z973 91),Z6166,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1988 101),Z7511,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2935 121),Z4164⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4580,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6626,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u46 (R Z2353 u38 38) 46),Z3277⟩,⟨⟨(R u68 Z602 68),Z5230,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u94 Z1547 94),Z7165,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R Z2644 u116 116),Z3545⟩,⟨⟨(R u8 Z788 8),Z5573,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1819,Z7372,Z1819,Z1819⟩,Z2839,Z3820⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6284,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2059 u72 72),Z7644,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u57 Z2955 57),Z4244⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4648,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u27 Z1372 27),Z7051,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u46 Z2437 46),Z3308⟩,⟨⟨(R Z668 u69 69),Z5328,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1591 91),Z7201,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2661 52),Z3618⟩,⟨⟨(R Z828 u72 72),Z5776,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1882 37),Z7425,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u52 Z2870 52),Z3875⟩,⟨⟨Z1148,Z6346,Z1148,Z1148⟩,⟨(R Z2168 u110 110),Z7681,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3052,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4456,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1201,Z6482,Z1201,Z1201⟩,⟨(R u108 Z2262 108),Z7788,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3211⟩,⟨⟨Z481,Z4724,Z481,Z481⟩,⟨(R u27 Z1398 27),Z7086,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u57 Z2490 57),Z3394⟩,⟨⟨Z728,Z5412,Z728,Z728⟩,⟨Z1657,Z7270,Z1657,Z1657⟩,Z2768,Z3690⟩,⟨⟨(R Z932 u66 66),Z6114,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1960 37),Z7467,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2907 u116 116),Z4112⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4532,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1234,Z6566,Z1234,Z1234⟩,(R u101 Z2316 101),Z3265⟩,⟨⟨(R u91 Z555 91),Z5096,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1528 94),Z7135,(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R Z2590 u116 116),Z3463⟩,⟨⟨Z771,Z5536,Z771,Z771⟩,⟨(R Z1762 u66 66),Z7317,(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2807,Z3757⟩,⟨⟨Z985,Z6186,Z985,Z985⟩,⟨(R u101 Z1998 101),Z7528,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2940 121),Z4180⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z4596,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1307,Z6704,Z1307,Z1307⟩,Z2388,Z3281⟩,⟨⟨(R u68 Z608 68),Z5262,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u27 Z1558 27),Z7173,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 Z2649 52),Z3569⟩,⟨⟨(R u8 Z797 8),Z5577,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u108 Z1846 108),Z7389,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2855,Z3825⟩,⟨⟨(R u21 Z1102 21),Z6310,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2063 u72 72),Z7651,(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u121 Z2976 121),Z4280⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4664,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1380 91),Z7056,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2444,Z3313⟩,⟨⟨Z672,Z5334,Z672,Z672⟩,⟨(R u91 Z1598 91),Z7212,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2665 52),Z3633⟩,⟨⟨(R u65 Z859 65),Z5785,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1889 101),Z7432,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2874,Z3881⟩,⟨⟨(R u21 Z1160 21),Z6364,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2195 u44 44),Z7733,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R Z3100 u116 116),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4476,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u8 Z1207 8),Z6490,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2266 108),Z7810,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3239⟩,⟨⟨(R Z506 u66 66),Z4931,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1404 27),Z7093,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2541,Z3432⟩,⟨⟨Z749,Z5428,Z749,Z749⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7293,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2777 u38 38),Z3716⟩,⟨⟨Z936,Z6134,Z936,Z936⟩,⟨(R u37 Z1970 37),Z7486,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2911 u116 116),Z4128⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4548,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1242,Z6590,Z1242,Z1242⟩,(R u46 Z2332 46),Z3269⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z5108,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u94 Z1537 94),Z7142,(R u94 Z1537 94),(R u94 Z1537 94)⟩,Z2594,Z3496⟩,⟨⟨Z775,Z5546,Z775,Z775⟩,⟨Z1787,Z7338,Z1787,Z1787⟩,Z2813,Z3799⟩,⟨⟨(R u68 Z1021 68),Z6234,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u8 Z2029 8),Z7541,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u121 Z2944 121),Z4212⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),Z4612,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72)⟩,⟨(R u94 Z1344 94),Z7038,(R u94 Z1344 94),(R u94 Z1344 94)⟩,Z2406,Z3295⟩,⟨⟨Z621,Z5293,Z621,Z621⟩,⟨(R u27 Z1565 27),Z7188,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u52 Z2653 52),Z3575⟩,⟨⟨Z810,Z5648,Z810,Z810⟩,⟨(R u108 (R u68 Z1853 68) 108),Z7401,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,(R u52 Z2860 52),Z3854⟩,⟨⟨Z1134,Z6318,Z1134,Z1134⟩,⟨(R u121 Z2100 121),Z7658,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3003 27) 57),Z4300⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4679,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1384 91),Z7067,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2460 u44 44),Z3317⟩,⟨⟨Z698,Z5339,Z698,Z698⟩,⟨(R Z1627 u30 30),Z7233,(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u37 Z2703 37),Z3641⟩,⟨⟨Z898,Z5843,Z898,Z898⟩,⟨(R u101 Z1894 101),Z7448,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u52 Z2878 52),Z3886⟩,⟨⟨Z1181,Z6384,Z1181,Z1181⟩,⟨Z2222,Z7743,Z2222,Z2222⟩,(R u121 Z3143 121),Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1212,Z6538,Z1212,Z1212⟩,⟨(R u108 Z2270 108),Z7817,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3246⟩,⟨⟨(R Z511 u66 66),Z5042,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1425 91),Z7113,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u52 Z2557 52),Z3437⟩,⟨⟨Z758,Z5468,Z758,Z758⟩,⟨Z1712,Z7299,Z1712,Z1712⟩,Z2790,Z3724⟩,⟨⟨(R u91 Z964 91),Z6150,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1974 37),Z7503,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2930 121),Z4144⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4564,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1252 u72 72),Z6618,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u46 Z2345 46),Z3273⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z5215,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u94 Z1541 94),Z7149,(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2632,Z3522⟩,⟨⟨Z783,Z5550,Z783,Z783⟩,⟨Z1814,Z7357,Z1814,Z1814⟩,Z2829,Z3814⟩,⟨⟨(R Z1037 u116 116),Z6254,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2045,Z7558,Z2045,Z2045⟩,(R u57 Z2949 57),Z4228⟩⟩,⟨⟨⟨Z300,Z4628,Z300,Z300⟩,⟨(R u94 Z1351 94),Z7044,(R u94 Z1351 94),(R u94 Z1351 94)⟩,Z2429,Z3299⟩,⟨⟨Z647,Z5301,Z647,Z647⟩,⟨(R u91 Z1584 91),Z7194,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 Z2657 52),Z3613⟩,⟨⟨Z822,Z5749,Z822,Z822⟩,⟨(R u108 (R u68 Z1862 68) 108),Z7408,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,(R u52 Z2865 52),Z3863⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),Z6338,(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨(R Z2141 u44 44),Z7665,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 (R u91 Z3029 91) 121),Z4332⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4692,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1389 91),Z7073,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2469,Z3337⟩,⟨⟨(R u94 Z703 94),Z5379,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1632 u30 30),Z7248,(R Z1632 u30 30),(R Z1632 u30 30)⟩,(R u101 Z2738 101),Z3649⟩,⟨⟨Z910,Z5857,Z910,Z910⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7453,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2889,Z4080⟩,⟨⟨Z1193,Z6454,Z1193,Z1193⟩,⟨(R u108 Z2254 108),Z7760,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u46 Z3172 46),Z4412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4444,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1198 u85 85),Z6464,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2259 108),Z7773,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u94 Z3199 94)⟩,⟨⟨Z471,Z4712,Z471,Z471⟩,⟨(R u27 Z1395 27),Z7081,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u108 Z2480 108),Z3385⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z5405,(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨(R u94 Z1647 94),Z7262,(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2762,Z3668⟩,⟨⟨Z922,Z6106,Z922,Z922⟩,⟨(R u101 (R u70 Z1941 70) 101),Z7463,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,Z2900,Z4100⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4520,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1228,Z6560,Z1228,Z1228⟩,(R u46 (R u37 Z2278 37) 46),Z3262⟩,⟨⟨(R u91 Z544 91),Z5066,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1470 u30 30),Z7129,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2587,Z3446⟩,⟨⟨Z766,Z5516,Z766,Z766⟩,⟨(R Z1737 u38 38),Z7308,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2803,Z3749⟩,⟨⟨(R u91 Z977 91),Z6174,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1995 101),Z7522,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2936 121),Z4168⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4584,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6678,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u46 (R Z2354 u38 38) 46),Z3278⟩,⟨⟨(R u108 Z604 108),Z5231,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 Z1548 94),Z7166,(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R Z2645 u116 116),Z3563⟩,⟨⟨(R u8 Z794 8),Z5574,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u52 Z1821 52),Z7374,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2841,Z3821⟩,⟨⟨Z1095,Z6294,Z1095,Z1095⟩,⟨(R Z2060 u72 72),Z7647,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u57 Z2956 57),Z4248⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4652,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u27 Z1377 27),Z7052,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u46 Z2438 46),Z3309⟩,⟨⟨(R Z669 u69 69),Z5329,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1592 91),Z7205,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2662 52),Z3619⟩,⟨⟨(R Z829 u72 72),Z5779,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1883 37),Z7426,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u52 Z2871 52),Z3876⟩,⟨⟨(R u21 Z1151 21),Z6354,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2170,Z7685,Z2170,Z2170⟩,(R Z3075 u44 44),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4460,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1203,Z6484,Z1203,Z1203⟩,⟨(R u108 Z2263 108),Z7789,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3219⟩,⟨⟨Z484,Z4728,Z484,Z484⟩,⟨(R u27 Z1399 27),Z7087,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 Z2516 121),Z3395⟩,⟨⟨Z733,Z5421,Z733,Z733⟩,⟨Z1659,Z7271,Z1659,Z1659⟩,Z2771,Z3691⟩,⟨⟨(R Z933 u66 66),Z6122,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1961 37),Z7480,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2908 u116 116),Z4116⟩⟩,⟨⟨⟨Z88,Z4536,Z88,Z88⟩,⟨Z1236,Z6568,Z1236,Z1236⟩,(R u101 Z2317 101),Z3266⟩,⟨⟨(R u91 Z557 91),Z5098,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1529 94),Z7136,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R Z2591 u116 116),Z3488⟩,⟨⟨Z772,Z5537,Z772,Z772⟩,⟨Z1765,Z7318,Z1765,Z1765⟩,Z2808,Z3763⟩,⟨⟨Z989,Z6188,Z989,Z989⟩,⟨(R u101 Z1999 101),Z7529,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2941 121),Z4184⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4600,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R Z1329 u30 30),Z6706,(R Z1329 u30 30),(R Z1329 u30 30)⟩,Z2392,Z3282⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z5278,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u27 Z1559 27),Z7176,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2650 52),Z3570⟩,⟨⟨Z804,Z5578,Z804,Z804⟩,⟨(R u68 Z1848 68),Z7390,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2856,Z3830⟩,⟨⟨Z1108,Z6312,Z1108,Z1108⟩,⟨(R u57 Z2067 57),Z7652,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2978 121),Z4288⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4668,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u91 Z1381 91),Z7058,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u46 Z2449 46),Z3314⟩,⟨⟨(R u46 Z675 46),Z5335,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1603,Z7213,Z1603,Z1603⟩,(R u52 Z2666 52),Z3635⟩,⟨⟨(R Z878 u85 85),Z5803,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1890 101),Z7433,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2875,Z3882⟩,⟨⟨(R u21 Z1164 21),Z6366,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2198 108),Z7736,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3105,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4480,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1208,Z6492,Z1208,Z1208⟩,⟨(R u108 Z2267 108),Z7811,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3240⟩,⟨⟨(R Z507 u66 66),Z4938,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1421 91),Z7108,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 Z2544 52),Z3433⟩,⟨⟨Z752,Z5439,Z752,Z752⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7295,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2778 u38 38),Z3718⟩,⟨⟨(R u27 Z941 27),Z6136,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1971 37),Z7487,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2917 57),Z4132⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4552,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1245,Z6598,Z1245,Z1245⟩,(R u46 Z2335 46),Z3270⟩,⟨⟨(R Z588 u44 44),Z5179,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1538 94),Z7143,(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u52 Z2598 52),Z3517⟩,⟨⟨Z776,Z5547,Z776,Z776⟩,⟨Z1788,Z7340,Z1788,Z1788⟩,Z2815,Z3810⟩,⟨⟨(R u68 Z1027 68),Z6236,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u8 Z2030 8),Z7543,(R u8 Z2030 8),(R u8 Z2030 8)⟩,(R u121 Z2945 121),Z4216⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),Z4616,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72)⟩,⟨(R u94 Z1345 94),Z7039,(R u94 Z1345 94),(R u94 Z1345 94)⟩,Z2414,Z3296⟩,⟨⟨Z637,Z5294,Z637,Z637⟩,⟨(R u27 Z1570 27),Z7190,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 Z2654 52),Z3578⟩,⟨⟨Z813,Z5738,Z813,Z813⟩,⟨(R u108 Z1855 108),Z7402,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2861,Z3858⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),Z6320,(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,⟨(R u121 Z2106 121),Z7659,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3012 27) 57),Z4304⟩⟩,⟨⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),Z4680,(R u8 (R (R Z374 u4 4) u6 6) 8),(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨(R u91 Z1385 91),Z7068,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u108 Z2466 108),Z3326⟩,⟨⟨(R u70 Z699 70),Z5376,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R Z1629 u30 30),Z7235,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u37 (R u21 Z2710 21) 37),Z3642⟩,⟨⟨Z901,Z5847,Z901,Z901⟩,⟨(R u101 Z1895 101),Z7450,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2879,Z4052⟩,⟨⟨Z1182,Z6390,Z1182,Z1182⟩,⟨(R u108 Z2251 108),Z7745,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3144 121),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1215 8),Z6540,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2271 108),Z7846,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3247⟩,⟨⟨Z512,Z5043,Z512,Z512⟩,⟨(R u91 Z1427 91),Z7115,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2560,Z3439⟩,⟨⟨Z759,Z5495,Z759,Z759⟩,⟨Z1726,Z7302,Z1726,Z1726⟩,Z2792,Z3742⟩,⟨⟨(R u91 Z967 91),Z6158,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1985 101),Z7504,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2931 121),Z4148⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4568,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1253 u72 72),Z6620,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u46 Z2348 46),Z3274⟩,⟨⟨(R u68 Z593 68),Z5216,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u94 Z1543 94),Z7150,(R u94 Z1543 94),(R u94 Z1543 94)⟩,Z2639,Z3524⟩,⟨⟨Z784,Z5566,Z784,Z784⟩,⟨Z1815,Z7359,Z1815,Z1815⟩,Z2830,Z3816⟩,⟨⟨(R u21 Z1044 21),Z6256,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2049,Z7564,Z2049,Z2049⟩,(R u57 Z2951 57),Z4232⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4636,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1357,Z7045,Z1357,Z1357⟩,Z2430,Z3300⟩,⟨⟨Z648,Z5303,Z648,Z648⟩,⟨(R u91 Z1585 91),Z7197,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u52 Z2658 52),Z3614⟩,⟨⟨(R Z824 u72 72),Z5755,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 Z1878 37),Z7409,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u52 Z2866 52),Z3864⟩,⟨⟨(R u94 Z1139 94),Z6340,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u108 Z2145 108),Z7666,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4336⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4696,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1390 91),Z7074,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2470,Z3339⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z5384,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R u94 Z1636 94),Z7249,(R u94 Z1636 94),(R u94 Z1636 94)⟩,(R u101 Z2740 101),Z3661⟩,⟨⟨Z911,Z5858,Z911,Z911⟩,⟨(R u101 Z1932 101),Z7456,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2893,Z4084⟩,⟨⟨Z1194,Z6456,Z1194,Z1194⟩,⟨(R u108 Z2255 108),Z7761,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3180 u30 30),Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4448,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1199,Z6474,Z1199,Z1199⟩,⟨(R u108 Z2260 108),Z7774,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u94 Z3202 94)⟩,⟨⟨Z472,Z4716,Z472,Z472⟩,⟨(R u27 Z1396 27),Z7083,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2481,Z3386⟩,⟨⟨Z724,Z5408,Z724,Z724⟩,⟨(R u94 Z1648 94),Z7267,(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2764,Z3670⟩,⟨⟨Z924,Z6110,Z924,Z924⟩,⟨Z1958,Z7465,Z1958,Z1958⟩,Z2901,Z4104⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4524,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1231,Z6562,Z1231,Z1231⟩,(R u46 (R u37 Z2285 37) 46),Z3263⟩,⟨⟨(R u91 Z550 91),Z5067,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1499 u85 85),Z7132,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2588 u116 116),Z3447⟩,⟨⟨Z768,Z5529,Z768,Z768⟩,⟨(R Z1760 u66 66),Z7310,(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2804,Z3752⟩,⟨⟨(R u91 Z979 91),Z6178,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1996 101),Z7523,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2938 121),Z4172⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z4588,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6680,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u46 (R Z2355 u38 38) 46),Z3279⟩,⟨⟨(R u68 Z605 68),Z5234,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u94 Z1549 94),Z7170,(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2646,Z3564⟩,⟨⟨(R u8 Z795 8),Z5575,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u52 Z1824 52),Z7375,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2850,Z3823⟩,⟨⟨(R u21 Z1096 21),Z6302,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2061 u72 72),Z7649,(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u121 Z2974 121),Z4272⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4656,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u91 Z1378 91),Z7053,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u46 Z2439 46),Z3310⟩,⟨⟨(R Z670 u69 69),Z5330,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1596 91),Z7207,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2663 52),Z3620⟩,⟨⟨Z830,Z5780,Z830,Z830⟩,⟨(R u37 Z1885 37),Z7429,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u52 Z2872 52),Z3879⟩,⟨⟨(R u21 Z1152 21),Z6356,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2193 u44 44),Z7686,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u108 Z3090 108),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4464,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u8 Z1204 8),Z6486,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2264 108),Z7794,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3233⟩,⟨⟨Z485,Z4732,Z485,Z485⟩,⟨(R u27 Z1400 27),Z7090,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2519 121),Z3397⟩,⟨⟨Z735,Z5425,Z735,Z735⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7284,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2774 u38 38),Z3694⟩,⟨⟨(R Z934 u66 66),Z6124,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1962 37),Z7481,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2909,Z4120⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4540,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1238,Z6570,Z1238,Z1238⟩,(R u101 Z2322 101),Z3267⟩,⟨⟨(R u91 Z558 91),Z5100,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1531 94),Z7137,(R u94 Z1531 94),(R u94 Z1531 94)⟩,Z2592,Z3491⟩,⟨⟨Z773,Z5544,Z773,Z773⟩,⟨Z1773,Z7333,Z1773,Z1773⟩,Z2810,Z3764⟩,⟨⟨(R u52 Z1002 52),Z6222,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z2000 101),Z7531,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2942 121),Z4188⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4604,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R Z1330 u30 30),Z6708,(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2398,Z3283⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z5279,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1560 27),Z7178,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2651 52),Z3572⟩,⟨⟨Z806,Z5579,Z806,Z806⟩,⟨(R u108 Z1849 108),Z7395,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2858,Z3835⟩,⟨⟨(R u94 Z1132 94),Z6314,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u121 Z2093 121),Z7655,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2980 121),Z4292⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4672,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u91 Z1382 91),Z7060,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u46 Z2450 46),Z3315⟩,⟨⟨(R u46 Z678 46),Z5337,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1606,Z7228,Z1606,Z1606⟩,(R u52 Z2667 52),Z3637⟩,⟨⟨Z883,Z5829,Z883,Z883⟩,⟨(R u101 Z1891 101),Z7444,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u52 Z2876 52),Z3883⟩,⟨⟨Z1173,Z6368,Z1173,Z1173⟩,⟨(R u108 Z2201 108),Z7738,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z3106 57),Z4384⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4488,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u8 Z1209 8),Z6534,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2268 108),Z7815,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3241⟩,⟨⟨(R Z509 u66 66),Z4962,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1422 91),Z7109,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2553 52),Z3434⟩,⟨⟨Z754,Z5454,Z754,Z754⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7297,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2779 u38 38),Z3719⟩,⟨⟨(R u27 Z945 27),Z6138,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1972 37),Z7488,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2918 57),Z4135⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4556,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1248 u72 72),Z6610,(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u46 Z2336 46),Z3271⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z5183,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u94 Z1539 94),Z7144,(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u52 Z2600 52),Z3519⟩,⟨⟨Z777,Z5548,Z777,Z777⟩,⟨Z1812,Z7342,Z1812,Z1812⟩,Z2824,Z3811⟩,⟨⟨(R u68 Z1029 68),Z6246,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u8 Z2031 8),Z7544,(R u8 Z2031 8),(R u8 Z2031 8)⟩,Z2946,Z4220⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z4620,(R (R u70 (R Z297 u69 69) 70) u72 72),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨Z1347,Z7041,Z1347,Z1347⟩,Z2418,Z3297⟩,⟨⟨(R Z640 u5 5),Z5297,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1571 27),Z7192,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u52 Z2655 52),Z3579⟩,⟨⟨Z816,Z5739,Z816,Z816⟩,⟨(R u68 Z1857 68),Z7403,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2862,Z3860⟩,⟨⟨(R u94 Z1136 94),Z6329,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2117,Z7662,Z2117,Z2117⟩,(R u57 (R u27 Z3014 27) 57),Z4308⟩⟩,⟨⟨⟨(R u8 (R (R Z375 u4 4) u6 6) 8),Z4684,(R u8 (R (R Z375 u4 4) u6 6) 8),(R u8 (R (R Z375 u4 4) u6 6) 8)⟩,⟨(R u91 Z1387 91),Z7070,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2467 108),Z3327⟩,⟨⟨(R u94 Z700 94),Z5377,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R Z1630 u30 30),Z7236,(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u37 (R u21 Z2716 21) 37),Z3644⟩,⟨⟨Z906,Z5853,Z906,Z906⟩,⟨(R u101 Z1898 101),Z7451,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2887,Z4056⟩,⟨⟨Z1183,Z6392,Z1183,Z1183⟩,⟨(R u108 Z2252 108),Z7746,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3155,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4504,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z1218 8),Z6550,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u108 Z2274 108),Z3258⟩,⟨⟨(R u27 Z518 27),Z5047,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),Z7116,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2574,Z3441⟩,⟨⟨Z761,Z5504,Z761,Z761⟩,⟨(R Z1733 u38 38),Z7304,(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2794,Z3743⟩,⟨⟨(R u91 Z970 91),Z6160,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1986 101),Z7507,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2932 121),Z4152⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4572,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6622,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u46 (R Z2350 u38 38) 46),Z3275⟩,⟨⟨(R u68 Z596 68),Z5228,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u94 Z1544 94),Z7151,(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R Z2641 u116 116),Z3525⟩,⟨⟨(R u8 Z785 8),Z5567,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1817,Z7360,Z1817,Z1817⟩,Z2836,Z3817⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6262,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2054,Z7565,Z2054,Z2054⟩,(R u57 Z2952 57),Z4236⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4640,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1363 27),Z7048,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2432,Z3301⟩,⟨⟨(R Z665 u69 69),Z5313,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1586 91),Z7199,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 Z2659 52),Z3615⟩,⟨⟨(R Z825 u72 72),Z5774,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 Z1879 37),Z7410,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2868,Z3866⟩,⟨⟨(R u70 Z1140 70),Z6342,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u108 Z2157 108),Z7679,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 (R u91 Z3040 91) 121),Z4344⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4700,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1391 91),Z7077,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2471,Z3341⟩,⟨⟨(R u70 Z708 70),Z5399,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1642,Z7254,Z1642,Z1642⟩,Z2753,Z3663⟩,⟨⟨Z913,Z5863,Z913,Z913⟩,⟨(R u101 Z1934 101),Z7458,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2894,Z4088⟩,⟨⟨(R Z1195 u85 85),Z6458,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2256 108),Z7766,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u94 Z3188 94),Z4420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4452,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1200 u85 85),Z6476,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2261 108),Z7775,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3205 u110 110)⟩,⟨⟨Z475,Z4720,Z475,Z475⟩,⟨(R u27 Z1397 27),Z7085,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2485 u110 110),Z3390⟩,⟨⟨Z726,Z5409,Z726,Z726⟩,⟨Z1651,Z7269,Z1651,Z1651⟩,Z2766,Z3689⟩,⟨⟨(R Z930 u66 66),Z6112,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1959 37),Z7466,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2905,Z4108⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4528,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1232,Z6564,Z1232,Z1232⟩,(R u37 Z2291 37),Z3264⟩,⟨⟨(R u91 Z554 91),Z5069,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1527 94),Z7134,(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R Z2589 u116 116),Z3449⟩,⟨⟨Z770,Z5532,Z770,Z770⟩,⟨(R Z1761 u66 66),Z7312,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2806,Z3756⟩,⟨⟨(R u91 Z980 91),Z6180,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1997 101),Z7526,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2939 121),Z4176⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4592,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6702,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2382,Z3280⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z5241,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u27 Z1554 27),Z7171,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2648 52),Z3566⟩,⟨⟨Z796,Z5576,Z796,Z796⟩,⟨(R u52 Z1830 52),Z7376,(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2853,Z3824⟩,⟨⟨(R u21 Z1099 21),Z6304,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2062 u72 72),Z7650,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u121 Z2975 121),Z4276⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4660,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u91 Z1379 91),Z7054,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2443,Z3312⟩,⟨⟨Z671,Z5331,Z671,Z671⟩,⟨(R u91 Z1597 91),Z7210,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 Z2664 52),Z3632⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5783,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7431,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2873,Z3880⟩,⟨⟨Z1158,Z6362,Z1158,Z1158⟩,⟨(R Z2194 u44 44),Z7687,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u108 Z3097 108),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1206,Z6488,Z1206,Z1206⟩,⟨(R u108 Z2265 108),Z7809,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3234⟩,⟨⟨Z492,Z4904,Z492,Z492⟩,⟨(R u27 Z1401 27),Z7092,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2529 121),Z3417⟩,⟨⟨Z739,Z5426,Z739,Z739⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7290,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2776 u38 38),Z3713⟩,⟨⟨(R Z935 u66 66),Z6130,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1969 37),Z7482,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2910 u116 116),Z4124⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4544,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1240,Z6572,Z1240,Z1240⟩,(R Z2325 u110 110),Z3268⟩,⟨⟨Z565,Z5104,Z565,Z565⟩,⟨(R u94 Z1534 94),Z7140,(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R Z2593 u116 116),Z3495⟩,⟨⟨Z774,Z5545,Z774,Z774⟩,⟨Z1786,Z7335,Z1786,Z1786⟩,Z2811,Z3793⟩,⟨⟨(R u68 Z1018 68),Z6224,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2011,Z7536,Z2011,Z2011⟩,(R u121 Z2943 121),Z4200⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),Z4608,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72)⟩,⟨Z1331,Z7037,Z1331,Z1331⟩,Z2404,Z3284⟩,⟨⟨Z618,Z5292,Z618,Z618⟩,⟨(R u27 Z1564 27),Z7180,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u52 Z2652 52),Z3574⟩,⟨⟨Z807,Z5580,Z807,Z807⟩,⟨(R u68 Z1851 68),Z7399,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2859,Z3841⟩,⟨⟨(R u70 Z1133 70),Z6316,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u121 Z2096 121),Z7657,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2981 121),Z4296⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4676,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1383 91),Z7065,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u46 Z2451 46),Z3316⟩,⟨⟨(R u46 Z684 46),Z5338,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1626,Z7230,Z1626,Z1626⟩,(R u52 Z2670 52),Z3639⟩,⟨⟨Z896,Z5839,Z896,Z896⟩,⟨(R u101 Z1892 101),Z7445,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u52 Z2877 52),Z3885⟩,⟨⟨Z1180,Z6370,Z1180,Z1180⟩,⟨(R u108 Z2205 108),Z7739,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z3112 57),Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4492,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1211 8),Z6536,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u108 Z2269 108),Z7816,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3245⟩,⟨⟨(R Z510 u66 66),Z5006,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1424 91),Z7110,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2554 52),Z3436⟩,⟨⟨Z755,Z5467,Z755,Z755⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7298,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2783,Z3722⟩,⟨⟨(R u27 Z954 27),Z6140,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1973 37),Z7502,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2929 57),Z4136⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4560,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1250 u72 72),Z6612,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u46 Z2341 46),Z3272⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5188,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u94 Z1540 94),Z7147,(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R u52 Z2604 52),Z3521⟩,⟨⟨(R u8 Z782 8),Z5549,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1813,Z7354,Z1813,Z1813⟩,Z2827,Z3813⟩,⟨⟨(R u68 Z1032 68),Z6248,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R Z2032 u38 38),Z7545,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 Z2947 57),Z4227⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z4624,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R u94 Z1350 94),Z7043,(R u94 Z1350 94),(R u94 Z1350 94)⟩,Z2427,Z3298⟩,⟨⟨Z645,Z5300,Z645,Z645⟩,⟨(R u91 Z1580 91),Z7193,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2656 52),Z3593⟩,⟨⟨Z819,Z5743,Z819,Z819⟩,⟨(R u108 (R u68 Z1859 68) 108),Z7406,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,Z2863,Z3861⟩,⟨⟨(R u70 Z1137 70),Z6331,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u46 Z2135 46),Z7664,(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R u57 (R u27 Z3015 27) 57),Z4312⟩⟩,⟨⟨⟨Z406,Z4688,Z406,Z406⟩,⟨(R u91 Z1388 91),Z7072,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u108 Z2468 108),Z3331⟩,⟨⟨(R u70 Z702 70),Z5378,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1631,Z7237,Z1631,Z1631⟩,(R u101 Z2729 101),Z3645⟩,⟨⟨Z908,Z5854,Z908,Z908⟩,⟨(R u101 Z1899 101),Z7452,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2888,Z4068⟩,⟨⟨Z1184,Z6394,Z1184,Z1184⟩,⟨(R u108 Z2253 108),Z7747,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3158,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1221 8),Z6552,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u108 Z2275 108),Z3259⟩,⟨⟨(R u27 Z522 27),Z5052,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),Z7117,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2577,Z3443⟩,⟨⟨Z764,Z5511,Z764,Z764⟩,⟨(R Z1734 u38 38),Z7305,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2800,Z3746⟩,⟨⟨(R u91 Z971 91),Z6162,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1987 101),Z7509,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2934 121),Z4156⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4576,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6624,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u46 (R Z2351 u38 38) 46),Z3276⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z5229,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u94 Z1546 94),Z7164,(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R Z2642 u116 116),Z3539⟩,⟨⟨(R u8 Z786 8),Z5572,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1818,Z7362,Z1818,Z1818⟩,Z2837,Z3818⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6282,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2058,Z7643,Z2058,Z2058⟩,(R u57 Z2953 57),Z4240⟩⟩,⟨⟨⟨Z343,Z4644,Z343,Z343⟩,⟨(R u27 Z1365 27),Z7050,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2435,Z3307⟩,⟨⟨(R Z666 u69 69),Z5327,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1590 91),Z7200,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 Z2660 52),Z3616⟩,⟨⟨(R Z827 u72 72),Z5775,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1880 37),Z7424,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2869,Z3868⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),Z6344,(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨(R u108 Z2158 108),Z7680,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 (R u91 Z3041 91) 121),Z4348⟩⟩,⟨⟨⟨Z455,Z4704,Z455,Z455⟩,⟨(R u91 Z1392 91),Z7079,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u108 Z2478 108),Z3382⟩,⟨⟨(R u94 Z709 94),Z5403,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1644 94),Z7255,(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2755,Z3665⟩,⟨⟨Z916,Z5865,Z916,Z916⟩,⟨(R u101 (R u70 Z1935 70) 101),Z7459,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,Z2895,Z4092⟩,⟨⟨(R Z1196 u85 85),Z6460,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2257 108),Z7767,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u94 Z3193 94),Z4428⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23173 ok23173)
