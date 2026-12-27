import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s22204 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837755302262030364) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 9395896332) (lf 97318121824393) (lf 97318121824393)) (lf 15906611405) (lf 114852565098911132447113276)) (node (node (lf 92919001325703) (lf 837755296490553372) (lf 92919001325703) (lf 92919001325703)) (node (lf 864788446912512144) (lf 8117459186528457113620) (lf 864788446912512144) (lf 864788446912512144)) (lf 136354475983060) (lf 3318163)) (node (node (lf 117108525670547) (lf 837768490630152236) (lf 117108525670547) (lf 117108525670547)) (node (lf 1126004372998078618) (lf 17180917840) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 140752589668572) (lf 3162463)) (node (node (lf 103914386186381) (lf 107764152664132) (lf 103914386186381) (lf 103914386186381)) (lf 106115557171377) (lf 909361) (lf 105564391694400))) (node (node (node (lf 1204359) (lf 123156577779808) (lf 1204359) (lf 1204359)) (node (lf 1342130966965354530) (lf 7305757406889440149516) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 16040714383) (lf 139104127525053)) (node (node (lf 147337511141389) (lf 1026937273742688284) (lf 147337511141389) (lf 147337511141389)) (node (lf 134702859460757) (lf 999883785980477466) (lf 134702859460757) (lf 134702859460757)) (lf 14698569883) (lf 3424537)) (node (node (lf 14429659287) (lf 1135033561612517422) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311917) (lf 8707854084876131860516) (lf 68723839311917) (lf 68723839311917)) (lf 1099008066820260004) (lf 3539325)) (node (node (lf 122606218076311) (lf 103363220307976) (lf 122606218076311) (lf 122606218076311)) (lf 1613893) (lf 2056419) (lf 136351522578484))) (node (node (node (lf 4630618117) (lf 136351925272634) (lf 4630618117) (lf 4630618117)) (node (lf 33538124849165) (lf 666610815545278478) (lf 33538124849165) (lf 33538124849165)) (lf 121510330785989) (lf 9445881521099734106302)) (node (node (lf 6420178585566483398790) (lf 1144001175226777630) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466519) (lf 108863462883376) (lf 1466519) (lf 1466519)) (lf 139103322218653) (lf 3309867)) (node (node (lf 828746454143238280) (lf 16644882660) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1135012671898730676) (lf 1062957271447371844) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 16040960235) (lf 15436636304)) (node (node (lf 15235080355) (lf 8191237149027105013768) (lf 15235080355) (lf 15235080355)) (lf 5436399685) (lf 16443547861) (lf 136353670520916))) (node (node (node (lf 4764803079) (lf 7895918118056491204636) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176731410598) (lf 8117261028144852451348) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14967038103) (lf 141304358969569)) (node (node (lf 10134659219) (lf 1135009371954053178) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 13153992772) (lf 16711688377) (lf 16711688377)) (lf 140202699612375) (lf 3227973)) (node (node (lf 8043618171440365453450) (lf 12013830180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12819325103) (lf 1957999) (lf 1008892087766876188)) (node (node (lf 1026913085091496068) (lf 9445804897225986129928) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1794253) (lf 16980599019) (lf 138553767059580)))) (node (node (node (node (lf 286727) (lf 1008892088102420508) (lf 286727) (lf 286727)) (node (lf 101716705222793) (lf 130851279847436) (lf 101716705222793) (lf 101716705222793)) (lf 5436465167) (lf 141304224768189)) (node (node (lf 6198790635083801870468) (lf 1008892084880769052) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1482931) (lf 90170288537626) (lf 1482931) (lf 1482931)) (lf 136354475966616) (lf 3244301)) (node (node (lf 117110136348821) (lf 136351924568108) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738222026781) (lf 140752253354076) (lf 35738222026781) (lf 35738222026781)) (lf 15772475619) (lf 3244397)) (node (node (lf 121506572181645) (lf 76974940848136) (lf 121506572181645) (lf 121506572181645)) (lf 869299194305118384) (lf 8657936465) (lf 16644595880))) (node (node (node (lf 1335435) (lf 98965710602284) (lf 1335435) (lf 1335435)) (node (lf 3288702989) (lf 8117450174931155845132) (lf 3288702989) (lf 3288702989)) (lf 14698586323) (lf 9335178535360133824700)) (node (node (lf 7526974222789667537028) (lf 1117015863359963164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857885867424759956) (lf 96768029491236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 51133398294557) (lf 3277083)) (node (node (lf 14429708439) (lf 1135033562015170612) (lf 14429708439) (lf 14429708439)) (node (lf 68723570810909) (lf 8117450194722365145136) (lf 68723570810909) (lf 68723570810909)) (lf 1099008066820014244) (lf 85771571781660)) (node (node (lf 122606218043535) (lf 120955406614536) (lf 122606218043535) (lf 122606218043535)) (lf 954875284410613892) (lf 1859763) (lf 136351925231674))) (node (node (node (lf 9463472261) (lf 1135023663994601556) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 103363622961166) (lf 1433647) (lf 1433647)) (lf 14832803989) (lf 2105473)) (node (node (lf 7600842271574514024582) (lf 116559507521580) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1368215) (lf 129754184122416) (lf 1368215) (lf 1368215)) (lf 9298167940976811344028) (lf 3424565)) (node (node (lf 10404368998033204142098) (lf 98415418146824) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592315) (lf 990900775847329862) (lf 4362592315) (lf 4362592315)) (lf 16846282987) (lf 954870333587488792)) (node (node (lf 1315079681447600162) (lf 8707754990291166740488) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 5436399625) (lf 974935) (lf 1144031962425442390))) (node (node (node (lf 11208302727) (lf 783718704608559132) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 107762072190996) (lf 1450033) (lf 1450033)) (lf 122609976533143) (lf 141304224751809)) (node (node (lf 14161207443) (lf 1135023665605214292) (lf 14161207443) (lf 14161207443)) (node (lf 9150449853405299277976) (lf 130855037943876) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9371954918371161194654) (lf 3162443)) (node (node (lf 33537051025429) (lf 16577429564) (lf 33537051025429) (lf 33537051025429)) (lf 17114325167) (lf 140203773452463) (lf 136349911965724)) (node (node (lf 11342766243) (lf 6936642381429482881036) (lf 11342766243) (lf 11342766243)) (lf 1794255) (lf 17114816731) (lf 16644882571)))) (node (node (node (node (lf 548899) (lf 92369581113374) (lf 548899) (lf 548899)) (node (lf 828755251310133384) (lf 738667310071709708) (lf 828755251310133384) (lf 828755251310133384)) (lf 7449862223) (lf 141304224719085)) (node (node (lf 756688309946753158) (lf 1144000075715149852) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1482805) (lf 108861986488346) (lf 1482805) (lf 1482805)) (lf 6376087579) (lf 3162383)) (node (node (lf 7822230218758660702340) (lf 1008922871206674476) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570860085) (lf 140753327095916) (lf 68723570860085) (lf 68723570860085)) (lf 130307497681093) (lf 3285391)) (node (node (lf 990878240020267148) (lf 8781280757807751200776) (lf 990878240020267148) (lf 990878240020267148)) (lf 1153027620231119024) (lf 1007733) (lf 15301959724))) (node (node (node (lf 1597603) (lf 123154966773804) (lf 1597603) (lf 1597603)) (node (lf 7315234853) (lf 1062926485121794060) (lf 7315234853) (lf 7315234853)) (lf 14698569875) (lf 115457138711704186634616894)) (node (node (lf 1171471) (lf 1135032460892930076) (lf 1171471) (lf 1171471)) (node (lf 466967) (lf 11006509092) (lf 466967) (lf 466967)) (lf 68725718556701) (lf 3195173)) (node (node (lf 1261038683667218440) (lf 1117015865775882304) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557187741) (lf 1062946276331094064) (lf 106115557187741) (lf 106115557187741)) (lf 1108016365720846502) (lf 9664225324)) (node (node (lf 999903581552459926) (lf 738665111048454152) (lf 999903581552459926) (lf 999903581552459926)) (lf 1630279) (lf 7852433461) (lf 125357211607104))) (node (node (node (lf 10000375941) (lf 136354475409504) (lf 10000375941) (lf 10000375941)) (node (lf 97318524477583) (lf 792711605111881742) (lf 97318524477583) (lf 97318524477583)) (lf 134705007206597) (lf 8658083937)) (node (node (lf 97316510998665) (lf 16644374572) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362543157) (lf 108864268189756) (lf 4362543157) (lf 4362543157)) (lf 1826911) (lf 3309885)) (node (node (lf 102815008792731) (lf 98415686582284) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 999920069864292432) (lf 4228341807) (lf 4228341807)) (lf 139104127639781) (lf 92369446854684)) (node (node (lf 99517145063587) (lf 1071931485487497224) (lf 99517145063587) (lf 99517145063587)) (lf 565257) (lf 2023639) (lf 136354475827296))) (node (node (node (lf 13355835527) (lf 963862689703706652) (lf 13355835527) (lf 13355835527)) (node (lf 1369129474381430828) (lf 122055723565076) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 14430150809) (lf 1157564759124410560)) (node (node (lf 29139004497941) (lf 1144037461929738336) (lf 29139004497941) (lf 29139004497941)) (node (lf 105016045559963) (lf 122059079008326) (lf 105016045559963) (lf 105016045559963)) (lf 1843297) (lf 3293515)) (node (node (lf 51131384569883) (lf 2023504) (lf 51131384569883) (lf 51131384569883)) (lf 70922862567473) (lf 1144045712696787118) (lf 963857191004717086)) (node (node (lf 11745419427) (lf 6936669403027247153164) (lf 11745419427) (lf 11745419427)) (lf 1925315) (lf 9372081034554964132026) (lf 138555109695612)))) (node (node (node (node (lf 1204357) (lf 1144001176435408926) (lf 1204357) (lf 1204357)) (node (lf 3959808035) (lf 792710505600253964) (lf 3959808035) (lf 3959808035)) (lf 16040714439) (lf 141304224653501)) (node (node (lf 1269899) (lf 7084360458003596869660) (lf 1269899) (lf 1269899)) (node (lf 103916265447573) (lf 129752707727386) (lf 103916265447573) (lf 103916265447573)) (lf 14832853147) (lf 3293455)) (node (node (lf 5838725143) (lf 1135030259721961516) (lf 5838725143) (lf 5838725143)) (node (lf 35738221977645) (lf 882795692287361060) (lf 35738221977645) (lf 35738221977645)) (lf 134706081079461) (lf 3219847)) (node (node (lf 990895282651824268) (lf 8781316786604770230280) (lf 990895282651824268) (lf 990895282651824268)) (lf 1614019) (lf 2007251) (lf 125356003647534))) (node (node (node (lf 1409359877) (lf 864790094165835828) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350181) (lf 8707854071681992327180) (lf 33538393350181) (lf 33538393350181)) (lf 12544308438262509879316) (lf 140204578824415)) (node (node (lf 9961593105864873598982) (lf 963857187447603230) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1515671) (lf 130852890460196) (lf 1515671) (lf 1515671)) (lf 12839492374438441811996) (lf 3162411)) (node (node (lf 101715094446217) (lf 1135032464651026516) (lf 101715094446217) (lf 101715094446217)) (node (lf 139101174472885) (lf 9445795918614033694780) (lf 139101174472885) (lf 139101174472885)) (lf 1925227) (lf 102264246198330)) (node (node (lf 1335331) (lf 7231970428395444469768) (lf 1335331) (lf 1335331)) (lf 963883583311200390) (lf 16712114357) (lf 1144021520621748288))) (node (node (node (lf 13221666949) (lf 138553767100540) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221903) (lf 999877188910710798) (lf 131403519221903) (lf 131403519221903)) (lf 12618104422856248672278) (lf 8657838145)) (node (node (lf 96766755192968) (lf 1008901985317683246) (lf 96766755192968) (lf 96766755192968)) (node (lf 12416622745) (lf 129754989428796) (lf 12416622745) (lf 12416622745)) (lf 69825364418591) (lf 3440961)) (node (node (lf 120409073901723) (lf 12013699092) (lf 120409073901723) (lf 120409073901723)) (lf 12953575611) (lf 130307833233612) (lf 837755301926486044)) (node (node (lf 125905424130181) (lf 8781641045777941495816) (lf 125905424130181) (lf 125905424130181)) (lf 876635) (lf 8523849851) (lf 15436906635))) (node (node (node (lf 1122313) (lf 136350717411356) (lf 1122313) (lf 1122313)) (node (lf 106114751733905) (lf 7305757411287486660628) (lf 106114751733905) (lf 106114751733905)) (lf 16711950549) (lf 1157563659344150720)) (node (node (lf 83418980840616371454885892) (lf 138553901514876) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855787295844221082) (lf 14764703824) (lf 855787295844221082) (lf 855787295844221082)) (lf 70925010313297) (lf 3408215)) (node (node (lf 51131384569869) (lf 15973376110) (lf 51131384569869) (lf 51131384569869)) (lf 11806492703664571351088) (lf 7449976913) (lf 136352529367070)) (node (node (lf 15503515783) (lf 96766418878476) (lf 15503515783) (lf 15503515783)) (lf 8634058124478226382986) (lf 68726792364093) (lf 711654512695427100))))) (node (node (node (node (node (lf 155653) (lf 864776900026302492) (lf 155653) (lf 155653)) (node (lf 101716705222821) (lf 120955675049996) (lf 101716705222821) (lf 101716705222821)) (lf 14832738445) (lf 114852675792886373586534460)) (node (node (lf 84122371432581) (lf 864776894657429532) (lf 84122371432581) (lf 84122371432581)) (node (lf 105564995911824) (lf 999880487445594132) (lf 105564995911824) (lf 105564995911824)) (lf 123159665344664) (lf 3227913)) (node (node (lf 99516339658901) (lf 864790088797028396) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548349) (lf 122060555403356) (lf 1548349) (lf 1548349)) (lf 15504023779) (lf 3318163)) (node (node (lf 121506572230797) (lf 135802840023108) (lf 121506572230797) (lf 121506572230797)) (lf 141300197728441) (lf 1056877) (lf 123156577738848))) (node (node (node (lf 1335431) (lf 15302197392) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370914) (lf 8117414146134136815628) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 794705) (lf 9445872513900345131196)) (node (node (lf 1206988891270258692) (lf 8265105201110486532124) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 134702322458773) (lf 1062934181703188506) (lf 134702322458773) (lf 134702322458773)) (lf 16846119067) (lf 3162395)) (node (node (lf 10671546515) (lf 7084387492795500675124) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311901) (lf 9445723847825856102436) (lf 68723839311901) (lf 68723839311901)) (lf 1062975421309026468) (lf 3359103)) (node (node (lf 105014032031887) (lf 107761266884616) (lf 105014032031887) (lf 105014032031887)) (lf 1459212463387459588) (lf 2056403) (lf 136352529547316))) (node (node (node (lf 2483200005) (lf 1135009370343440442) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 693632413309550606) (lf 59927477723173) (lf 59927477723173)) (lf 117112149942421) (lf 9445881521099733975230)) (node (node (lf 7600770206283894702214) (lf 98967321215020) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1564839) (lf 11811815472) (lf 1564839) (lf 1564839)) (lf 139103053717661) (lf 3326251)) (node (node (lf 1269787) (lf 1144052860461236348) (lf 1269787) (lf 1269787)) (node (lf 1135012671898730652) (lf 1153029265336959044) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 15906726115) (lf 16644178059)) (node (node (lf 1017911383462019235) (lf 8781532959386884407304) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 581701) (lf 16443547829) (lf 1135023663659057236))) (node (node (node (lf 4764852231) (lf 8264852999531353325596) (lf 4764852231) (lf 4764852231)) (node (lf 1071953480082833550) (lf 90169885884436) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14430036119) (lf 141304358969537)) (node (node (lf 10403094675) (lf 1008911880922333248) (lf 10403094675) (lf 10403094675)) (node (lf 12416524441) (lf 120959433146436) (lf 12416524441) (lf 12416524441)) (lf 140202699579551) (lf 3260741)) (node (node (lf 8043618172539877081226) (lf 16577232932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12819325087) (lf 8523735087) (lf 1008913529384468508)) (node (node (lf 8412526037914533249156) (lf 639588118269378572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1925325) (lf 16980599003) (lf 138553767518332)))) (node (node (node (node (lf 548871) (lf 125354795728924) (lf 548871) (lf 548871)) (node (lf 6789194545579406164104) (lf 140746884644876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6375989319) (lf 139105067180253)) (node (node (lf 684626317392527492) (lf 126454306537500) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1532083) (lf 96767358402586) (lf 1532083) (lf 1532083)) (lf 1794139) (lf 3260685)) (node (node (lf 6641530511650192507012) (lf 1135009369000722476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723839311931) (lf 129757271130206) (lf 68723839311931) (lf 68723839311931)) (lf 15504007331) (lf 3309933)) (node (node (lf 121508719730837) (lf 7231754255613330292744) (lf 121508719730837) (lf 121508719730837)) (lf 9445602264933595545776) (lf 1056849) (lf 138549740527740))) (node (node (node (lf 1597579) (lf 102264245534764) (lf 1597579) (lf 1597579)) (node (lf 7315267629) (lf 891789697402585100) (lf 7315267629) (lf 7315267629)) (lf 14295916691) (lf 9445872510601273245884)) (node (node (lf 918813498284261508) (lf 9298167905236374257692) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002839869819446395028) (lf 103365099356196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 68725987057749) (lf 3293467)) (node (node (lf 14429642887) (lf 9298023806540972556346) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 891809488611885104) (lf 68723570745373) (lf 68723570745373)) (lf 131407143526599) (lf 86871083409438)) (node (node (lf 122608365592719) (lf 122054918258696) (lf 122608365592719) (lf 122608365592719)) (lf 1026932878448541828) (lf 1728691) (lf 136352529596474))) (node (node (node (lf 10000343173) (lf 1008923973939626070) (lf 10000343173) (lf 10000343173)) (node (lf 3288719375) (lf 107761669537806) (lf 3288719375) (lf 3288719375)) (lf 16443416773) (lf 8658083965)) (node (node (lf 79724190736521) (lf 117659019165740) (lf 79724190736521) (lf 79724190736521)) (node (lf 2023591) (lf 130853695766576) (lf 2023591) (lf 2023591)) (lf 9298167940976811278492) (lf 3359035)) (node (node (lf 10404369013426501156891) (lf 135798813491208) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362592303) (lf 999907975236288582) (lf 4362592303) (lf 4362592303)) (lf 1941613) (lf 125354527252504)) (node (node (lf 1315075282931302404) (lf 990866690986868744) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 581641) (lf 2040055) (lf 125359359090784))) (node (node (node (lf 13355786375) (lf 837761900137103388) (lf 13355786375) (lf 13355786375)) (node (lf 3288719405) (lf 108861583835156) (lf 3288719405) (lf 3288719405)) (lf 9076798001593970114710) (lf 141304224555201)) (node (node (lf 14161240211) (lf 136353804517462) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 140750642741316) (lf 1531963) (lf 1531963)) (lf 9371954918371161129118) (lf 3195211)) (node (node (lf 51129237069845) (lf 13154803780) (lf 51129237069845) (lf 51129237069845)) (lf 17114325151) (lf 1144045712696983758) (lf 136352529350684)) (node (node (lf 11745435815) (lf 666609716033650700) (lf 11745435815) (lf 11745435815)) (lf 1925327) (lf 17114816699) (lf 16644882627)))) (node (node (node (node (lf 9518817198302440767492) (lf 963857191340261406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828759099802173576) (lf 8117306059743079727116) (lf 828759099802173576) (lf 828759099802173576)) (lf 6375989263) (lf 141304224719069)) (node (node (lf 756688309946753156) (lf 8264925057125391384604) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 33538661720085) (lf 10335420442) (lf 33538661720085) (lf 33538661720085)) (lf 14967087323) (lf 3211535)) (node (node (lf 7822230220957683957892) (lf 1135023662652096556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33539064438813) (lf 8117360116132747804708) (lf 33539064438813) (lf 33539064438813)) (lf 130307497681061) (lf 3252619)) (node (node (lf 990895282651873428) (lf 639585919246123016) (lf 990895282651873428) (lf 990895282651873428)) (lf 1153027620096901296) (lf 2023669) (lf 15302418476))) (node (node (node (lf 7158066364012550996100) (lf 15302000684) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094009357) (lf 1071933684510752780) (lf 4094009357) (lf 4094009357)) (lf 8043744303020015894674) (lf 141304358985967)) (node (node (lf 1216014782356905990) (lf 136354878160924) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1515699) (lf 120957285662756) (lf 1515699) (lf 1515699)) (lf 12839366271999406669852) (lf 3227941)) (node (node (lf 84122774184073) (lf 1135043458425126976) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399665309) (lf 1071953475720052784) (lf 103916399665309) (lf 103916399665309)) (lf 1108012517094375590) (lf 13087408172)) (node (node (lf 999903581552459918) (lf 8117306057544056471560) (lf 999903581552459918) (lf 999903581552459918)) (lf 127008023109831) (lf 16980582645) (lf 125357413367872))) (node (node (node (lf 11074117765) (lf 1135030261064368224) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221927) (lf 882783597659455502) (lf 131403519221927) (lf 131403519221927)) (lf 121510330671253) (lf 8658083905)) (node (node (lf 79724123619464) (lf 138549740404780) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543129) (lf 12617121852) (lf 4362543129) (lf 4362543129)) (lf 69825498701911) (lf 3350935)) (node (node (lf 120407194837147) (lf 135799081926668) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 1153042459476590672) (lf 4228341791) (lf 4228341791)) (lf 139104127590605) (lf 107213659275292)) (node (node (lf 125905424130211) (lf 1152996279988125704) (lf 125905424130211) (lf 125905424130211)) (lf 663561) (lf 17249018101) (lf 1135030260728823904))) (node (node (node (lf 13355901063) (lf 1008898685977493532) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783081) (lf 129752305074196) (lf 106114751783081) (lf 106114751783081)) (lf 16711950551) (lf 9482770506747171569856)) (node (node (lf 46731190542357) (lf 15436906664) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528627387) (lf 129755660517446) (lf 138001528627387) (lf 138001528627387)) (lf 53332690051153) (lf 3342667)) (node (node (lf 33537050976269) (lf 14765416540) (lf 33537050976269) (lf 33537050976269)) (lf 96718788228421268288241712) (lf 1144045712428351662) (lf 1008893187278503966)) (node (node (lf 15503515811) (lf 8117261023746805940236) (lf 15503515811) (lf 15503515811)) (lf 1925339) (lf 2072701) (lf 139654620864638)))) (node (node (node (node (lf 1335429) (lf 11275468844) (lf 1335429) (lf 1335429)) (node (lf 1342104577880981538) (lf 8117360102938608271372) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 13893165199) (lf 141304224522429)) (node (node (lf 1155085) (lf 7084387479601361141788) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 130852219371546) (lf 101716973625493) (lf 101716973625493)) (lf 14967070931) (lf 3326223)) (node (node (lf 10268893331) (lf 1144037459110920236) (lf 10268893331) (lf 10268893331)) (node (lf 35738221977629) (lf 8117450188125295378468) (lf 35738221977629) (lf 35738221977629)) (lf 130307497435301) (lf 3375485)) (node (node (lf 1302559) (lf 84671522357256) (lf 1302559) (lf 1302559)) (lf 1630403) (lf 2056439) (lf 125357413220398))) (node (node (node (lf 2483101701) (lf 1008905282241953844) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 8707863078881247084556) (lf 26941055082509) (lf 26941055082509)) (lf 14832804051) (lf 140204578824383)) (node (node (lf 96216999387271) (lf 1008893184392396830) (lf 96216999387271) (lf 96216999387271)) (node (lf 2023609) (lf 140748495257636) (lf 2023609) (lf 2023609)) (lf 139103322218715) (lf 3195179)) (node (node (lf 10268876937) (lf 1135032465456332896) (lf 10268876937) (lf 10268876937)) (node (lf 139101174472861) (lf 891820483728162884) (lf 139101174472861) (lf 139101174472861)) (lf 7449976939) (lf 105562781081664)) (node (node (lf 303139) (lf 7305793433487435923464) (lf 303139) (lf 303139)) (lf 1035941177349128326) (lf 16980549861) (lf 1008922874092453972))) (node (node (node (lf 13221798021) (lf 138553901318268) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 84672327663636) (lf 131403384938639) (lf 131403384938639)) (lf 14967038163) (lf 141304359002361)) (node (node (lf 96766755176584) (lf 136351120162862) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711622837) (lf 130854501072956) (lf 16711622837) (lf 16711622837)) (lf 105785658228184424664121374) (lf 3547567)) (node (node (lf 6862900449933387776138) (lf 16577101844) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12953575599) (lf 138554371817676) (lf 864776899690758172)) (node (node (lf 125906229436549) (lf 9445723832432693313544) (lf 125906229436549) (lf 125906229436549)) (lf 1486246157188972610) (lf 8389615675) (lf 15436906691))) (node (node (node (lf 1188963496369373188) (lf 1134999475544096796) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 105564995961000) (lf 8117414150532183326740) (lf 105564995961000) (lf 105564995961000)) (lf 15101239449) (lf 3195139)) (node (node (lf 83418980840616371656237060) (lf 138555109474428) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1126004373065261234) (lf 14898937936) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15101321437) (lf 3178845)) (node (node (lf 86322065875085) (lf 17181335680) (lf 86322065875085) (lf 86322065875085)) (lf 106115691421873) (lf 7449976881) (lf 1144001176099864606)) (node (node (lf 8486285992611741450374) (lf 103363488743436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14832738501) (lf 114852675792889672658419772) (lf 92369446895644))))) (node (node (node (node (node (lf 286725) (lf 954848892573876252) (lf 286725) (lf 286725)) (node (lf 97318121808009) (lf 122055186694156) (lf 97318121808009) (lf 97318121808009)) (lf 15906480269) (lf 141304224768237)) (node (node (lf 92919001325701) (lf 954848888547016732) (lf 92919001325701) (lf 92919001325701)) (node (lf 434227) (lf 1153002877057892372) (lf 434227) (lf 434227)) (lf 1117015867253227672) (lf 3178765)) (node (node (lf 99516071190661) (lf 1135006070465789996) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738222026805) (lf 129757136912476) (lf 35738222026805) (lf 35738222026805)) (lf 15772459235) (lf 3178861)) (node (node (lf 121508719730843) (lf 108863664291910) (lf 121508719730843) (lf 121508719730843)) (lf 141300197728433) (lf 893009) (lf 15302418600))) (node (node (node (lf 1597575) (lf 16644374672) (lf 1597575) (lf 1597575)) (node (lf 3288703013) (lf 7305793435686459179020) (lf 3288703013) (lf 3288703013)) (lf 5839167571) (lf 9445872513900345000124)) (node (node (lf 112710479126669) (lf 9371909845535072895004) (lf 112710479126669) (lf 112710479126669)) (node (lf 6936804533563976614036) (lf 8191345245313766752282) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9224371956933029675162) (lf 3195163)) (node (node (lf 14429642899) (lf 9297996781644673400884) (lf 14429642899) (lf 14429642899)) (node (lf 33538661785629) (lf 9445795905419894161444) (lf 33538661785629) (lf 33538661785629)) (lf 1099004218327990436) (lf 3383707)) (node (node (lf 122606218076303) (lf 108860778528776) (lf 122606218076303) (lf 122606218076303)) (lf 125908377247941) (lf 2056371) (lf 125356808953914))) (node (node (node (lf 4630683653) (lf 136352327925824) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 90169483231246) (lf 59926403915789) (lf 59926403915789)) (lf 14832804037) (lf 9445881518900173848766)) (node (node (lf 7600842263877932630150) (lf 102265856147500) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1564823) (lf 120958090969136) (lf 1564823) (lf 1564823)) (lf 9298167940976811344076) (lf 3178801)) (node (node (lf 32437673631771) (lf 12013600776) (lf 32437673631771) (lf 32437673631771)) (node (lf 1135011022429913244) (lf 8707854102468317904964) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 16846266603) (lf 16644595856)) (node (node (lf 1351717) (lf 9445615746041636225032) (lf 1351717) (lf 1351717)) (lf 4765294601) (lf 16443416757) (lf 1008923973604081750))) (node (node (node (lf 9597689991) (lf 9371657643955939688476) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731410574) (lf 96766955749396) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 122609976631495) (lf 141304358772929)) (node (node (lf 14161191059) (lf 1008922876038611028) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 122058944790596) (lf 16711622825) (lf 16711622825)) (lf 9371954918371161194702) (lf 3293509)) (node (node (lf 1286173) (lf 12013928496) (lf 1286173) (lf 1286173)) (lf 17114325179) (lf 13503584176538449985582) (lf 125354795687964)) (node (node (lf 1026919682161262724) (lf 5682263784414951669772) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1679499) (lf 16980598971) (lf 139653278687358)))) (node (node (node (node (lf 286739) (lf 136349912006684) (lf 286739) (lf 286739)) (node (lf 828759099802173604) (lf 6493992581253686394892) (lf 828759099802173604) (lf 828759099802173604)) (lf 7449731143) (lf 139105067180221)) (node (node (lf 756683911430455428) (lf 136349911187484) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466531) (lf 103364428267546) (lf 1466531) (lf 1466531)) (lf 6376104027) (lf 3293453)) (node (node (lf 7822122132367603810436) (lf 1144016568389681196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33539064504365) (lf 140752387571806) (lf 33539064504365) (lf 33539064504365)) (lf 15772442787) (lf 3342701)) (node (node (lf 121508719730829) (lf 630578719991365640) (lf 121508719730829) (lf 121508719730829)) (lf 1153027620231151800) (lf 1056817) (lf 139651064332414))) (node (node (node (lf 1335443) (lf 105562780467244) (lf 1335443) (lf 1335443)) (node (lf 4094009381) (lf 8707754992490189996044) (lf 4094009381) (lf 4094009381)) (lf 14698602707) (lf 2089087)) (node (node (lf 918820095555379338) (lf 9371954881531346681884) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 9002857884217955877012) (lf 107763145932836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332555767837) (lf 3326235)) (node (node (lf 7895918115861830975622) (lf 1035951072080560186) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 95509714816837451367415836) (lf 990888681219424304) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 131407143297191) (lf 11275468939)) (node (node (lf 855771350710796430) (lf 129751499767816) (lf 855771350710796430) (lf 855771350710796430)) (lf 1026937276495052932) (lf 9224480056518695862450) (lf 1135014320964337722))) (node (node (node (lf 11074084997) (lf 1144031962760986710) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 9530114062) (lf 7449485359) (lf 7449485359)) (lf 14295802005) (lf 70927023841377)) (node (node (lf 97316511015053) (lf 123156577386540) (lf 97316511015053) (lf 97316511015053)) (node (lf 2023575) (lf 140749300564016) (lf 2023575) (lf 2023575)) (lf 9298154428528259072156) (lf 3391803)) (node (node (lf 10404369013426366930962) (lf 12013633548) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362592287) (lf 1062958370958999622) (lf 4362592287) (lf 4362592287)) (lf 8389500973) (lf 136349643530264)) (node (node (lf 10773132750418740527108) (lf 999873890375827464) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 663621) (lf 2089207) (lf 125359359549536))) (node (node (node (lf 10134610055) (lf 864783497901375516) (lf 10134610055) (lf 10134610055)) (node (lf 4362477615) (lf 9932767252) (lf 4362477615) (lf 4362477615)) (lf 15101255893) (lf 141303956119745)) (node (node (lf 7748434236364146507923) (lf 136354475606112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124059) (lf 13288210502) (lf 4094124059) (lf 4094124059)) (lf 9371954918370892693662) (lf 3244363)) (node (node (lf 33537051025421) (lf 16577511494) (lf 33537051025421) (lf 33537051025421)) (lf 9371810785588751483038) (lf 1144045712696983726) (lf 1134992877333479452)) (node (node (lf 11342766215) (lf 8117234002149041668108) (lf 11342766215) (lf 11342766215)) (lf 1695883) (lf 16846250171) (lf 139653413363838)))) (node (node (node (node (lf 1106053) (lf 1008893187614048286) (lf 1106053) (lf 1106053)) (node (lf 828759099802157192) (lf 8707601870102859120652) (lf 828759099802157192) (lf 828759099802157192)) (lf 7449731087) (lf 141304224719037)) (node (node (lf 1155211) (lf 1116988375568859164) (lf 1155211) (lf 1155211)) (node (lf 93091568025198314593337364) (lf 120956614574106) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14832853203) (lf 3244303)) (node (node (lf 7822230220957885309060) (lf 1008923970718318636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723570860077) (lf 8707655926492527198244) (lf 68723570860077) (lf 68723570860077)) (lf 125909316706469) (lf 3449251)) (node (node (lf 990895282651873420) (lf 7231790284410349322248) (lf 990895282651873420) (lf 990895282651873420)) (lf 565315) (lf 2056437) (lf 16644595756))) (node (node (node (lf 1089541) (lf 16644177964) (lf 1089541) (lf 1089541)) (node (lf 7315365933) (lf 1152998479011381260) (lf 7315365933) (lf 7315365933)) (lf 1744981) (lf 141304358887647)) (node (node (lf 1216014783430647814) (lf 1135043456009207836) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1564857) (lf 122056797306916) (lf 1564857) (lf 1564857)) (lf 12839492374438441861148) (lf 3309861)) (node (node (lf 10268893333) (lf 1144050657679884352) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021045) (lf 8191345257408394657840) (lf 139100906021045) (lf 139100906021045)) (lf 1108016365720617126) (lf 95667176431662)) (node (node (lf 999903581552427150) (lf 7231916385199915925512) (lf 999903581552427150) (lf 999903581552427150)) (lf 127008023044231) (lf 16712114405) (lf 136352327884864))) (node (node (node (lf 13221601413) (lf 1144037460319125600) (lf 13221601413) (lf 13221601413)) (node (lf 105015240155279) (lf 891790796914212878) (lf 105015240155279) (lf 105015240155279)) (lf 134705007206549) (lf 8658067553)) (node (node (lf 792713258540826760) (lf 139649252048940) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953526453) (lf 120958896275516) (lf 12953526453) (lf 12953526453)) (lf 53332690001951) (lf 3375425)) (node (node (lf 102815008776339) (lf 1112510063635562508) (lf 102815008776339) (lf 102815008776339)) (lf 8523341883) (lf 1135037413930598604) (lf 85771235459100)) (node (node (lf 125906229436579) (lf 8191345235418162102280) (lf 125906229436579) (lf 125906229436579)) (lf 745539) (lf 17249018041) (lf 1144037459983581280))) (node (node (node (lf 13356032135) (lf 125355601133596) (lf 13356032135) (lf 13356032135)) (node (lf 97318524493969) (lf 130851816718356) (lf 97318524493969) (lf 97318524493969)) (lf 15101255833) (lf 1157564759124213952)) (node (node (lf 46732801155093) (lf 16644866216) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393243) (lf 130855172161606) (lf 138001394393243) (lf 138001394393243)) (lf 70925010329693) (lf 3391829)) (node (node (lf 51129237020685) (lf 16577691740) (lf 51129237020685) (lf 51129237020685)) (lf 11806492703664705601592) (lf 9372022478413690945710) (lf 125354929905694)) (node (node (lf 11745419399) (lf 8191048000041778364428) (lf 11745419399) (lf 11745419399)) (lf 1794187) (lf 70926889492573) (lf 139654621323390)))) (node (node (node (node (lf 1597573) (lf 95668787085358) (lf 1597573) (lf 1597573)) (node (lf 1342130966160048162) (lf 8191147079233580695564) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 16040845519) (lf 139104664527069)) (node (node (lf 147336437276676) (lf 8264979100320919928860) (lf 147336437276676) (lf 147336437276676)) (node (lf 103915996881045) (lf 738675006653104154) (lf 103915996881045) (lf 103915996881045)) (lf 16846151899) (lf 3227925)) (node (node (lf 10671562903) (lf 16644882476) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311925) (lf 891802891542118436) (lf 68723839311925) (lf 68723839311925)) (lf 134705543946405) (lf 3391869)) (node (node (lf 52228882915343) (lf 693629114774667272) (lf 52228882915343) (lf 52228882915343)) (lf 1728707) (lf 2023651) (lf 136352529498158))) (node (node (node (lf 1409392645) (lf 864793392700719162) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416805) (lf 9445795892225754628108) (lf 59926672416805) (lf 59926672416805)) (lf 14295916741) (lf 140203773386943)) (node (node (lf 96217938927759) (lf 125354929127454) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564851) (lf 103365904662576) (lf 1564851) (lf 1564851)) (lf 139103053766869) (lf 3244331)) (node (node (lf 12416393365) (lf 1135033564967960672) (lf 12416393365) (lf 12416393365)) (node (lf 139100905971869) (lf 990899676335702084) (lf 139100905971869) (lf 139100905971869)) (lf 893035) (lf 15302000779)) (node (node (lf 11208532131) (lf 882780299124572168) (lf 11208532131) (lf 11208532131)) (lf 1035945575395639430) (lf 16980549845) (lf 125358553784404))) (node (node (node (lf 1105927) (lf 138555109277820) (lf 1105927) (lf 1105927)) (node (lf 131404458745999) (lf 6936669407425293664276) (lf 131404458745999) (lf 131404458745999)) (lf 14430134471) (lf 141304359002337)) (node (node (lf 1204243) (lf 1135002774884286510) (lf 1204243) (lf 1204243)) (node (lf 12953526441) (lf 140750105870396) (lf 12953526441) (lf 12953526441)) (lf 123710025195735) (lf 3178821)) (node (node (lf 8043492070650799079562) (lf 12013748250) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12953575583) (lf 1135037413930598604) (lf 878307490923020316)) (node (node (lf 810740302977712260) (lf 9445732839631948070920) (lf 810740302977712260) (lf 810740302977712260)) (lf 1695949) (lf 8523833403) (lf 16644866187))) (node (node (node (lf 84122371432583) (lf 1144006674798854172) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318457376912) (lf 882786896194338836) (lf 97318457376912) (lf 97318457376912)) (lf 16711852185) (lf 3227907)) (node (node (lf 99516071190675) (lf 139654621102206) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227824150620029082) (lf 15838576720) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 17248821471) (lf 3277149)) (node (node (lf 103914386186389) (lf 17181892736) (lf 103914386186389) (lf 103914386186389)) (lf 141300197744829) (lf 1056879) (lf 11275427884)) (node (node (lf 97318121824421) (lf 107761535320076) (lf 97318121824421) (lf 97318121824421)) (lf 15906480325) (lf 114852675792889672658288700) (lf 85771571003420))))) (node (node (node (node (node (lf 155655) (lf 963856091828633628) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 129751768203276) (lf 101716168319113) (lf 101716168319113)) (lf 6376005711) (lf 141304224768221)) (node (node (lf 92919001391241) (lf 963856087935975452) (lf 92919001391241) (lf 92919001391241)) (node (lf 483379) (lf 9445795896623801139220) (lf 483379) (lf 483379)) (lf 136354475983000) (lf 3195149)) (node (node (lf 117110136316053) (lf 864793387331960876) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738222026797) (lf 130856648556636) (lf 35738222026797) (lf 35738222026797)) (lf 15369789603) (lf 3195245)) (node (node (lf 103914386137229) (lf 135805658841168) (lf 103914386137229) (lf 103914386137229)) (lf 141300197695665) (lf 892977) (lf 16644374667))) (node (node (node (lf 1204363) (lf 139649252196478) (lf 1204363) (lf 1204363)) (node (lf 4094042157) (lf 882782498147827724) (lf 4094042157) (lf 4094042157)) (lf 14430150867) (lf 9445872513899808129212)) (node (node (lf 702640716170477700) (lf 1026943870812553244) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9002857885867424759972) (lf 9445795899922336022554) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810525) (lf 3244315)) (node (node (lf 10671546503) (lf 9298023803242437673012) (lf 10671546503) (lf 10671546503)) (node (lf 68723570810925) (lf 882802289357127728) (lf 68723570810925) (lf 68723570810925)) (lf 9003074083391570215076) (lf 3408255)) (node (node (lf 122608365592731) (lf 9127460872) (lf 122608365592731) (lf 122608365592731)) (lf 1026937276964839618) (lf 1859795) (lf 125357413318714))) (node (node (node (lf 4630814725) (lf 1008922874427998292) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723149) (lf 96766553096206) (lf 59927477723149) (lf 59927477723149)) (lf 16443482325) (lf 9408965512754617893054)) (node (node (lf 7600842271574581174410) (lf 105564391079980) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 2023615) (lf 122057602613296) (lf 2023615) (lf 2023615)) (lf 8265136760400524181660) (lf 3391797)) (node (node (lf 10404224882845128286226) (lf 16577003528) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1135012671898681500) (lf 9445723865418042146884) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 16040943843) (lf 878300893584719896)) (node (node (lf 10773132750418740527108) (lf 891787498379329544) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 663623) (lf 1040503) (lf 125358688002134))) (node (node (node (lf 10134560903) (lf 92369446076444) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 103364025614356) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 118211661586583) (lf 141304224751841)) (node (node (lf 10403111059) (lf 136353670299732) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 129755526299716) (lf 16711622809) (lf 16711622809)) (lf 8265145767599913156766) (lf 3342661)) (node (node (lf 15944730714125) (lf 12617932860) (lf 15944730714125) (lf 15944730714125)) (lf 12819226783) (lf 140203773452495) (lf 125357413072924)) (node (node (lf 1026919682362613892) (lf 81373255860236) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1695939) (lf 17114816747) (lf 139653279146110)))) (node (node (node (node (lf 548883) (lf 1134992877669023772) (lf 548883) (lf 548883)) (node (lf 792726454291169416) (lf 6936714439023520940044) (lf 792726454291169416) (lf 792726454291169416)) (lf 5302181903) (lf 139105067049149)) (node (node (lf 756688309476966532) (lf 1134992876326191132) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1466515) (lf 107762474844186) (lf 1466515) (lf 1466515)) (lf 6241869851) (lf 3326221)) (node (node (lf 7822230220957885309074) (lf 1135012667535654956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33539064504349) (lf 130857722298476) (lf 33539064504349) (lf 33539064504349)) (lf 8634112179769926238370) (lf 3211631)) (node (node (lf 846763051944411276) (lf 8190984947447971807240) (lf 846763051944411276) (lf 846763051944411276)) (lf 1153027620231151792) (lf 663601) (lf 107214866432044))) (node (node (node (lf 1597587) (lf 116557896908844) (lf 1597587) (lf 1597587)) (node (lf 3020201997) (lf 990868890010124300) (lf 3020201997) (lf 3020201997)) (lf 14430134419) (lf 115457138711704186634747966)) (node (node (lf 918820095354028164) (lf 136354743943196) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 516153) (lf 108862657576996) (lf 516153) (lf 516153)) (lf 68725987057693) (lf 3178789)) (node (node (lf 1253401) (lf 1135043458022473786) (lf 1253401) (lf 1253401)) (node (lf 106115557187765) (lf 999895880608383024) (lf 106115557187765) (lf 106115557187765)) (lf 1108016365720846534) (lf 9664815148)) (node (node (lf 999886538786652302) (lf 130851011411976) (lf 999886538786652302) (lf 999886538786652302)) (lf 8412670172895966150788) (lf 8389566549) (lf 1008913531800387648))) (node (node (node (lf 13221568645) (lf 125359359131744) (lf 13221568645) (lf 13221568645)) (node (lf 7449468943) (lf 738668409583337486) (lf 7449468943) (lf 7449468943)) (lf 16443416725) (lf 70927023841345)) (node (node (lf 97316511015049) (lf 15302197292) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653869361316282518) (lf 107764756545596) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 9298167940976408625308) (lf 3522875)) (node (node (lf 10404369013426501148690) (lf 16577036300) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8523358271) (lf 1071965570347958342) (lf 8523358271) (lf 8523358271)) (lf 1639378441399517228) (lf 136352529317912)) (node (node (lf 1315079681447600132) (lf 1062924286098538504) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 5436383241) (lf 2023655) (lf 136354475368544))) (node (node (node (lf 11208351879) (lf 954855490448949276) (lf 11208351879) (lf 11208351879)) (node (lf 4362477613) (lf 120956211920916) (lf 4362477613) (lf 4362477613)) (lf 16711868629) (lf 1157564759124410592)) (node (node (lf 1220629) (lf 1135030262674980960) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 120959567364166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9371950412022486253726) (lf 3260747)) (node (node (lf 51129237069837) (lf 1466448) (lf 51129237069837) (lf 51129237069837)) (lf 1581121) (lf 1076488969238724782) (lf 1144021518205829148)) (node (node (lf 15503532199) (lf 84671790792716) (lf 15503532199) (lf 15503532199)) (lf 1794243) (lf 16846119099) (lf 138555109236860)))) (node (node (node (node (lf 1138821) (lf 136350046224414) (lf 1138821) (lf 1138821)) (node (lf 3959808045) (lf 9445471633052583362572) (lf 3959808045) (lf 3959808045)) (lf 14966972615) (lf 141304224653533)) (node (node (lf 1171595) (lf 6862999529118679597084) (lf 1171595) (lf 1171595)) (node (lf 103916265447589) (lf 122056126218266) (lf 103916265447589) (lf 103916265447589)) (lf 16846135515) (lf 3260687)) (node (node (lf 5838675991) (lf 1144031961552699436) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 8707709969688055742500) (lf 68723570860061) (lf 68723570860061)) (lf 134706081079493) (lf 3187075)) (node (node (lf 8117414155484147122316) (lf 666607517010395144) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 581699) (lf 2007267) (lf 138551552344108))) (node (node (node (lf 872488965) (lf 138548129792044) (lf 872488965) (lf 872488965)) (node (lf 7315234829) (lf 8191345237617185357836) (lf 7315234829) (lf 7315234829)) (lf 51132995510293) (lf 141304358887615)) (node (node (lf 1216014783430770703) (lf 136350717427742) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515687) (lf 129753378816036) (lf 1515687) (lf 1515687)) (lf 12839492372788973043740) (lf 3326245)) (node (node (lf 10268893321) (lf 1026943874570649684) (lf 10268893321) (lf 10268893321)) (node (lf 106115557138589) (lf 8707854091473201627184) (lf 106115557138589) (lf 106115557138589)) (lf 9076870067985174806694) (lf 95667175841838)) (node (node (lf 8191210140077751713934) (lf 792708306576998408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1035945575865442498) (lf 16712114389) (lf 136352529645632))) (node (node (node (lf 11074183301) (lf 16644866192) (lf 11074183301) (lf 11074183301)) (node (lf 131404458762415) (lf 8191246159524894654478) (lf 131404458762415) (lf 131404458762415)) (lf 9003002017000365523092) (lf 8658067521)) (node (node (lf 96766755192972) (lf 963865989043896366) (lf 96766755192972) (lf 96766755192972)) (node (lf 12416622761) (lf 122058407919676) (lf 12416622761) (lf 12416622761)) (lf 69825498701855) (lf 3408193)) (node (node (lf 120407194820755) (lf 12013649934) (lf 120407194820755) (lf 120407194820755)) (lf 8523341871) (lf 138554371817700) (lf 810733704162213916)) (node (node (lf 125906229469349) (lf 8707854069482969071624) (lf 125906229469349) (lf 125906229469349)) (lf 876611) (lf 1153058410315284664) (lf 1144037463741677664))) (node (node (node (lf 7305658333200028598407) (lf 126455112761372) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106114751783057) (lf 738671708118220820) (lf 106114751783057) (lf 106114751783057)) (lf 16711868569) (lf 1157564758855778496)) (node (node (lf 46732801187861) (lf 16644882600) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001528610971) (lf 140750776959046) (lf 138001528610971) (lf 138001528610971)) (lf 70925010329681) (lf 3359063)) (node (node (lf 51131384569877) (lf 15839158380) (lf 51131384569877) (lf 51131384569877)) (lf 11806492703664705601584) (lf 909421) (lf 136350046183454)) (node (node (lf 15503581351) (lf 90169349013516) (lf 15503581351) (lf 15503581351)) (lf 1925259) (lf 70926889492541) (lf 1144052856904466556)))) (node (node (node (node (lf 1138823) (lf 105564391735360) (lf 1138823) (lf 1138823)) (node (lf 1342130966965370924) (lf 8707655913298387664908) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 14966972559) (lf 139104664527037)) (node (node (lf 147337511018500) (lf 1116994972638724124) (lf 147337511018500) (lf 147337511018500)) (node (lf 134702859460773) (lf 8117414153830718210074) (lf 134702859460773) (lf 134702859460773)) (lf 14967070875) (lf 3277077)) (node (node (lf 10268893319) (lf 139654620758060) (lf 10268893319) (lf 10268893319)) (node (lf 35738221912093) (lf 1071946878650286116) (lf 35738221912093) (lf 35738221912093)) (lf 1099008066820260036) (lf 3416479)) (node (node (lf 87421577519247) (lf 90169080578056) (lf 87421577519247) (lf 87421577519247)) (lf 1859779) (lf 2023603) (lf 954870335466537012))) (node (node (node (lf 2483134469) (lf 1008908580776837178) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 81373390077966) (lf 59926672416781) (lf 59926672416781)) (lf 14295916693) (lf 9445881521099734106334)) (node (node (lf 113810124972175) (lf 136350045405214) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466535) (lf 107763951239216) (lf 1466535) (lf 1466535)) (lf 139103322218709) (lf 3260715)) (node (node (lf 12416393353) (lf 1144050659827368032) (lf 12416393353) (lf 12416393353)) (node (lf 864795044787683484) (lf 999906875724660804) (lf 864795044787683484) (lf 864795044787683484)) (lf 909419) (lf 15302418576)) (node (node (lf 15235063971) (lf 8117450172732132589576) (lf 15235063971) (lf 15235063971)) (lf 8486466157489704943750) (lf 16980549813) (lf 136353670062164))) (node (node (node (lf 1006706695) (lf 139654620905598) (lf 1006706695) (lf 1006706695)) (node (lf 855780697969049742) (lf 7305604288900155785236) (lf 855780697969049742) (lf 855780697969049742)) (lf 14967038151) (lf 141304359002305)) (node (node (lf 1812111379) (lf 136351925469242) (lf 1812111379) (lf 1812111379)) (node (lf 12953526425) (lf 108864805060676) (lf 12953526425) (lf 12953526425)) (lf 140202833862815) (lf 3195205)) (node (node (lf 8043618172539944263818) (lf 16577151002) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 17114341567) (lf 138554371768524) (lf 954848892238331932)) (node (node (lf 1026919682362613922) (lf 8781713103371979554824) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1679555) (lf 17114833147) (lf 16644866243))) (node (node (node (lf 92918464454791) (lf 810733698323677212) (lf 92918464454791) (lf 92918464454791)) (node (lf 105564995960976) (lf 891794095449096212) (lf 105564995960976) (lf 105564995960976)) (lf 16711950489) (lf 3293443)) (node (node (lf 99516339626131) (lf 136351119163436) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126003273486450842) (lf 15972810832) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 17248821469) (lf 3342685)) (node (node (lf 121506572230805) (lf 135800692539428) (lf 121506572230805) (lf 121506572230805)) (lf 141300197744817) (lf 909393) (lf 95668787044398)) (node (node (lf 92919941079177) (lf 108861046964236) (lf 92919941079177) (lf 92919941079177)) (lf 13758931085) (lf 114852675792889672121417788) (lf 810733704497758236))))))
set_option maxRecDepth 524288 in
private def p22204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4325fec3df07ca2fee147828d00652fe62ea867897ef009c00c8405015d2fd602c83fb08a60ea2385c7030e152fce1ff80ae89db016c1d644e989da0fa427447838b9a0d943c146438b9a190a5f8c5e50c452fbe02783ac97db0b941094beb8bb2171c32585630c5d2f36144810305b20aa2523c09905f30a2c17c47a18ce211e433a473983762d9a395c9f902de2b12392c68f0a7a1b4c379c6f307b50be61b182f88d071c4c341427387ee0fb404b8725174e09cc395826306b61cd612f81f70ad51cae04b8a4707ee0fb42b88bea84e70a541af8bcd04e61caa392c097012a035c04b8a4701322a2c392819d158e06cc14a835f04e70264545809513f200a400b80970e720bb40a28abd0e520cdc3978217045e1cd4554827303b91c9604b8a4701321cac0d787250f4206cc31a8beb8e6a093c56547078e321c1a153c649054d1b1e363828497d3026404b835d025206b20d9c3f501320fb404b84eb09ca11840d94b8f87ea0fb45c7835f09c90bbe23a84ee850f0a1c0a282ee97cf0a1c1774bdd85720ad40d647258132025c5ee47238e4a1c8a5f2c491033a05225efc7b5013d1b7e38c86de8f43026404b87a097bb0d741c882b903592f3e06f809d0fe705243f4cb6d0d091f3e22484c68f6b1a3c36986e68f430d9c12f82c903591e1e11b840f00c602843bbcb6f01651c5609d808a8d931c5436446cb8e4a1b2a3a6c09907170cd45d0433b82de266a0f7c1ef0a650a9e1c5878107ee0f9401380170e9a0cec153847908f612fc3bb86270f0e042c3d047a986b609ca3c3c7870ab11e8619d84bf17a61ea23bbc33b0ed2009c00b8339021629ea153c7810e9a0b741c5833b07ee0fb41f2802b004e007c00b8bdf0eee0a242df833917a61e1c153810d08ea15641dc838f071a188c0fe82c70b4214cc3f4477786761da4013801702261ed427d8099012e06bc3df87a10eee03dc5e747b5804e005c19d811314f61da23c3c5bb05ba0a2419c81d7054d1d363a6878117be1ed23a6c38b0f021f3c2e68bdd0fd207bc3f485df0b9a0fb40158027003e005c5e687770f0e2e541dc86430c7e11b423a845d057a14ac3df874d0b5a16fc3d0811101ea2f3a3c3c7870fb91f3e329878117be1fca1c5c78107162f7c5d8438b8f020b741c585bb17ae1f3c1fb83ed012e00ac00f85cd0bbe0d7c321826504e615bc0f78b950f0d09ce0f5827304bd0e2e1c58781002e0ce401481e505ba2f9410682790e862ede2e58bb697cb0fdc1f682c3059607ac0f7856f04ca2edc3e7c7f30ca21f3a5f1c45f09cd2f8621d85ac87171e041c58bdf8b962f761728bb697b70da42b7438b8f021f3c328838b0fe52f6616182b504250e2e5d882dd06be0e2c13c87428baf172c17285d697af172c2eb4bcb82ee27ca5dfc029002e07841554a7b977e29ea14ac36517950a1614282948c7f17342ef863e8deb1c7c37a4bd5878228025dfc0ef013202545df433b89820cea5e9c28906720b542df82a88677026404a833a97a3173c3c34bcf8132025c51f8a71033a296a5e6c099012e137c0d74bcb81320a2c2f58300979316ec31242ad85120ab25ddc09905162eea5e3c28905aa0aa20d9c35d035906be0d782c503652efe5df8175178305ac4f74a7b813202545e047a98ed21e8404c8a7b06520c3c3d44a7b8ed21e8404c8095004e005c3a6810b01e227a452eca5d02de29ea5e2c5bf0bbe18925e1c23714e52f065d78a5a977f026404a8a0314de059c54a4bbd8a06147a350c7150d412eee1ac82f89773172c2da8787056e175a3c5c5cb0b720b6c2eb47878a0614ca363c6d70e3e1b1a3c1c5eb0c851e063c3801f002e1e043c1847f0e5a023c5da47818b96196432a87810f160b845dbc5b30bad0cee19d81948b4b16941674bb5812e02540694b8f87ea0fb404c8097005600a400f801709ce2e3c0d64bb38b860aaa5d8c7b50cb21f3a5d7c9e7175b05bc53747a98fde2e843d44bab851617342f585ac97530a2415342ab85120aaa58ac13b011d287e1178231143d283658a823714192e9e04b809501ad1bde39286f684cb177c320426384c60b0c1324ba5837a07ea34fc7110d3d2e8e24c815c8c570a2c17d859b059d0a9614482a48c4f18ac2ca862697430a2c2f282fe8c530a2c17c45298b7a18a2291c5cf03e6142c29843938a46165c294438f87260ad41c74b9f856a0b0c1084b9d8b82147a5cdc2e304252e6604a805101512e5e1c3837f059d2e5622f83b897270254202805301551c2638486e18e261b825c8c40300a206240544b5980aa2d621ddc39b077514d604a805507fe02aa10ac1ef0a69083e10782b704292e3e08e811b09ce0fd40194b8d812e03125c5c1f70a0614c25c4c09701860314046808b02520d9c1718b5e8d731c5c35c4b8785aa0e325c2c68b0d831c4437e46818d021b025c1c54107f11b9637286b58e061ad25c0c49b0b591aee38c86ba96ff02d45b4cb690d752df624f83f896cf00fc5b3809e96f714fc126821c96f30b8c1064b7785be0e425bac20501192dce35c87170d092dc603180b496df1a14348c7170d212db638b86a296d71a945b4c7190d252d9e0e58b658d121ace38986b296c712ac2d785fc96c3109422c4b5f8b9e07bc1674b5d884203225adc1d303b200ca5acc3ff07552d5e2e6856903ee14da5aac1ef0a61) (ReplayFast.packedGroup 6 0x109422c84390dea1be2687c3fd194d343602c83fd1949342e01181e29a1304f409a82ce99e30e6c6784b1580962c525cac17f1729341e026808b011e081406b4d0582660b3a681c075059d3406071804b089204ec0864cff86c60bea5b7c45b086518760598b6f01391156200861d08aa133267ec54116fb02645be4cfb86c61b4a67cccd50b5933de28d8cb299eb1014679c053015d33c62a08c5c98e31ed4638469f8d3e1a2a677c23b013d33b6209819d016d33ae0e880328e7308ec39c4ce98a8a150c2d64ce78b860ab2672c0df02ce2f92671c22f18ff14fc0dd8c7e99c30e641fe83f899bf14fc3754cdd97a215ba66dc45d086533662098bbe97ff01645ff471187fa1c42667c413199d335e22e8cd581ca10ca626c02d03c11c4628d8710822b3134154410f822a00640874cd1880214642898cd099a712842d64aa58c3a182c6238aa50b59334662384cb098e182c5f04ccf833a02ca62ac05b0a363152666c4211821332e1d583a907f2144428b8429093a16b2664c04f1939331e30b85548e3f1a3434286810d221c7a662c3fd0a36308a661c2570ae1330638e8cbf8d261a1c0504cbd8d0a028a65dc05b0a360eba65cc5030a6132de32d862497e710545f94cb5889a0eba659c5410ab132c635483da995f15142a18cad887a112c2d64cab88d204b2373c6e70d1f1a3c04e4ca988c604b2653c04f194b11341d44ca38b7a1892351c6a31931328602980a6993f01146384c9d80d6022a64dc63509c9326606f816b02910bf62f782fc992f0b3c093c123024e00ca64ac6a90d2e02ca649c5f30a9d314e02a840318a51a8e3518c70992300840454c8f837608725bec41d16f914862e08520991b01ac0194c8b88e20ee2643c22b190d322622f83b6990f092c64386930169321e35d853d04961bac008821c990b14f43754c838cf61c12361c21d0d861bca640c3ff00aa02a263fc24f043931f634280a098f712343794c79837a00ca63bc48f029531d60ba803d014531ce1ec84b48a2b145428e85ac98e310dc1d14c6f8a061482636c435096531ae071815c98d300dc04e4c6787f6016422983ae98cb14f433d471389221c4a631c05f0165318612c80c6983b10641dc4bf380be093c05a4bbf80be02d25d6c41b00e203225cac0e302192e262f5836505f52d860ce8be5000e02ca100c20104120b3a3f9c41b00e2030a38fc0b50012087238ec24b16e11c6612580b48e2f01945c44713807a1fca381c2d5177d1c061128a1e8db7059c5d645c9882e2e521d1c395074511662e484588c6317245b045c78b8e18c2317c5c70c5d1b4e1458c1c8d9f1b6c36746c38da61b0a35bc6d30d6d1ab636986ac8d371b4c34d46eb8e321baa009c71900251ac638c86b08de31c7c38e46cd8e3e1b32368c7030da119f6389867c8cf71c5c33d46ef8e2e1c021edc6ef07b51bb637683da8dd71bac1ed46e98de20f6a33dc6e907b5004e33d80128cff19fc009467d8cfa004a5f7c099012e06ba5b8c40f16e12fae1cc8bee974702545f9435786ae2faa0f7c5cf03dd09962e6826489db0e642764b8b81322e8a5aec5cf171508562e7821482bf02640af415b8132056a0b0c09902c1058e04c8162877f0e6c1df43b787360eda060c09701812d5604b8b5c8193025c064430185160c0217fc28b05fd191e2e686468c831734320415d81320572219c39d086502b604a80ac815f025405740a7812a029a1d4c399075119162e6864481db0a3c07642a985120aa2299c5cf0a6514de2e785368a5f173c29745a98b9e2d52298c5cf0a610ef61cd83bc87730e6c1dc450f873e143a1d3c399074d0ebe1cc83ae875b0e641d643ab87320eaa0e1c28d0385031e04b80c68187025c06140ab812a02aa054c095015111ae2e8846a818b1084062459f8b3e16a25fac39917e91e063248780972302545c84b5987322d623f9c16701be1fcc0514c5f8a5a07ea62ec41907f1311e24b8c4698270fec6094be3882e2f8a62dc3dd07d2131a62cc2511749315e12882ce98ab0fec629c399088a0eba628c04f189f0fec1cc84450751313602b81e080cf019c03482ce812708dc05140918122005404946238b76188a625c39907f6111402d83a883cf13f433b41df83ce006c0ef40c5812e01bc12d80c49893067c1674c47892a16b2622c1950ff9310e500816d1525310610f86810d551a9638c86a4987f2be40b88a92987b00b40884c3b93f62b540b78a8c8d0f1c643434aa5873a0fe2388c39900b60eaa37ec6fd0e221b8a4facaa5146e05c44fa4aa582da05e45524c398bd2190a17ec28b06c60bf261bcc3702f205c44f74c37940605b454a4c3585220442619c4270b591f3e27d87ce986304741b381ac8d3b1c4c34e4c2f81be0532351c6a30e2e1b7217dc28b05f530b603280cb171913ae31a84ea9857019402480cb011930a61fc8c278a92151c2d64c25802a008c0f04c238732013c1d54c21805e0fe260fc6350ae130762f282fa98370e7c2d64c1985be0e2260bc4f509691a3e369868e982b05b40504c13888a131a275c4fd09d5304604a80650196030a607c09901c62e8a606c037013d302e2e885cd09dd30261f083dd180f17442e684e48b530afc2d48530979f059c5e746a98e221aa2602c45f09c9182630486150b59300e03583ba9803097c2ba4bff889a)) (q (ReplayFast.packedGroup 6 0x2a9c1148233159a2ce414e8a8702ce1cf43b2827506661e6410b87a49c5f025411b8a0a964b08bc1188a3c942f02545928237142d387e1b0825e9c371e4470f8e1a9c5b026404a81950eca0c2461d4e2b85aa38a62df8ba89c370254014801703ca27dc01480170f22079470d4e27812e1ea43cc8e2597761e94711c2170f213886081818e9c3f08bc04a8e1d8462281a618c099012e30c270dc237156d386610281e0998302646604e178c9e17642e34c6986c215c23bbc77718d11ae635c8b6d043e086c1ec800d029937b604f8b6596ca07323f4c48f1bda1fa40504be98132025c0d783f507da2fa4335865f09c9385630d84ca84cf0b241334e138bba171a19ec099012a0cf426081949c230b5c2e181d70555383e16d82a88fa70b6c2dc8ba88f770fdc1f2855a8ebf1d7c3e984b10f7533061b086288f8718842ad476d845233023afc75f095a12bc3e1475f8ebe12ac3b6477189a6135c3b8471580961c52706c5b50bad382e0c68cf296f706ec5bd4cef807e33ba700c6131c01382603880329c0f118c29682ce9c0b05ec5cc4c638826318a701c5ad184e0e7c6b94d898a7e3622700c6070b5937fe16c82a49913105c6444ddd88be37726fec3f1006537ee12c8d809b3309646cc4df98046148c1dd4df58a0614ba5b9c68d0d02338a355c22f19c62dcc63a43d7807e0f56117809e801f0f5400783d71bea0bb43558df78d0208826fac2ed02e205326e7c4030306373a6f9c2d7054937c614e81dc9bdf07fc0de81dc9bdb05bc0a44da58a32144c2d64d6987c235a2610c42100e214ac1dd46ff8132128c17a8c208dd307840ef81bf053e16b21edc53d046a0bb41ed86e90d521a040a6800d1b491a3e20280ac896b12d434786fe9bd7127c23280eb086537a603885c89bcf18642ab4d0380e6340a6f2c3ff0751378e16482129bc3021c17181409bbf2d843424ddd8926105c2724ddb82da2d826ecc055075d375e09d84889bab00b400d8110987b015c61e81e498bb0e6c62e4dd380e2106c1dc4dd185be0e32610cc2102c1373e02480a89a1700546854dcd8d72086a6e5c3fb075d33fe0b08cff02b9318e0ce8c629b9309040514dc78316043a483c403031a02ba480c51500b60eba441c31f064a0c4c491487f92020c3c43f830511050c3e4808309061e240a480c88112020c6c483490b9b8e243c48283051215371e6e389070622240a6e3c30b063a24026e0c1071b81046e08f811b00652cee4dd8b3b13792d865b6869108262d826e2c293039d370e09280329b8317141554d7f8bb235fc2fe8dbf8de21c9a318c4d30c6136f6031840f01712cee1e883cb167526ee1e683c707a626ea6ddc3f307c215526dcc6cb0e3536de1f983e91b6b173c2e6856a9b6701cc1dd4db180ae042a5f2cb6b17c9346602b810f021a0a2468c4daf80ce023a6d6c3a90a4d1dde02f8776970b05d46d18b85096536ae2318b5e899f11bc1dc44c989920f842674b79811602340f58b789a6f012469b4da9831a02b264cc48f19311bf637e84b69b4f04e414cc2990215369629e82209b4700f40ba809c9b43010404e4d9f802a36760c180ae9b37022c046811d040136662108b8c9a6f101469b4c2d884230b26cbc08f1b2b11dc1dc455f8f1607722abc55707c6157a6c9c1f70a61364624f815e9b1f00cc5fd81f1059d17862f085e307f1363605e81b49b17005401181e49b13093410f4d8787320fec1fc4d858bba2f9a6c1c5af096217f26c0c07108362e326bfc5d90c5d35f603583b908ea022a6bdc64f069e0dd26bcc33d179935de2a0855a9aeb177c3214c17891a305a6b9c4931ae310741fc4d6f807e091404f4b71849e1a4c5b84d6d886633a26b5c053015534e669c8c6a9ad30fcc2ac4d6787e6131a6b2c06d172d06260288189015d358e24f817b18d5326e175870d89320582228c41d193511062a2854308a211042d646b78d6e1c326b0c63509d12d9e1178b669abf1b4c0b14d5d8a360ebc657855899bb150412c8421018a33742ac4d5b883e139a375c48f0dd535662c28ad28d8b1a443624c29873630a26abc49f036935560688ca09aa715042b84d5187d202fc6354ba380aa2e8a0e5c1bb0395346607082ce99bf092468c440d881a337a0d4c1a90185353e28185ac9a9b127424d8d309a97011c1d14d4980c6103c0594d4788c60ee23e7c49303121f3a608cc1106ce30b2614c4191851087629e821c9a8b058467d815c8e2f106c03583bb0e2e0ee26a1c06b0b930e6c2e44d418806060c0544d3f849e2dc269ec509077d1bbe37786fa9a77132c26385bd0bc216b21b2c5eb06ca190269cc36302c134de06880aa9a6b128c2508d309a67151c6564d318a22145c2d64c61819a3182697cc7f16d22dc2696c1f30a16070a633c04b08a6319c08681130b8604e45d44d2b89f61312690c19b18d504fe027839907fa308c1d48511195e34846564137827e04dc1674d29882219ea62bc0c318ae2e32693c2d90551096e12d825d059d34960d481ab059d315e1b38c569a47013403280cf16e9348625183f89a3f05fc68ec0e302c1346e1fc81610bda0bea68cc19b0191345e0ea80329a2b0ad40d84d1389fe1312688c463059d33de21080c2989301b403782ce8df30ff467b46f580b60f8425184a10a2a0eba22cc1a3189110e667483f8884b) (q (ReplayFast.packedGroup 6 0x31040a3421d8d760872722c289051a078a0f3c63503cd2b262c78ac89c87061c0534e418b0a281a71fc20703fe0b3a71ec17d02c138ee14d8db09c4b048c7124e398a7a08c464743db891e05c41ed4e2d809a081c7164e37805a07726e3c29d1b8d38d612e8bac94df106c5374d85883e06946c281629c370f3470d4e338786261235bc53d03961adc2a740f9801a03e26cec4031b3938c627d8403092606342634e2f89321332716c29b03b938ae071817d1b61389e24c815e9c2f13fc70b4e2586c605540d84e2387860f444e34e1b878628aa70cc3d11319385e26584c9088e311a68fc4991a3d384e0b98a6c9c17025c032804d17f537c612a80c706ba09fa36dc6db1be205d454a4df18db6296a68bc1db1a2d313600c8c4c9bdf0a2414681e49bdb080c14d81de9bcb05e457c4cbb833232ec0ca41a980da06a262bc3e107e6156a56ac06f18ad29be2e785d100e20efa533ca6f02f205d45334a6f95aa05cc5374209841202424eec4f309f227726ecc6210aad371626f84e309092c3627984f9161937062e783be8413033c6c082550fe6106c1d2806504120eec1dc859f02522d7a38bc39b00ca025c5fd87168fb30f743ec4da9883e09642a08c1e9b4f0f444e64d29891a14fc6944cc184063302550c48f091a2a826cfc28905160d126cbc28f051605826c6c123023a36c2544cab302de2a226c2c021018535ee071817d00ae0a740894d798946334a695c45d0b59340620f80c899830a5c0ef4cbb81c6058a65ac3dd07d61572655c5c3175132962ca85a10a4931e62e88129059d31c61a08151068d318630c8d74987709f413f82dd042130de2dd852498370a740ef4c1580863712351c0450d450b4e31f82d28fd305bc3f448838806367a187c883061d1d7e0358d96802305943af400f8022003a607c24718292fbe0258da697b70d9c6c64b7580e632aa5b7c40501552d9e0268dee9673100c6d44b2586aa3612553c49b16dd2a362108c608f9f100c3e741ab883e06ac1b480c88313100c0c44a878806382a523c3391c5528f602a8de48fcb0ffc6ec47e185b237023eec5bf1af11f661f5855a8f9710042ad47c78a7e08823e1c4010f85045608a81de8f7b05fc68047b1823a06d2382c6210e351a56382854e853319f434a413d827a0a623d2c13b1a0d1e665ed856a8f23013470c47758a0616a23b2c0571be11d360208c711b451d2e02c8ca48e7b0ffc6b5473582fe303a391c4931a551c6e24c818509991c0e2468b848def01345ba46d5826e023a365c41707f11a8607e80328ce706ec5b3464d873a306a322c0cd1b3118c626f86428bfb016465a4573891a12da2b6c3fd19750bf602783a882b3056417e456182be058c071819889a3104c05943ed80a202ba1d2c065019e36621bac417083a14ba1abc57307d615b21a7c405015d0d26071815a867b0e6c03a8c7886670e9428f840108ad0b4e322878306be0d0a158ca8d033a2b5a14ac5db0bf9099e04c8095036f30dc61d41b38b8a041c69341318b8a041c381411781320ccc08b87e102620c0c5d087a50f220c1c3d886690fb904c608b87e106660b4c19981170fc204c430c81b30f4a1d3470d41b383661ec41a78333022e1f8409886190c92026404b82950bba1b5436587231b0a384c31784d10ac2388c3cc82b10eea0d9c13381b68563045c3f084d7028a1f2c3b2833d1c3504c60d987b102621b543918099022e1f845d087a506920ccc71684ff0f960ac4169c7e50cb61f72158c3330c92384c26884d717de1dd20d9c1170fc20ccc335865f0f961f941588be903661dd426b8ad685630ccc04a8097070a28f214ac29504de1e4214ac3330c920d241bb41318132045c3f08ba10f4a0d241ab8630822f0ccc15881170f62198c3ee411785620a543d28b250c9a1f2c15883330fba0a543d283490616176c324801f07da19cc3a582d306ea1b6436b86a10de22d8c3de846f0f8e0ee408b842302620f2c57646738f9617cc1fa83e507da11f423b8c310f7a13143e3877509ce12ac26a8b028c9b0ac419986610fb918c63e5842315a50ac632687b105621e64318830306162a1a318c64d0be60ccc33a87e50c9a1ec41a7833309fa2fbc3ba83570daa1c8c70b84d90f8e11cc3ee4357866619cc3248095012e1bda158c7e50c9a1ec41a783330c92025404b8631056219cc1ab86f786e609a451e43578daa1c8c1ab467385a61f7423f874a8c630c843c842b1866619342f986730f961ec43f285d90c921cd415882d30e9611f423b87bd0f8e2d8c31886f70e351cd639a864d0f6235ec3f24735866619342f986730f961f943d8834f0daa1cd439187bd1c2e11bc26987c68e6b1f9432687b1069e176419986490daa1b5c39186f11c2e2d8c26b830306161dd452387a48c9b1cd432687988e6b0d6c32782770e79193e1fb83ed012e1cd4131464d8c9a09cc13587908c9b0ccc1c28e248667007c1f683330f020a9c3f08aa70fca193c32687b10fba1f2c16e847317ae0ee42cb81ef0fb12a9e1998781154e0b741af839106661e0455382790e792a9e14a8aa706660a9c3ee878b06812a9e19982a70fc22a9c32b87b0964b388c3cc4aa78666389c3c04a8799821e9251ec0d70e790cce1998790942f06ec6f6433387ee0f942ac8099012a00a400b8b25142e07940f08e2f147a) (ReplayFast.packedGroup 6 0x1a34345870b0d8231cc2a743358316038c19a8d1e8d870894361487f8fb215c2187c87f061e226c44b83071131226e18c830d113524c651189310ca624fa511c6510cb224d24f8c057053a079208fc11d023e030a4f4ca2313d205ac4f8450f8a86143a10ec21d0d253afe11b8e5c9d7b2e341b380c29d77100430b8d769d7305bc04e44eb883a13aa092c42f024a03b270ac4ff1c29134602f84d0903f207c136881c9d6f12e44c04eb186be0d642f84eaf80e2106c1dd41498d4a052260fc41d183d0a36146828900ae078a704c28d0512014c0ee497b845239724bcc097051a0a3c1cd8e0892ef15042008d7281130834044496b819e161a0e3c2bf05660a344b540098012071a381c4f30e0525ce04b8eb08d8b191c33742718d8a09c24a2c05b1289259e15f82b3051a0a24029896692d70a244b3c21303b9259602a89448973163c25c44b787b212da4acc09512b1258604a839900aa2fea4aec44d147925660248c8c92af08cc72e4945851a0a2428d81e48973259425c858512ee34dc4a2494d81a214d225cceaf12ae25341e6896b128a3adc6288973009e0ff43888d0d075225844ac8435007e08bc0dd895d1b462d94346868b12ce1a043608ce312f235dc2f98619097213e44bd4eaf9d5e259275bc58512ed3abe067894587a625124aec16502ea059c4b98eaf12b93ad62008cf09d67096421085410add3236146828f073632326c2c49f1b093ac60328d9a9d5f12646cb4c9399261312756c071083629bc0fe82031d5938f607182f51c793ab66928a208a1314242984dc988ba3722755cd091ba9085610a8df50a460782754c0e30329323e1168c8e9d4f0fa42664ea18a360ff42fe4e4380a2390a74dc3c315c137260758e9a8dc31b843444d5b893e06946ad4d5d81d62a9a691c3fd1ab92c5e2008b1698eb185c2ab4a21819209d406147c7879615fc3e343a5845a0e923e3c0cf134d16960718e3c874b0bb43e34209848a1ed2067cd23019e29bc4b683c712e2033e03280cf0e2a31d42d28209074a28845044c7584120e9455c8209074a29d411783a50412169401f8c51160e31d4516c68d0d6a072a2d2c209074a169457442098412025c0328a2d1b370e640278bfa945b16944b54a2582da0952104c20900ca033c38a4255807e3722104c20904aa2886067853484ab082469b85a50aee2b9a104cead13ee3ab475485770b4a01940678ea104122e346c080c107ba2894516804f011a366c1d58a2103460d8c1ae8e111d55082606785a51d5a3a84032825104aa04dc753820914493a867568ea90aee0f1c7504eab86820cfc31081909d43169403280cf144e28c402783fd1d562e3406083e907d60eac1d48d9b0a2232b41b1836b1d4218342f84eab8b4a3aac5134ead8afe2ac41178ea98afe280403280cf1d523aac060819b171a107c0278a6d15f6366c0d1871315253aae067806504a20954753c04f1d4d3aa62bf85a515c13a9e09b808a8f8f06ec3e34b6582e60a4c5b280a29d4b0f341e18b1c9ca30f347284ea3879a0f0c5a641a9883e06a261bc39f07be0fc42ad8c370ab128861168a209d4308b456946e18dc20e8a74fc4f31409395e2bf8a088413033c1044a9f82ce2a7a530c5d10909297652e816d02f22982714ccab1c52155a58bc6211cad169658b825504a20f0c1e68065019e0e942d28aec962f0f0c1e680cf1b022bb22d2ca6f083608241dd859f026d08862cd85a4829708dc58b4147828e052c00683d90441395672a8a989d3b3a646264d579aae058258bc233162d3a6e21d843297c7124c5f14e99840607f41674e9795b205e45824cf98662058a4eecd8f03ea0b3a4edc23315a527564ee89d509ee276a22ac40108aa13343058cf89bb3100468f873506c6376274ac1a1059d37666ec82fb0da615142aa4e9387e6133272ec53f1cb92c5e1178b169d2308bc5444e8f845e258a746cb0502de2a62745c6d30aad0cd619a81129d1308bc5904e87827638aa742c13b02152aee1178aba9d0708bc5594e81845e2ada19dc33b1351238e478865311c539fe1028e7d80d62c5273bc35f0ae1384e7098ad284a7094c73b4e7b82fa31aa72ec0411cb931c66388301068139e6144828d03b939de12b82ce99f71cd468f8cfb1c5d393e1448e4e98b301c40fe852d18b139d627e84509ce70e1413d4e33879a38ca738c4a507f11ed663a87b5193d39be209867a9cdb0f444e94e6b8b86349a658c49119623392734c06b0779399e6818469077d39962e683569cc700b400d81129cc30a6c6814e5f8b96173433b4e07883219e433a85d50c6e340c1dc8e07077520a668185c8863b0c7441445658c5a159272ec4151cb7093c38fc71f013d39666bc816297c3128c2d646b985da05b435c8cbc888f111c5f04e57893206142654e2b853a38aa717c17f1c5d39560b68ad89ca70e7c0df80329ac313f46b04e5187862d3a224c13b0891393e16a82ce9c97059c53946a3891e1a8a6c4c2ed1b11113e22782a30221043e14d810e8d87093429f81bb0d851c26384854e86e30dc45804dc7887e392a224c4491b8d380e30386131c05393629683be9c9703945534e4988b611424d5c4f3135538ee038845f077d347601681e4959305ec68e458795922b0c2c38e48827304e471d4e4995fa2b262c28ac89c8f03b42d3851e9883)))) (q (q (ReplayFast.packedGroup 6 0x2a7a40ac7a713d11f5650487c713fd1d4e20a853b1cb51d461a481610ea627d2291c3e31d250cae1958843062620da195c32b062e20aa26ccc4315a5131e42a884b09b2205222ace6907721064291437f8b9608562e6866e829704540d982d90512052c22a85cb0b721e2c23f82a9179a0dfc5cb8669099203f474c82151942131c3a881b702c218ac3a9c3e915a91d463a9815910ed131e1338750842b115416c85b9055204ec5da814b05b211542dc82a9020a172c144878b172e06f41bf8e9903c2045423b847f179a19a433181b3099203f409d84c70a0608540ac83990a3d131e13b8e99174a0d5c681806f13ea18ac27480d319ea2e8c56b84c710c21da671189bb167d131e61f892d0faa13cc2bf8b0688ab0b6442b84550552170c47a445588aa209413b885702960a8c263876895af356456c4769820604140d988f50ed223dc281851f07320ea40ac83dd07c627942b88530898f052c151845510ae23dc47a8bf51779115642b88f70296215c16c8b99020a2b5c2008bbb0a26040c15181b30512173c62384c708ea11525ddc94103c232cc2914b9985522f4c2e1855695af209442b810311ea1da410a88f68ed3099c3b442158296144c0818105069e03f413b811515ae2f4410a815907de058256bcad717070cf42984ad78a5a150420c89e50ae1085613b821517a2150416181f91ba2307c0d88b550276034a523c55b18ae35b24fac35d11c124f6274886115ad24b649e8317125927b621985f10b5927962e6835f1c9d25a61ad85cf03ee393a412c8571049238631581ac90af052c13c81d710ad22b6081814090cb10642b883f319b6309a3e4c10303311e9e3d387c913ca05c44f647c982d22f2a3d3c17314b91e263c4886b10f60c54433478989d227d445c832b06262382108c2a90b3203b20a5c2d91956045c16c87d31956052c47a82d91752165c6ff87d31956250416c8211010214cc1cd8d2d03d9052e16c8dff0206291c3e98cab022a052c0ac89408c57355c0ad415983e605620a5c3df07e21e2413c855517321e9c3c987670626052a08ac2d906b2045460b8ba882b307e40f6411586b22eec16c82891ba20e2443287c902b21b4c5c482fb0b36088474c81150c560094033806f115a2e0a423c4b1095e211a456c4fd0cde11dc27283dd19e6034c13e462b822a2eec16c835905f608841c488650f9218a40aa85950552041419e82890b363a642f685a1171218ac0f681fb07ce15c429748a589fa19ba08ac2d906b20bec110859505520a241c4859b1d3217b42d086d30c562eec0fa811503da0e641ef88a38ab6147a432cc171799028612385f90141218e4a7897502f225a23e4cc7306b21f2463586288f930fa41f787c890c3218443188a309b222b2431c4d709aa2292430c86310c2134c432425180de09440604ce580de07b2639c2d906b20aa460bc59505f52f9e424880909562012424c80f109212b44294b9f9112223c255888497070d6431581b51c4a0e2403780cf0066015c0a0462b837a18aa350cd17195507b608286a083d307b40f44b6b8a920fe250fc5f5182d1f261f087c8941f1504201818309322fdc6a2855a941b012406580aa83d307a40194923882e172463980750a12322248dc44d1bad245e1ca8d28922b025c2108b82839f0f8c6b341c9839e00140e4490f9b7a2da410d49058b4e168425249038076072a460c5950b42149a286c0310386169c2d0850d1ce122ee5cf82808fab2bc41e18ae485630ac45244323830e0c8a3e4c62905f6038c2518d1a8c070b0c15a820a8bff0c1410d44398732353421c43ed8a821074670432999ca2dac6314325846231fa034c091011a01a409b425d84ba2d52191c40507d90c6e18d832306560c9449343238636243c194890286370c7c191831b120917ee2ed85fb1b722f9a2c8c5ff0b22180a3e2c28905ae0b3a1bcc35d03690dde32d863e855f0de415783768ef70c9c18a89228ee70fa41f585f08ee31dc43ea87c509b21dca3b8c7710f9213543bd477f943e28323bec77d04d61dfa45cc8b9122a22ec26c891a9173245c45c84d31181245e26a84d7122d24961838321063224920a5cad9029608c45074cc980d6013c664808d08e21dd47344ed3809e3b46035808e866b0fec19a4ec1880a3b0261bc399186d113e02b844e9c470f347114ecf82f62e8a206c39708192dee1128b7a837f144c0df4d3981c634e26e4c40511352f6e2508dc8823b04745ed496f897225ba68dc0991a351ba672286e89a770fcc69d4ecd8bce0fe222dc45b1c0513ae24f81a509d5143e4b580cb172506fe0df852b0a1d33766cc807119b935966cc80c51ac93b2e2b5879918713b262368dd2896f013c1d4854f086a12da72dc2371cb5324600c8c909d8f15ac1314ec58032008404649338ca6192c4994ec38cae250a370c0410dc2028a373c0410dce0e8a138c24b04e21c6271ec19d19322dac6a44c67893205fc2634bcf894638f238dc03d179d0cd602780e302fe114c63383350e353b060c18055015d34066988b589997140c6564c738732005400f8cca989f350c06946cb893e02641cd86ca827f026409f4a238b920054627493f893612741f9841d0c6a35dc2ac856b0c22353a44dc6191aed1486611852105f9226601b80a2912f0194680450b83e6142c29940a18142) (q (ReplayFast.packedGroup 6 0x20419b832f05b20aac00c862b0db622ba060c35d06b60302155c28906f6204c1558593040201a2423c751108e20d2488c751106a006c19b83390cda211a409c2051025211e11b808104222c123a8c2d90ea2050400d8339066e1d4423f89110cda20cc00d829d010208447448245108d244600d88ef0ea2026c06d48ff91722c0a477c3850f1523a641282aa8ea316e42e5801b05b204ec155804d0ea2021c41288ad9c9e22561be878a87d70fa41f589ec8ea30b642dc813b0556172c00d828910261e2c1be8e3e84a30b2c3a8884904a121be1188a38909327d40d8841f0fa5211e00d82d902820a740408ab2908723fc4b4891c8f230364336464f8c9e0914744464f846e2c8226bc237166d052e424814a895b2e7c256864f123112b625884af122112ae25684d7095e12ac43744ad91d223bc256887a8efb16945e78cd289af135c439464f895a244a139c2730c9e1df2150c01b054203f4082832f06720a242e789691c9e07cc2d383f70be219340ac877d04e50fde1fb8dfc8b4f0fd41f78032853f227c10b889483c338744fb4081803622b43c8847b06720cdc40a832f05b2020400c8021005a03f423f847509fe13ec1dc829f0dd2057c07685990b4e0aac42381e08dd30d741bc80cf07210a7e24c849501d902063c88475003622b419c83370f2211ec432829f0dd20f7c04046e980360ce43c8847b066e22b414f8865099a0fbc040c59d0b260b2c2e782d902760aac73480810af50a7e3c8829f06be22b416c8665072224e4144820113ca1ba4041882512591ba616c813b10850a7e00d88ad0f220b6437485b9053e24da49ec049120d24e600d829f05b21e4445685b9126f13fc144893706f6080447a493787220b0c10688f48dd3006c19c83370f2211ec4568523065e0b6414488e50dd224b609d82aa91e708a43bf486587ca23ca374c5a1073e169c02686e910ca0204479c3f50999239662389ec915b006c3c882d9028211fc144829d09fe22b447a48b19c9e173c47948ad8c060dec5af89408c07180c1c8479180360cdc19c82d90992041c0a0801b066e0ce426487e1009a1e44453c1ff10491e4600d8337067213243f0804d020e11c421d879107d20fd41f7849901da0204453479180360cdc19c84c9020e10ec23887e104220cbc26588ad02c200b43c88586915b0f941ee804d01da2194453cc251ca622861dc857a90cb0f7c1f28081809a020467545c79b7e171a42ac0d700fa0322421c813055521062098cb0902f0494076842b0901204e0268c2501190bbe17785008fa70b2c56a478981b60c8c0a0469f80de0a52336c81317cd0ebe083814086a720344208145102d0c5e50d822514250a5616182cb012e363c5c6428787fa0eba07dc1751b461a7c07d421180360ce42ab41cf8856115a0a5c8b1114212ac453401b85b2052c00d82c3071106ce1f283df03d104561fb83f103d102961a98286810b0c5c14a401b829604540d982d913ca27a41ae801b014a073c71080850b721e2c23b82a90cda19a409d893d0992084c3c440858036029410881cf1c42052c3e982d9041a2e6c042808103ae07443eec767022e00ca3e9c0a5039e38843e940c180ca03022cbc89f116a0c5444641cf93ca052c0e785970fba2f341c785b91159165e0e784030312165a3e9c01b10f11f2e29988650a611da644e88551155073e3e58105014a27a40e78ba300360d744f2814b10862e6c43c85b90fa611fc23b8cf509d2218443a8bbd015e0f741db8768908704ec3e5c2d9014a073c6ff82a900a616e42e180a70f93378447a459799e637fa0e7c103032502964f4835d029604540d980a507c60fcc0af81630fba2f340818019071e170c6ff8d130f921f2c62640a593d20d744f2814b022a073c1f0815f02c61f745e6810310860e3c2cb85b90b8637fc0528199115b13fc33740a580320294626838f07ba19bc6be884783de25020e7c9e50296073c3ee8bcd071e16e4423866e909b13cc56148478296073c42181031bfe2f342e1804d0b720e3c27f87c911ea1f2e6f080aa8af714cc479453795f60f3457241cf925a04544f4835d02be0fa40ad802105b20d2415485c30b72165c5e989e5029615c41c7866f08ea14da00dc9e906ba24b44f2814b022a0b640b281cf071e19b400d834902b6057c154847500420fa41f985970b8615c429bc3b90a6e250200dc1cf02960e3c3358165125a27940d982110af602543e583f107c602bc00a801b11591f2e0d9814b13ca24b40e7838f0cd61f2c2bd4819880a15523e5c587080a156a2bdc165036e148c40a85710f9615ea40ac3dd1d4d073e0b289e906ba24b44f2814b022a06cc1c788190692211c0db84c9039e316c30b85710af7205442688e5153615ec54548e582da27e42bd8a08909b2af42bd8ada9093212425684af1271212649b84b11275211e40c81050296211c2028586908f0594057481982960e3c4f28bd305b20aa42dc866e90270594423884889af239425888ee898f131c26b881909a6204a26bc4d509ae21324f4c2d902960e22496c14b05b20d6c1c4426184be33dc13048ad85b207b40198dff009a050235cc2330d71215e1ae81b083eb0d6c0fa8e4e84230b6407e821090ab0c54444484b80ea1064726484385b222b2412c1bd03c1205672a8a068f4f1e9c40a8a5d02ea) (ReplayFast.packedGroup 6 0x141c0f6806f1159052e16c80fb03820eb400d8339020e052c19b847702760a7407e81050102170c2e5832f05120fac11f8e4f06ba031c212825186462e8c293423f8382006c19c80fb020e020414485c30b9603f414e8477095e041416c806f047e0a520e0c08108ee374c00d8339023203ec083821100220cdc256814b0512170c2e580fd053a12bc2648105065e0e141bd8e0d1c9e09f40378251019a07b405f81c10efa215c6e385ad093a139431c8e910fa90846144801b067202042e185cb01f6041c07e829d08ee12bc19b84c9020a0cbc16c82d306ba27d472780971ba6084403780bf03da07043be88571b8e16b424e84e5075a18e457787c7160d0b4e0a5828900360ce404085c30b9603ec08380fd053a11dc257813b066e132408282d90b260f741f283e109ce2c0c169834f084a131c4f283ad03d209f2169c01b066e020407d8105053a0ce408384c908ee03f40a5859307ba0f8427383e31606170c637856f09aa135c45c866305a51356040801b01f60a7419b84d48b270ce42e185cb0512291c2bdc3a90725135e327886f142512ae1af864282970464144801b067202042e185cb01f6041c07e829d08ee12bc19b84c9020a0b641ad84d707ca2e3c0088c311606291c1d487711182198c32141198036020407d810708ee04ec082814b095603bc08c8337053a109429bc32309ab2e8c1c9442581a6036c6e9825082330cdc19c87f9100a203c4038809023213542d784248957006c19c833701f6041c255866c89af0d6c0fa8d8e895f0e641cf83df148e149a255c01b01f604ec25588ef01b112ae00d80fb020e02040a5829d08ee04146e98251047f11dc6e980fb0276006c19b823e84a3170c2e58339070a0dec13b82791772393c03780c903f60f743ec81c11b59052e144801b06720cbc19b80810b8603ec083829d08ee04ec07e81050b960b641ae89f51c9e025c6e9806f042202f405f814b095a08fc1c280cd04f22ee40fd803103821df442b8dc70b5a127427285e70c720fe425787c7095609441fe8423079222ac4f085f513bd12be257842315d912be44e8217112512ae3e3825107920f044e14251963e08bc519423f81b62e8c122421193ea01bc1ae84770b960d241288857075a107c27283ef0529052e00d833701f60ce408384c915f2006c197833701f603f44fa829d0672041c264813b08ee374c57782d90422052c47787888423108c1e48889046226ca0a5c3c913ad03ee040801b066e0b645d98e1103b6050407d807d11de0eb40a58cf5174602bc61583dd07c61e2c2e185cb06fa393c5de8ec71749052e16c801b01022ecc708847d08fe11dc0a080fb00fa23bc1d68ba7066e0ce4264832f060608fc3c58649029612bc2558210895f2214444888f110e220444885d916c6134c409421190e621f4435887b10e20d542ed854d0b22134c2e3414b8262052c10843ad86be198c1c8423f8742006c04082d91766384423e847f08ee050407d807d11de0cdc19c84c90b960cbc06b82ab1ba6144c3ec8c570f160df43318e4f09ca08fc05e815f0262218429b423f974a14bc2a0887e8423211c4fe414b83b6172c144839907521bd468b878b07c603ac33185f10a2904c636d8911140503ee0ed8e110b960a2444a8068810717a45c04081829611f40a581070fc2006c16c808106f6050407d820511610206040801b066e052c041833908f6202c42c84af109d03ee02688a68103020410880fb026208a426b4131810620d207dc01b066e052c3f080831942020450d8833010208441158a388107052c08387e10102084416c8de108e2050423d8083104a0eb407d813113ca286c51c89550456393c1ae84e9117228da098c9e5160a25d4562823f1c9e0d7427488fe81f70eb400d814b020e37843f082d90282020c4128c2502623134729847b08e210d40408337065e04bc07d89f51ba615ea07dc9e5066e0cbc148815b09d2164c07d86db10c229c22c9c9e509d20cdc488886114090eb600d814b020e37843f082d90282020c4128c25026231347298471066e02bc1ee88a085df0d741af837d05dd09167118b3a847b0f841ee835d06be13ba0a5c245047a164c00d829d066e0ce4417814b08fe23d2122c593020a006c19b80a7075a09144fe8a0102760f3c4c44349869216944fa845907d20fbc34f423d8b2604ec11e80810f92233e1e889ca8f930f3411ec593020a0eb400d829d01fa09140408211066e0b645148b45015e0f7c59e813b047a0e142c48b46847b2c6c08b8b29047a233c0f4820a8b27006c19b87c905b205044748081048a280c3e4801b066e0ce42c987c90036243419c854d10b124465e089e68eff08ac3bf490d8f920914108801b066e0b640a08a0711d3012405347c985b205040418de1003624341be87c90b9616e44748e4e921b1e2c47a481386aa171a3a8c0851b06176448642458ea2091440987c8908f2b8c0ba8a689027091400d829d102620be0438279041d204e3a888f48557036c4b580d681f700f407d42458102084400d8337065e0ce416c8911108e164c155814108ea041407e829d075a202c409834913ea374c7408245155a267c1e28aae8557006c19c8337108e164c3a88211055604ec405817514ca08fc5394813951209147464593906e1ff4258882e855704ec00d80cf06f6))) (q (ReplayFast.packedGroup 6 0x7ec067801b06f60cbc0fa82d9014a06cc14e808103aa07040428011066e0ce414481450b9a04542818157099211146688b9c808301045ef83a282af07542e68115026218ac075822b041606d431c8d431be9051606081fb019e006c1bd832f03ea0b64052807d03660a7404081d50382021400885c3066e0ce41448159035a27d40da815701d60514105823f0be211c42918ce903c212b4582858515f105660ea82950c5607cc0ac4295845604c4076843b099108ae075815f09460514105c5c30512353c08a41fb818201f416c80a50366006c0fa829d010a02042e18337065e0ce41448391058e0d741af81590416056e21581fb01d905660ed81d502b6021c2d3813107ca132a060c1b3003607d414e81c1010a00440408337065e0ce41448ca101820b1c1ae835f06f60a54010815b0262132466884710456056441a422b89d2131c41a8a3b0456287214ac1db0119030616c80c100360cdc0fa8ca103660a7404081db03820cbc14480691d8a18aa034c06903e6253a139c8a90caa22d211fc77309c907ee163835d1c4e057c22b84a30a2906ce16c801b002206cc0fd408783b607542e18289010d082e0428011090202045d3820a810f345c1fb85a7010d082e03e80d710aa2eb444b83e708d610bc68b41b3814a0cdc19781b283f7006c0e083370ff5030606780c1072107d604082d902762eca0d9c29f111904561448e4f00ce07ea043c5f10c99021604080851c2204ec08a8081010a384407e810503ae11ec04381b30af5021e16c80850512006c04081d7010e180c1bd8b5f1c22041423a811508f6170c727859d0a4e0ea41ee83b703f1045600d8339066e11ec16c8081010e02140fa8c570fb2384407e8105051204540d982ef0a02393c5af813b191207e208ac01b06720cdc23d8081010e02140fa8c570fb2384407e81050ab635dc1778501022a1dd409d8c891c9e07e64a3896d079225c20f9c95f02ce256a0f8c49f0b4907860f08237160907860ba8bc282b308dc0f9414b8a0e07b208cce9103c10216040820b0a0607c40a58085010e11ec2e1801b066e0cbc19c82d9051204641c88e4f02b22ecc23a814103b608fc06781f90262140431580eb1a86127c6c885ad04e617c46138df483f3148c62887c3177907ce7258a9882b307e40f980810a0600442e1801b066e0ce408280fd053a0fdc128823d02b20f9443287ef0f7e156c25884d6847b0e641ef855b0a4d0466040820b0a0607c408c814b00360d741af837b052a021c00d833705b20a84082823c854311d4043847b0102170c00d8337065e0ce416c8289176605040ea81db047e01f415082d30262057c0758be085a7205442a42a182b60fdc4728130852b0d7c16180810416140c0f8811908f6170c16c8289052a050476287ca852b140c2e1828901fa1f2a11ec13b0722036c23a8189047a02ba11fc8e901a2241c0578391047b08f428041f58a461f0a0f8c011028b173c47b4119810e004400d833905b2029442e8087028a25f416c8087014a00443a1874505b2021c1ad8391014a020472781f503e207b408c414585b2021c05280110c9605142e6885e828b0b64043835b0722029423d808100360ce472781f503e2046414e80fd0b860a2423a8781095e07b208cc2d917661bdc0a040858022006c19b8085111902961ad82770721021623d88c905b2006c23d8087028a046411f82730b5e004400d832f060624242ed88bf014a1b3c39080850b061802139c35f09be1ba43218857179e050211fc5af0022006c19783031212247c32583551afe158c421414580360ce4469411989622322043c23f0232051404384b108f60044473423f80360e1404081d7041e0706040813b1c21021e00d8011065e0ce449786650036004419c8943028a0464332801b06fa0e143248081066e0c0c1aa85dd010e18bc39386cd164a05bc0b581c10422393c1058e1103d6041407e8357036602bc50442118b8616744ad894f053a0942105c01111ed07060a2811902d6129c332801b06fa0e1404085c3066e0b6414485cf0a062d7c72781f905422ecc5d78cf51746147a043c5630102006c19c82d90382248447c81d703d6082c043885a83830a244b48b5f11b9051614482d900360cdc1be814510ce2d7c445414580360cbc19b8011113e07040a2896910ed070614482d900360cdc008837d16be22ca0a2c21710d104660a281190297004400d833710f1051608c847b0022051447341198232006c1c28081066e0b640eb8e11020a03f427f81c1010e052a0e0c20b036602bc07d4145803600441978339060605120a5c8e901f50516332864909fa237c0a58143028a215c45b414b91fa2c942ee86cf0e42360c47d41198cca006c324847b0022020419b832f06720c0c08c8e1109fe052c44681310286232446988c511aa07046dc8b24838316bc3a8414b85b2046427e801b0cca0df41c280811c2209cc5d981db0282170c19b832f19ea2e8c05380af185601f41ef83e106f2345c0af8e468233006c0408337053a14dc00d829d01fa04141c282d9023220bc09d820b0e5e1ccc0f4411980360e1409d80db1035004623f801081f70c5c114822f1625004600d80fb020e0cdc19c813b0422004447787908023006c19c80fb020e04641088011051202042e185cb01fa0a7423b84af0296) (q (ReplayFast.packedGroup 6 0x5428d89811306289c0ba82450b922cfc1f48da50c0a12ea1f4c0150032117421983e9077112ee2468a270be62d0c27a84b48963173c00e80170a2615442a9837507f217841d9c49b1b490dde24e8da482cf154c0b381d906ee23dc2e7860b00ae013400e80170a2615442dd896f188e0fe42238489090204841d98533056e05021bbc1670c16185c02685130a36172c5db82b305ce3694223848308ba09120b3c60b0c2e006425d84bf02ce172c5db8473056610cc6d2416783b21304310805700a6006428d887906ee13641e6816686ef130425d86211a8909962e588f6810725bc2a980830bbe17340ec85130aa216ec1bb8da48107177c28985510aa616ec041863d0c6a25bc25840838aa2154c0ec85130b76020c47b865b176e0ad413240838b9a007400b859f06ea020c1fc43778bbe131c1bb863f0c8e12b447b44c780ae014c00e80170986131c30c86170cb623dc2b383f90942065c3d38878898f177c25882c3056a14cc5db88f68987005c00a8419077210b467844b19aea007400b85cd0c82020c6b844af86920ff41d544ad858618dc29844978826123464344418986328a0bbca670882279c0bb8a02892b16d428f4487846e2bf2235ce2d005a04e2220ca6713f50abe36382ae8877163c55e4337866e2f1a21cc66902b10d2e1a58372884b111426443f79a060efa1fac5b702b103de62480c881e703dc079874682cf29a40b389fc87db16540ac41f78ad607dc2b843eb87fa0ea21e4c50b0a660e7c01943af8efe23cc3808a1486f3149465a435d8a56300a1abc5d10b9e0eda0b3c16703810d5615c82b503690d4e1818bf1061d0b8e17182e5090d0d462a8855307f10d266a683ec86770f7c1f88558862f0a842ad42f988fe023a177c6050c221932169c3f107be156a150c60d0c3e193214fc5bf05510a56028817b069d0a060c08ba284ef06fc66b85ac84b712347374251893e057211fc24f046234ba115ce99050105fe0bf84990e6a34e40da4215819a2dba0a4cc63033a124406f81490d2508462c78afc841729bc4b641fb96c21bea0fac26f100507060e08a9283e73af40d841ed80ea14b41dd41cf922a125c24a8d3118a507060e0858f1515070654981cf1336070452d83cd078e2a3c548804f18a2350c54a8a9709e612344a689ef170a10d42c283a907fa2a620e0ca93079a2a3c68681c083c301ac37b41cf87a62a4a0e0c585153106ce2a087c282bf18342d6415b971a01b413e8df11d3105661708bd682af0d9c64b414b8b72383a095c15105f1046e0958dc28023046c0084143819a35aa08cccf50806146c2b6844109861572086c18d0d1d041e0868111053a0652082c53b082a1bca07ec22f1cb903ee4a88959130903be24684f30969030631a80bf89fa3012042c163032102066718b6917e501be25c895080d3145c21c401b89f22b82008c2d900360cdc04080690182050414e80110a6e036a008c01b070a03bc4be80ef00de006c1bd838500d20b640a0829d017e004419b8085164608bc44680fb013203f2042c01b00d20b640a0829d01de01bc1c28107010a0cdc19c8abb095903be03780c104f2006c1bd806905b2050414e8107017e0214008833706721e0407780fd04e603ec74884ac81f70a4419d8037156608bc50b40ef92ea3a3c256406f803601a416c814101de020419b8211003601a416c8141053a0414040833701f601ba08ac4f515f501be00d837b00d2030413c828906720cdc04085c30022021416c8141020a041c14e811502861e0407e827704e612b472780bf0232315c3ec80d300de032442b8dc719d233842ad83df03da141c29240fd9c9e01a416c814101fa02042e1801b066e0cbc14485a50efa18ac1f7850719c9050e1c280fb1415045600d80bf00d20b640a08105053a020419b8a0301f72e8c1a78392818302fc03480850022006c19b832f06720b641448141020a041c07e80a701820dec33689750692393c07d884906a627ca07dc2d900360ce419b8011010a02fc0348141020e19b441a829d1d05030600d833700d20b640a08105014e0a7408380bf010a004419c866d01f620d205fc069010a006c19b833905b20ebc26440698022006c19b832f01820e1408a81f5053a02fc03483e507ea385453d8ba70e5102fe14e802f07be0fbc70a816102621daa034c01b018202140088339042a02040fa806903aa076c019801b01820df416c8339065e0cdc0408011010a0e1408a81f5053a01a40ed81d503ae170c144808d102e03ac05f85a10416035c05e825b1b221b1205fc81701d602341c280d70b5a128c0af80bd017e050c181866f0bce1bfc199864911a223ec46f88e711b615342d783510bf501f6563884d158901a600d81f5053a02040ed81d7022a03041be8011066e0cbc144802100fa0194315806910f1045604085c300360cdc16c809511d20124057807d07be04545d9814b04a1045600d8337009202bc1ef88e900fa241c5d180950102170c14e8d17039e006c14e8337009202bc19788e900fa020404a83df1a2e0f8406580c106fa02140088339090204940af81b509c619ba060c085002202042e1801b066e0cbc16c828903ea0a740ed80c100fa045404a80af1aaa0f7c1f083911a2e0d740ad815f024a120208ac1151402162c50541459402162450541158182) (ReplayFast.packedGroup 6 0x16e416d802517521e940a5434b81ea172c144839f073a16e42d682db07e20f7c1a58ba902960d340eb878b0c0a15721a6c02516290d2e07a85cb05120c5a188cc3f15a50b460c0834e81eb03d429787ea855f1ea42b84285850a0f141e089ce850b27241e78b4c84db13a475140f581ea1f7a08ec1310ecd03d607a896f0acd03d61cf839d0ae60a442bd8589062203d43e085c117560d0207ac57b0b121edc2b9857b0b120c443f884e306960b442d8830301ea1d3c08e86d90dae1b243788285086e15342c8411d83de09b41b9879d069a1de426f811c81eb0b442d880f5055d0d2e137879484db09b41a5454d8a9a1e522c4c665014a1fc22bdc7f10af61f42188c3cd062115ee21183f107be156c3ca854d15f90c462b9831115a515ce3d185c307e20f7c1cf83991145159e2dd85228ac70c6455e455f8b962982299c5df0b6632da22ac4550ae61eba22bc10b08ad14be1cf839b079214ba296c5630fd90f261f8801d005600941f3802f073607dc1e4856a806300c400e8025005e1f7211ec3f1073e13a40eb85c30479149e56083c11585142e15c8de28a07029428587f689d31e4c17cc54d0fc507be1cd839f05f207bc3a042f989aa0074012808c8583010c17c42bd85820af210bc945042d1156278857a84ab038412a4439844e362208cc96502310fd6035845487db0c843bd43ad8ca63b0a1aec41906b90dd617083ac867713ec5f143378b6610e20f6c41903d902962f980a48667397c70340098002002218ac3e1127d0be61208b64857b0ae4733421780b6348a079c3e31a7503262e08332815708e460a40a589ae029427480a501e61e7428587f509ba0fc41ef87950ab6153405580c9042d03ce052850b0fea0e6c1cf8b570fd503261af85eb06020cc429940ab97122b6418a87aa814b137417085cb0a160294281838d057a0d7c32685b50fcd029628580a50fce38343c640a589ba0b8419d839b075a029405580d11c45029626e833705c20eb42e5896f062e0dd417c80a5092a1cfa052c4dd05c20cdc01283e7014a034c06483ed01e50be600e802505f10dd670682790e7d0cde26e83f509ae1374170850b0a5a172c1af838d12de0c5c1f783df006213142b385271c1a1d941ba85b507de0e7c1ce802f17560cdc0b085370262157a2b3c4d70caa1f3226ec4dd0ace16222c9c19d0381162627184d68a5b19543eb450b89ae142c32587f08a17142c29645678a161eca26ec4dd0a16159c3f1450b9c1a142a26ec4dd09ad03ce1b5863081e303cc3cf80f10e9115ee2b986510f7113361f783df099611e4266453387de00bc0b0853302b912561cf8399092915ce32c86530fad159e32b84d686eb00c400e837503c9149e1cf83990b6a149a2afc6550ec5154619c8b8686232e24188435b86b639da29bc3df003a02ba299c4df0f050cee19d84d70732160c2c58b408a5b0e7c1cd87db03de1e12291c5cd0bbe193210bc2170f55142e1cf8399006200742af85b50a490cee1f883df0ab230dc19d8375806200741ba433b86760e6c1cf852f0fd5141e2da855486770e641cd85071d6e0f9c1f88db505a60cec26383f107be0e7c01583e7154a177c5e445078a0e172c2e787ea8a0f25bc18b401b80362b8a281c3f107de0b84758838c89d31f4432a87f089c71edc26ec6570fe1051e176814689af135c580431186221e3c19387ac86230c3418887968597173c16382cb0b9a3002055c3df003a02aa26bc39907362bdc1e08aea862f0fc41ef831689ab0e641cd824489a7107c04b849d16d5132611886b680d30ff403444c18096034425fc17b014d09560998b7482e705cc12a44b587f611141d344b18132126475a43e983b233fa1bace0d0abd0aa60358d0684cb18ec6a941d9851e03ac6d24167856e0aa45b340ef89ee2c0a041c58b159900d60b3805703b2014c00e8017002a144c2a88553010600d4077826505660afc5db88f706ea2f441fc84dd077109961f4860d03b2020c01a82650032369425888f708f22a9a1f4c05303b2015c0b38083006a03bc026801d002e146c2a985bb0c4a178420b824481df1864333819902ee21e201ac4c101de020c278816700ae013402980350a3617cc25f84c9096a0f441f489ca899326341e88a26898303bc26044b5967a29f425a8b3e898f07dc5e8856a81df146c01a8053009a015c26383d30be60f3407744c782ce013428d83d309870f344df44b5891a05d425a43e982ea10dc24684ba81070fa4026851b0972020c26189ba84cb173c13244c3802e15442a98c5d1b6e130a041c3e907a6020a077c98b132a27040ba80ee81070fa40418057009a014c28d857f1322270c3a6899881070fa40b3804d01060f4c2bf89d881070fa425c8083009a146c2a884c70b9e130c4dd44c78ad610644dd44c3802e15442a984c318ba178c6d243e987d2059c026851b119e2cf21f4c3e90983015c026851b14fa0f444cb44bb8dfa327a1f4c55300ae16ec28d816707d2115c2d58427010601340ec8053002a144c25d84b1048a130c6e98d93097e131c46688ed11e2130446c44c7898e23f421c827b01aa209a263c4d311d6232c46b84c18872158c135827b166512fe6d38b3e89770ef412243e9809a014c00a851b0be60fa464f86e30d8210dc12283d10b9226344e681750ae50fa60268053006a))))) (q (q (q (ReplayFast.packedGroup 6 0x171c2ed83b1084215046da8405092a2e8c29a8559032634d415f896117a202ec2b745db8b8e10142a08421012e0ec46e48db50ab235dc26385c307f2190c4b783488bb314dc4d345d78a1a00cc21880ec822b045457c45c7880a0ec42e345d38a6e28022e3ca0d0489007624a801d076516ce6e38da4842308442d985c18a6e29322d9c53715fa143e29b82ab140108461e58210875f089429b8ab08423143c1088537075e294429b8225149d0ebe1d785c10b650ebe1d783ff141a273a2e0c3fd0b8e0894508450f842214dc2e0850e8b9b0ec4122450f8a1e172e1e18a528a1f16cc28785cb12d6273a2e5c4050b8f283411289b08a1f0f0c51342118a1e14dc37c82111661143e2e0850e8b870b0c5e887988b8314dc2dcc3d115c116de06585348b672cc44db85671431143e29b8a4d0a6e269c29b850f14010c5e27f83168b63151422345af85e617c22d5c43d0751169620087048b3b15042b545078802141a24ec545093916462808484874f34c41d3458987fa308a2bdc0191a8915e63168d528ae7018c0b483d98cfe0f646fb45678092032c5b740a9832602a20b4c16901be06ec176867d0d4e30ba177c06305dd0a6638e81bb053115360c38ba28a6f0ec40ce410f821e346228fc41d0a3d127624e83ce8a5f17340718e5917122eac6bd84291cf514b61b58d528a47127c73a451f893a15241e742c7859a0b1c0d68c0a8a0f150466345038806124c27d8e310e461144311408981960222274c13b01c605f45ff44e381a2060447443ef84ae04da1a9c25906a50f1e0718d3907dd0eae20e83f905410aae20280cd19b9019602480cb00ca2de461642a1883a36d45c083ce833b0f1c15083c70556067437c83cd15bd06760ce83c707a626941e684e2833b0f1c15083c7155e2bbc1e68adf07fa0f4c4d2804f055606744ff896d0972329c1d583eb14d6144428b8435195a05d438184dd15e22b440cc82ad095e0a4c3ab42ab878e0aaa26ac04f09a9138e6288ade89bb18346bb44d7935626a226ac44d02762fac0488c9103ae0442269c3f90949007600e84d286a300741a84127803a049a0abc01d02ad004600e80108237007408d41e9803a07a2266c01d0d41125600e891488ff007467e447d803a25da22bc01d1a2d115600e8e0a884b00745fd43f9803a17821f8c01d1ae50fbe00e8d1a87cf00745be43df803a2d6a1e7c01d07f100ce00e803284a3127c67c825087932c3458443c181d236921cfc1d902c50e766b48d44873708b463f4373836e3112177cbe5199d0036125800c833b067429a8373009206745b782a1033a0dcc1e0804916de0bba1b9c19d07a6269429a8372873316144d6419d843603441e983c71349053e6288abe801b0bb4248819d19da1a4c35286bb001a053a10dc58f078e2b02006c00d0435073e64a8c76823f00741ff81ce811300746e78421182201940248ccd018a02545c9897703620ae408f808886e70f044d142ff8bde0bfa007c00f07b50da62188da486a7173c732434d9d3e280a1a5c16902910c5e30d842485f3197c6ba40f79a4a03da177c58515cd056e12c80cd0842056a16dc58f157d0b4e2c7857f15950aae2bf8af485431614579428581a61ff207cc69d01f109b604c84a3185108f6216842f19e22e0a0f7c5c11865052e2008cfb0c4238ba08ec2d703ae32aa07ac01d06d22772078c01d18723b3432140a5836203da018c72b0381007600e839b07322b7c1e3801d07322b82017c35f05c2198c1c6402b83d615ba012c063092d007607a81ef07e20f7c00e8025073600ac052802f0062140c26e83750f2e09e4047855b050a125417c403181ea16cc017802b003a00942eb808f09a900be01880f507e20f7c01785b30a0d00c6015803101ea02942e5839f073a25bc2d684950b661f8a018c595005f03d41738bd700570e6c07a8e330b9600ac17782d2805700ac1cf80f50736174c1cc851f04d900ae1cd8e2303de25ac1cf80f50ba60e6428f85cb1c660e742d6802b004a196c3048607079214bc728852d005e06641558b1504ea1e6a017c1ef01a2098c3cd402b81ea172c1f7839f07320e74017839b029616cc015865b1c6616b417786090bca181c0b08ea30792147c72887670af20c42015c96f005603d40a585b30062172c1f7839f073a00bc2d685e502c203c4307849501ea16cc1ef801d005e02bc11e8113023903c607a814b066e052c01580f50b6600c41a9839b15a60f04568402b92de135c07a814b0b6600c42e583f107de0f7c1cf801d073a00ac1f3802f073616b429182a1154a17940b0833708aa11fc23c810b05b60c4407883c114be2a040b88a7885b71d74329876e829703d42e5814b05b6140c26e835f05c225bc18b838c85b700c407a85cb07be0e7c00e802f0736174c7198e17047a044c29b8e1b07860f3453f874d1691052e01880f50b960f7c1cf8399003a0e74017839b029638cc2e98e170b5a147c11e81130ece14dc1f883df07ce04c437f8176847b0e6400e839d005e11f422b414b81ea029424a87e280630e641cd824501ea172c144839f073a0b6c0a580310c122eda018c0f50b960a241cf839d0b7216b41f883e707be052c37f8537069600c411e813b099a04c211ec01d004a0e6c047823d1d4500c607a85b9073e0e6428f8030829714dc1a5896b01ea) (q (ReplayFast.packedGroup 6 0x2ab42c9849117ea1c6c531423b81da31444fe40ed879a03b2112c06b0e2907ee6a181cc81db07346a181fb149612e408680ec8423012c182413f80960842076c1cd08320d5c0f684b907fa1d2c09f817701da00a428641fb839a350c0fd42119a5a0c120fdc3cd097208440868aad03f62b8a086c10d039907ee0e6867303f5043620c8357021907ee25c84190a8227f4502834d129e0ff417e820d03f6113409842118972073420c85410422258c55989f7156a2aac279817903f60f3455641fb891a0ff417e820d086a07040fd84b284230f3425c81cd0832150410881b710c608345718acf02f227f2108c1cd0832300c69680ed044a2b3a076c06b183a1174231841906ae12e41fe804f05fa1d2c09f846d01da0844019422593fa08b401f8a2d0139084625c84190a8236d4106819508461d82106c3fd0176308a0f4c4711839073600981c5833a2bb2086c3fd0b12043426e8d30832f00fc37081cd086a30d20c7c04905a105ce29a84a5085a212a0b4c4370975052e42582ce8107163c041411f832e1e9c3944119880e102452b410d809e10f41f540f98a82107418a83ce81e3049c16740dd852605cc16080f90d1102260f4820c80cb155c6b48d5e80c310b42524043808606ec176822d02d2037c1ec40138a8214dc009896f0112025469b82ab080a32cc6bb85bb00c2014c2898065120e0eac0c48a0f15a6037452640618026022420282ab1a6e025429b83970a8201943e1818907e2283c56980dd149e264c52c8a41148600ec03080f081bb14dc06e40f1892205a206ec1c1134e2bec1a58a6c811314dc04486f91d3502262a080890f860192044c08900c9029620e849f1aa62e242b040898a6e280404484010932125429b8ad313b6037405283af079631444c940dd893205947098dd91a3e34e40a582fb08a63292052c5370b8e037434280a3113200fc05283351361037629b86911a92066c39a80a514da028c34686b5182a2ac2044c1c100ca022406e896f07620d242e340dd8a82100404483f1012e14dc56980dd02da276c0c7875481bb0e5c50889eb13c6010c06f82ed037608b42b940a5807e00f453b40898a6e2b4c6218a010762004c4b7853713b6022452680cf014a0912044c53701122bea052c2590842354c2008495012e150405285070aaa03c425e836b050e00545aa408985de2d840018cbc8027004c04480650a6e25c408c85c680ff014c5c980951c12259c03f8424811307142e9401380ca14dc20080130112126424a8a4c811314dc55884010a6e004c04481c50886150404a83f101ba0ec41e5894b1292047c12240dd872e264c5218a5901b2018401d8491021a2e4456981691481022600981c50a6e03740448a4c81bb14dc1d88e1b18a2289a009c537158602c40e283b10422004c2e9818301b2320412240138a6e31443de85d30092060c1688ad3044e004c29b83b11d4a2c62055c6e50155004e29b8013008e010c53e401380c60e5c1128d490d2606ec1258013121e037464d422580c60e5c0cd8b8b01ba0a62108c0b108021504108820f044a0fc404a80d50e590896108820f016206bc06c88110b26131a108c401038a14dc2a08c5104760fc404a8a11144e0894108423b8a6e2bec29b81c504760a84569893d14010a8611c8ab084770714628823b127a14dc5088211144d08ee29b8c5115a62b8429b8211001a2a72108c047042107160e28065078614dc6288ae0838b14dc561809b01b60a8411d81c5041e206a150c5d9078a019429b8ae118aa2ac2114c51f054102f6210819b017a15e426d406580ca08a22c6ceb9038101960328d0d0b8d131e29b8afa86930ff42fe8541083a36d426386391b8e34c2032c1c90b8e01944b7853714da368c34686b5009e1be41fe89711562308c1f58511195a13744ed8c1515a501960328349039314dc0e443498a6e34dc50040a5884209642a08db507fa3acc04b83490176170c5e882c9056e02921d7c5370b95019629b8065158507261e589a680cb08a42e685c712ba17342e081c900c909c606c8b6e8393018c2078537075e2ac42c68ad30e3a1a4c35886bb0392092c0dd85ff04e1163629b8dc9042216340218a848b9b01942e985c10b8e0ff41e58063081e14dc38c876d0d2605d43438cef14ee329c4d845c18e22171a114c53715f101962e387110b82152c032853704520f2c4d88cef0d1a1ad44d8803f039517062a580650a6e0ec4027858907d610f42e083fd0a82108424a89731b6a131c2f48d4d1a6a12922e3c3c30a6e2b822e0c739149d1666652850e8a6b129428684310065143e48284a50b321492153c2a71aed120607280e309490c1604c80e300650846031840f0e320c14349406580ca170205dc0991a6a0f3a032c0650a6e2bf2032c2110176143c03244438a6e14d2182c6b1039501962e38323080a12542408541084214dc1d88ad300ca083c2e685fd0bb6131c5c486350bd20c8c0288405069e35dc462817b0cba197c32d84a5118e110c2168305118638a416c84848bb70e3c463837186e22b4a2e6c4810b8e01942e645c78a6e0ec470d8a271a1e14d61e5898c8903150421080970762015c2e9840506462e4c24a80cb038e36d42ac8d770a32144c26383f90c4a16b4299865d085210b4240437186e22b0a087c05702223aa408740bb8ba6) (ReplayFast.packedGroup 6 0x20fa086c0e300ae25bc0208113021611c41dc802300e63a640ee40a9813200c400983d3134201ac102810d033205cc1548e6b05b2313405441738026013410284190a8236d44b781bf029f2d9c0ef81dd0a3200b46bc815d06aa02f2086c01307a639fc4d040f99aa60d7c13d40f79cc2115a076c2571aa60d7c13f40bd883215046da806104ae14b2030cc791a063072020c0e301320a8c14d8d791a72351468184570aad00c602081b7032a011c030802f8026106412c8d5317122eb41b5896f1d5a18e46d484df04f637440178dc5194600c42cb8adc80c3010403040a988ae0a7c2ab4069861e197c017859680c309645d684191aa60dac0d881291ba5011e12c8bad0832354c1b5801318b2025c2a08db512de011c31c80f70b6637b2023c05706d606c40938d8d03aa07442ab82f904f50106009841904b2354c5c48bad06d6316406785411b6a25bc37c81a508b2067c101827b070e374401789e50a0235d4023806100ae038c085810f07a6059421a89d50082101c261848d017a1bbc2594041931e01044e0406182ee066401883c90ed101061198040808f033c37c83d3079a26e2018c177033209ca009c0ed00262bb4023803112de0832018c03101da269c02380f9006201841388055002a043404a840519e2106460e842d0b92166425283f91b75018602380a900e201844b08069032d0186023896f0152043404a840519e210640a785991b760fe40308dd2829f29bc0238095080a33c420c851f093638ec29585ad0c3e315a00dc01b168502a60238405021a00c40a7805502e603e40548d0d029d05ce08680f9029e3434038804712c203b4018820f036605cc0c98311039506ce038804700aa025420281b283970dc41c7886c821b03e4086814f12de150420c80470596025420281cb19e1053e07685b8821b011c04a840519e2128425180ed00e229bc2dc89611a0103e6023896f01da03e40a780690b7103e6023896f012a101420c8d7707f232cc67880f9021a011c4b78405196635dc2dd84190a8236d404a8cf11af214ac2b7856b0a660eec00a8b6f04ea23da076c0ed03390036113800c81db011c07684b9041b02542028cf1083211f42a08d771b6a3aec552852b1d9507ee30f855c83e717bc17d41cb9a6a2d62076c0ed033901a602384050a82025420e83cf093632cc6da806881db011c0e580ed080a150404a841d079e126c28f84b91aee36d430f85ad0a5615ac27083b68397072c0ce419780e201541688095080a33c419181968397011c07684b9029f02542028cf1083237242a084dd196635dc6da8ecb0c3e14ac292814f0b5903e62028541012a10741e7851f1b6a03e2076c0ed033906ee5c48c6905f5063e1e689b481f303e40c741b399e2065e20c82a081530364054418f8ab22f2462b4173808e025420284190a8218d42ce852b0452184440c85b5114903b6023803107a612e404a84190a8236d42028cf118ae0fe42ac85bb0c4a03e4076850f012a101467884b9083215046da8c5707f215642dd862501f212940a7c429147903b62028559097202ec076410d894a10a451e8598808f011c0868ab0827f35e4678410d808e19cc50040478062011c1e9899e81db0f344d140478ce6011a05ec07104b2366405e8bac81bb036c2808820808f0f4c02340c38b92005400f84ae808f2624018c0470ace00c45588031008e030c39c8a008187033c56140318062011c2c780cf155100c602380310196012438b819c815707cc0614031879a03746a1858f0062011c067814f158900c607680ab008e163c253803f019e07042c682db006201f4247868b07fa0bf43608c6c81db011c2c780cf13f1037602380cf043502ae02384210a82067406e80cf079a0b6a023c1cd015612c40768a4d156207040868d370092241c5618ad318a208e457080470376072c12582ed1b9a1aba086c0ed039a02ac258810d03661362086c1cd1a8603b4500810d15c2073405584b1038229341438afa821b314405540f58386084206ec09900d60ff46cd81fb19c102ae07681cd00d62be406e8ae101ea01240558d4302e502ae0768d3715860734558841900d6063c5698c03027e29b40558c9e81eb07340768ab101ba2b840238af9149a280407a81c10b1a05bc3428b611a862bea07ac1cd00d603b406e8ae11562280457c874d14da08440dc80e3009615041eb80f50d1a2b4c35a8179048204ec0cb40f595622b8457c896f12e210640358099045e1ed4536804b02fa038c1088bef1a5a0efc2b5856f08c603d206ec0ed156225bc4b881cd083215041fe82fd0556083421a8a01021a0c4401f8ad301ba11345364173880a02540b940ed879a03b469b823b18a20b6a0b9c54118ba10642cc855d07f205ca11dc1cd047603b2155c541080a025462e8049083207ec16082aa854330740f682a08477350c11d42c188320d5c257423b847634dc16d82ab8a82101404a8c5d009210640358c1d03da2574150c4630bad08ee2a08405012a317469b84b908320b6c0fdcc2306ae34d2076c3cd03f612e4076810d149503b611d81fb039a03b42588401149629140e08a4905fa2fd401f816d086a037451f429981ae0892143cddf1b4107ee1e681fa800f001c30e41fb83f6073407684b104760a1c0e08c5115ca06cc567816d1bbe2892143c1c1156a))) (q (ReplayFast.packedGroup 6 0x4c020819501c6015c04c833d02a2006c0df897908b2004c087819501c6036c227843f0b5a077c16e85570c0a020c5698371105a20e4186883c808310642a0801b008204b471a8299003601042a08419025a004c03282a31b6a06fc06d810b01b60a240b081028083004c03284190a8236d40208e7d05360a24681805703a238fc099855907ca03840938ca88083150420c801b00ca0a24009829b0056036c020402b8a1600ac10940418026019420c85411b6a06fc020410b81c6040e0db880a80830a240208069836e1fea032c0650a8210640814065802610642a08db500ca015c03481ff040e02f4167828f1d0902f603580bc80d3015c72281e3005a06f408581391a09019620c85411b6a004c03480571c8a0192081c12d056a0b0c009801b020601ac12e8298825b0dac1b385708207015c1098d0b03c600b473181e9021500ae5af802a817b038423181331b1a04b2034c01300ae006c06d880b036e099c071810b067a2e6a032c1e3005a06f41174031946a2d4c542874d168500be2ab84411879006e20c85411b6a25bc00981bf01da00bc0ca81990132038c02b833d0036042408182a3053635e468184cd0aae019410d8c7919aa16b4302878b0b21006e009802f032a02640cc80e301da10642a08db512de01a40758e7d002600bc0cc805712de10642a08db5032a038c076809900d203ac0ee833d1d56004c4b784190a8236d40178199032a038c076809900d203ac01881650366034c13e805703ba008c19e85190b9206fc6bc8351099e095400986f9086a03b456984190776065c2b48173017a19bc00d41b38132004c4b784190a8236d402b80e301da03ac19e86f904b22eb413d845905be043c21a816795c202f63738e1880d3004c01781950132066402b80e3067a03b44b78ded017a0192017c0ed00d200ba076c41904ae03b42968bac80d309940bb801300d201ac0678273002601a4102887480d3004c0b385570a32075c0e58bc700d1059e14f8bd30406053e141806984f60964069402f84ca05dc0188ad3083215046da896f0026053c28c802f02ce04dc03441619af20572034c013019e0aa2017c26502ee00c4569896f002610640d98259005e2eb46a98b89061e0584034838c82c30ae41c381b11872039c0b0414f92de004c20c8557029e077c5d08205061e06cc13c8dfa84cb10642a08db512de099416182b504ae03b45d68459008d0996009803115a610642a08db512de06fc150826504fe010414d8c430c52340c22b87bb0eb21d54183875b0aa2197c5f481f702a909fe009805712de10642a08db50542042c0f68d0884cb004c4b784190a8236d41508057196637b41f2826484ab10fc6d2424b9a0607b46888c1c848300a40ee40a984ae354c31b8bc4814b015c68e80a8806309546a18013049609040528195036e00c420c80d3039606cc1e989a084ab004c12585190482029420c803101da15046da825512de059c09b82a884e739ac6834255835e06540db801301a6072c12a424b8482106401880ed014a06540db85411b6a25bc0098d6904e60a1c125820504063a640698469057a13bc2b48635071a09fa125c0130496155a143c0130aae2f7414f81df040a034c40542738026155c0ca81b7083206bc12582050406034c14f82558ff206cc158424b984a077c5e985bf1a4e0a0c68380d2848302940098419006203b43148195036e15046da896f04960a8414382ab04e601ac102846b04aa09040aa82530052317a155c01312de10642a08db501da0a845ee88e1059202f2143c1af050d0a8602b8021005a038474c81dd05360b3c1298c5e850f39fc139c96f01a61ca412080eb05360a0c16f8db08497004c02b8419006203b42a08db512de32cc6f683e50496099619e80bd0481092e0708e9c8483015c19e815481db004c07680f9040a034a0aac2cf1a06118c684812c8153015c6d88d8b1916044a052c0a9093e11fc20c85411b6a25bc00982410332053c2a983e90c7217c40528155041b117c27740a5802602a405284190a8236d41208199093e25bc0a783e90c7207dc0ae81a1059e026407581770062313c14182e11019053e0a7820d01cd090600980a9014a026420c85411b6a25bc02b80e3067a086c07b801312de10642a08db5013202a405280e300ae0cf410d80eb03ba08ee01185c8825304a448583ed124e0c3449542398132038c02b833d008208be684810a8437038c6f6821a814b095c0d380a484373a5403241e587a60f344e2410d92660eb449a40eb8406340c1ef40e78a8236d400c802d01ce03ac0ee81e51b4a080c74c825304c902a60188013021a0664054820d1cd6072c15480d2841b155c0a7829f040631320e5c51903ae2f1c141414f873a155a054c10d033205dc0548031083215046da896f002606fc0d9804d040a053a0d9c0d3050a03b43ff8327061a203c3698800821b004c73f810c81f3095c07c412986de2494485410d87a6004c04c805701c60cf40548031083215046da896f037e034c076810d02521064009803101a603b402b85411b6a25bc0df8d090222113c21f85ad032e135c0b94197883215046da896f0a0211b4302863307721e840398b9682530a8c14d8bcd0212340c167830508ae07442ab8065050604a42a883370cd612120b9c83b10620c9c18688530da6) (q (ReplayFast.packedGroup 6 0x146402b840507ca06fc20c854107be041c05286790f0615ac1da82e2814b1404338843f175501a600d8013053a0d04202804707c201cc2ab806101b6015c0e381ed083215046da80ff0eca008c1dc806908ee048405584750cf21e0c70f857080d30a7402b8405020e11bc12a82e905e6118c110406183da004c20c85411b6a10141f280ed12de0a84075876500460ee40a7838100c20b3c0908ca8808f004c00d829d00d20d141f283e100e6015c0df84190a82155c023851903ee0cf40728baa80d3006c009829d0832154c0524047883215046da801b00260a746cf8347008e08e403440478036004c14e8347068a0d646cf82a10702011c0d7815480e71064715817d1cf635ec69c8d9708e20d5c0308dd306a9006e00d8073002625642028095017a35dc20c806b021e33c41fc8da5085a3072054ca8316a205a459f40738026047c28c801b080a33d45c981bf00e601fc06c8a6f027e064c202801314de0074038809519e2014c20c85410ab605cc1fc848104aa0cf42d384571d5501ce009811f0a32006c67a8405012a06fc20c85411aee25bc6da83f9027e16b45e4819301ca01cc14d84570152340a039c013012a014c28c8405083235dc1fc896f037e15046da85ad01ca0cf46788429022201cc1ef80f91a1101ce20c85411b6a014c5c9802300e6077474c82750c6e354a08fc01b017b1014659406587922c0200dc41900260194026801b017a01ac6ca8c9c817b006c05e817703322032017c41900d6043c0268c8d00660da4678401b88320194035810f002600bc00d854101ae025c22a817303da046e09b841900d6043c026808f183a074c08d8e3e817b02f420c80650026006c2a0835b0712081c73e40bd817a0194009802f03ae39f205ec01300ca02f4035802f032a08440e98e7c817b019400d822500262d9c23580bd051612e41878ad2817b004c05e841900d6043c2a082cf02e6035a07bc41900d6043c04c8c8d027d01a600c8057022636c40f68b9b03ba008c0f4406580d2066400d80650a8210641ad8c19005e004c02b81c7047203dc10d81dd0052058207bc01300d2150420c801b00ca015c0e3823901fe0d6c6da802f1aee0f9407b801300d2150420c801b00ca015c0e3823901fe35dc1f2833d18ae036c1ad8c191b6a00bc0ee8111004609540ca835b071e18cc2b885f102a2098207fc0ff003101960348065033104260f2803080cb01a4009801b00ae071c08480650036106400981c70a8236d403481bf005e146408f406581fe004c14d84190a8236d40178519037e35dc1f2845700ca340a084c1090036004c02b81c7027201a20cbc73b04de1cba09cc013037e00bc28c84190a8236d408fc553023d042608481291aee0f9462b801b0026015c09c80690a82065407181510fe606ca084c01b021105860098057083215046da8519037e154c1a883ab07f2120412a8110823f04fc0ca40698026058403485410832006c0de8239027205dc3fd4019803238da034c139002606f420c85411b6a00bc28c81bf023e075c0cb8553027e01a20cbc161003604e40848177032d047e00d813902c2047c00981bd083215046da802f0a3206fc0fa81b70aa60d4409f82fe836f074455e8177036d07d600d822e836f07d43fe41618036004c0db816104370a6c2a0841906b60e220b0c013005e06dc00d8057038e086c09c81610716042412e8265063e0c4c41e426590560c24416425d90021ff4183880282c300bc009801b00ae071c10d8139083215040b0810906562004401830b101d06de00d801300ae071c20c8541036e08e40ee802d0046398c6458db084732f6416e802a836f004c017801b00ae071c10d8139036d074618d81d110060c643ff422f861e04220dbc1b706e6200c3ff826f0ac5086e20c85411b6a14640df8d791a7208e209fc099027d078e422865310bd0746416831d106d072e0f68bec832f200c40783210ff9047e04c811e805f065c01781770332202a030c1ed00c1065e0cb802f027201ac60e8477033205dc45741bd928a12e475b83d11291065e0cb801b0272035c0358c1d0832300c00982070a8211540b98daa837710b42148484836b049401941b388320cf40b18b89037615c417b825e832f004c09c804d1da105ce20c812d1c6905865c48c690c5104e600d80da826707947368b42824f068c12e410f8ba23702085c41914de0b2a017c02f044a00bc035801b0a821064085812d04ba035a085c01300ae10642a08db5005e01ac08581ff040e307423182cf022e3232085ce7d005d042621d8ad280cb06540968db51cb20bdc0dd402f803600bc2a08419025a38d4020c0d517b2208a017c0130036019402084190a8236d40df8109005e03fc0ca82a31d163962084c01b008200bc0ca801300ca10642a08db50536042407f82a300ae02640a9833d08b2155c12f82770bbe354a032c2bf00c903860fb825f0ae100be0098057008210642a08db50036036c0ca809901c60cf4032802f0fe60384081cd09022103860ca80e300ae026419e81bf0832097c6a98b890a5e32ec2de8dba805f004c00d8041032a038c02b8099067a019420c85411b6a342401740658566084c146402f8832004c02081950036038c02b8099067a019412f8d5301c2142c0da86390c6a00ba070c1df0025019620c85411b6a) (ReplayFast.packedGroup 6 0x44018863507c202fa018c405003e006c2a98013052e0d1c1a082b50832150428c851b005600440df845f00622eac6e980e08063036c6e381911bd611e401a8083006100d6422865710b900ae2a0802b0ab2004c00d802b003e004403481bd008e14640df84190a8208e42ad8229067200d412040698026014c03f801d04e1011e008802b0026006c44d801f037a011a00eca6f0039011e00981bf083215046da801d01aa011a02bc49b06ed011e28c854104520a9c0cb8acc8057101400f80db0026006c0238de700ae06f40088c0907c206fc20c85410aae187c30685ad08ca212c273812d00d200ac1678c1b0342008a034c01108323024009801b037a011c2ab861f037e18342d68465052e01a202bc78b0396077a023c013003e10140de801118120f8420c85410a32011c1ad823900ae212c22884e502b218e46d280db1b8e008c6ad825f0156029202bc45f0021011e2a98013003606f40088c0907c20f9420c854108be212c27384e5025a18e4638829703aa076c078401f8022006c00981bf083215044b78db5008e13746598da50a321194114801f0771011e009801112de011c20c85411b6a006c02b8cc101da20a202bc3e5002600444b78047083215046da801b0aa603b402b83811051015e07684190a8236d44b78013029e015c0eb82a1068e039c0c84047883215046da8095080a33c428f83b31965008e09881911019004600d8011113614040114041883207b41ab802c8047010401180130036004444d84190a8206f403e855d0c1a0ce4255804703bd01f6009801b008206f40118011113606fc20c85410a320564042860d006a0ce42558db506b608e40ee856b0b5a0384014823d092a10a45bb8484808f0b7402340418046006c20c854106f60e044b78db50495008e00d801111361404020801b0022226c03e802301062c0203ec013003606fc2a0809919e2042c25084a3037a35e46d281fa804700442a085590082004c00d8011113610642a0851b010a17cc3068035038e36d41538da519e210c42458ecb067a008c038817307be115c6308301067e01f4684816080fb059403e88e2814b020c5614023802600d42a0827100462edc15a8c6101c1008e06a81e31aea15a45ec881f00462142042c0111aed010600d80111136140400980110036226c37c8133002625bc20c85411b6a0044659801b09ba3694020809519e210a42168d7717260c8c44d8085083224c46ba82c501f237840dd4085976e0b9c241407d80e602a427a8af880e72c3407740418026004400d889b0df204cc020801312de10642a08db5002232cc00d84dd1b4a2ec4678843100af10642a08db512de004c07680eb029d01060088cb30036226c706814e8023006c00885530c3210142a080571aea05cc076804080af10642a080111b6a006c2a9860d0c3e004c0df81f700ae06f42d6845d00c2142c5ec87c500d3362c1dc4061984a0ee202bc541002210642b881f71b6a006c2a9860d0c3e004c0df8cc104ae25bc68182cf0b5a119c1dc404797b2142c1098b5f03d615d2011c07d09ea13e4597401180460f841f28013003606fc20c85411b6a155c28c804705120a5c0ea81db00ae0cbc1ad80111a0600cc030807300d20e4203ecb3509ee2cb2039c38502b2140425585a301921222030c5411b6a07dc2f883c1059d015e009801b0aae011c0ed81d503ae0a5c14484190a8236d401183fd080a0f841f2805700c201a43c183430322092c096863b073d01a631986371b4a340c01980e9085e052a030c289083236d40fb857102ae018433a867108e600b41dc8361004202141a140618a021e2c49880310792037202bc0130aae011c0eb8405029d011e009801b0aae146420c85411b6a008c1fe840507c206fc02381bd00ae08e45ec802b068e0d04172816500c22eac2f5819108ba07642198435080a0ff4034858f02cd01a61fe806907a6063a030c67100e5015e00984050046011c0de801b0aae146420c85411b6a06fc00c80bd06b601841ba8057070619943198da508ba0fdc2b480db10a220d4052807c80af036c1c88783068a015c1aa8d810ad23aba030c541083202f41ad8405008e004c00d85570a3236d40fb8061037a0e0c016406181b614040ac8060817b101402380db0026006c00c8023037a155c20c85411b6a0f841a3834103220bc40a882f50fe636940708783017a340c22e8c1c817b2fe433082e908ba11ec2194073821a0422034c9b707a22c9a023c0130036155c20c85411b6a008c20283e512de011c10180ed01d63a6468180e701d2048c0c88da514420d141a385eb055d018642880650ca2217a02bc19106623962023c1ed0832006c07c896f0a8236d4202802d0702053a016cd031a8e0b3a011c01b0026015c1f081bf083215046da80230c3e18342a989f11bde00b42d6845d087e10ca011c0130036155c20c85411b6a0a7402b81ed00c2071c034835b04721d9401183b9008e375416f8121059d011e20c8013003615041f080470aae018402b81c700d208e43b2802307760ee4198840501b636d4237825508da17c42b480730157206c052c26b103901ce20280db00fa2142034c01b008e004c1f080730aae018402b81c703da146414e81bf083215041a0806917b200ac5f68b9b014a03940808bab091219c428040a58026)))) (q (q (ReplayFast.packedGroup 6 0x134c1e740ed8462240a002c19b06d9000620a824f0ea608dc002800101d9078e4ab81b283bf339c15685c50fc9077600781c080ef07f403b4181830206ca0edc10902e208fc0e2417d9a96090c384403b807613220b6ce5f008d01a60be8068804f3b04013403182da00c20ecc5a303b1007e4ac801e81cf0fec0734019856e006205dc3fd017507662cd826c83af003c0d941cb882a072a0eac59302bd074e0ab81d1878607120e6c2470145072e1278b7f0649071e16485311b6501960328aa0837f019424340fb80ca03ea0dec06509b106ee03289da836f019470941b580ca37920d9c06515a506b60328a308353019457f419d80ca26320cbc065140106460328986831f01944b8417780ca273a0b9c065169905c60328afc82d30194593416780ca28ba0b0c06516a5057e0328afa82bb01944e6415980ca26f20abc06515c10556032899682a30194536414f80ca27420a5c065160105260328af8828f0194551413f80ca267209cc065169d04de03289c68267019458e413180ca28aa096c0651691048e0328b2a824301944e5411f80ca274a08dc065134d046603289b6822b019458c410b80ca26c2084c065156103ce032897e81df01944a940eb80ca293203ecac300cb0f342bf8065002201f2061c40101e501961e6858500ca2b9a041cb97095a19da03ec06515d101d604186150ce901860688041880635aa00fc419180614ac035807d183a013c04a83ff16b228f428e8061003e09b4020406580ca039403a404192ba0102032c0c3019e0674084809b00d603bc683820500ea01f40f6858512de0044032810b01d5019603a80110b0a03bc061819d019e042404d806b1a0e081460e8419022a129c0278e971a861d7c73e84751616066403288a881df01d40848585002203ba08ac58500ea00440618c511609043631b8cc28217030c1f78e72820f118c0834109818601d4008894d1c81041e100801c80eb067403a82d2820327c43ba876480eb030c2c280750afe2c3c662810080eb030c03a8e56820319cc55c407581a22d646648a3c8047126c011402d8b9201d400a8021082e0d5c0f8817d05e204f401640278806060c679849917ee05746a2870d06c60bec01385950b420de207fc6dd193d03e629e8c650d2903de02884be81e7185c63a84ff0ab6315c1bf84c50a0a16c2078c4030932060c6a0857b099503be3398ab681d7162c58840e981d603a2076c21d0169032602a83ff083216ac5ac8357019103ae0c1849917b6100c20b845f09f61b2c4418c071a7a03ca074c403012a105c22f8493058e0cec07483cf17ba0dac1fb81ad05921422074c4fb1bb901f62e8807c81cf114c63340e58022161a070c171038103760608b5881ab0ff42a28caf074d030e1e980c28193145428e826c818715fc1cc8011135d03061fe85170181009e17d85ed004d006e1fe801a818333a405d40bf872e010a00dc41706ae006a05ec5c916b2322403a8cb8815728f45ac83ff012a322428f8cca81530f8469040a582d6052201fc03f01272dcc1ea406980d239ea047cc650d0a024a003c60d0ab5000e0b787e90006001a046c3b91bf206d2043c397081e0f6a042c3fb1925020e1f98023184d003e11a800e80ff01ac60e407d8b9e0ef2039cddb0d0a303a034cd390f6238aa032c4f316090186035842b084e0fd40194057891a14f424b800b1cdd011e3048332808301ac238812507be3b4a01ac38306fa0102018c233028d00be2c580110afa2bfa015c10f1a560efa013c1f30c5202641e7402389fa392200fc5d103dd006615f80188037030c491401985921f4a00bc1191696104c52a401180220732009c711048900460088401083215046598db50026146420081bf083215046bb896f0c162a946238da5088e009c66d40118832006c00b801100d60ee4009804d083237bc0df845d0045005e0098011002e006c44d84190a82006400f8205040e0d6c1c8401f8a82106400c835b003d00a603280730229007e0098011009a39e400ec41900d6043c0f686d48033004c00d80171136004400e820503ae074c7068019003e00bc04b809501ae1d0a00fc60d05e60d0200cc01312de07fc103841900310076009801b002e06fc0088519009a03dc009804d1cf21064035810f1cfa07b460e808d011e117409281371b4a03e4306863b05e62e9c0438340803301ac087802c802f004c008801b002e01340358bfd0aa60f8420c810f0a8207b40168c1d08ba369431d85ae802f004400982b5056e01340358bfd07ca1064087811a8023004c00d801f037a005c00881bf0832006400e80238a8236d42ab861f02bd007620c84651096084c0304019802e004c00d82971b160aec0de8011037e10642ab861f0c1a16b423283b8802f006c008801f003201a400981bd003a035444d8519037e150400b8bd70e8608a200bc54105760adc14b805718ba005c01481dd17da1d0a00cc02b003e004420c854107c21014018835b00320e4433280be8033150420c80130036007c0de823906b600ac008829705c2006406d80350046094426f81a501c100d611d87648063106400984050aa60f8428c80110062117c0608013003e06f420c8541002201f442580db04262f5c01a8acd008e207a03ec12d0c7a13ba023c84b083236d416783f7035215a407040318832) (q (ReplayFast.packedGroup 6 0xe8a00fc1a90f8e071200bc4110d8500160668b388007039400281c10006007c0a4848f002e05bc0c7801102e225bc0588033023600a401b803b038a32242958583029613f40118385008d00ee1cb840f011d00ce00281c10006007c0a4848f002e05bc0088d43038a0e5c2078171037e07ba00fc00f00063144511800b82360f2c0e24005800600440b8804d002e003c0018005023600dc02f809b016225bc0198149093e00440b8800b036605e412385f9039a1e1c142868d0d12066c0cc8cbb0da21a0c02c844d01c60bac1968291022204bc03d400b800625bc0088171031e007c0f44005801e000c4b7818f000a0f8c005814b0022160c0b840338132063c008817107f611143918d5d1c0607a2014c09b094e06540de81b3048e0a1200fc4fd0c6a0e1403a800a802f003c001801112de05c40c78197015607141cb840f00c6005c0e0801f029225340eb811b091e00440b8800f0a9a05440b58039004b037c29e8c850dda1bcc349867d0d5a02d410c8c2e803f02541ff851f00aa00444b784450e46372c483850308b6188a00bc09507fe147c4b7818f002205c4077828107ce00140a481b30a8e046c2fc8cad007635744808108801700cc2914005809e02641f383a90a3e34ca001c00f002e001400f81c1000605bc5fa81488007007c0ea801702be002c0e084130022000a005c01f03aa02c40d7815f000a005c04d800f02923144069800a803f005c008817112de063c0af800f000a113402c80b101c6021c0a480250236007c0b281b5022606cc14e81091ade1a1434884d101521d2a00fc0170162003c002801102e2063c4b78059089a021c0a48025023600dc0af80e308261ddc04e819b0d1a1a1434586d10d221b0466c8a1f0492052c01481b30bf2091c00f81c508321d2c0f683e107c6058c1758571065a18dc1488102803f005c058800f000a00440b8818f12de016422680870292009408d815f0826123401b801e805339ec1f0874a804b038c09d8bff02ca11345f58ca707c60f74628813b00b2038c2748111036604740508e7d09e200a448d85d50b8636ba005c4130ff2002c008818b036600940bb8147006e08cc0f54025882601cc3bb813e80171ddc0904005802e0044007815102e200140b281b702ea052418b81e8800b057c00b8151007a02c4002800b0292026c069801102e2123420981bf0e62023a005c15f002e001408d801102e2054401e80b1013a1a3435a83290382003c00581b3048e06cc0a88c4b182a0422005c09b002206140df8284800b005c008815102be00140ea81c1037e1c4a002c151002e003c628814902ea00440b8803d12de063c0af804f1b461a34342868b0e161b0450f814b004a071420c807f000a06cc12385f9096e0f8c2c3810d020d001603f8463001e07b43488c51029212340088171082625bc0c7804f037e14f402b808f0e3e01f40058249020e2e5c05982f10c6e0012012c15f002205c42468413003f0e5c0474017801e005c4ae8196802f03dc007801f032e005c0a8815f0292009405281c0804b02541ff80550b5628f4225841906ae25bc6148149002205c40a88281019207646bc81b30212077c294852b0bf20a4c4944017802e05440e2815f0292009471e81c0804b00440b88149001e0a040d985f9091a0e5c0088171046a03e200fc02502360044007835d032e0ffc00f8520804b046c07b819701f600440e2807d02be05c4012814881f7253400740f781ee06240cb40f7801e31440cb80ef001e046c02a89070366070407ac1510696057a077c0551b39022e34d8040801f055c007808987a2046a007c00f003900d601a816c803b00440b8400f803a003c0e98089044a02c404d80d68113152c0e981ed06ba01ac00e8e7d1a86003c102839301ea02c40d781d5046e22f2043cb95026a05fa019c4610065005e058840f002d003e0ab80110b0e0f44007404d838a117c026400f832e003c0448171023600743e78d4301a2390c0d981c10292021c0e24089832e0074260811a801f0f44007408387c23512020c39518f5003e0088041032e003c2c3406f85ae0222007c11b003a034407b8e430366057c0b881c1001e0522020c01d031206742c3806f01de06b45ea813106ba01fc22e84630082051200ec011003a055a026c52303d1012603c8244803b0f4400e40338c6a10742b881f704a62e5c2ea81e6803b055c0e8811b02ae05c400e8033009201f439c810880930074019815112de01fc231845d06ba1064035810f03d201040848209029101060f684ff172e38041994033803a046c1c9858702e201040f6835d03860ec407d8197022e01fc2318419180607b41ae8d4300d6043c02480d1020e00cc6be808b024a11dc2718083036600a43138161127501060b381ed06ba070c08b807f00d6010409280330092065a020cdcf032d00762c3804102361064035810f040a01344b7809b01621d7c1ae807f003a07b46018d0708c611d4041811f83d205c2020c04103c205dc0ac81550a7a07cc0ae845f0b06047c6b0852303361a8c09f41f3872a096c07f41e183c2059e0688196808301040f9812101a2059a0f9c11b00c2065a020c04103c20482020c1e1008206720b0c5f70bf20582007c413001d07c63928c0c83df319463e4003837e000a0f5cddb197907a62c1814a83cb) (ReplayFast.packedGroup 6 0x5c000801307fa25bc00a841b1ba6117406a80c10ab1005600f8000800f001c00a801782e215dc0d440158002004c066896f019e031412c80211875004e000820b0f8e0d4c0c8400f812e0002005ca6f0a222d740e385310b3e2eb416180bb0361002610587c70321000e001805100fa0854000400382a2001c0e080110352008c0008003080a050c004822700f9002629f802305da037c00080031726032c003830319ea064c0b28405028601f4126843918821afc0cd86a9029a12440af833b0025000e00380110006008c0a88157035207040848395074a0a4c11680430d7a1acc00440078016003c00180010ace001c08d845f0091002e00880010006055c1ca800f001605ec67a840500460c0c7028d51078e122c0d4807d0212005c0af400b8006002c0088024801f000400880230606101404a8143019a2dbc4b78295015a005400f841b14de1fcc00c812b033e054c1e78027001e00bc0a5400f86062e5c0078128804f150c2a2896f002200bc0a58b970c220a0c2d4802a8017008c1818026800701540008405012a004400585ab083629bc3a5897901ba000a005c0010b6e002a011c001012a008c02a81b30646159c16880110006002a012c1a90292055c1ca815102be34a407f40238002159c026402184b210846cc80c71aca01b40d1822a80371ae466f8030800300040754007893e069420f8011012e356c27784fd06ca36140b180db004210140d5849d0c81000e038841b0119000601985770076000400381710292010400d8183038206340d98d370236017c0c48151000625bc05880f501d202fc0e2401b9746055c69b8088801b0b3415d81410abd000608481710002065c003814918aa00f454381b300a63674001811b00c206a403e81c108720034340815f0d32350c38e81c4801f37cc15282d50505001e00081970006008c0148157000e0e5c05e81c4800f003c020801b0052055c4a6811b0072017c0198023000e07040b5848f082a0092014c0330046001c29d800f003607042478415072a19ec07f400f801e0542011c00f02a200cc127801b03aa019420a81c119321aa43568697004602e402f811a804701040198d37129a05c401481568037006c0ab802d0366010401980230aee05c2011cd370236017c20a824f016a1a4c35d839b0e22042200dc00f02a200cc02284370036057c48b80228037006c019402d808200cc271828102ae046c02f802d0036057a016c0330a7e093c20a802c801f014400781b3030e010405783e11c8603442a6803f006610540588171023614ec02f8047049e02d4349804b003601a2023c041001e06cc72180d10236017c019803f02e2072c084400f807e00cc20a804701c205c429d804f0212003c7678156801f17e40be84a9001d013e0238165008235545d1804d807a046a023c03f008200cc20a81710bf2011c0ee400f872a320c007404782f6038c0b88303046a013408d805f0396011c084404d81a2355411281da808f33cc041888e807f0144020854b064634dc1a781b3052a059408d805f006610540e0800705da07540e7402d811602d200dc01b0d26093c20a802d177e046a016c01b0d26350c69f81c48037093c003853b00761c1c35d86df003600b40a88c9f02ad00b671c849f016201446b18ac901c605ec0d381a105160bac111821f037208d418280a7036600b409e803f1d0e1d9403b80d8807f03cc08a813300ce0f14085401b8a7600fc2a785f9003500fe11a801b83022e8a003c171000e006c019803f1a8616042938168807f011c019824f082a02c400182630076036408c8b930e6e042c5bd86c30d76122c01f40478066093c058800304c601e4023803a803700ec69b801b023500fe29f824f082a1a4c3878d3f016e04dc0cd8565007d012e0ab81c1072a1baa00dc03d000f00ec020896f1a6e001c00d81f8808f03645c9820f10390106019858100f9001e10b803b12de006c69b8003000e06cc020814f079604e2020c1c50a7e093c69f86930d76323c084400792de101451e8b59087a32bc0038d30807700040cb400f8486153a000c03b02a2003c000811a807f105c1064001800200cc04081091d4200f61e88156801f000c0d4803f007a003c102803b1cfa054201ec1c500c6010401e8415007605440e0813b049e38ac0d981b5046632fc05a4041801e08140208e7d008e123c0e2840d16e1011e0a4803d8082011c22481e30079011e628804702ad00f66288156801f00f4025809b0162035c11283a1001e0f0c09c8581024500f6025803b14ca25ec1d0800f0079012e0ab80b10136035c01d81510276012c26a8ca70e2a11341f28021012201bc08840418076054201eca750077000c0d4804f007a017403181c5007e00ec0ab8395009a046c6a1815f0a7e21040e0809b0162341c75f817100b21d340a4403d809e00ec0ab8395009a046c20a803d013602c402b81c500d6350c0af824f0a7e21040e080930212341c75f80b502e21a6c020814900b32c5c23d85a4807f00fc08440578076171a027c1b30076255c0ab404d87a200ec0ab404781fa042201dc0010e2200cc01d811b021231443558148807700ec34986871b46052401d86930d76000400184450ada06a467181088077000c5f981a88067000c0d4400182e2000c00081a880530e5408240238dba))) (q (ReplayFast.packedGroup 4 0x40078eaf000a374c22e8de9083600244b783fd01aa338400584b503ca36ea006c0011bd2071400080cf0391000e0018197000203344b78005002e004c20d80710fe6006475e800d18f2374a009c001019a033c08d80130e7a00f2009c001003e000400b8013019a25bc00280cf04b22a3432280c5001a01b416788571175005e00b8001019a107c00c801312de09640ad80cf1875003615c8d14800709a40018196800b00340088005023d00567648000801b00140a5857d035100260048000800f000421086330a9215c2002c00709fe003400080cd000a03c2006c001000e13fc067801502ae1114073800d032e000400a8157000e0094309860712de008c5ed84b51a9e3aba011c001003e000400780cf023600dc0038499002a055c27f8c1302ca1114012861b004610846c381bb0a72028c346870b079602140b94025800e1264012801c802b00540004025888a0fec6894023800e25bc0614021837e07c2003c007003b00040ab8015819e0222003c015000e00740cb8001046e033c08d8037013e1a3435a80ed02110056000801504b2004c4b7802100e2374c0f6812708c62e5c74c827a8043001c0cb8001002a0074067811b00420f2c09640218002033c08d803709d600440e2815f037e0e5c205848d0e4a027a00ec01d002b) (q (ReplayFast.packedGroup 2 0x340af4007800e05c400880090039001e0008003019e046c2a581bf181a0004007868b0d821a145b6868d0d021ad400180cf02360f440ab8eaf00e2106c00281c1031e00dc076801b021206cc02d8c4b029205bc50f814b000e37e4080808c800f00046e9845d12de09646108035000e005428a84ec8013) (ReplayFast.packedGroup 1 0x80110352160400140018002161a001c07d0003000400281c1000e007c0e28011001a0e5c0af8491081600040018171019e008408d4007800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22204 : (runProg 6 (evenMask 217) (s22204,get4 s22204 0) p22204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h80 h85 h86 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u36 Z2653 36) 52) 56)
  have u50 := (R u56 (R u52 (R u36 Z2659 36) 52) 56)
  have u60 := (R u56 (R u52 (R u36 Z2664 36) 52) 56)
  have u20 := (R u56 (R u52 (R u36 Z2666 36) 52) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s22204 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4756 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,(R (R (R Z6938 u16 16) u80 80) u104 104),Z1021,Z1021⟩,(R u101 Z1939 101),Z3183⟩,⟨⟨Z175,(R Z5090 u86 86),Z175,Z175⟩,⟨(R Z1252 u120 120),Z7259,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u108 (R Z2270 u100 100) 108),Z3326⟩,⟨⟨Z492,(R Z5431 u86 86),Z492,Z492⟩,⟨(R Z1499 u85 85),(R (R (R Z7467 u16 16) u80 80) u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R (R Z2485 u80 80) u104 104),Z3750⟩,⟨⟨Z705,(R Z6538 u104 104),Z705,Z705⟩,Z1643,(R u56 (R u52 Z2866 52) 56),(R Z4270 u20 20)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4792 u8 8) u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6983,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u101 Z2000 101),Z3204⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5159 u50 50),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1352,(R Z7372 u104 104),Z1352,Z1352⟩,(R u101 Z2320 101),Z3434⟩,⟨⟨(R u91 Z548 91),(R Z5579 u51 51),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1515,Z7554,Z1515,Z1515⟩,(R Z2589 u116 116),Z3879⟩,⟨⟨Z763,(R (R Z6782 u16 16) u80 80),Z763,Z763⟩,Z1712,(R u121 Z2939 121),(R Z4458 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4846 u8 8) u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R Z7045 u104 104),Z1112,Z1112⟩,Z2148,Z3259⟩,⟨⟨Z347,(R Z5221 u86 86),Z347,Z347⟩,⟨(R u91 Z1385 91),(R (R Z7425 u16 16) u80 80),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2371,Z3524⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5854 u50 50) u51 51) u60 60),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1548 u86 86),(R Z7745 u104 104),(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R u101 Z2729 101),(R (R Z4032 u8 8) u51 51)⟩,⟨⟨(R u65 Z872 65),Z6843,(R u65 Z872 65),(R u65 Z872 65)⟩,(R u36 Z1819 36),(R u121 Z2980 121),(R Z4612 u60 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5065,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1196 u85 85),Z7182,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u108 Z2203 108),Z3296⟩,⟨⟨(R u65 Z434 65),(R Z5361 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1427 91),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2420,Z3635⟩,⟨⟨Z669,(R (R Z6294 u16 16) u80 80),Z669,Z669⟩,(R u91 Z1590 91),Z2806,Z4162⟩,⟨⟨(R Z932 u86 86),Z6883,(R Z932 u86 86),(R Z932 u86 86)⟩,(R u101 Z1891 101),(R u121 Z3136 121),(R Z4686 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4761 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1032,(R (R Z6944 u16 16) u80 80),Z1032,Z1032⟩,(R u37 Z1962 37),Z3188⟩,⟨⟨Z188,(R Z5095 u86 86),Z188,Z188⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7293 u16 16) u80 80),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 (R Z2275 u100 100) 108),Z3375⟩,⟨⟨Z504,(R (R Z5451 u60 60) u86 86),Z504,Z504⟩,⟨Z1503,(R (R Z7478 u16 16) u80 80),Z1503,Z1503⟩,(R u121 Z2525 121),Z3813⟩,⟨⟨Z715,(R (R Z6716 u16 16) u80 80),Z715,Z715⟩,(R Z1653 u80 80),(R u56 Z2873 56),(R (R Z4304 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4800 u8 8) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1098 21),Z6995,(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u121 Z2096 121),Z3209⟩,⟨⟨Z295,(R Z5175 u60 60),Z295,Z295⟩,⟨Z1356,(R (R Z7399 u16 16) u80 80),Z1356,Z1356⟩,Z2336,Z3446⟩,⟨⟨(R u91 Z557 91),(R Z5645 u51 51),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1519,Z7646,Z1519,Z1519⟩,(R Z2593 u116 116),(R Z3978 u8 8)⟩,⟨⟨Z768,(R (R Z6787 u16 16) u80 80),Z768,Z768⟩,(R Z1760 u100 100),(R u121 Z2943 121),(R Z4502 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4874 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R (R Z7071 u16 16) u80 80),Z1148,Z1148⟩,(R u108 Z2156 108),Z3264⟩,⟨⟨Z352,(R (R Z5318 u20 20) u86 86),Z352,Z352⟩,⟨(R u91 Z1390 91),(R (R Z7431 u16 16) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2378,Z3566⟩,⟨⟨(R Z640 u5 5),(R Z5998 u104 104),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1554 27),(R Z7770 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2740 101),Z4088⟩,⟨⟨(R (R Z905 u20 20) u50 50),Z6853,(R (R Z905 u20 20) u50 50),(R (R Z905 u20 20) u50 50)⟩,(R u36 Z1825 36),(R u57 (R u27 Z3015 27) 57),Z4646⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5074 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,(R (R Z7192 u16 16) u80 80),Z1201,Z1201⟩,Z2214,Z3303⟩,⟨⟨(R u65 Z447 65),(R Z5388 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1446,(R (R Z7451 u16 16) u80 80),Z1446,Z1446⟩,Z2431,Z3661⟩,⟨⟨Z677,(R (R Z6308 u16 16) u80 80),Z677,Z677⟩,(R u91 Z1597 91),Z2850,(R Z4178 u60 60)⟩,⟨⟨(R u91 Z964 91),Z6906,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1895 101),(R u121 Z3143 121),(R (R Z4698 u51 51) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4768 u8 8) u20 20),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1039 u116 116),(R Z6951 u104 104),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u37 Z1972 37),Z3195⟩,⟨⟨(R Z192 u100 100),(R Z5101 u86 86),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1307,(R (R Z7298 u16 16) u80 80),Z1307,Z1307⟩,(R u37 Z2291 37),Z3382⟩,⟨⟨Z509,(R Z5474 u86 86),Z509,Z509⟩,⟨Z1507,(R (R Z7487 u16 16) u80 80),Z1507,Z1507⟩,Z2573,Z3823⟩,⟨⟨(R Z719 u80 80),Z6729,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1657 u80 80),(R u57 Z2915 57),(R (R Z4346 u50 50) u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4806 u8 8) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1102 21),(R Z7013 u104 104),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u121 Z2109 121),Z3234⟩,⟨⟨Z300,(R Z5181 u50 50),Z300,Z300⟩,⟨(R u27 Z1365 27),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2348,Z3489⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5735 u60 60),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1529,(R Z7664 u104 104),Z1529,Z1529⟩,(R Z2642 u116 116),(R (R Z3991 u8 8) u86 86)⟩,⟨⟨(R Z773 u80 80),(R Z6798 u104 104),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1765,(R u57 Z2956 57),(R Z4530 u50 50)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4886 u8 8) u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1180,(R Z7110 u104 104),Z1180,Z1180⟩,Z2160,(R u56 Z3272 56)⟩,⟨⟨Z391,(R (R (R Z5324 u20 20) u60 60) u86 86),Z391,Z391⟩,⟨(R u27 Z1395 27),(R (R Z7435 u16 16) u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2382,Z3603⟩,⟨⟨Z647,(R Z6070 u104 104),Z647,Z647⟩,⟨(R u27 Z1564 27),(R Z7803 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2784,(R Z4126 u20 20)⟩,⟨⟨Z911,(R Z6861 u104 104),Z911,Z911⟩,(R u52 (R u36 Z1834 36) 52),(R u121 (R u91 Z3041 91) 121),(R Z4664 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5080 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z7197 u16 16) u80 80),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,(R u108 Z2253 108),(R Z3312 u120 120)⟩,⟨⟨Z471,(R Z5402 u20 20),Z471,Z471⟩,⟨Z1476,(R (R Z7456 u16 16) u80 80),Z1476,Z1476⟩,Z2435,Z3668⟩,⟨⟨Z681,(R (R (R Z6320 u16 16) u80 80) u104 104),Z681,Z681⟩,Z1621,(R Z2856 u120 120),Z4222⟩,⟨⟨(R u91 Z973 91),Z6921,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1899 101),Z3155,(R Z4724 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4783 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1053 21),(R Z6974 u104 104),(R u21 Z1053 21),(R u21 Z1053 21)⟩,(R u101 Z1996 101),Z3199⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z5116,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1345,(R (R Z7304 u16 16) u80 80),Z1345,Z1345⟩,(R u101 Z2311 101),Z3388⟩,⟨⟨(R u27 Z531 27),(R Z5492 u86 86),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1511,(R Z7523 u104 104),Z1511,Z1511⟩,Z2585,Z3868⟩,⟨⟨(R Z723 u80 80),Z6762,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2933 121),(R Z4398 u50 50)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4827 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1106,Z7024,Z1106,Z1106⟩,(R Z2140 u44 44),Z3251⟩,⟨⟨(R Z326 u5 5),(R Z5214 u86 86),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1381 91),(R (R Z7409 u16 16) u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2355 u38 38),Z3517⟩,⟨⟨Z605,(R Z5805 u50 50),Z605,Z605⟩,⟨Z1539,Z7731,Z1539,Z1539⟩,Z2700,(R Z4002 u8 8)⟩,⟨⟨Z830,Z6829,Z830,Z830⟩,(R Z1813 u100 100),(R u121 Z2976 121),Z4552⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4892 u8 8) u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1184,(R Z7147 u104 104),Z1184,Z1184⟩,(R Z2193 u44 44),(R u56 Z3284 56)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z5333 u20 20),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u91 Z1423 91),(R (R Z7441 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2401,Z3616⟩,⟨⟨Z660,(R (R Z6174 u16 16) u80 80),Z660,Z660⟩,(R u91 Z1580 91),(R (R Z2802 u86 86) u120 120),Z4142⟩,⟨⟨Z925,Z6872,Z925,Z925⟩,(R u37 Z1885 37),(R u57 Z3106 57),(R (R Z4674 u50 50) u51 51)⟩⟩,⟨⟨⟨Z141,(R (R Z5085 u20 20) u60 60),Z141,Z141⟩,⟨Z1244,Z7239,Z1244,Z1244⟩,(R u108 Z2261 108),(R Z3316 u120 120)⟩,⟨⟨Z484,(R (R Z5410 u20 20) u51 51),Z484,Z484⟩,⟨(R Z1494 u85 85),(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2449,Z3718⟩,⟨⟨Z691,(R (R Z6342 u16 16) u80 80),Z691,Z691⟩,(R Z1632 u16 16),(R u56 Z2862 56),(R Z4244 u60 60)⟩,⟨⟨(R u91 Z982 91),(R (R Z6934 u16 16) u80 80),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1904 101),Z3178,(R Z4751 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4757 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1026,(R (R Z6940 u16 16) u80 80),Z1026,Z1026⟩,(R u101 Z1940 101),Z3184⟩,⟨⟨Z178,(R Z5091 u86 86),Z178,Z178⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z7267 u104 104),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,(R u108 (R Z2271 u100 100) 108),Z3353⟩,⟨⟨Z497,(R Z5432 u86 86),Z497,Z497⟩,⟨Z1500,(R (R Z7474 u16 16) u80 80),Z1500,Z1500⟩,(R u121 Z2516 121),Z3756⟩,⟨⟨Z706,(R Z6540 u104 104),Z706,Z706⟩,Z1645,(R u56 (R u52 Z2870 52) 56),(R Z4286 u20 20)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4793 u8 8) u20 20) u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6986,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u56 (R u36 Z2028 36) 56),Z3206⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z5165,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1353,(R Z7374 u104 104),Z1353,Z1353⟩,(R u101 Z2322 101),Z3441⟩,⟨⟨(R u91 Z550 91),Z5587,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1516,Z7556,Z1516,Z1516⟩,(R Z2590 u116 116),Z3880⟩,⟨⟨Z764,(R (R Z6783 u16 16) u80 80),Z764,Z764⟩,(R (R Z1737 u38 38) u50 50),(R u121 Z2940 121),(R Z4460 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4847 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,(R Z7060 u104 104),Z1113,Z1113⟩,Z2152,Z3260⟩,⟨⟨Z348,(R (R Z5314 u20 20) u86 86),Z348,Z348⟩,⟨(R u91 Z1387 91),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2374,Z3525⟩,⟨⟨Z618,(R Z5872 u60 60),Z618,Z618⟩,⟨(R Z1550 u86 86),(R Z7747 u104 104),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u101 Z2732 101),(R (R Z4038 u8 8) u60 60)⟩,⟨⟨(R Z878 u85 85),Z6846,(R Z878 u85 85),(R Z878 u85 85)⟩,(R u52 (R u36 Z1821 36) 52),(R u121 Z2981 121),Z4614⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5066,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1197 u85 85),(R (R Z7188 u16 16) u80 80),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u108 Z2205 108),Z3297⟩,⟨⟨(R u65 Z437 65),(R Z5366 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1428 91),(R (R Z7447 u16 16) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2427,Z3637⟩,⟨⟨Z670,(R (R Z6296 u16 16) u80 80),Z670,Z670⟩,(R u91 Z1591 91),(R u56 Z2815 56),Z4164⟩,⟨⟨Z933,(R Z6893 u104 104),Z933,Z933⟩,(R u101 Z1892 101),(R u121 Z3137 121),(R Z4688 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4762 u8 8) u50 50),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1036,(R (R Z6945 u16 16) u80 80),Z1036,Z1036⟩,(R u37 Z1969 37),Z3192⟩,⟨⟨(R Z189 u100 100),(R (R Z5097 u51 51) u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7295 u16 16) u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2276,Z3376⟩,⟨⟨Z506,(R Z5452 u86 86),Z506,Z506⟩,⟨Z1504,(R (R Z7480 u16 16) u80 80),Z1504,Z1504⟩,(R u121 Z2529 121),Z3816⟩,⟨⟨Z716,Z6721,Z716,Z716⟩,Z1654,(R u56 (R u52 Z2876 52) 56),(R Z4306 u20 20)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4801 u8 8) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1099 21),(R Z7001 u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u121 Z2100 121),Z3210⟩,⟨⟨(R Z296 u86 86),Z5176,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1357,(R (R Z7400 u16 16) u80 80),Z1357,Z1357⟩,Z2341,Z3447⟩,⟨⟨(R u91 Z558 91),Z5661,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1520,(R Z7652 u104 104),Z1520,Z1520⟩,Z2632,(R Z3982 u8 8)⟩,⟨⟨Z770,(R (R Z6788 u16 16) u80 80),Z770,Z770⟩,(R Z1761 u100 100),(R u121 Z2944 121),(R Z4504 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4876 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1151 21),(R (R Z7072 u16 16) u80 80),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u108 Z2157 108),(R u56 Z3266 56)⟩,⟨⟨Z380,(R (R Z5319 u20 20) u86 86),Z380,Z380⟩,⟨(R u91 Z1391 91),(R (R Z7432 u16 16) u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2379,Z3589⟩,⟨⟨(R Z642 u5 5),(R Z6000 u104 104),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1558 27),(R Z7771 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2753,(R Z4098 u50 50)⟩,⟨⟨(R (R Z906 u20 20) u50 50),(R Z6857 u104 104),(R (R Z906 u20 20) u50 50),(R (R Z906 u20 20) u50 50)⟩,(R u52 (R u36 Z1828 36) 52),(R u121 (R u91 Z3029 91) 121),(R Z4650 u50 50)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5076 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1205 56),(R (R Z7193 u16 16) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2222,Z3306⟩,⟨⟨(R u65 Z450 65),(R (R Z5394 u20 20) u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R (R Z7452 u16 16) u80 80),Z1447,Z1447⟩,Z2432,Z3663⟩,⟨⟨Z678,(R (R Z6310 u16 16) u80 80),Z678,Z678⟩,(R u91 Z1598 91),(R Z2853 u120 120),(R Z4180 u60 60)⟩,⟨⟨(R u91 Z967 91),(R Z6909 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1896 101),(R u121 Z3144 121),(R (R Z4700 u51 51) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4776 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1040 u116 116),Z6953,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u37 Z1973 37),Z3196⟩,⟨⟨(R Z193 u100 100),Z5108,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1324,(R (R (R Z7299 u16 16) u80 80) u104 104),Z1324,Z1324⟩,(R u101 Z2304 101),Z3384⟩,⟨⟨Z510,(R Z5479 u86 86),Z510,Z510⟩,⟨Z1508,Z7506,Z1508,Z1508⟩,Z2574,Z3854⟩,⟨⟨(R Z720 u80 80),(R Z6740 u104 104),(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1658 u80 80),(R u121 Z2930 121),(R (R Z4348 u50 50) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4807 u8 8) u50 50) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1103 21),(R Z7014 u104 104),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2112,Z3239⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z5184 u51 51) u60 60),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1378 91),(R (R Z7405 u16 16) u80 80),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2351 u38 38),Z3491⟩,⟨⟨Z593,(R Z5750 u60 60),Z593,Z593⟩,⟨Z1532,(R Z7665 u104 104),Z1532,Z1532⟩,(R Z2644 u116 116),(R (R Z3992 u8 8) u86 86)⟩,⟨⟨(R Z774 u80 80),Z6800,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1808,(R u121 Z2973 121),(R Z4532 u50 50)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4887 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1181,(R Z7129 u104 104),Z1181,Z1181⟩,Z2161,(R u56 Z3273 56)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5325 u20 20) u86 86),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u27 Z1400 27),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2388,Z3613⟩,⟨⟨Z648,(R Z6072 u104 104),Z648,Z648⟩,⟨(R u27 Z1565 27),(R Z7807 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2796,(R Z4128 u20 20)⟩,⟨⟨Z913,(R Z6862 u104 104),Z913,Z913⟩,(R u52 (R u36 Z1837 36) 52),(R u108 Z3090 108),Z4666⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5081 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1232,(R (R Z7199 u16 16) u80 80),Z1232,Z1232⟩,(R u108 Z2255 108),Z3313⟩,⟨⟨Z472,(R (R (R Z5403 u20 20) u50 50) u51 51),Z472,Z472⟩,⟨Z1477,(R (R Z7458 u16 16) u80 80),Z1477,Z1477⟩,Z2437,Z3670⟩,⟨⟨Z688,(R (R Z6326 u16 16) u80 80),Z688,Z688⟩,Z1628,(R Z2857 u120 120),Z4226⟩,⟨⟨(R u91 Z977 91),Z6926,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1901 101),Z3158,(R Z4726 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4784 u8 8) u20 20) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6976,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u101 Z1997 101),Z3200⟩,⟨⟨Z247,Z5127,Z247,Z247⟩,⟨Z1347,(R (R Z7305 u16 16) u80 80),Z1347,Z1347⟩,(R u101 Z2313 101),Z3390⟩,⟨⟨(R u91 Z541 91),(R Z5493 u86 86),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1512,Z7525,Z1512,Z1512⟩,Z2586,Z3873⟩,⟨⟨Z724,(R (R Z6764 u16 16) u80 80),Z724,Z724⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2935 121),(R Z4400 u50 50)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4831 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,Z7028,Z1107,Z1107⟩,(R u108 Z2144 108),Z3252⟩,⟨⟨Z332,(R Z5215 u86 86),Z332,Z332⟩,⟨(R u91 Z1382 91),(R (R Z7410 u16 16) u80 80),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2358,Z3519⟩,⟨⟨(R u108 Z606 108),(R Z5841 u50 50),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1542,(R Z7733 u104 104),Z1542,Z1542⟩,(R u37 Z2703 37),(R Z4006 u8 8)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6839,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1814 u100 100),(R u121 Z2977 121),Z4594⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4896 u8 8) u51 51),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R (R Z7173 u16 16) u80 80),Z1193,Z1193⟩,(R u108 Z2197 108),Z3291⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z5337 u20 20) u60 60),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1424 91),(R (R Z7442 u16 16) u80 80),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2406,Z3620⟩,⟨⟨Z665,(R (R Z6176 u16 16) u80 80),Z665,Z665⟩,(R u91 Z1584 91),(R (R Z2803 u86 86) u120 120),Z4146⟩,⟨⟨Z929,Z6873,Z929,Z929⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u57 Z3112 57),(R (R Z4676 u50 50) u51 51)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z5086 u20 20),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R Z1249 u86 86) u120 120),Z7242,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,(R u108 Z2262 108),Z3319⟩,⟨⟨Z485,(R (R Z5415 u20 20) u60 60),Z485,Z485⟩,⟨(R Z1495 u85 85),(R (R (R Z7463 u16 16) u80 80) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u108 Z2462 108),Z3742⟩,⟨⟨Z702,(R (R Z6346 u16 16) u80 80),Z702,Z702⟩,Z1634,(R u56 Z2863 56),Z4250⟩,⟨⟨Z985,(R (R Z6935 u16 16) u80 80),Z985,Z985⟩,(R u101 Z1936 101),Z3180,(R (R Z4752 u8 8) u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4759 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1027,(R (R Z6941 u16 16) u80 80),Z1027,Z1027⟩,(R u101 Z1941 101),Z3186⟩,⟨⟨Z181,(R Z5093 u86 86),Z181,Z181⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7271 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2272 108),Z3372⟩,⟨⟨Z499,(R Z5441 u86 86),Z499,Z499⟩,⟨Z1501,(R (R Z7476 u16 16) u80 80),Z1501,Z1501⟩,(R u121 Z2519 121),Z3810⟩,⟨⟨Z707,(R Z6570 u104 104),Z707,Z707⟩,Z1647,(R u56 (R u52 Z2871 52) 56),(R (R Z4292 u20 20) u50 50)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4796 u8 8) u20 20) u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1096 21),Z6992,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u57 Z2067 57),Z3207⟩,⟨⟨Z288,Z5171,Z288,Z288⟩,⟨Z1354,Z7383,Z1354,Z1354⟩,Z2325,Z3443⟩,⟨⟨(R u91 Z554 91),Z5596,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1517,Z7565,Z1517,Z1517⟩,(R Z2591 u116 116),Z3881⟩,⟨⟨Z765,(R (R Z6784 u16 16) u80 80),Z765,Z765⟩,Z1755,(R u121 Z2941 121),(R Z4490 u50 50)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4856 u8 8) u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z7068 u16 16) u80 80),Z1114,Z1114⟩,(R u108 Z2154 108),Z3262⟩,⟨⟨Z349,(R (R Z5315 u20 20) u86 86),Z349,Z349⟩,⟨(R u91 Z1388 91),(R (R Z7428 u16 16) u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2376,Z3545⟩,⟨⟨Z621,(R (R Z5970 u16 16) u80 80),Z621,Z621⟩,⟨(R Z1551 u86 86),Z7756,(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u101 Z2734 101),(R (R Z4040 u8 8) u60 60)⟩,⟨⟨Z883,Z6847,Z883,Z883⟩,(R u36 Z1822 36),(R u121 Z2982 121),Z4622⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5072,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1198 u85 85),(R (R Z7190 u16 16) u80 80),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2207,Z3300⟩,⟨⟨(R u65 Z441 65),(R Z5383 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1429 91),(R (R Z7448 u16 16) u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2429,Z3639⟩,⟨⟨Z671,(R (R Z6302 u16 16) u80 80),Z671,Z671⟩,(R u91 Z1592 91),(R Z2832 u51 51),(R Z4166 u50 50)⟩,⟨⟨(R Z934 u86 86),Z6901,(R Z934 u86 86),(R Z934 u86 86)⟩,(R u101 Z1893 101),(R u121 Z3138 121),(R Z4690 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4765 u8 8) u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1037 u116 116),Z6947,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u37 Z1970 37),Z3193⟩,⟨⟨(R Z190 u100 100),(R (R Z5099 u60 60) u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7296 u16 16) u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u37 Z2278 37),Z3378⟩,⟨⟨Z507,(R Z5453 u86 86),Z507,Z507⟩,⟨Z1505,(R (R Z7482 u16 16) u80 80),Z1505,Z1505⟩,(R u121 Z2532 121),Z3817⟩,⟨⟨Z717,(R Z6723 u104 104),Z717,Z717⟩,(R Z1655 u80 80),(R u56 (R u52 Z2877 52) 56),(R Z4312 u20 20)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4802 u8 8) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1100 21),Z7006,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u121 Z2102 121),Z3211⟩,⟨⟨(R Z297 u86 86),Z5177,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1358,(R (R Z7401 u16 16) u80 80),Z1358,Z1358⟩,Z2342,Z3449⟩,⟨⟨Z560,(R Z5688 u51 51),Z560,Z560⟩,⟨Z1525,(R Z7661 u104 104),Z1525,Z1525⟩,Z2639,(R (R Z3986 u8 8) u20 20)⟩,⟨⟨(R Z771 u80 80),(R (R Z6790 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1762 u100 100),(R u121 Z2945 121),Z4508⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4882 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1152 21),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u108 Z2158 108),Z3267⟩,⟨⟨Z382,(R (R Z5320 u20 20) u86 86),Z382,Z382⟩,⟨(R u91 Z1392 91),(R (R Z7433 u16 16) u80 80),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2380,Z3591⟩,⟨⟨(R Z643 u5 5),(R (R Z6042 u16 16) u80 80),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1559 27),(R Z7773 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u56 Z2768 56),(R Z4110 u60 60)⟩,⟨⟨(R Z908 u50 50),(R Z6858 u104 104),(R Z908 u50 50),(R Z908 u50 50)⟩,(R u52 (R u36 Z1830 36) 52),(R u121 (R u91 Z3038 91) 121),(R Z4652 u50 50)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5077 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1210 56),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u108 Z2250 108),Z3309⟩,⟨⟨Z455,(R (R Z5400 u20 20) u60 60),Z455,Z455⟩,⟨(R u21 Z1455 21),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2433,Z3665⟩,⟨⟨Z679,(R (R Z6316 u16 16) u80 80),Z679,Z679⟩,Z1603,(R Z2854 u120 120),Z4182⟩,⟨⟨(R u91 Z970 91),Z6911,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1897 101),(R u121 Z3149 121),(R Z4708 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4777 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1041 u116 116),Z6956,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u37 Z1974 37),Z3197⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5112 u60 60),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1330,(R (R Z7301 u16 16) u80 80),Z1330,Z1330⟩,(R u101 Z2307 101),Z3385⟩,⟨⟨Z511,(R Z5481 u86 86),Z511,Z511⟩,⟨Z1509,Z7509,Z1509,Z1509⟩,Z2577,Z3861⟩,⟨⟨(R Z721 u80 80),Z6754,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2931 121),(R (R Z4360 u60 60) u86 86)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4810 u8 8) u60 60) u86 86),Z35,Z35⟩,⟨(R u21 Z1104 21),(R Z7015 u104 104),(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2117,Z3245⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z5190 u60 60),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1379 91),(R (R Z7406 u16 16) u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2353 u38 38),Z3495⟩,⟨⟨(R u108 Z595 108),(R Z5751 u60 60),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1533,Z7673,Z1533,Z1533⟩,(R Z2645 u116 116),(R Z3994 u8 8)⟩,⟨⟨(R Z775 u80 80),Z6819,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1811,(R u121 Z2974 121),(R Z4542 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4888 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z7137 u104 104),Z1182,Z1182⟩,Z2162,(R u56 Z3278 56)⟩,⟨⟨(R Z402 u104 104),(R (R Z5326 u20 20) u86 86),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u91 Z1421 91),(R (R Z7438 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2389,Z3614⟩,⟨⟨Z656,Z6080,Z656,Z656⟩,(R u27 Z1566 27),(R Z2800 u120 120),(R Z4130 u86 86)⟩,⟨⟨Z918,Z6869,Z918,Z918⟩,(R u37 Z1882 37),(R u108 Z3097 108),Z4670⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5082 u20 20) u50 50),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1233,(R (R Z7200 u16 16) u80 80),Z1233,Z1233⟩,(R u108 Z2256 108),(R Z3314 u120 120)⟩,⟨⟨Z475,(R (R (R Z5405 u20 20) u50 50) u60 60),Z475,Z475⟩,⟨Z1483,(R (R Z7459 u16 16) u80 80),Z1483,Z1483⟩,Z2438,Z3708⟩,⟨⟨Z689,(R (R Z6328 u16 16) u80 80),Z689,Z689⟩,(R Z1629 u16 16),Z2858,(R Z4230 u50 50)⟩,⟨⟨(R u91 Z979 91),Z6927,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1902 101),Z3172,(R Z4728 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4785 u8 8) u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6977,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u101 Z1998 101),Z3201⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5131,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1350,(R Z7312 u104 104),Z1350,Z1350⟩,(R u101 Z2316 101),Z3415⟩,⟨⟨(R u91 Z544 91),(R (R (R Z5500 u51 51) u60 60) u86 86),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1513,(R Z7531 u104 104),Z1513,Z1513⟩,Z2587,Z3874⟩,⟨⟨Z739,(R Z6771 u104 104),Z739,Z739⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2936 121),(R Z4412 u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4838 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,Z7035,Z1108,Z1108⟩,(R u108 Z2145 108),Z3257⟩,⟨⟨Z334,(R (R Z5216 u50 50) u86 86),Z334,Z334⟩,⟨(R u91 Z1383 91),(R (R Z7423 u16 16) u80 80),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2361,Z3521⟩,⟨⟨(R u108 Z607 108),(R Z5845 u51 51),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1545,(R Z7742 u104 104),Z1545,Z1545⟩,(R u37 (R u21 Z2710 21) 37),(R (R Z4026 u8 8) u50 50)⟩,⟨⟨(R u65 Z859 65),(R Z6840 u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,(R Z1815 u100 100),(R u121 Z2978 121),(R Z4598 u50 50)⟩⟩,⟨⟨⟨Z88,(R (R Z4901 u8 8) u60 60),Z88,Z88⟩,⟨Z1194,Z7177,Z1194,Z1194⟩,(R u108 Z2198 108),Z3293⟩,⟨⟨Z406,(R Z5338 u20 20),Z406,Z406⟩,⟨(R u91 Z1425 91),(R (R Z7443 u16 16) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2409,Z3632⟩,⟨⟨Z666,(R (R Z6234 u16 16) u80 80),Z666,Z666⟩,(R u91 Z1585 91),(R Z2804 u86 86),Z4148⟩,⟨⟨(R Z930 u86 86),Z6877,(R Z930 u86 86),(R Z930 u86 86)⟩,(R u101 Z1889 101),(R u57 Z3118 57),(R (R Z4682 u50 50) u60 60)⟩⟩,⟨⟨⟨Z172,(R Z5087 u20 20),Z172,Z172⟩,⟨(R (R Z1250 u86 86) u120 120),(R Z7249 u104 104),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,(R u108 Z2265 108),Z3321⟩,⟨⟨Z488,(R (R Z5416 u20 20) u60 60),Z488,Z488⟩,⟨Z1496,(R (R (R Z7465 u16 16) u80 80) u104 104),Z1496,Z1496⟩,(R u108 Z2467 108),Z3746⟩,⟨⟨Z703,(R (R Z6348 u16 16) u80 80),Z703,Z703⟩,Z1636,(R u56 (R u52 Z2864 52) 56),(R (R Z4254 u20 20) u86 86)⟩,⟨⟨Z1016,(R (R Z6936 u16 16) u80 80),Z1016,Z1016⟩,(R u101 Z1937 101),Z3181,(R (R Z4753 u8 8) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4760 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,(R (R Z6943 u16 16) u80 80),Z1029,Z1029⟩,(R u37 Z1960 37),Z3187⟩,⟨⟨Z184,(R Z5094 u86 86),Z184,Z184⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7291,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 (R Z2274 u100 100) 108),Z3373⟩,⟨⟨Z501,(R Z5443 u86 86),Z501,Z501⟩,⟨Z1502,(R (R Z7477 u16 16) u80 80),Z1502,Z1502⟩,(R u121 Z2523 121),Z3811⟩,⟨⟨Z714,(R Z6624 u104 104),Z714,Z714⟩,Z1650,(R u56 (R u52 Z2872 52) 56),(R (R Z4302 u20 20) u60 60)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4798 u8 8) u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1097 21),(R Z6993 u104 104),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u121 Z2093 121),Z3208⟩,⟨⟨(R Z294 u86 86),(R Z5172 u50 50),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1355,Z7396,Z1355,Z1355⟩,Z2329,Z3445⟩,⟨⟨(R u91 Z555 91),Z5606,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1518,(R Z7644 u104 104),Z1518,Z1518⟩,Z2592,Z3882⟩,⟨⟨Z766,(R (R (R Z6785 u16 16) u80 80) u104 104),Z766,Z766⟩,(R Z1759 u100 100),(R u121 Z2942 121),(R Z4492 u50 50)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4869 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1115,(R (R Z7070 u16 16) u80 80),Z1115,Z1115⟩,(R u108 Z2155 108),Z3263⟩,⟨⟨Z350,(R (R Z5316 u20 20) u86 86),Z350,Z350⟩,⟨(R u91 Z1389 91),(R (R Z7429 u16 16) u80 80),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2377,Z3564⟩,⟨⟨(R Z639 u5 5),(R (R Z5972 u16 16) u80 80),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1552 u86 86),Z7758,(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u101 Z2738 101),Z4072⟩,⟨⟨(R Z904 u20 20),(R Z6848 u104 104),(R Z904 u20 20),(R Z904 u20 20)⟩,(R u52 (R u36 Z1824 36) 52),(R u57 (R u27 Z3012 27) 57),(R Z4626 u50 50)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5073 u20 20) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1200 u85 85),(R (R Z7191 u16 16) u80 80),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2211,Z3302⟩,⟨⟨(R u65 Z443 65),(R (R Z5387 u20 20) u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1430 91),(R (R Z7450 u16 16) u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2430,Z3641⟩,⟨⟨Z676,(R (R Z6306 u16 16) u80 80),Z676,Z676⟩,(R u91 Z1596 91),Z2849,(R Z4168 u50 50)⟩,⟨⟨(R Z935 u86 86),(R (R Z6902 u16 16) u80 80),(R Z935 u86 86),(R Z935 u86 86)⟩,(R u101 Z1894 101),(R u121 Z3142 121),(R Z4692 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4766 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1038 u116 116),Z6948,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u37 Z1971 37),Z3194⟩,⟨⟨(R Z191 u100 100),(R Z5100 u86 86),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7297 u16 16) u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u37 Z2285 37),Z3380⟩,⟨⟨Z508,(R Z5462 u86 86),Z508,Z508⟩,⟨Z1506,(R (R Z7486 u16 16) u80 80),Z1506,Z1506⟩,Z2537,Z3820⟩,⟨⟨(R Z718 u80 80),Z6726,(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1656 u80 80),(R u56 (R u52 Z2878 52) 56),(R Z4324 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4804 u8 8) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1101 21),(R Z7010 u104 104),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u121 Z2106 121),Z3233⟩,⟨⟨(R Z298 u86 86),(R (R Z5180 u50 50) u60 60),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u27 Z1363 27),(R (R Z7402 u16 16) u80 80),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2345,Z3488⟩,⟨⟨Z565,(R Z5705 u60 60),Z565,Z565⟩,⟨Z1527,(R Z7662 u104 104),Z1527,Z1527⟩,(R Z2641 u116 116),(R (R Z3990 u8 8) u86 86)⟩,⟨⟨(R Z772 u80 80),(R (R Z6791 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1763,(R u57 Z2952 57),Z4528⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4883 u8 8) u50 50),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1164 21),(R Z7087 u104 104),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u108 Z2159 108),Z3268⟩,⟨⟨Z385,(R (R (R Z5321 u20 20) u50 50) u86 86),Z385,Z385⟩,⟨(R u91 Z1393 91),(R (R Z7434 u16 16) u80 80),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2381,Z3596⟩,⟨⟨(R Z644 u5 5),(R (R Z6044 u16 16) u80 80),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1560 27),(R Z7774 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2778 u38 38) u50 50),(R Z4112 u60 60)⟩,⟨⟨(R (R Z909 u20 20) u50 50),(R Z6860 u104 104),(R (R Z909 u20 20) u50 50),(R (R Z909 u20 20) u50 50)⟩,(R u36 Z1831 36),(R u121 (R u91 Z3040 91) 121),(R Z4662 u60 60)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5079 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u56 Z1216 56),(R (R Z7196 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u108 Z2252 108),(R Z3311 u120 120)⟩,⟨⟨Z459,(R Z5401 u20 20),Z459,Z459⟩,⟨Z1470,(R (R Z7455 u16 16) u80 80),Z1470,Z1470⟩,Z2434,Z3666⟩,⟨⟨Z680,(R (R (R Z6318 u16 16) u80 80) u104 104),Z680,Z680⟩,Z1606,(R Z2855 u120 120),Z4188⟩,⟨⟨(R u91 Z971 91),(R (R Z6917 u16 16) u80 80),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1898 101),(R u121 Z3150 121),(R Z4722 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4781 u8 8) u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1044 21),Z6958,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z1995 101),Z3198⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z5115,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1344,(R (R Z7302 u16 16) u80 80),Z1344,Z1344⟩,(R u101 Z2310 101),Z3386⟩,⟨⟨(R u27 Z522 27),(R Z5487 u86 86),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1510,Z7519,Z1510,Z1510⟩,Z2584,Z3866⟩,⟨⟨Z722,(R Z6756 u104 104),Z722,Z722⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2932 121),(R Z4364 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4811 u8 8) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1105 21),Z7022,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2135,Z3246⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z5205 u20 20) u60 60),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),(R (R Z7408 u16 16) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2354 u38 38),Z3496⟩,⟨⟨(R u108 Z600 108),(R Z5796 u50 50),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1538,Z7675,Z1538,Z1538⟩,Z2646,(R Z3995 u8 8)⟩,⟨⟨Z776,(R Z6821 u104 104),Z776,Z776⟩,(R Z1812 u100 100),(R u121 Z2975 121),(R Z4544 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4891 u8 8) u50 50) u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1183,Z7140,Z1183,Z1183⟩,Z2168,(R u56 Z3279 56)⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z5332 u20 20),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u91 Z1422 91),(R (R Z7439 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2392,Z3615⟩,⟨⟨Z657,(R (R Z6110 u16 16) u80 80),Z657,Z657⟩,(R u27 Z1571 27),(R (R Z2801 u86 86) u120 120),Z4138⟩,⟨⟨Z924,Z6871,Z924,Z924⟩,(R u37 Z1883 37),(R Z3100 u116 116),Z4672⟩⟩,⟨⟨⟨Z139,(R (R Z5083 u20 20) u51 51),Z139,Z139⟩,⟨Z1235,(R Z7207 u104 104),Z1235,Z1235⟩,(R u108 Z2259 108),(R Z3315 u120 120)⟩,⟨⟨Z478,(R (R (R Z5409 u20 20) u51 51) u60 60),Z478,Z478⟩,⟨Z1489,(R (R Z7460 u16 16) u80 80),Z1489,Z1489⟩,Z2443,Z3716⟩,⟨⟨Z690,(R (R Z6338 u16 16) u80 80),Z690,Z690⟩,(R Z1630 u16 16),(R u56 (R u52 Z2860 52) 56),(R Z4242 u60 60)⟩,⟨⟨(R u91 Z980 91),(R (R Z6932 u16 16) u80 80),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1903 101),Z3173,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4788 u8 8) u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6979,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u101 Z1999 101),Z3202⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5135 u60 60),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1351,Z7347,Z1351,Z1351⟩,(R u101 Z2317 101),Z3417⟩,⟨⟨(R u91 Z546 91),(R (R Z5507 u60 60) u86 86),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1514,(R Z7544 u104 104),Z1514,Z1514⟩,(R Z2588 u116 116),Z3875⟩,⟨⟨Z761,(R (R Z6779 u16 16) u80 80),Z761,Z761⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2938 121),Z4436⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4842 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,(R (R Z7038 u16 16) u80 80),Z1111,Z1111⟩,(R u108 Z2147 108),Z3258⟩,⟨⟨Z335,(R (R Z5219 u60 60) u86 86),Z335,Z335⟩,⟨(R u91 Z1384 91),(R (R Z7424 u16 16) u80 80),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2367,Z3522⟩,⟨⟨(R u108 Z611 108),(R Z5851 u60 60),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1547 u86 86),(R Z7743 u104 104),(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R u37 (R u21 Z2716 21) 37),(R (R Z4028 u8 8) u50 50)⟩,⟨⟨(R u65 Z866 65),Z6842,(R u65 Z866 65),(R u65 Z866 65)⟩,Z1817,(R u121 Z2979 121),(R Z4610 u60 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4902 u8 8) u60 60),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1195 u85 85),Z7179,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u108 Z2201 108),Z3294⟩,⟨⟨(R u1 Z411 1),(R (R Z5360 u20 20) u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1426 91),(R (R Z7444 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2418,Z3633⟩,⟨⟨Z668,(R (R Z6236 u16 16) u80 80),Z668,Z668⟩,(R u91 Z1586 91),(R (R Z2805 u86 86) u120 120),Z4154⟩,⟨⟨(R Z931 u86 86),Z6881,(R Z931 u86 86),(R Z931 u86 86)⟩,(R u101 Z1890 101),(R u121 Z3132 121),(R (R Z4684 u50 50) u60 60)⟩⟩,⟨⟨⟨Z173,(R Z5089 u86 86),Z173,Z173⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z7257 u104 104),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,(R u108 Z2268 108),Z3325⟩,⟨⟨Z491,(R (R Z5428 u60 60) u86 86),Z491,Z491⟩,⟨(R Z1498 u85 85),(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u108 Z2473 108),Z3749⟩,⟨⟨Z704,(R Z6372 u104 104),Z704,Z704⟩,Z1641,(R u56 (R u52 Z2865 52) 56),(R Z4258 u20 20)⟩,⟨⟨Z1018,(R (R Z6937 u16 16) u80 80),Z1018,Z1018⟩,(R u101 Z1938 101),Z3182,(R Z4755 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22204 ok22204)
