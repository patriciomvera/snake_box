import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s33878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 1080971124630487086) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9372062987713613070400) (lf 1581121) (lf 1581121)) (node (lf 127008828350631) (lf 78074720927756) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7379382255801213173892) (lf 3408193) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128655344107682) (lf 1035953271707844708) (lf 128655344107682) (lf 128655344107682)) (node (lf 745551) (lf 882783596854009870) (lf 745551) (lf 745551)) (node (lf 132507192058031) (lf 7305793436785970806798) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607919) (lf 1135012668878323776) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295802005) (lf 13153894451) (lf 14295802005) (lf 14295802005)) (node (lf 16443547861) (lf 8117306067439661121562) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129237069837) (lf 1135014318682636312) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622761) (lf 837756398552432670) (lf 12416622761) (lf 12416622761)) (node (lf 121510666338460) (lf 8781289765007005958152) (lf 121510666338460) (lf 121510666338460)) (node (lf 70927023726687) (lf 8191345257408394657840) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 954870335869190202) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559281) (lf 135800021213210) (lf 17248559281) (lf 17248559281)) (node (lf 16846266603) (lf 8191093036038052151308) (lf 16846266603) (lf 16846266603))) (node (node (lf 94567664820356) (lf 3539273) (lf 94567664820356) (lf 94567664820356)) (node (lf 15906218125) (lf 756690508969213980) (lf 15906218125) (lf 15906218125)) (node (lf 7449731143) (lf 9932529684) (lf 7449731143) (lf 7449731143)) (node (lf 17248952559) (lf 8781713106670514438158) (lf 17248952559) (lf 17248952559))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417827) (lf 139647641436256) (lf 417827) (lf 417827)) (node (lf 16711868629) (lf 14764703795) (lf 16711868629) (lf 16711868629)) (node (lf 1693423836756623416) (lf 8707745992987516633114) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14832345229) (lf 1144021518205829148) (lf 14832345229) (lf 14832345229)) (node (lf 1532059) (lf 1035920280117837864) (lf 1532059) (lf 1532059)) (node (lf 140202699579551) (lf 8191047997842755108872) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 8707854102468317904964) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3408159) (lf 11074084997) (lf 11074084997)) (node (lf 11342766215) (lf 1135014321366990912) (lf 11342766215) (lf 11342766215)) (node (lf 1026937276696404162) (lf 882780298319126536) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13429788193594314408036) (lf 108861046964236) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 927837191354310790) (lf 3244381) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040468655) (lf 963857191340261406) (lf 16040468655) (lf 16040468655)) (node (lf 16174882961) (lf 12013748250) (lf 16174882961) (lf 16174882961)) (node (lf 2007267) (lf 8707601874500905631764) (lf 2007267) (lf 2007267))) (node (node (lf 10330428896601853558792) (lf 107213659177000) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16443154581) (lf 6862945485923151052828) (lf 16443154581) (lf 16443154581)) (node (lf 6376104027) (lf 15973376110) (lf 6376104027) (lf 6376104027)) (node (lf 17114816747) (lf 7231916400593078714404) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671546511) (lf 900812289283219496) (lf 10671546511) (lf 10671546511)) (node (lf 16980123829) (lf 9298113870836938735660) (lf 16980123829) (lf 16980123829)) (node (lf 6913024035) (lf 8117360100739585015816) (lf 6913024035) (lf 6913024035)) (node (lf 70926889525313) (lf 129755660517446) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 11208302727) (lf 11208302727)) (node (lf 10920724719606218145800) (lf 1117009268907638868) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466157489704943750) (lf 1062947927477813256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399366828) (lf 7305577264003856629774) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1187977) (lf 3408231) (lf 1187977) (lf 1187977)) (node (lf 62125695688745) (lf 94567664451628) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995624981) (lf 1062947929356861476) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131109) (lf 8781541973183208931348) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 878287699444989976) (lf 1269787) (lf 1269787)) (node (lf 1564839) (lf 864776896805077020) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 7231754255613330292744) (lf 1810525) (lf 1810525)) (node (lf 17249050875) (lf 8781641061171104284708) (lf 17249050875) (lf 17249050875))) (node (node (lf 12953297049) (lf 963877534184423468) (lf 12953297049) (lf 12953297049)) (node (lf 8523358271) (lf 7822257255745224917044) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 8191345235418162102280) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224686273) (lf 8781713150650979549278) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 286727) (lf 3293449) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 878304193998700596) (lf 55528894275619) (lf 55528894275619)) (node (lf 1441222253865320496) (lf 9372026963314640552008) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 1108012517094375590) (lf 8117234002149041668108) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7379454317793767399556) (lf 3547567) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416805) (lf 1144039662764933220) (lf 59926672416805) (lf 59926672416805)) (node (lf 876611) (lf 16577052686) (lf 876611) (lf 876611)) (node (lf 8855513644349823500462) (lf 9445615749340171108366) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980840614172431630340) (lf 3252619) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751733905) (lf 116557897007188) (lf 106114751733905) (lf 106114751733905)) (node (lf 9003002017000365523092) (lf 1062957276212330564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991351) (lf 8781388854094412939290) (lf 991351) (lf 991351))) (node (node (lf 10537361557) (lf 878297595318222876) (lf 10537361557) (lf 10537361557)) (node (lf 16711688377) (lf 774711501327269928) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 7231790284410349322248) (lf 1826911) (lf 1826911)) (node (lf 115457138711701987074490430) (lf 9445723854422925869104) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 872488965) (lf 3277077) (lf 872488965) (lf 872488965)) (node (lf 8412490009117514285188) (lf 1035935129162006586) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 1112466082901360648) (lf 680003) (lf 680003)) (node (lf 1958123) (lf 7305703363693911605260) (lf 1958123) (lf 1958123))) (node (node (lf 25840603750407) (lf 3260747) (lf 25840603750407) (lf 25840603750407)) (node (lf 15906250925) (lf 900805697045331996) (lf 15906250925) (lf 15906250925)) (node (lf 7449731087) (lf 1062930883168067604) (lf 7449731087) (lf 7449731087)) (node (lf 16175177905) (lf 6493947549655459119124) (lf 16175177905) (lf 16175177905))) (node (node (lf 5838725143) (lf 3383707) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 1144050654458658936) (lf 1466531) (lf 1466531)) (node (lf 16711868569) (lf 1062970470351863900) (lf 16711868569) (lf 16711868569)) (node (lf 2056315) (lf 9445624763136495632410) (lf 2056315) (lf 2056315))) (node (node (lf 14832345229) (lf 900827138461597726) (lf 14832345229) (lf 14832345229)) (node (lf 16845856923) (lf 1144006672785342504) (lf 16845856923) (lf 16845856923)) (node (lf 1144036915530023070) (lf 9445426594857286320136) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 70927023841377) (lf 8781650085962545086532) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221601413) (lf 3359011) (lf 13221601413) (lf 13221601413)) (node (lf 11745419399) (lf 109964249792584) (lf 11745419399) (lf 11745419399)) (node (lf 1026937276495052932) (lf 891787500996575240) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788193594314358828) (lf 8707854071681992327180) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731956873) (lf 3277151) (lf 9731956873) (lf 9731956873)) (node (lf 16040452263) (lf 1134993977180651550) (lf 16040452263) (lf 16040452263)) (node (lf 16107815056) (lf 1153006175593095194) (lf 16107815056) (lf 16107815056)) (node (lf 2023651) (lf 8191147083631627206676) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 107214464483380) (lf 10268893333) (lf 10268893333)) (node (lf 417831) (lf 9297915703657241051164) (lf 417831) (lf 417831)) (node (lf 8255168603) (lf 17181335680) (lf 8255168603) (lf 8255168603)) (node (lf 9372081034554964132026) (lf 96768029491236) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14966841503) (lf 92365419733032) (lf 14966841503) (lf 14966841503)) (node (lf 12148121757) (lf 1135001672419639340) (lf 12148121757) (lf 12148121757)) (node (lf 15504007331) (lf 8781442887394336833544) (lf 15504007331) (lf 15504007331)) (node (lf 70926620958785) (lf 9445804931310846591046) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355835527) (lf 3522869) (lf 13355835527) (lf 13355835527)) (node (lf 97318121808009) (lf 1026938375871692886) (lf 97318121808009) (lf 97318121808009)) (node (lf 1477220814650114056) (lf 1153019920025387016) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 62129856897071) (lf 6493947546356924235790) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812111379) (lf 3178861) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446953) (lf 1135001673762045996) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045589) (lf 1112496871911751728) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389566549) (lf 8781641052375011262484) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590957988797898440714) (lf 878297595049787416) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9076653869361316282518) (lf 1026906483659112476) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605853) (lf 76974940848136) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 8781650068370359042084) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86871888822416) (lf 1080971124496269356) (lf 86871888822416) (lf 86871888822416)) (node (lf 8523341871) (lf 9297996781644673400884) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260004) (lf 9445723832432693313544) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1157564759124410560)))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 107214464090164) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559295) (lf 1117024657037197408) (lf 17248559295) (lf 17248559295)) (node (lf 7449976939) (lf 7231817308207136849932) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 3260741) (lf 1155085) (lf 1155085)) (node (lf 1450157) (lf 1144040762276560998) (lf 1450157) (lf 1450157)) (node (lf 1794255) (lf 738671706172063764) (lf 1794255) (lf 1794255)) (node (lf 70926084202605) (lf 9445624756539425865742) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (node (lf 7084346957107568115856) (lf 1117010364996714582) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12618104422856248672278) (lf 1153057307447263300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040055) (lf 8117360110635189665818) (lf 2040055) (lf 2040055))) (node (node (lf 10537361557) (lf 900827138327379996) (lf 10537361557) (lf 10537361557)) (node (lf 9150449853405299277976) (lf 864783493874843688) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 8707529810309797806088) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887615) (lf 130853695766576) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 900827140743299136) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 806225706286743560) (lf 1728707) (lf 1728707)) (node (lf 62129722712165) (lf 9445525676248111906828) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 9961593105864873598986) (lf 3490133) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1433647) (lf 1026906486611935260) (lf 1433647) (lf 1433647)) (node (lf 1695887) (lf 1153019920830693396) (lf 1695887) (lf 1695887)) (node (lf 958547) (lf 8191048004439824875540) (lf 958547) (lf 958547))) (node (node (lf 14429659287) (lf 3309953) (lf 14429659287) (lf 14429659287)) (node (lf 11363716797751741530148) (lf 6862972505321892069400) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711753881) (lf 14899142750) (lf 16711753881) (lf 16711753881)) (node (lf 8389615675) (lf 122056126218266) (lf 8389615675) (lf 8389615675))) (node (node (lf 52228882915343) (lf 1026927928028200990) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980123835) (lf 9372080988917983051816) (lf 16980123835) (lf 16980123835)) (node (lf 193520556818524) (lf 8117306057544056471560) (lf 193520556818524) (lf 193520556818524)) (node (lf 70927023808577) (lf 8781713136357328388164) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 7231862348606289805445) (lf 3375401) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1384489) (lf 1117002671837872200) (lf 1384489) (lf 1384489)) (node (lf 56629748359175) (lf 999897532694511624) (lf 56629748359175) (lf 56629748359175)) (node (lf 139104127639725) (lf 8781650055176219508748) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1187983) (lf 3490145) (lf 1187983) (lf 1187983)) (node (lf 131403384938639) (lf 1026913083681701928) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 990890335318802468) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 8117450179329202356244) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 117660831580246) (lf 12416393365) (lf 12416393365)) (node (lf 1515699) (lf 9371720694350722990108) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 1153057310131617900) (lf 16846135515) (lf 16846135515)) (node (lf 68727329366109) (lf 107763145932836) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140077751713934) (lf 1116999921246863400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1135012671697354924) (lf 9371972904725949218860) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 64328745918533) (lf 107761266884616) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304359002361) (lf 129757136912476) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1122313) (lf 3473719) (lf 1122313) (lf 1122313)) (node (lf 828755251310133384) (lf 1135024766928781398) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646791) (lf 1112496869495832588) (lf 1646791) (lf 1646791)) (node (lf 69826438291503) (lf 90169483231246) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333661736) (lf 1144013271063314484) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832804051) (lf 11811577904) (lf 14832804051) (lf 14832804051)) (node (lf 7852433461) (lf 129752305074196) (lf 7852433461) (lf 7852433461))) (node (node (lf 837756402579759250) (lf 900827138058944536) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639541) (lf 9298185919634883772444) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 5682236760618164142088) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050861) (lf 8781713118765142343716) (lf 17249050861) (lf 17249050861))) (node (node (lf 105563586494608) (lf 878300895061114926) (lf 105563586494608) (lf 105563586494608)) (node (lf 12953575583) (lf 9298276008120105762874) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820014244) (lf 9445732839631948070920) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 1135014320561684532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559281) (lf 1144052852273938528) (lf 17248559281) (lf 17248559281)) (node (lf 8255299691) (lf 9445426597056309575692) (lf 8255299691) (lf 8255299691))) (node (node (lf 9887652997285959254020) (lf 3211591) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11611185293) (lf 1135043458626453624) (lf 11611185293) (lf 11611185293)) (node (lf 1925339) (lf 1112496870032703508) (lf 1925339) (lf 1925339)) (node (lf 1657395039200722992) (lf 8707863079980758712334) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827363070096) (lf 126453501706336) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967038103) (lf 13289021510) (lf 14967038103) (lf 14967038103)) (node (lf 2039929) (lf 7305793443383040573466) (lf 2039929) (lf 2039929))) (node (node (lf 10537312397) (lf 1026927927893983260) (lf 10537312397) (lf 10537312397)) (node (lf 11585104751532957909018) (lf 9298113868637915480104) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664186958) (lf 6493947543058389352456) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881521099734106334) (lf 108864805060676) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630683653) (lf 3244315) (lf 4630683653) (lf 4630683653)) (node (lf 3154436131) (lf 1026927930309902400) (lf 3154436131) (lf 3154436131)) (node (lf 11953868501719538221060) (lf 738665109102297096) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68727060930661) (lf 107761535320076) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 783713206245908614) (lf 3473751) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026049777679) (lf 1144000076923781148) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845519) (lf 891797393312735258) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 9445426601454356086804) (lf 811059) (lf 811059))) (node (node (lf 7895918115861830975622) (lf 125357412614155) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622741) (lf 8486340027006813945880) (lf 12416622741) (lf 12416622741)) (node (lf 1117010369560772760) (lf 15839158380) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114833147) (lf 130852219371546) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671579287) (lf 878296496611885096) (lf 10671579287) (lf 10671579287)) (node (lf 16980074669) (lf 9371756731943835041836) (lf 16980074669) (lf 16980074669)) (node (lf 6913040483) (lf 8781388844198808289288) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590897) (lf 8781641079862801956934) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1543626759) (lf 3178801) (lf 1543626759) (lf 1543626759)) (node (lf 26940786647049) (lf 116561319559252) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 12013600776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135039063399416036) (lf 140746884644876) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11879456909) (lf 3391845) (lf 11879456909) (lf 11879456909)) (node (lf 26941189365801) (lf 864785696119324716) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 11006271524) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 9445615752638705991700) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 131954482741360) (lf 12416393365) (lf 12416393365)) (node (lf 2023609) (lf 837755299040804892) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 5460866824533992112136) (lf 14967070875) (lf 14967070875)) (node (lf 14020088513050675347548) (lf 108862657576996) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671562897) (lf 878300894926897196) (lf 10671562897) (lf 10671562897)) (node (lf 1135012671294636188) (lf 8412553062806469427246) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 130307497681093) (lf 8191246156226359771144) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358969537) (lf 9445795936206219739228) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9740205152082650513412) (lf 3440955) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15772115117) (lf 131954482479200) (lf 15772115117) (lf 15772115117)) (node (lf 13490495625) (lf 12013633548) (lf 13490495625) (lf 13490495625)) (node (lf 110621361578709332567638062) (lf 8191147080333092323342) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 15944596496403) (lf 3285391) (lf 15944596496403) (lf 15944596496403)) (node (lf 132503030849709) (lf 1116994971833925690) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832804037) (lf 1112518862144634928) (lf 14832804037) (lf 14832804037)) (node (lf 16712114357) (lf 9445795896623801139220) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983952621714) (lf 1026927927625547800) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825541145) (lf 7895981169550786134046) (lf 3825541145) (lf 3825541145)) (node (lf 12839492372788973043740) (lf 7305550239107557474312) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549853) (lf 107763951239216) (lf 16980549853) (lf 16980549853))) (node (node (lf 1351843) (lf 963877534318641198) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 1144019866924875840) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219110) (lf 8781713103371979554824) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260675))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 155653) (lf 155653)) (node (lf 24741763391523) (lf 1116999921649516590) (lf 24741763391523) (lf 24741763391523)) (node (lf 70922862583857) (lf 9372081002112122585152) (lf 70922862583857) (lf 70922862583857)) (node (lf 131407143297191) (lf 6493920523659648335884) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379454313395251101828) (lf 3440961) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128655344124066) (lf 1080989267981631588) (lf 128655344124066) (lf 128655344124066)) (node (lf 876623) (lf 1112510063769780238) (lf 876623) (lf 876623)) (node (lf 140203907735759) (lf 8191237152325639897102) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801155093) (lf 3391859) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849681) (lf 1144019868133081152) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443416725) (lf 13154803780) (lf 16443416725) (lf 16443416725)) (node (lf 16443547829) (lf 8191093043734633545754) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237020685) (lf 1144021517937393688) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622745) (lf 8486340030305348829214) (lf 12416622745) (lf 12416622745)) (node (lf 138553297944732) (lf 9445372551661757775880) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457138711704186634747998) (lf 120958090969136) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1597603) (lf 3326223) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 963877535123947578) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 135802974158899) (lf 1597507) (lf 1597507)) (node (lf 1941739) (lf 90169349013516) (lf 1941739) (lf 1941739))) (node (node (lf 94568470151309) (lf 3162443) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879686309) (lf 774704907478728732) (lf 11879686309) (lf 11879686309)) (node (lf 5302181903) (lf 12013699092) (lf 5302181903) (lf 5302181903)) (node (lf 16175194289) (lf 9445795893325266255886) (lf 16175194289) (lf 16175194289))) (node (node (lf 7822230220957885309060) (lf 3441021) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417811) (lf 1117018061578109028) (lf 417811) (lf 417811)) (node (lf 14430150809) (lf 14765416540) (lf 14430150809) (lf 14430150809)) (node (lf 17249018101) (lf 8781532969282489057306) (lf 17249018101) (lf 17249018101))) (node (node (lf 1810589) (lf 878294296917508126) (lf 1810589) (lf 1810589)) (node (lf 2056379) (lf 1080956277062631464) (lf 2056379) (lf 2056379)) (node (lf 1144036915530088654) (lf 84671522357256) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 2105473) (lf 9445723865418042146884) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3440927) (lf 13221568645) (lf 13221568645)) (node (lf 15503532199) (lf 1144021520621748288) (lf 15503532199) (lf 15503532199)) (node (lf 954873085387358340) (lf 882780301741817864) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13429734148749317144620) (lf 8707754992490189996044) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956877) (lf 3277149) (lf 9731956877) (lf 9731956877)) (node (lf 97318524477583) (lf 86871083057182) (lf 97318524477583) (lf 97318524477583)) (node (lf 16107815112) (lf 16577151002) (lf 16107815112) (lf 16107815112)) (node (lf 2007251) (lf 8781388850795878055956) (lf 2007251) (lf 2007251))) (node (node (lf 1261038683667218452) (lf 94567664214060) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9002839869819446395028) (lf 7822176177757792567324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241869907) (lf 15972884590) (lf 6241869907) (lf 6241869907)) (node (lf 17114816731) (lf 7305703376888051138596) (lf 17114816731) (lf 17114816731))) (node (node (lf 14966579351) (lf 900827139132686376) (lf 14966579351) (lf 14966579351)) (node (lf 12953428125) (lf 963864884700430380) (lf 12953428125) (lf 12953428125)) (node (lf 15504023779) (lf 8191147077034557440008) (lf 15504023779) (lf 15504023779)) (node (lf 70926889394241) (lf 130855172161606) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355786375) (lf 3424565) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824421) (lf 1135023667417153620) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 1062924286836965384) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 81373390077966) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 3424615) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446959) (lf 1026915282704957484) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734814781461) (lf 1112518861339328548) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131093) (lf 9445624759837960749076) (lf 8121131093) (lf 8121131093))) (node (node (lf 32437673631771) (lf 878288798956634136) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023615) (lf 9150449837458353291292) (lf 2023615) (lf 2023615)) (node (lf 68725987057755) (lf 7305541231908302716936) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067180253) (lf 9445723847825856102436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12953297041) (lf 107213927219244) (lf 12953297041) (lf 12953297041)) (node (lf 4228341791) (lf 837768493180338228) (lf 4228341791) (lf 4228341791)) (node (lf 130307497435301) (lf 120955406614536) (lf 130307497435301) (lf 130307497435301)) (node (lf 141303956250817) (lf 130857722298476) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 548871) (lf 3326217) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 878307492533633076) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806492703664705568816) (lf 1026937269984690260) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1108016365720617126) (lf 81373255860236) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 106507) (lf 3178821) (lf 106507) (lf 106507)) (node (lf 59926672416781) (lf 1080990367493259366) (lf 59926672416781) (lf 59926672416781)) (node (lf 876635) (lf 1112518859862933518) (lf 876635) (lf 876635)) (node (lf 9372026984762365821102) (lf 8117459183229922230286) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83418980840616371454885892) (lf 3375481) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132504104607913) (lf 1117009265485086804) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 1112518863486812228) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 9445471640749164757018) (lf 1040503) (lf 1040503))) (node (node (lf 10537361549) (lf 878300893853155356) (lf 10537361549) (lf 10537361549)) (node (lf 12416524441) (lf 9150359772062875484200) (lf 12416524441) (lf 12416524441)) (node (lf 53332690034775) (lf 7305577260705321746440) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358985967) (lf 122057602613296) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 1409359877) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 1080971125435793466) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 811075) (lf 806222407751811080) (lf 811075) (lf 811075)) (node (lf 1925347) (lf 8117360102938608271372) (lf 1925347) (lf 1925347))) (node (node (lf 9961448981879698046982) (lf 3293515) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15906218149) (lf 954848892573876252) (lf 15906218149) (lf 15906218149)) (node (lf 1695943) (lf 1062947928283119636) (lf 1695943) (lf 1695943)) (node (lf 17248952497) (lf 7231817312605183361044) (lf 17248952497) (lf 17248952497))) (node (node (lf 10268893331) (lf 3408255) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 1144052853481914492) (lf 1466515) (lf 1466515)) (node (lf 16711852233) (lf 1112518865097424988) (lf 16711852233) (lf 16711852233)) (node (lf 8523849851) (lf 120956614574106) (lf 8523849851) (lf 8523849851))) (node (node (lf 1302559) (lf 954870333990141982) (lf 1302559) (lf 1302559)) (node (lf 12953542837) (lf 9298185926231953539112) (lf 12953542837) (lf 12953542837)) (node (lf 1144036915261587614) (lf 6493992579054663139336) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 70927023841345) (lf 129755526299716) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074183301) (lf 3457315) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 1026930679290298440) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 990866690986631176) (lf 1630279) (lf 1630279)) (node (lf 132507057873125) (lf 8781641047976964751372) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 97316511015049) (lf 3318163) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819226767) (lf 1144001176435408926) (lf 12819226767) (lf 12819226767)) (node (lf 16107765904) (lf 882803944261713956) (lf 16107765904) (lf 16107765904)) (node (lf 2023635) (lf 96766955749396) (lf 2023635) (lf 2023635))) (node (node (lf 10268893321) (lf 107214867136570) (lf 10268893321) (lf 10268893321)) (node (lf 516135) (lf 7822194192156302082076) (lf 516135) (lf 516135)) (node (lf 6376087579) (lf 17180917879) (lf 6376087579) (lf 6376087579)) (node (lf 2072701) (lf 8781442902787499622436) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 107213658783784) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980025517) (lf 1144008871808598060) (lf 16980025517) (lf 16980025517)) (node (lf 8634112179769926238370) (lf 7305793433487435923464) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926084087873) (lf 122060555403356) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 1035945575126450262) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512069) (lf 1153057303420731400) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574767) (lf 84671925010446) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 3195245) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126824) (lf 1144008873016803372) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 64327135043605) (lf 1112510066051481648) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566517) (lf 9445723839029763080212) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957989897410068490) (lf 878300893584719896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 1116978477548699676) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 8781280757807751200776) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 129753378816036) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105563720745112) (lf 1116999921515298860) (lf 105563720745112) (lf 105563720745112)) (node (lf 8523341855) (lf 8412670162993851039802) (lf 8523341855) (lf 8523341855)) (node (lf 1062975421309026468) (lf 122054918258696) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 1157564759124345024)))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1026927929504596020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953526449) (lf 1144046255204073568) (lf 12953526449) (lf 12953526449)) (node (lf 7315742819) (lf 7305604284502109274124) (lf 7315742819) (lf 7315742819))) (node (node (lf 1206980094170578948) (lf 3293509) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879686285) (lf 1117024662070427760) (lf 11879686285) (lf 11879686285)) (node (lf 1925327) (lf 806234503185203220) (lf 1925327) (lf 1925327)) (node (lf 62129856946225) (lf 120955809267726) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (node (lf 8855234388183685070992) (lf 1135024763506229334) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967038163) (lf 990900775847247923) (lf 14967038163) (lf 14967038163)) (node (lf 2089207) (lf 96767358402586) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230805) (lf 954870333855924252) (lf 121506572230805) (lf 121506572230805)) (node (lf 1531963) (lf 9298023796645367906344) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 8781316786604770230280) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358756543) (lf 140749300564016) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 2483134469) (lf 3522841) (lf 2483134469) (lf 2483134469)) (node (lf 2751782947) (lf 954870336271843392) (lf 2751782947) (lf 2751782947)) (node (lf 1859779) (lf 666607519627640840) (lf 1859779) (lf 1859779)) (node (lf 68726792478821) (lf 7305793435686459179020) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 81605370723245044522893318) (lf 3359063) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 26941189316623) (lf 1035913685866692636) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966972615) (lf 738675004706947098) (lf 14966972615) (lf 14966972615)) (node (lf 1007715) (lf 84672327663636) (lf 1007715) (lf 1007715))) (node (node (lf 14429642899) (lf 107213926793227) (lf 14429642899) (lf 14429642899)) (node (lf 11363716797751741530132) (lf 6862999526919656341528) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 136353804878024) (lf 16577708126) (lf 136353804878024) (lf 136353804878024)) (node (lf 8523833435) (lf 8707863086577828479002) (lf 8523833435) (lf 8523833435))) (node (node (lf 52228882882575) (lf 1116999920575774750) (lf 52228882882575) (lf 52228882882575)) (node (lf 12550840477) (lf 8412499018511429255212) (lf 12550840477) (lf 12550840477)) (node (lf 1585337444088922204) (lf 8191093033839028895752) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023743073) (lf 8191345269503022563398) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1105927) (lf 3408169) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 1135017070347386952) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821735768226848834) (lf 999873892053663752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091621) (lf 9445732841830971326476) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11879456911) (lf 3514795) (lf 11879456911) (lf 11879456911)) (node (lf 131404458745999) (lf 1134999474738790440) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 990882085961695268) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 107762072190996) (lf 2056371) (lf 2056371))) (node (node (lf 1253525) (lf 13087408224) (lf 1253525) (lf 1253525)) (node (lf 1564857) (lf 6862972507520915324956) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 1153052358504087662) (lf 14832853147) (lf 14832853147)) (node (lf 14020102025499227619436) (lf 8707745998485074772004) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10671595673) (lf 1135014319756378152) (lf 10671595673) (lf 10671595673)) (node (lf 1135012671697354908) (lf 9150666019036560490540) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 59930162274341) (lf 8707745983091911983112) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304359002353) (lf 130856648556636) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 40134926082057) (lf 3522871) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173576) (lf 1144031966183538774) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512009) (lf 891811141905858572) (lf 13490512009) (lf 13490512009)) (node (lf 61029808201775) (lf 8707601871202370748430) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 14161240211) (lf 3162479) (lf 14161240211) (lf 14161240211)) (node (lf 97318524526761) (lf 963872584503050298) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916741) (lf 12013928496) (lf 14295916741) (lf 14295916741)) (node (lf 16980582645) (lf 130851816718356) (lf 16980582645) (lf 16980582645))) (node (node (lf 981871590655615122) (lf 954870333587488792) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543145) (lf 9298275991627431346204) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861204) (lf 6051171642093026263048) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050845) (lf 9445795905419894161444) (lf 17249050845) (lf 17249050845))) (node (node (lf 1335331) (lf 878307492130979886) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 1080969471202164800) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 129751499767816) (lf 1892455) (lf 1892455)) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 1144021519816441908) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 2105537) (lf 9372063014101892137072) (lf 2105537) (lf 2105537)) (node (lf 13355992209000642732130) (lf 7231862344203410636812) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 95118293082253) (lf 3227975) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218149) (lf 1144050657881211000) (lf 15906218149) (lf 15906218149)) (node (lf 128657491869890) (lf 891794094777851924) (lf 128657491869890) (lf 128657491869890)) (node (lf 141303419363565) (lf 129751902421006) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 131951059927136) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 16577511494) (lf 14430036119) (lf 14430036119)) (node (lf 1693423836756623476) (lf 8117450182627737239578) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1286293) (lf 1080971123422527516) (lf 1286293) (lf 1286293)) (node (lf 1414197357163462682) (lf 9371900844932887904296) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 105785658228184424664121374) (lf 7231817306008113594376) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099734106302) (lf 8707755023276515573828) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630814725) (lf 3277083) (lf 4630814725) (lf 4630814725)) (node (lf 6912532515) (lf 1035935129564659776) (lf 6912532515) (lf 6912532515)) (node (lf 11953940559313576148996) (lf 806234502379896840) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129722662957) (lf 8707745985290935238668) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 927828394321764486) (lf 3490135) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879702695) (lf 756691608480841758) (lf 11879702695) (lf 11879702695)) (node (lf 14966972559) (lf 990890334647713818) (lf 14966972559) (lf 14966972559)) (node (lf 111830139851395718072385586) (lf 6493992585651732906004) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 85771571191836) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 9150422813661565763608) (lf 101716973625493) (lf 101716973625493)) (node (lf 136353804779672) (lf 15838666860) (lf 136353804779672) (lf 136353804779672)) (node (lf 16980599019) (lf 140747824168986) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671579279) (lf 878300894658461736) (lf 10671579279) (lf 10671579279)) (node (lf 16980074653) (lf 8412580083304722071596) (lf 16980074653) (lf 16980074653)) (node (lf 7181475939) (lf 9445471630853560107016) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590881) (lf 9445723866517553774662) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 4764852231) (lf 4764852231)) (node (lf 31339370061833) (lf 1026937276360065108) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486466157489772093634) (lf 9127780360) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1080994218402152620) (lf 9445795892225754628108) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1187981) (lf 3424613) (lf 1187981) (lf 1187981)) (node (lf 35737416622125) (lf 900814493138354220) (lf 35737416622125) (lf 35737416622125)) (node (lf 8043744303020015894674) (lf 12013830180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056518695862450) (lf 8117459186528457113620) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393353) (lf 136352529252472) (lf 12416393353) (lf 12416393353)) (node (lf 1564851) (lf 8486340029205837201436) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 5682227753418909384712) (lf 14698569883) (lf 14698569883)) (node (lf 14020102025498824900700) (lf 8707755005684329529380) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12953313433) (lf 878307491996762156) (lf 12953313433) (lf 12953313433)) (node (lf 4362592315) (lf 9150422825756193669166) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681061) (lf 108860778528776) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358904001) (lf 129757271130206) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 110512261177481) (lf 3506491) (lf 110512261177481) (lf 110512261177481)) (node (lf 102266259734690) (lf 136352529055840) (lf 102266259734690) (lf 102266259734690)) (node (lf 13490495625) (lf 16577036300) (lf 13490495625) (lf 13490495625)) (node (lf 110621361578709332299202606) (lf 96766553096206) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 29138736029715) (lf 3309935) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751783081) (lf 1135009370343440442) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443482325) (lf 1071953476324278320) (lf 16443482325) (lf 16443482325)) (node (lf 16980549861) (lf 9445804903823055896596) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 1035935126880305176) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 774706003769131038) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441811996) (lf 8190993954647226564616) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980484317) (lf 8781532981377116962864) (lf 16980484317) (lf 16980484317))) (node (node (lf 15235063971) (lf 107214061436974) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 9150666030031676768320) (lf 12819226783) (lf 12819226783)) (node (lf 13208400238163494748198) (lf 9445795890026731372552) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3326211))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 1135014320159031342) (lf 29139809902627) (lf 29139809902627)) (node (lf 11806492703664705568816) (lf 9371909869724328706120) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1108016365720846534) (lf 7231790286609372577804) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7379454317793297612932) (lf 3506497) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 1117018065000661092) (lf 1417261) (lf 1417261)) (node (lf 647179) (lf 9529876494) (lf 647179) (lf 647179)) (node (lf 140203907735727) (lf 107761669537806) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801187861) (lf 3473779) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390276241) (lf 109960827240520) (lf 97318390276241) (lf 97318390276241)) (node (lf 121510330671253) (lf 13154312260) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 90170288537626) (lf 16443416757) (lf 16443416757))) (node (node (lf 1279072873654468628) (lf 878288799225069596) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 16711622837) (lf 9150422816960100646942) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763703452) (lf 6051198663690790535176) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138711704186634747966) (lf 8707854091473201627184) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 873787397950718084) (lf 3178773) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 107214866743354) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 2023475) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 9445471633052583362572) (lf 16040943843) (lf 16040943843))) (node (node (lf 94568470126724) (lf 3195211) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318390243469) (lf 783712106733486108) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 9933086740) (lf 7449862223) (lf 7449862223)) (node (lf 17248952557) (lf 9445804900524521013262) (lf 17248952557) (lf 17248952557))) (node (node (lf 2080579607) (lf 3539325) (lf 2080579607) (lf 2080579607)) (node (lf 1482931) (lf 1135032460087623780) (lf 1482931) (lf 1482931)) (node (lf 16711868617) (lf 14764925020) (lf 16711868617) (lf 16711868617)) (node (lf 17249018041) (lf 108861986488346) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572181645) (lf 878297595452440606) (lf 121506572181645) (lf 121506572181645)) (node (lf 16845856923) (lf 1116985074618466344) (lf 16845856923) (lf 16845856923)) (node (lf 1004422578034032798) (lf 8707556831907562078216) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 70927023841401) (lf 122058944790596) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 10000375941) (lf 10000375941)) (node (lf 11745419427) (lf 954873085252239432) (lf 11745419427) (lf 11745419427)) (node (lf 1026930679425286276) (lf 1112496869227397128) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429788193594314407980) (lf 8781541968785162420236) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 97316511015053) (lf 3342685) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015240155279) (lf 1026907586123563038) (lf 105015240155279) (lf 105015240155279)) (node (lf 13826064528) (lf 1062947928685772826) (lf 13826064528) (lf 13826064528)) (node (lf 2007219) (lf 7231916391796985692180) (lf 2007219) (lf 2007219))) (node (node (lf 10330428896601853558792) (lf 107213927612460) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516153) (lf 756690505747988508) (lf 516153) (lf 516153)) (node (lf 8255152219) (lf 16577839214) (lf 8255152219) (lf 8255152219)) (node (lf 17114816699) (lf 8117360116132747804708) (lf 17114816699) (lf 17114816699))) (node (node (lf 12819095695) (lf 954870334661230632) (lf 12819095695) (lf 12819095695)) (node (lf 16980123821) (lf 9371909854331165917228) (lf 16980123821) (lf 16980123821)) (node (lf 15369789603) (lf 96766150443016) (lf 15369789603) (lf 15369789603)) (node (lf 70926621089889) (lf 140750776959046) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 10134610055) (lf 3473717) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 1144030866671910996) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 1112518859460280328) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929839) (lf 8707529813608332689422) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1450129) (lf 3457383) (lf 1450129) (lf 1450129)) (node (lf 35737416605737) (lf 1035922481959714860) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327672045637) (lf 1153057305299779620) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131061) (lf 120956211920916) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590831888008332066826) (lf 878294296514854936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1368215) (lf 9371810766343270563868) (lf 1368215) (lf 1368215)) (node (lf 68725718605909) (lf 8117197971152999383048) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599021) (lf 122056797306916) (lf 16980599021) (lf 16980599021))) (node (node (lf 12953264273) (lf 1026927928967725100) (lf 12953264273) (lf 12953264273)) (node (lf 8523341883) (lf 8486340042399976734772) (lf 8523341883) (lf 8523341883)) (node (lf 134705543946405) (lf 8707854069482969071624) (lf 134705543946405) (lf 134705543946405)) (node (lf 1157564759124410608) (lf 140753327095916) (lf 1157564759124410608) (lf 1157564759124410608))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 900827139937992756) (lf 55528357437477) (lf 55528357437477)) (node (lf 1441222253865271344) (lf 9298185950421209350228) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 9076870067985174806694) (lf 9445399575458545303564) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 122891) (lf 3195205) (lf 122891) (lf 122891)) (node (lf 59926403915789) (lf 1117019164512288870) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175328519692063621130) (lf 1153057303823384590) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9372022478413690945710) (lf 108861181181966) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 83418980840616371656237060) (lf 3408249) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132503030800529) (lf 1135023663994601556) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232641470535) (lf 1112519962998456388) (lf 52232641470535) (lf 52232641470535)) (node (lf 974951) (lf 7231916395095520575514) (lf 974951) (lf 974951))) (node (node (lf 1286299) (lf 878304192388087836) (lf 1286299) (lf 1286299)) (node (lf 16711622825) (lf 9297933724652820332584) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 8191020976244990836744) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985951) (lf 8707863098672456384560) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1116999922454822970) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 1112467182413004808) (lf 1614019) (lf 1614019)) (node (lf 2056427) (lf 96766418878476) (lf 2056427) (lf 2056427))) (node (node (lf 9961593097067773902854) (lf 3342667) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130303739076749) (lf 963856091828633628) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827023) (lf 1112518860265586708) (lf 1827023) (lf 1827023)) (node (lf 1153054011731837104) (lf 7305604288900155785236) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10671562903) (lf 3539327) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 6862891440528599253016) (lf 1482805) (lf 1482805)) (node (lf 14295834777) (lf 14898937907) (lf 14295834777) (lf 14295834777)) (node (lf 8389615723) (lf 8707854079378573721626) (lf 8389615723) (lf 8389615723))) (node (node (lf 17044242358287) (lf 963877533244899358) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953542829) (lf 9372026945722454507560) (lf 12953542829) (lf 12953542829)) (node (lf 70925010329693) (lf 7231862342004387381256) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808625) (lf 130855037943876) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (node (lf 15503515783) (lf 1035937878545055816) (lf 15503515783) (lf 15503515783)) (node (lf 56630151028807) (lf 990866692798906376) (lf 56630151028807) (lf 56630151028807)) (node (lf 139104396091627) (lf 9445723834631716569100) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956873) (lf 3375457) (lf 9731956873) (lf 9731956873)) (node (lf 16040583343) (lf 963862688898400296) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 1112496871106445348) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 8707655917696434176020) (lf 2023603) (lf 2023603))) (node (node (lf 1253527) (lf 107215269789760) (lf 1253527) (lf 1253527)) (node (lf 319511) (lf 774704904257503260) (lf 319511) (lf 319511)) (node (lf 14967087323) (lf 17181892736) (lf 14967087323) (lf 14967087323)) (node (lf 68727732019293) (lf 8117450188125295378468) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218043535) (lf 1026927928699289640) (lf 122606218043535) (lf 122606218043535)) (node (lf 16979959965) (lf 8486529189186280128556) (lf 16979959965) (lf 16979959965)) (node (lf 1876069) (lf 8117450172732132589576) (lf 1876069) (lf 1876069)) (node (lf 116061638510497148659695712) (lf 8707863122861712195676) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 13356032135) (lf 13356032135)) (node (lf 828759099802173604) (lf 1080981571400237142) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13490512069) (lf 806234502648332300) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324327) (lf 8707556835206096961550) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403094675) (lf 3244397) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678124) (lf 864790094165835828) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12544308438262509879316) (lf 999895880608145456) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852564565) (lf 122055723565076) (lf 7852564565) (lf 7852564565))) (node (node (lf 102815008792731) (lf 878304192119652376) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 1134992876326617116) (lf 4362543157) (lf 4362543157)) (node (lf 53332555767837) (lf 9445363544462503018504) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050869) (lf 130852890460196) (lf 17249050869) (lf 17249050869))) (node (node (lf 105563720745104) (lf 1135014320024813612) (lf 105563720745104) (lf 105563720745104)) (node (lf 12953575611) (lf 8486457139288823463994) (lf 12953575611) (lf 12953575611)) (node (lf 1099004218327990436) (lf 8707863076682223829000) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1157564758855909568)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 1080971125033140276) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581241) (lf 1135043453861691488) (lf 1581241) (lf 1581241)) (node (lf 8255283307) (lf 8117261023746805940236) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206988890263601156) (lf 3342661) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15906250925) (lf 1135039060579942512) (lf 15906250925) (lf 15906250925)) (node (lf 1794243) (lf 738671710735466516) (lf 1794243) (lf 1794243)) (node (lf 70926084202545) (lf 9445723835731228196878) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827497320592) (lf 1144031962760986710) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134471) (lf 990900777659367494) (lf 14430134471) (lf 14430134471)) (node (lf 2023655) (lf 8707655920994969059354) (lf 2023655) (lf 2023655))) (node (node (lf 10537361549) (lf 963877533110681628) (lf 10537361549) (lf 10537361549)) (node (lf 1414164371814629402) (lf 954855486422417448) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451359) (lf 9445399573259522048008) (lf 69825364451359) (lf 69825364451359)) (node (lf 140204578824415) (lf 8781713125362212110384) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630618117) (lf 3162395) (lf 4630618117) (lf 4630618117)) (node (lf 3154452519) (lf 963877535526600768) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 1112470480947937288) (lf 1613893) (lf 1613893)) (node (lf 59930565189677) (lf 8117450174931155845132) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 96217938927759) (lf 3408215) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994319) (lf 1116978479159509020) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714439) (lf 792718200235491354) (lf 16040714439) (lf 16040714439)) (node (lf 1007699) (lf 8707556838504631844884) (lf 1007699) (lf 1007699))) (node (node (lf 14429708439) (lf 107214866432011) (lf 14429708439) (lf 14429708439)) (node (lf 93091568007182266614972436) (lf 7822257240352062128152) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 117661972889752) (lf 1153057309192093790) (lf 117661972889752) (lf 117661972889752)) (node (lf 8523833403) (lf 8781650062872800903194) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613777399830) (lf 1135014319085289502) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980074677) (lf 810742497369554988) (lf 16980074677) (lf 16980074677)) (node (lf 193522637217886) (lf 90169080578056) (lf 193522637217886) (lf 193522637217886)) (node (lf 70927023743041) (lf 120959567364166) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1006706695) (lf 3424553) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 1144024269602144328) (lf 26940786663433) (lf 26940786663433)) (node (lf 98530627489893313900199942) (lf 1112511162878771208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057823917) (lf 129751768203276) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731940489) (lf 3539297) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715618958) (lf 1144006673993547816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 999897534573559844) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 8707745989688981749780) (lf 1859795) (lf 1859795))) (node (node (lf 101715094446217) (lf 125357412974692) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515687) (lf 6862999529118679597084) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 1153057310265835630) (lf 14967070931) (lf 14967070931)) (node (lf 14020102025499227619420) (lf 8781532974780047196196) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10671595665) (lf 1144006672785104936) (lf 10671595665) (lf 10671595665)) (node (lf 1135012671697289372) (lf 9372026947921477763116) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 13134604257418382426148) (lf 8781532959386884407304) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304359002305) (lf 140752253354076) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9740061028098481635332) (lf 3359035) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 828759099802157192) (lf 125357412614240) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13490512009) (lf 1112497969007476748) (lf 13490512009) (lf 13490512009)) (node (lf 110621361578709332567834702) (lf 9445471634152094990350) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 102264245846074) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 11812134960) (lf 14295916693) (lf 14295916693)) (node (lf 16712114405) (lf 140747421515796) (lf 16712114405) (lf 16712114405))) (node (node (lf 981886983952629915) (lf 963877532842246168) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543129) (lf 9372062967922403770396) (lf 4362543129) (lf 4362543129)) (node (lf 12839366271999406669852) (lf 6493893499862860808200) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664527069) (lf 8117450194722365145136) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10699552943005363372067) (lf 900827139535339566) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12819325103) (lf 1116998268757999680) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 130851011411976) (lf 61029808365639) (lf 61029808365639)) (lf 3227907)))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 878307492936286266) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953526449) (lf 9372081032898448162936) (lf 12953526449) (lf 12953526449)) (node (lf 16040960235) (lf 7305649320498383061004) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907479523460) (lf 3342663) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1417357) (lf 1144052856904466556) (lf 1417357) (lf 1417357)) (node (lf 1695823) (lf 999880487445356564) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 130851414065166) (lf 16175194349) (lf 16175194349))) (node (node (lf 7822230220957885309074) (lf 3375485) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 434227) (lf 136349106503776) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 1112519963132674118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 8191237158922709663770) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14832345237) (lf 1116999920441557020) (lf 14832345237) (lf 14832345237)) (node (lf 1564859) (lf 8855401018067335692328) (lf 1564859) (lf 1564859)) (node (lf 140202699612375) (lf 7305604282303086018568) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099733975230) (lf 8191345268403510935620) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9463472261) (lf 3326235) (lf 9463472261) (lf 9463472261)) (node (lf 6912598055) (lf 1080971125838446656) (lf 6912598055) (lf 6912598055)) (node (lf 11953940565910645915652) (lf 1112479277041090568) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 8781532961585907662860) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927837190414786694) (lf 3539287) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819243183) (lf 774706006990356510) (lf 12819243183) (lf 12819243183)) (node (lf 16040714383) (lf 1112510064575086618) (lf 16040714383) (lf 16040714383)) (node (lf 2023669) (lf 7231862348601457147924) (lf 2023669) (lf 2023669))) (node (node (lf 13745439023113) (lf 107212853870620) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148056213) (lf 9297996766251510611992) (lf 12148056213) (lf 12148056213)) (node (lf 136353670561944) (lf 16577822828) (lf 136353670561944) (lf 136353670561944)) (node (lf 16980599003) (lf 8781713113267584204826) (lf 16980599003) (lf 16980599003))) (node (node (lf 12819095707) (lf 878304193193394216) (lf 12819095707) (lf 12819095707)) (node (lf 12953493677) (lf 8855301941074556616748) (lf 12953493677) (lf 12953493677)) (node (lf 6778806307) (lf 7231916385199915925512) (lf 6778806307) (lf 6778806307)) (node (lf 70926889590849) (lf 122059079008326) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 9597689991) (lf 9597689991)) (node (lf 10920724719606218145828) (lf 1035944475614822484) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7896134315035445444742) (lf 16577003528) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135039063399415980) (lf 6493920524759159963662) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 11879456909) (lf 3457381) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688749) (lf 954857688666898476) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 11006828580) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 108861583835156) (lf 2007157) (lf 2007157))) (node (node (lf 1253513) (lf 138551552508028) (lf 1253513) (lf 1253513)) (node (lf 1466535) (lf 9150422815860589019164) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 6051162634893771505672) (lf 16846119067) (lf 16846119067)) (node (lf 141304224768237) (lf 120957285662756) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12953313425) (lf 900827139401121836) (lf 12953313425) (lf 12953313425)) (node (lf 4362592303) (lf 7822284274044454305838) (lf 4362592303) (lf 4362592303)) (node (lf 125909316706469) (lf 8707754990291166740488) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224751857) (lf 130856782774366) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 128654538801314) (lf 138551552344160) (lf 128654538801314) (lf 128654538801314)) (node (lf 1646729) (lf 738668407637180430) (lf 1646729) (lf 1646729)) (node (lf 140203907735787) (lf 8707655914397899292686) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46730922074131) (lf 3441009) (lf 46730922074131) (lf 46730922074131)) (node (lf 97318524493969) (lf 105562780729408) (lf 97318524493969) (lf 97318524493969)) (node (lf 14832803989) (lf 999906881429028932) (lf 14832803989) (lf 14832803989)) (node (lf 16980549845) (lf 6493992588950267789338) (lf 16980549845) (lf 16980549845))) (node (node (lf 15944730714125) (lf 1080971123154092056) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 9371720695450234617886) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 78074452492296) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 8191246178216592326704) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368227) (lf 1026927929101942830) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 9372026958916594040896) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 9445804897225986129928) (lf 131407143526599) (lf 131407143526599)) (lf 3514795))))) (node (node (node (node (node (lf 155655) (lf 3227913) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 1144021519413788718) (lf 55528088969251) (lf 55528088969251)) (node (lf 1441222253865320504) (lf 1144024264971386952) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1108016365720846502) (lf 7305577262904345001996) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7379454317793767399558) (lf 3522881) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055082509) (lf 1135032463510175844) (lf 26941055082509) (lf 26941055082509)) (node (lf 745539) (lf 12013649934) (lf 745539) (lf 745539)) (node (lf 9372026984762366017742) (lf 8707745986390446866446) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83418980732527781374738436) (lf 3506547) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030833297) (lf 1135017066924834888) (lf 132503030833297) (lf 132503030833297)) (node (lf 134705007206549) (lf 16577495108) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040562678857908) (lf 8707601877799440515098) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1279072873654468620) (lf 878296495806578716) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953526441) (lf 9297996769550045495326) (lf 12953526441) (lf 12953526441)) (node (lf 138553297895580) (lf 6493920521460625080328) (lf 138553297895580) (lf 138553297895580)) (node (lf 115457138711704186634616894) (lf 8781641067768174051376) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1089541) (lf 3227925) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855906) (lf 1026927929907249210) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 806221308240166920) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 7231916387398939181068) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 3244363) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 837755302262030364) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989263) (lf 16577101844) (lf 6375989263) (lf 6375989263)) (node (lf 141303419347121) (lf 6051225691885624573972) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5838675991) (lf 3359103) (lf 5838675991) (lf 5838675991)) (node (lf 1532083) (lf 1135043455203901560) (lf 1532083) (lf 1532083)) (node (lf 14430052505) (lf 16577691740) (lf 14430052505) (lf 14430052505)) (node (lf 1153058410315284664) (lf 8707755000186771390490) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832345237) (lf 878300893987373086) (lf 14832345237) (lf 14832345237)) (node (lf 12819325083) (lf 1134999473396383784) (lf 12819325083) (lf 12819325083)) (node (lf 1144036915530088606) (lf 8781343808202534502408) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023841393) (lf 8707863109667572662340) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 963880284506996808) (lf 15503515811) (lf 15503515811)) (node (lf 8412670170696942895236) (lf 891787497708085256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788191944845590572) (lf 120955675049996) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956877) (lf 3162463) (lf 9731956877) (lf 9731956877)) (node (lf 11745419407) (lf 1116979578671136798) (lf 11745419407) (lf 11745419407)) (node (lf 131955221397648) (lf 1071941381696372762) (lf 131955221397648) (lf 131955221397648)) (node (lf 2056439) (lf 8117360107336654782484) (lf 2056439) (lf 2056439))) (node (node (lf 1261038683667218440) (lf 107214061830190) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 466983) (lf 8412471988117571960860) (lf 466983) (lf 466983)) (node (lf 6241869851) (lf 17180917811) (lf 6241869851) (lf 6241869851)) (node (lf 16846119099) (lf 8191147092427720228900) (lf 16846119099) (lf 16846119099))) (node (node (lf 14966579343) (lf 963877533915988008) (lf 14966579343) (lf 14966579343)) (node (lf 16980123805) (lf 1026915279752134700) (lf 16980123805) (lf 16980123805)) (node (lf 15772475619) (lf 8707655911099364409352) (lf 15772475619) (lf 15772475619)) (node (lf 70926621089857) (lf 9445795924111591833670) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11208351879) (lf 3506485) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222821) (lf 117660831187030) (lf 101716705222821) (lf 101716705222821)) (node (lf 180324806475844) (lf 1112519958971924488) (lf 180324806475844) (lf 180324806475844)) (node (lf 69826572574823) (lf 9445399576558056931342) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1204243) (lf 3391851) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 1116987275252531244) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132995510293) (lf 882803945067020336) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566565) (lf 8707854076080038838292) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590957989897477251082) (lf 878296495538143256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023591) (lf 8412670146501176623132) (lf 2023591) (lf 2023591)) (node (lf 51133398294557) (lf 8190984947447971807240) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599005) (lf 8707863092075386617892) (lf 16980599005) (lf 16980599005))) (node (node (lf 864778000343957648) (lf 1035935128222482476) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 4228243487) (lf 9150422829054728552500) (lf 4228243487) (lf 4228243487)) (node (lf 1099008066820260036) (lf 8781641045777941495816) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482770506747171700928) (lf 140753461313646) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 954870335466537012) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581247) (lf 1135032458745249888) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 6493947545257412608012) (lf 1925227) (lf 1925227))) (node (node (lf 221195) (lf 3227973) (lf 221195) (lf 221195)) (node (lf 11879686309) (lf 1135033563021803622) (lf 11879686309) (lf 11879686309)) (node (lf 1695939) (lf 693635709898276884) (lf 1695939) (lf 1695939)) (node (lf 1974385) (lf 8707754993589701623822) (lf 1974385) (lf 1974385))) (node (node (lf 99516339658901) (lf 3424633) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607889) (lf 117657408634966) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641372183) (lf 1153029268759904324) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 7305703371390492999706) (lf 974935) (lf 974935))) (node (node (lf 14832345243) (lf 878307490923020316) (lf 14832345243) (lf 14832345243)) (node (lf 16711622809) (lf 9371720700947792756776) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 81372987424776) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887647) (lf 129754184122416) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855876) (lf 1135014320964337722) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630403) (lf 666607515064238088) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 8707655913298387664908) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105863866925062) (lf 3391829) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15906218125) (lf 85771571429404) (lf 15906218125) (lf 15906218125)) (node (lf 1958095) (lf 1153002877057654804) (lf 1958095) (lf 1958095)) (node (lf 1007733) (lf 8117261028144852451348) (lf 1007733) (lf 1007733))) (node (node (lf 10268893319) (lf 3277185) (lf 10268893319) (lf 10268893319)) (node (lf 31339638464533) (lf 6862900447727854010392) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711852185) (lf 14899634270) (lf 16711852185) (lf 16711852185)) (node (lf 8389615707) (lf 9445723842328297963546) (lf 8389615707) (lf 8389615707))) (node (node (lf 34636696870927) (lf 107212987695134) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953542813) (lf 9298275998224501112872) (lf 12953542813) (lf 12953542813)) (node (lf 1585337444088922204) (lf 7305649318299359805448) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023808609) (lf 140750642741316) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 13221798021) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 1080973874818842696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 999873890375589896) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127639781) (lf 122055186694156) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 11879456911) (lf 3440993) (lf 11879456911) (lf 11879456911)) (node (lf 16040452239) (lf 92368641196072) (lf 16040452239) (lf 16040452239)) (node (lf 14430150867) (lf 990882084149420068) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 8781442893991406600212) (lf 2056419) (lf 2056419))) (node (node (lf 10268876937) (lf 116561319952468) (lf 10268876937) (lf 10268876937)) (node (lf 93696104730989123072213014) (lf 9297933718055750565916) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 1071986461673111660) (lf 14832853203) (lf 14832853203)) (node (lf 70926889492573) (lf 8191237164420267802660) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365592719) (lf 1080971124227833896) (lf 122608365592719) (lf 122608365592719)) (node (lf 864793395117523100) (lf 9150611975841031946284) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 59930162520133) (lf 8191237149027105013768) (lf 59930162520133) (lf 59930162520133)) (node (lf 116061638510497148122693696) (lf 9445732885811436437596) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 792726454291169416) (lf 1117010368419266646) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 110514274869385) (lf 882803942651101196) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076833839) (lf 6493992582353198022670) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161191059) (lf 3309933) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678120) (lf 1116991673299042356) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12544308434414017740820) (lf 999895882286219312) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564533) (lf 8707863083279293595668) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073901723) (lf 878307490654584856) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639449) (lf 1144000075715575836) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057693) (lf 5460875831733246869512) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 140748495257636) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 105563720712336) (lf 1144021519279570988) (lf 105563720712336) (lf 105563720712336)) (node (lf 12953575599) (lf 9150620990736868098106) (lf 12953575599) (lf 12953575599)) (node (lf 9003074083391570215076) (lf 8781650052977196253192) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1157563659344281792)))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1116999922052169780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581233) (lf 1144050653250650208) (lf 1581233) (lf 1581233)) (node (lf 7449960547) (lf 84671790792716) (lf 7449960547) (lf 7449960547))) (node (node (lf 1206988891270258698) (lf 3162439) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1417381) (lf 1144046259834699888) (lf 1417381) (lf 1417381)) (node (lf 1925315) (lf 792714901700608020) (lf 1925315) (lf 1925315)) (node (lf 70926084186161) (lf 122055320911886) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117110136348821) (lf 3539321) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497287824) (lf 125353990062176) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14967038151) (lf 13288128563) (lf 14967038151) (lf 14967038151)) (node (lf 2023639) (lf 8781442897289941483546) (lf 2023639) (lf 2023639))) (node (node (lf 14832345243) (lf 107212853477404) (lf 14832345243) (lf 14832345243)) (node (lf 1414197357364863026) (lf 8412670153098246389800) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 69825364418591) (lf 6051225685288554807304) (lf 69825364418591) (lf 69825364418591)) (node (lf 140203773386943) (lf 9445795912016963928112) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483200005) (lf 3195163) (lf 2483200005) (lf 2483200005)) (node (lf 6912548903) (lf 107215269396544) (lf 6912548903) (lf 6912548903)) (node (lf 55531042054213) (lf 1112473779482869768) (lf 55531042054213) (lf 55531042054213)) (node (lf 68726792478765) (lf 8191237151226128269324) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911367) (lf 3424599) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060943) (lf 1134992877669023772) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165199) (lf 1112485875318915098) (lf 13893165199) (lf 13893165199)) (node (lf 1007667) (lf 8781343814799604269076) (lf 1007667) (lf 1007667))) (node (node (lf 14429642887) (lf 107215269134347) (lf 14429642887) (lf 14429642887)) (node (lf 12416622757) (lf 837753100017549336) (lf 12416622757) (lf 12416622757)) (node (lf 136353804877976) (lf 15838576691) (lf 136353804877976) (lf 136353804877976)) (node (lf 8255266875) (lf 129752707727386) (lf 8255266875) (lf 8255266875))) (node (node (lf 10551960982613777367054) (lf 1144021518340046878) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12550774941) (lf 9150395803058917769260) (lf 12550774941) (lf 12550774941)) (node (lf 193522637217884) (lf 8707601867903835865096) (lf 193522637217884) (lf 193522637217884)) (node (lf 70927023611969) (lf 8707854103567829532742) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061861) (lf 963886881576763476) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217785703672605851654) (lf 9127223304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091565) (lf 130851279847436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731940489) (lf 3375461) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 837764098355052588) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1112511164757819428) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8781532965983954173972) (lf 1859763) (lf 1859763))) (node (node (lf 10268876937) (lf 126456924602470) (lf 10268876937) (lf 10268876937)) (node (lf 1515671) (lf 7822257242551085383708) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 5239505895649074839560) (lf 16846151899) (lf 16846151899)) (node (lf 14020102025499227553884) (lf 8117459195324550135844) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12953313437) (lf 1144021519011135528) (lf 12953313437) (lf 12953313437)) (node (lf 1135009372759752860) (lf 7822257252446690033710) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 13134604253569890156580) (lf 8117459179931387346952) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 141304358969585) (lf 8781713149551467921500) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 9740205143286557491204) (lf 3391803) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550791341) (lf 126456924258400) (lf 12550791341) (lf 12550791341)) (node (lf 1646789) (lf 1112510063635562508) (lf 1646789) (lf 1646789)) (node (lf 110620845065368920025317422) (lf 7305703364793423233038) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 3260783) (lf 1220629) (lf 1220629)) (node (lf 97318524526737) (lf 1026922979286351930) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510330785941) (lf 16577331248) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114389) (lf 8781713109969049321492) (lf 16712114389) (lf 16712114389))) (node (node (lf 981886983818403986) (lf 107212585041944) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120705081) (lf 9372080982320913285148) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861148) (lf 7231763262812585050120) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549869) (lf 8191237171017337569328) (lf 16980549869) (lf 16980549869))) (node (node (lf 11208532131) (lf 954870335063883822) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 1135012667535917120) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 140746616209416) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 900827140340645946) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559289) (lf 135798813253640) (lf 17248559289) (lf 17248559289)) (node (lf 15906726115) (lf 8117306059743079727116) (lf 15906726115) (lf 15906726115))) (node (node (lf 85771571798148) (lf 3375433) (lf 85771571798148) (lf 85771571798148)) (node (lf 1941677) (lf 711654512695427100) (lf 1941677) (lf 1941677)) (node (lf 6375989319) (lf 1112511163684077588) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107185) (lf 140747018862606) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 483379) (lf 138548129792096) (lf 483379) (lf 483379)) (node (lf 14430150857) (lf 1153057307581481030) (lf 14430150857) (lf 14430150857)) (node (lf 1693419988264583224) (lf 107762474844186) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1286285) (lf 1135014318951071772) (lf 1286285) (lf 1286285)) (node (lf 12819325083) (lf 1026913080728879144) (lf 12819325083) (lf 12819325083)) (node (lf 140202699612319) (lf 8117261021547782684680) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881518900173848766) (lf 120959433146436) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 10000343173) (lf 10000343173)) (node (lf 11745435815) (lf 1116999922857476160) (lf 11745435815) (lf 11745435815)) (node (lf 125908377182341) (lf 1112485874110955528) (lf 125908377182341) (lf 125908377182341)) (node (lf 68726792429613) (lf 8117459182130410602508) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 927837191354318991) (lf 3178845) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879702671) (lf 837756401773658142) (lf 11879702671) (lf 11879702671)) (node (lf 16174932113) (lf 10335182874) (lf 16174932113) (lf 16174932113)) (node (lf 2056437) (lf 90169885884436) (lf 2056437) (lf 2056437))) (node (node (lf 31337759285257) (lf 107212988088350) (lf 31337759285257) (lf 31337759285257)) (node (lf 16443154597) (lf 6862900449926877265948) (lf 16443154597) (lf 16443154597)) (node (lf 1794139) (lf 15972810803) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 9445804907121590779930) (lf 16980598971) (lf 16980598971))) (node (node (lf 14966579355) (lf 878307491728326696) (lf 14966579355) (lf 14966579355)) (node (lf 12953493661) (lf 954857685445673004) (lf 12953493661) (lf 12953493661)) (node (lf 7181492323) (lf 7305703361494888349704) (lf 7181492323) (lf 7181492323)) (node (lf 70926889525345) (lf 8781650087062056714310) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10134560903) (lf 3375413) (lf 10134560903) (lf 10134560903)) (node (lf 10920724715757726105608) (lf 1080980471888609364) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8486430125394151096454) (lf 1062924286098300936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135037413930598572) (lf 7231790287708884205582) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11879456905) (lf 3359079) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622121) (lf 963864887921655852) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995625029) (lf 16577232932) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 8707754996888236507156) (lf 8389599349) (lf 8389599349))) (node (node (lf 1515673) (lf 139651064135806) (lf 1515673) (lf 1515673)) (node (lf 1466519) (lf 9297996768450533867548) (lf 1466519) (lf 1466519)) (node (lf 9224371956933029675162) (lf 6493884492663606050824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224768221) (lf 8707854084876131860516) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10537345169) (lf 954870334929666092) (lf 10537345169) (lf 10537345169)) (node (lf 4362592287) (lf 900815589428756526) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079493) (lf 9445624753240890982408) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224751809) (lf 140752387571806) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 6198790635083801870468) (lf 3375425) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128655344124076) (lf 139651063988320) (lf 128655344124076) (lf 128655344124076)) (node (lf 647235) (lf 1112485874513608718) (lf 647235) (lf 647235)) (node (lf 140203907735783) (lf 8781442890692871716878) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849705) (lf 1116998270368809024) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416773) (lf 1112511166905303108) (lf 16443416773) (lf 16443416773)) (node (lf 16980549813) (lf 7305649328194964455450) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237069845) (lf 1116999920173121560) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526453) (lf 6862999530218191224862) (lf 12953526453) (lf 12953526453)) (node (lf 138553297944788) (lf 8707502788712033533960) (lf 138553297944788) (lf 138553297944788)) (node (lf 2089087) (lf 108863462883376) (lf 2089087) (lf 2089087))) (node (node (lf 1859747) (lf 1035935128356700206) (lf 1859747) (lf 1859747)) (node (lf 17114325151) (lf 9298276011418640646208) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526567) (lf 8117206980551277395980) (lf 131407143526567) (lf 131407143526567)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p33878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5411342d180ce0b4405e518389a2157a8c0c54f0db521ce1a7888910e520de48d8836a29318ac8a4517f885a110a8bec805101f246c407517b8862126a8bcc42d009e11128bbca3714861ebc51f447f8072120423f84e70af210e4461c8c311f222428bac54d0b01448e3429122924f249c49488cd0b6944860689120a2e7006405d51718e861e728b7d03505e145b65d78ba70f5e2ec28b5cef109ce3eaa8b4c2cb06d12bfe5818afd0f5e2bfa8b3c2cf0c5209f213cc279093545960ae81eea2c707e414048e39222238a481c9030d75458600d8228908b234c422515fa2ae1b6a8aec13b03dd456e08588279212209a8acc90f119d20d641a8919111522de48888b6a2af10cc315849aa2ab18b48a9c62b0db5449e1679126a2a315342c146278c4e189436d48af885a010c23d8444905b20b4457514f837e443a8a6c0210935452e2ac8174a29307fc14151478d4245163c7868a930b26140ee898ea253011c89451438936450621986daa27f11f4262513d8532416289dc1f904f544e60fc8224a26f062c04f50c38b5a15da242c4850902430a89ac14f010144ce0098176a26310b423c8504a0870a64821511b808e07e488d512f818e410a896c05d019a3fea40bc87d102d44ae27c8580a2530a6405251278c521a2a892c4fd0b01448e31482830046126a890c2cf017d447e061910d002202ea88ec6290935446e14c8224a2330b3c88bc62920b1445602e80c90175444e0149106a22318a4141510f8ab205ca886c0c32217068404f510980520252883c48321e1441638b87130b45440e0fc8024a2030d7436b8606a1ff068c0f850fd883a07ba87dc02900f143e61d08174907723e441d50f783f20a0a3b0c7610eda1b6a87ac3a30e9143ce14b81f9045143c68758094a1df0a8c18844118822107c1b450ed86560ca401250eb9ffa1912109c259042543a639186daa1cf1fbc34287e8a1cb0b3c05e485d91962172871c1c70b4942de01a90b68a0b01342828442a1c307040e28368a1bf00c404c88ef9ffa190a341c8cb11dd16ae02784468b4f16ac24885a68cfb1a0c33e849aa0e31c4c1fc90708f3b1c4c3ce50dd808611ec22350db871a09ca86cc6a10991435e03b88199032246440150d582a607c2869c35706a60742456c8ad091943464088079100f24244035093a126249a475c91b11d5433e3eb853aa19b1bdc3934399863e058c1cc50cb863e0e62864c87f218f24a449347278e220e3439350c58a9606c40b250c381d20592860d0b5012942fe40d888d9236223285ec77b0b0542ee0b290b9a002203285bc093087242d640b887d112942ce44d890910393fa63868fe8910f221c444892490c7244443150b182060cca43ac92910e942be0c08eaaa15b3e7c78f81811c7142ae1218608a153040c76950a7a10a0cca480c901066542963888726a147057404050678e22419a850c5170b49427e27886daa13b1bec329877ca10f1c241b89086a137054c08c50998e220e34833503d87fa1a22806c25d069e40344284869836a0d3c81e88428fff1ffc4344333863a0cca84bc7130e721e6283ac71520e942560399072a12724a4485485791fe215a848c1050ada058c757508f9106243e488890ea11b1ff448a508b90ae23fc489508986f61c2418e86e50416421e38f8331210b2184486508388ca3d42840c7ff110d41fe2e185e6905f244441748b99172239647f88e4a0fb15ac7cf507b8e221be41c28726920341e40a1482d924220b2400c80112021aea83cc861105941de1aa83530f361b3c30350758b861822839c44f1bb521864908860a0e31d143ce486b900221ac1a7506f91062156488885491bf24a446f506d828641ae1a7900d105541a612586810c15419e3798726a0cb1b4c1b448318e060d0a3fec7fd1061418e19387130e8a1b6a82fc70d0b72417a1a1c32506850e5e3988396916724a445950618e721e6a82fc44f0bf541763119058a0b7054c0ce81f0a0b307e413e482991f220a282bc55302e5415636785e88be31c5412385c90c0d17ae2f586c10be1304e5fc8c130f8e305a829c1bf20a303b40b9504f83424136024809ea0971c042f350498332011404f50478a2e1172822c2ad2087011c050504191da223e484888ea07f0124222503d922221ba22fc42f08bd0a9602480a084eb0a94050426f84de0d5413a503b8496170c303503980660a1c04a903785d640d6407891b10b540ce16086888fef025440887f7111e10ea818c813205f23e4461502d884a174c01d843aa057134436d50298c46126a813c6a909914096449884f9196213a811c39f037a05c2810c69d0c3a196a80fc2b7203140762ac849a909b00cc42680958116025280bc0dd202d406e01d825908ca015c03c5019811a02ba80bc2930141405615f80bc916b144435d88b52027248448148979232225a808c6930c85403e1a7885f201b24a4435500b84d2020a804c023002a1112803c05b015d131e25784c6a00b2034801c9191031052e0a58368a003246441a4fff906e246c40d4ffd91de232c40a484d842e2044484884c9ff712c405e4ff9892613127fbc56b0dd21d52468c8d311a10e5e18f83969feb13342884ff38e2a090c1b4460d849618327f8c2430c0d3fbe28e81310a793fb61b68feb863a08441984fe98b7217e238dc7090e35) (ReplayFast.packedGroup 6 0x495627e811ca4a70254928d0b50875493e40d880f01294936310924b8c3e1b6a924c0e902fa23e2923c1ff0bd9491622b82b10be61a22921c6210c3e4822920c2cf050548fe216849a875315741d48176a47b129c86f523b852a196a915c4a7245548e600f8228a167178c8bc412388ae42cc803411d8246004c08e5237850e0964884917d21f548d60af81f08c9f193c24d52338ab61b6a918c8e1119617528bdc7750ec646048bd86daa38b06ec8e251f182fa47c2917c287203645f4884522d8306139c49051fd90362074407888d100e47f4884522b836202b2914c4e7020d489e2738438a44b1d2c32c5223901a0262910c7ef0fda1ce43d0521f87f21d143d0521d8b86181a90dc5d511ba229290cc8e5069d485e87080bb017e01941628368a42b02ec0328368a39312a48e4521390761232908c5cd0cb5483e212805708ca1fec44a8438a41b0afc82e520b8a9622b441e8164a41313cc27f86da82b7151c0b4414b82b6052a903c895240b205c0495203901a024a900c4550872225c44551ff8a3604e28fec03508ca21b4106843aa3f70ac482e447b8086140423d51f99132203c049408983e602228f2d1e523e947de3c785a2a3eb03a40bf8164a3e7400c05651f181d205928f7c10300e947b63a786970c9147ae2e790b6a3d31c042f751e78c6615e231bc4e7007218dc31a8579118646ca8f2c8352365478e4458547109547860f99110a03b12e480e51df8a0245fa8eec7010bd111ee23d917ea3b71d3c34b8644a3b3145c22d51d784fa09fc0f983930fea20e40b451d5880245728cfd19f0875474e09d8106a3a3119421c51cf82ba021a8e5c047239547363fe814680ff017c03f51cb853202728e4c055203d471e47388e0a38b062482851c38d1a169c2f9850b08b147062a088aca37f07dc01251bd8562468a8ddc74f0af146e60c18031013146de0268448a36b17742f286daa367139c21e51b18dea170c2f451a1809646828d7d0010a8e0594006884aa35b151c8d5c0e902d146a60148092a323152c48c514785760da2893c0550159444e1459108a20705240a88368a20308243f850df80aa4062862c49304f942ee4438754a16f07d41a750a1856e401a843c1b111f2001c0565077803e0462823c611056e19e2806c4b700d202ea7fac055101a400c80c492f896624ba7f7c063085e440a498c1f5114908e611c823305d524be2a690a0925300a48064921811642da48fc08b21bd1fde01a87f692371c5c7f74919806242ea488c28b222524263729086920f10948c84905895e4362481c4b921b123fe25c914691f3023c86248f38e2641da46dc4b3208d17ee38685fa8bf31c342fc4439884a10e221ec425087910ee212843a872b0c7c1ca45118e1e1442469c70f1fe91c8638487208e3b1c2438e471f8e121c7a3c3c70b0f0d1e2638587888f071c2c3c147858e161e1222cc42708b10e6e18f839a82d7023c0b54169811e05a20b3c08f02cd114e213845288af109c22b4165811e0592058c08d01610cc618e8330866b0c7419a40ab811a02aa059c08d016502b604680ac88ab109c22a40938116024a04bc08b012d02660458098911312f489348479112211a419c88910652126488884890fb244446d47fb90fa1fea41ec87d1079208e43e882290e3246c43847f392361fca45dc8d3117522c646988b0907f234c41f41f591fe07d246ec8ff11b9239e49089028c37248430d48d99242247a465c92111b121de49088768ff324a43fc48c7919624c2455c8f9125d1fd648487f49137242444d484b9232212a3f8c9190fe122a648c88f2914f246446346bb920e1aea452c9050d75186e473861a891b22a424648a3914e1232438c8a5091921be455848c9097228c246434f90e20d3a424c86f069d07d642581f48ff321240fa400f8ff2003a3f9c7f3001d1fee3fd800e8feb1fd400747f18fe2003a803c4a3011a401a86ec42d21b942ae38a90aaa0c31c4c83045ab885a16aa834c71520d140ee38a903a88c310bc230445b885e116a3ccc7130f311e8638987a08f371c4c3cd44db8862136a3cfc7130f3d03d619580f48c131c54304460d8e2a1832302c7150c093fb63778fec9fe31c547f846078e2a181a305c7150c151176217845c8b9710cc2e54441885a1102224c42d0891111e2168446888b10b4222451d8e2e1472168c4bd05a11b3636691008a0b10b428251a78962445284cc7dd2131417614d905ca07f10b481f51a589ba160247bc0cf00d212dc80a48c98cf2166c47b88f9119142ee045817d01d242ec04c51a3851e41628d0c36902a20cec08c519f911a20128c9c425232610e28cec4b5093546062a89180a2070104881519b896642828ccc4910b01465e161836891f7232c47d51958f0219e2871c4bb0a9a438a221c043085a13e423d8442a327040403b40af80b6023421388051036226403b8079015a02bc22a812707ce08d48065191806a0a342e987f680c30234402881b00ee02b409d81ab03d1017e02f806081b303640d082930145462e06a918a80c301841b4518f8c2219e2806d0fb00ee0de4806518da082190a8c5c1a1007a027a8c4c4dd230d202e43e880aa30f142c09d8534a30b063c82b4089856209f2043c08700220222809c42d09f2013c221486d80ae43ea117c34f0d76404c4364227845e)) (q (ReplayFast.packedGroup 6 0x503625584710989502e02b8456a8130a2c04a51a582f64692883c28b220d501e21c88c30ae5501605d81ef00ca019c20846c18d821422a01d00f261548162bb92051189500607284caa7ff1b5436085c3088a14229fec0e50d594fee35284c2a7f3071c80653f7885e11b446d53f5a172024a209c41304ce0c6297fc36f25fd4fce09488d28f071cac3c1528180d64a029f8c36504e54fbe843880ca7db12ac256851ca7d7153425985a2a7d30de483653e788ee11029f2c91b0a654f8e02b846500ed4f8612e908b0e3d4f7e0fc822c90af215c19a519d885e46729eec069096e11728a6d14d02ed4a0e0089282a7b712b426253d9803e08aa9ebc50b27ab128c9a753d38362449a554caa9155610dc5584b05960a2c2421b8b16a7a3068405153cf8ef61de42f353cd834e04729e5c6e30e394f261ff879ea78f39c474285d31d354f16384837d024a21229e1d1b5009e11229e0c05525b601e29dfc0e512094e9e0748031274e05a29dec1a307a94eee09681d0a74b04549d2412f9d1a06c4792412b825e04ac01253b9806a025286bc05521ae40629dbc2c9059a0da29dac1a327671dcc2c35087a002400c25390868d371a6c97b53b18e2e1c4429b53af80aa016c6b15277806a49da9d6c88f08754eae0998024a7530ca40ff9180a74f20ec4098098a74b1c141a153a38a561fba9d0ce230ba639529cfc05501554e761fd83f722214e6e27d9180a7330a2c9c952af8dca4aba9cbc7310ea54e5643a891ca72700d48608438a7231264248938f8e2a1c4c343538d80b601546df538b80aa01e29c4c499014a4e1e00a8280a70b01ac22f5383809604629c0c0eb02311fde21287f6a6ff400c803537da4b223e67ff88f88273004c0088138a6f7203404a5379895e1a8426151f380aa47cc406537788e23d629bac28b0d2619129b9c1ab0b494dc603488daa6df0f0455b536d8336106c0f5536b8302151c0b2536983064cd49b3d0310ae94d96290845ca6c7016c22b5361a67a44229afc2cf1ed94d76063809ea6b7492478240838102020c11f814aa6b312c4262459b8f02166a9abc4771ea14d56009809ea6a70e2c13850eba1d602629a8c41706294d3e02d8454a69b15640df85a4a3eb151c8fa534b85424d263118280a68f230c2bc5345883607c241ec83d11894d0e21c9341918615d299fc1bb01754cf6014805521be02b487d807707ce049416c8235125105560aa933b8672046299cc177266f007c14053358062060c049533380ae1152998c181265f00d4049532d884a00d427381830126203440888131096223c81791e7a3ce10f2995c0ed26530e840bb5327866a41e40a25325a0f60892991c6e10e354c86340931f8496181a136c23f04d94c7601290ed048a0da2837d06f08151cf609281468e771cec39e849aa6370fa43c253198022006c11642d385a64c5e0e280bea62b06842c053138c52468a988c6e50e3d4c3e37485710ea94c3603484b701794c2e374837521614c263e983fd0d0a4182983c7ab07c2101a982c67f0f3d4c0e1ef8406a60319f43cd52ff8206050a97ec3df25f71ef41bb871d25f3423c20352f78c3a197297ac7390f394bce06e80a2a187150486152c1811a06c42a592c101594bc62a684b909354bbe01992ed851a0252975c3ff0f414ba602d80aca5cf212c2bc860f0e961972972c5810b0e14fc3a5884b11d2191213ac04704e922d602b85411169215e42b886490a7097442985d4a5c7126432d48cb831e154c2c048539196214a970c4990b014b7e02281a50149493627884fb24994b760af814d06d147de25c91f6a5b747cc40152d98302151c2ba52d7891a40bc2b950538312414a925c6610cb61cec92552d58fea2042969c4bb038e02ea968c8eb0c854b3e0148643259b3ff404a52cb8a8e21c2905c0e924154b260188094a4af495c36d4859a0062162963c88b258b400c95b52c3911a10e2960c823115949063149240a33f002403c502588ca00bc8cf4217a04a085a95fc80b00f107360e680baa57b006c13e519fa036174c8cf529d8aae4a7295dc5570aaa4a7a437c68310dd4ae601d85d308794ade02d84a301594ad628d845c916b15142a1802f08ca115403b812711694a264009288916b10e421d845508ae13942dc88b4a5670adc05852b180c610bc23a88daa03f12a480f52af86e21c72956c8a7117d4aae2c185810dfa1cec36d52a989ba10e21fcc74507f21e6a953c8d10d75489e01c9226a54b23643a952a38c5a4822950c06d0c0e116a94fc5d90bbe1b6a94ec62d09354a6e33b929991f6208294bc4f9252b11b48bf52938ba6404630890108197017406551438a9a16042c184fb09e21d8c9269142a523129442551978176465c05e528fa4a20262946c437147145a61639168a32f0fec8cb40cb81964052945c805101e46a2944c91d0ea54a1e032806706d14a1602691dea507006c115528180da0da293fc0e9020d49f628984daa4f702b48028092a03b187480e527980aa01da93bd251012549d6314901ca4e709f41409271847e49be1fa82d4a4db16b42b9526b807a035404f5269855a011c05252678542028a932d0b52365498e4148812a4c30a1c04a525f83fe172a880d101021549760d88918a49f493c803525b857609f292cc4a7036202c292bc1190e0a046a872c4bd21c9) (ReplayFast.packedGroup 6 0x5ec8e480ad0356166c22b94651969166e64b80e5082e07b222bc15301ca07a21cfc5ad0b3505663fa881d203d055602594fa81c7325c0718c90807f02340ac8457007e11cc68b403f82b6456c212861b25aa014c2578cbf1942309468b944308ba180c2fe81910a3603b401f831b063e0c740aa8369073e05dc5aa855d0ab60d0436d461b82f6186c03191351941186e18d8c23193632e489a803f01da408c0aa805e88af05648ad8035084a0234191832100b6128c3fa92d5103a05ec97481ab1942054c1a4c0e103d105663318035084a0234191832102b2016c25187f125aa203404a834908ca315a1a4c321084a0c8c3f988990fe2222c3fd86b706921ae421c843b08ae159c2fc88ad11c218d430d41599a2e54340ad8035084a02341918321085e056446d8c57197e34b402a84a70a821fc43fa87fb115a203440e860f012a42e480c4159984a056c8ad842506360064008805325aa05ec0ac9281204632fa0accca102b24ceaa86c4711a2d038e02080e2aa1706240de94bf07da07aaa84c7030bcd44d60709134a9fb10bc46d50b9850a53f20adc181266242e4191831f02b54b561918321006a4b54997503da07a1a1a007c32306420c740188183001e042aa4fc041293d541e445843aaa0b12ac23984c4aa0700c40494ff18b863fc2a80c323063a00c40c1810aa9ff440c99d546581da5192a7ec2b12825456e01a8323063a4cd4273915aa867012ca195265806a499499a54fb867a46fc881938284330c8418e80330431456e0c1915b102153e6a0b91a5265d53de2128920801f20a400754f589ce4ae2109c321063a084aa21c4ab28854a4e1449292a9e715342bf5023831a408aa78c1bf29e10af6148839d057a09eaa78c559031a05ca041c0cd0105402e46288172669038e071900aa26b00fc89a54ef895a130aa76c2b7207153ae85a91b8a147052c04240c980ba032485154e989561172a73c90f10f112ce259849aa9cb05cc24880baa5534aa48cc54e3a00a4f4aa70c05500c1537e26e9392a9bb200448e8754a9b7126c8a0c431228109e613c8176a9b311dc81f54d7a916200a951c42d0936455c95144c78d46131aa6ac4270a82127c42554d388ee45fa829c55920a5477e2a9818f22550136026847723bd53462a08578a99f188c13e54cd81b64f4210bc21708754bce14992f2a9970a1413e54c9a44e050a9a7c465269d531e02484f922fd531628b8534a987118c9ed54c1894e02b295fd2bf112950ee25684c8a523150494851efa3de086a8d3c2870131020e02e91a7010650ea842d4a1210a4abaa5fc0ed02e146fe217806d237d52f606d84c8a9771e7c83883f307a94c4e1609312a9471caca519306a9731cc43aa54b78dce1cc431c8752a96b05f40bf8e48a72f1b9c9cb54b38b1e4fcaa58c23d0cd23fa29cbc63f272d22ce459891ca95f04d40e854ad9ffa025aa55c127028552a643a83969c073aa40c08e0284c301cc13054a78dbe1c72198c6eb066152963758332a947221c3a954a18dca0cc2a4fc2690451527639890caa9370ff43cf54998f5647ce3958786a35347cc8d454978e3a1d54a4ac8d9121951262549448a5db00d497690b525714bee36f92faa9270ff497a542d8a8e50b485c8096a9231dcc2c147358e6a1e1a945c02900aa4a2c03c548f87021c0c1108342a91b173493b506f86e641bc12e548b89464312a44c6a30991521e3b8865c90a3431c4285485900e01d2a41c77b0cb942f60d190bca903223c451547f92a60092a3ec4710995020e1fd8082a06b0bb481a8098807b035c01e547b84960b523c9c793039216a2a3cc58901c21e8c3c08b210f3e0fcc1ff9164a8ef1bd4393547580820cdc1358224a8e70bac1b982eca8e306a4894546f80664982a36c7790db551ae2a684ad0b5143e62a9819721f151a61b49169073a09eaa33c259050e0bc2a32c3a102e1518e0d5939ea657064499554618b06160424d87790ece13dc8a0545f8a36180c1b4545d81a24d62a2dd1c9056e2162a1ed43d22214f4e25393d290b32164175545981b6515e14e80a2a8ab036c04f545381b64122a28c7e103e1513e314868ca3b312cc8ec5449a89240629f5c51727d5513606f91cea7d3437c11a8055015a00a403b812507ce4fa2062c29301894dc62179370a89707b402a813b03564b6e96d8076a2c300448b05449904223ec33c45f1803617c422f54478942502aa22c4ab08e6510e031845ea883170c302543f84f6007c0bb543da0e21a32a1dc05d1ff500f601e80a0a87305e400f827aa86f40dc04b54359036203c99a50ff882e43fa078c0f1037205caa19c33d044950c614b9058a85f066c20d83d883ef09940fb8224a85b06040b2542b84d2037c18c54298556188ca0854278bc2176c36d48c9817602f40d582b11191509611b9420a847012c19e822b003e0ca40fb91a0a84316e42fd541f82f649daa09c3a104fd45362ae83a52299461e251941288ab2044403880d112e015c2508077230e1152a0ec77b0346197c2c185e10bb646028b2c0e122c9506e14d9162a48b184430c921aa18b016c8018897248a4062062c0c5057e02840088015218a02f213ac0dd04e9506601e829d0141505e01a8438a82b11ac22051c78b7218548e38fe8a827225c801805b269e02b42859372a82307e4a07c3a10501))) (q (q (ReplayFast.packedGroup 6 0x555620a81f0aaa7489c72355518e2214eaaa7c43b2082191aaa6c6112521552e3a58586908f211c46a4169872605a2aa4c01f2705551e30884a11095467e30884a110e1085e017902d0ba60a2412c8895042e202c8cf554587e61e7aaa0c4f52a814f3627e93ccaa8715fc29087e4aa8303bc61c553f879604720fdc1fb0b951dae3b5857ea4630954918553d8c221912a9dc0fd0fe148c62dc92310bf154e64728912a89f12f43898715059e513aa99c6110d2654caa9bc3c90455482e047920aaa6b0f6c97d55338076174c1448634aa630c94194822a84d70c9419486c50dae179c11540eb81d64e0a132c26b04ca0da2a97c19102ed54b60968368aa5707e414b9432aa53069c2c05119852e4462a93c6110c6954962d087e8aa0b0a5c98853cd867a4f328b9c4b72a09072e25d81cb22e605e2a91c4370af147861c991e0a26744cc32445af91a216ba9c4c1f907420a5c13d5133aa460bc20cac29d074206549c491330149548e475885aaa4303b40c89382aa3f154c0ba542d811e50b2a8ec3a107a9546e2e982890c8554662f387030449545e9cd85810ef246029cdc5832736161a91cc013247154561928329045940c601a81812a2640c404c41cd80ca0732a89c547030215daa88c33d0336485e20b83d88677126432e40b9819e012c19d8227263208b4131826701720ca4353433b819e0c9419d921706ca543e0339196a42f033c90b550d819e01a480681c1232d541638a871700d21182a7dc1bb02e94d062739341244d53ae04c90b5087102e606782c5038a02e26d0c5470a823682a5dd227106a47d2a51cf5d09ce3afaa50d4eb244d48ee311923aa9331c5423054798552520aa21c4a1266550b62a5884aa64f089c98c830d05fe02f2578c26715e1415e192832707ad32d6195832702ed038e14f80e3264d30862a9932a82b7063c0dd917320ad038e06884b101c60c8c18f8321006a1094045815b0ef6068c26285870b06118c26e84d1093214fc2a9855108724e4c32f888b20021fc402980bb035605ac65a828718415046231945c82b750440ad4aef837603b405d90230022006c0338aef220610540f3541b81da0644025833d024132fe2ae923282b732fc0ad8d20a83312642c15411831a06ec46dc62311b54f7e00f8170a74f066c0dd9464a74b188c32f53638932197a988c04b067a4f7a071c0e3264d485625d81c7017d483600b802304492bc619b822695df0da4353806501d6123c0124aed8d7e1b3c2f646a7a1c2485234fc717026a0da2071c623057e483413e801b26221a7c35380cf017a12ec311827f243e09f40fe80e3063a105c188827107020e345768af115de1ec46a3531181a64c429a7c62305020c6c923533b8ef646560d19150990b12948ca43498962032a071c6a90692038c6428d2102b6032c24982bf282632fa993c0e319094c4631182bf0cba09fc1d88314842f00ec10b52fd8f56528a974c36f264d4b0625392c0a41f00bc90751e5807247928d7c08f235d003e045800ea5ab0604a16525d8a96497293ec17d274d498636f92fc8c6f122c31b50478d26411a109c02d0425497e251934ea10b0dc4842522d8dce3faa8d9c6e10e3d46b6212922c83eb0c840fa47f986421fe28c6c0392365242618e8908a26f0dc4a505029818644da696c3e12931345e25193628e6b0f9439a4cb9852e5042659c0d72831325e1b8931085a712f41694c398aaa49f260fc17f235918d68c6843a8637188ca0d42198c56497a0fbc3832749038e01f8035084a0c6c311829f03ee325c690877b0cbe19742e68cf10432038c68b842f0d3a12ac69f90290c6a153c2a88c1f284e30e2071c42500b6038c34e8d3e992f0a7c3118c970ef61aa432e41f7853e188c053831b1a5a325c3bd865d0cbe173467882191972018c659926100824174a0d8fef0bc2176c1d1839d05aa0d9c0fb942723020ecc2698584a4c3325c14f86230ef6197c2e68d2d24c132ce311831b096a46742a7855119b24174a1386810e2e1182610c31b19663084a134cb99a2e325c311829f0ef6197c2e68d2d006a109402d84a319720ac482e926199e2086466c515b9ffe05aa10cc035043134b614f8623192e1dec32e86a70d3e34fc6a380df082e068c8a883d91a5a52ec83d878116522c0c3de8b2aa173105c18c4cb9811a0c8c19087f5103a4062657c0e5204d32a62569026993b154c0c78582837b06f487c4c9b9076204c9974c97807e3482612c3ef05a9308e3bd865e8c370384a82459b8d2619da10cd261050e2054427821886931dec0acc6230cb9055e21784ab2051038e04683230642056201fc61b01c6055c23e803f1a7e12a401a8425011a0c8c190859b0fea207405681ab0691166e02991348693186c212808d25aa05ec1a440e3a2b6186c01f8d3f095200d4212808d06460c840718c9d2562326c02d87f525aa20740bd901f015a06ac2cd40e38c3611f48ad803f1a7e12a4046854101c632a423e80e109961a9465785ad28f1038e01a842506460c8430888a3115a1fd440b8053012a502414680e291b70e8499b81708d73199480c46b781da408c20b818926560e841488499297e0a041e7827f0372006c00a8339263918d60468323064201548e487f51039186e01f8d3f095200d4212808d06460c8462b80550fea456c0ad92d5103a) (ReplayFast.packedGroup 6 0xfa8f1d1e3244d06e6142841701ca098c0fc82bd2626080416b8035271206e401fc03f1de646b47e9403f806a12a4ae5803f006a024c8d6880f1b1e329499e55cb9bc6349469082b9012506e6ae591ad0302328c6538eb303720da2ae5cee51a46349c0be83691e5606e60dc9576a713039420b812d03da43fc0d5813b281a4c4496d84a909463f0a988cc5d18b20da231bc74f030618da23fc0e5082e07b41ea8c9d07ee11fa641c74b03f20af420b921707aa415c19b83a101ca11fc1318c83228f04b41b4447f81ca04b40f6915103a105a607481688577105c142814f12520c6401a8e9f1cc64c4c74e86110d220aec21d889311221a0c41486410e961d3c74981a3277a485c1d0832d066e39ac32380e902161374ac142bb92524c4c74e81f9057a32246438417050a173457880e504c60da423f8e93034604b2131c26305760c42323c1f9057a3224643817b030605f47498e6b2712154c0789146829f24a40a78646a0530394ae14647a0520a8c988414f92524c4c01a83191252572c323843b11261a0c4468417050a066c19e83cf064e485c39f874b040218bc21a80e5029e19043479475062a098c1fa95050df6179c3be86c9220643fa0a7c4830c22350c69f933d029d573630886910c81191e1428646ab9703ac49455af833a5652075cc87191207e4a95819b067a0af41338263220603ac1b44929ab5e571cae587f705ae00d42e980e519ba33649c9809509ba20344078897281a3d6425180af27aa36d4285815d08fa14d20f3c05524f243ec09d825103ce24a418855cb851a00d40728ebf082e46b47ae81a303e207b409d81ab02ba36d405592db0d4612a47b652db80aa4b6a0a7cdf5029e07c2ae4c4af0991571e072819b2b8b105c86a46b7a656125435b46378c6e1902ae1c4af2911552619e9548ab830ed40bb533d900a206c99e55bf85220c42adec0ed23415526aa49432ab6f0a3c14055b38a9a461aad6c03521e156a6348953caa4f1a44a935507a21245f493c5475882e56b2929c5cd24a5473e06f8269239d517e38887130fd90c6618c847d2b6946be36485e6882751d403f4319882646bcadb842101ca1aac0558319277f0a346da43198d560394ad28319294200d462e8db51b1e40b444a88170132060435b8da286331aac07280351b6a378c2e993bf099237d424886112b421d2caa740abaa0e0a1418c831504a20ac405551af8d5646ba15cc4a900aa20344089003100e02b480c82b900ed46be8d78412a59b00d49664791896a1fbc3f587250f224a0422e945f08bd04b609681f0a35f56dc8d75569a50253f28d7d1af050a108401a808b084a039418c831504a20ac405595bb2626378c6fa8611287637ac948888b0876489c2e695051b1d02ae02a928b21f605ec40181ed200602aa8d7d5b72ad2108401a94a101ca541c6c793131bea1844254815303e207bc0bd8189035602646d191af101955a6adb842101ca56d4a838de3099212b46f5905b1b1e4974ab48da2aa0f00d48848055101a2044801880700ee01e409d82512b51104e35595b7006a18bc21a8413278e10ec44a88172a0e322473880e52b4a0a3404c91b90302398c35b8e6aaa0f56ec749412d825a07b2209d5b72b660a142108035011610946438c8901ca1aac0fc931308260af418c8e9d04c618441b4943b1d2e56ec749847f2522541aaddd5b501ca4ed4adcc52d21fd11fe3088285011610942e6863f2622398c913818308fe222c42592910a8e3a5c73581c32aed56de23195b58d565002ad9d313084200d42128e9d01ca1aaca0086112b663a4c26484ad1d2e416c73195991cd655a60c7956903e156ce308808b084a528473195b325223a5c8298e6b0a8e551c2388e8cab6700d440680992b6305ec86a55af920e39c2323c5cd262115a6045889311162254341884b102e191c2b4809882f332fc0bc407f829601faad6c2a3063115962b2884aab5746f486f55a983de0c5c494c1ab05624e7a15cc12507ce0ae449455a7901e2234a7c54638562518c0f740ab835602aaad2c48f0991568e2bf909f89f6427a8f3c48b102640bc408888f23cd568601a857f0b0613740bd94eaab3f1c2c3868674ab3b364c2738de6aa430cf4a9054238336508aacdc28b0fed56660be95792445565e11f90daa767069c9d9551f831e547a117c3db045d565627e8586ab27068c2c14931864224c2ac8c153033a161c0f583c1023955960a984fd2ac9563e0c1874f21d556362a5927cab1711944365589878a07aaa9dd53b00ed561e24f942ca88f015c01a808b084a05f4074927701262484376880d112e1fc4a23823b0ff316f43fc88d70ba9186640b94088a9318642a4884a8273146409c5037a06e5022ac2c17d1e25560e0d18586ab030a1c7ad557f9de205f479b557d837655daabdc37f06d140a62e687f68193010406440c3818640a2abcc4a5285955de65c83a12aeb063424c8174aae755b441e91f4aae3489c461956ca9cb106c29681f08187004400980c30376062ca72556f8176006408c837f03cd55b62a384e702fe15d2ab5c7170e26169aab4c52d2331559e3a584dd0b0d55960ce811aaac7054c0cd833d0239558620881eaa48b185c922555f850609f4aaec3ad076e07c2a32c18d28c91f563ea9060aab707048b4555987b209dc1e955578336)) (q (ReplayFast.packedGroup 6 0x12c405f81c50f3e06ec7fd806700224c3401a95270b9a1a44308842522c2545413386a71a3634cc66184a10f0256642638bd5194e349c185905a816f00d4a9385cd007e12c43d18425058a46f4161879f05461a4406780b9016e02ea05cc7a322c24c6417f82fb20f62ef45ea87b117a502de158808b0376070405b80b90d22184468d8d33198632142a5919f11e902e65788417019e02e48cb88a9064a0c9c3a583d085870b1416184b1019e4b4c0e380112ad60bd413382f32a2a1a9a8dec2b1006a549c2e6803f09620a8c067900d037645cc9fc80b911521d2c8b9841715e25434192832707a122a634886112b5243ac47488a9190a3bb40be8f30a3430a140a7803f0c5e0afc0dcc0cf096202fc0dd81ab1ff60194033801b002210d40dc91a301be09ec24c862b04ce0c9ca3486bd194e330c2f394bb045a349c1da9592a0af0afc01f48ed833646820a7c03f0962033c0a7868f0991053e476803f019e00d40a79057125218d430790ef857e3fec00d90b5852209f282bc0350116109430895270ba63d6404a84a1102a2034263884b0d06484c29f95a90e965682476c03f11ee0a34142803f0962033c2128f6d1eb236d430882bf082e485405f83111eca06ec1288f052b1655e4401431784ce0c5a2b3c37b27c1131e3a780350116109430886912b5243ac47488ed1096223c2b3843885eb12c406792d3038e48540e680110036019c8b082c52a6208ac1b482f5070607ba18cc41721dd053e47b803e81bf033c20b82bf062100fe01f846301ca131c01f846320ae473c85a80e509961a3c0a780df0632022c2128df71fce3a7c884861109522054406884b0d060a8c322856315c1415e0a783191fce039401f846309961a3c06f8319029e415a85ac14f01ca00fc2318319216a473ca0691a59bee451e2328fc4a16b039401f814f01be0c647fe8fd508c6132c34784c51fce124430890b4a0af3ff482b50b5a34a190a7fec5d31edd320e8dc90b52319104e0df919a829f320c3a7803f08c6104c8e780e509961a8c34780df006a3ff46fa8611029e563c8758deb030247927fecc830e9e039401f846309961a3c06f9109102a1a0c324843719061d3c20980e5007e118c26586a30d1e3fe406f8035011656a432284830916442499691a323ce3bcc18095b09907320c01f84630826473c07284cb0d463fe406f8fd31d26378c88484a9101a400cad54c83807e118c07284c509224f6ca068413239e132c351868f1ff2037c641874b2b25320e6418df51bd61844ad488e9115246f46424c8388ca3ff47e1441381ca00fc23184cb0d461a3c06f9147007e118c06f80e509961a8c641868f006a104c0ae944d061607c40bd8099102a1a0c909cfd31eba18442e98642882700fc23180df01ca132c3518c830d1e378c7e984131eb9320e265868f098a068c64151e59b1e414c6d14ffda2123ff4ad451a5806a23b4478888f102e10f48d28098a28f1d3c8a38611125246be9668648a28f1d3cad650578c224b343214c838922160c3a592cd0c9256a4494c5d31ed9104e88486110825224e253884a829f12940a746b78e9e56a2323c5fd0431104e2e988ee83cf006c0f340df807e118c07580de83cf005404040eb81ca131a06fc285007e118c18c862f082e03ac072864703ce132c7fc8417086a07e41318cb923460af4adb80df1b460bfc1938d8f18ba4b7420990ff03de0ecc6f181ab044e151c2e691e483cf0c6401f841701d60394323828508ca1adc01f846301ca3fe404581f9197256dc193889312523b747e18fb51e4a12a40f3492981ca12ac262489383f20af407284170346503468d84128d6f50347464647851a0a1423184251ce23dbc75f8f6d27b618442548f650576053c7828f5d031a154c1d08581079e07dc0f84637891a11fe81785788827098c96e81f08577022c2a592132491079e2a3932c829f1d3c308808b084a16b42a0929125ae23a421b95cc81d70a34142803f08c618bc21a842501d6053c0dcd5110336105c19e83cf064e0394a95950504c60e7413386fb0bce1b248a3414f81ca337c7b693db0c221adc7b28f052582014c02a91351b69052e1da828081d703ac738403f92520a8c20b803f029e18bc01a843503f20af40a580e504c6037c0dc817b03460aec04c880d20060a8c20b9507251604ec1289463062106e621a862f12520a8c0fc8035007e052c07282bd082e098c06f814f0372079c15dcd8f2942378a0f3d109101a2044801880703cd06e621a862f12520a8c0fc8035007e4c4c0a580e5057a105c13180df08fe4e2487f874b15e204ec2e695072a9e18446fa414b92524c4c151803f029e0c6401a8e9f1cc63a74a5086112a4e1a4474985cd03462bc43238c8321d5037e0208269293e0894192833f235e052a03fc15d01be43fa01fc41705760a140a7892904020c6401a81f926260af401f843b111a0394131807f1fce35346a48d471a9612a40a5933d1bed052e0208269082501fe494814f057600fca0f8929050a105c0a782bb01ca098c01a803f08762254405888b2006224c34181f9057a4c4c0f3814b00fe57347798fd31bea18dc347942a80ff1d2c3a79057242e378c6938337008209a403f414b81ca11fc87f874b2b9a35146a0814b1be900fe98981f9050a080416b85cd15e2527c0dc817b0346) (q (ReplayFast.packedGroup 6 0x4d7aafbd5f705f64482afbd1212bee11c49ac55f7abee44867ac84a11eda127c7b2849d038e4482afcc0d1099157de2609370abeb1a7426455f39ea23afc23d8db4abe316ec319872d24354dae95d923e81070604a8988bf118a400440b932f2bb23d44001802926d636d466f8cdb010611e473881b11eca03849ed55ef81a6409a2e4c0290131091e12385c90c11527e0c0808b084a4cc4490949f24ed57b63f190a4abd71ef484255e986de040c19a55e789821972af2d5e52bce2fd43da8c16abcf1ecc3e58c00abcb1f1c3e287ad17f1578e025833d0459578605b8b20abbf187c2e553658a564d92aeec42d25e1576e05e83fb017557660c080928267135c09980f4abaf12c426454c180aa5302aeac2b1052209eaae9c329064e0a3c13d55d180d212dc22f5255833a054c92a55cf864e0cac0dd818902e15736192832b2135451625c9144ab971decac155b7855656da933c19f24cd30c601780391861570612c9038ab7f1874978557baaf634e2adec62305e556de19383250ef6068c1eb55a9ab5634e2636c2d706ba0d441948325050a0a24636804f2b5156ce1948327248156c6486871cab5b0a149a455ab853e4d26194832726910a6614c934aab5309cc112534b86ba0d6c194832704f60a0431482d4a1db0ca4193934a809310b402490ecab43401499742c386520c9c16152c5a58a2032abdc329064e0a549a453bd85624442134c269277906460c88120aa9f0d741ad835106be4c420e5c559039554be0cb9510aa2b1baca5c55118aa632d2925d24b0eea19829d6d3ad1c41543607683a52a5d53e62e38606a9d31c0c36d549f901a1bb426f9245109541de83b9432a7674ecc408546d805201dc8be92c8987303cc61c54699002235c2eb5463857e0a441d0827aa89b188c91f543f81da54baa15c74f2b99507e6418de2a7f30a44a09425d86f609728b0c553032e458206fc28f01bd2f1e0d591908107010c23c8082976b38e41468f509713276410789e489772ed45c4820f178d073625d81cca7c31b242f653bd8082131a9d9c88f08794eb63c08e24a7131734611531988fa4d6296bc2bf2b7d4b363c08b20a55320c41e852398ef63272910c77319391d9e3b3946ca0cb1b1c832521783361decaca52138792047a8f3c19b21a9465e0df81ec9aa740cc406888b29f1349611392392b8116f625492da8467054c9e6420389fa4eca055c233242602ac01a85bc8157479c90991530466571c05540f99aa6196a055c0ab235a03e48368de281f346b401f82d701f2129c5ea8fca815702ac8368d8e8157039420b80aa81f346b4692828501c600d4101817b02fa03e479584390202465c96d51e7a2a6571c8f352138d5208ca8aed227112220a427394bb01d206ac8ae8106a3cf398c8d68e92a2a708cc45cc6a9117111ce031847329d108ceae3803f1d363bc411991ad1fa108ce01f823300fe37ca119c03f1de234ec69b82d70466080c8d6817b2afe3f442a980e521fe454c2c0852d098947960798176a39f4c741248368a37b0e841e74233806a109404a9393102208cc9d651a1831e1602119c6ed012a2044403880d011608ca101c035084a080a8cbc1ab11b543e637684df24890c5e2a990f9062e45861d0943ea2a7127401a817b01f24aa2119d50700aa4e2c1bc953b040e08ca101d2771242024c4088807101a1bb40458055251649e4a9d820d22a503e602a8035084a022c44a888d10164cf493c938b040603e43fd5153827e08ca89ac88d225b040421c50b98aa6068c1d093bd02ee1d9c3bc801f01e6454c1404d538c46354a837c06308e644d2836c47d2801415e0c09086a06712b4ad94d5586f2015486f80ad046a35527fec05521be02b411a83e710d53cfe354923a9df71534a944bd383362f4a5dec833028516f604a8811111e2ef2119c2330b7a214a6aac12507ce41b26a9c3a10cba1ddc9a74ca9a332130a642c0ed031204625eac0e519512f4e20b81f0977b10ec2e6923a95e3039485c492981ce4daa47ac1811b4522e631194789153345c9ea92b7200e08f47f488b92965131e1928329044910863149032863311f49ed431783560ac405842fb89560bea189c5c7093509e62a9827885f711c426142f5864a55ea161c2c1222106e699584992825053e8638786816f1dfc57f87b10f6e2c7201fc03f20ae44b401f80cf20ae4c340a78463016e56d48d2414f807e053c82b912c829f00fc067814f097a52220a7c0b7007e033c01a814f037212c482b92151ff602fc03381bb038a0b0c21d89291a8235147f382fb0d4e1aac18b42c3819e225440b809902f60b0c21095b50d56488429881f0858705ec25880cf1aa6355479f86a702fa107486a8efa837302dc01f80cf20ae12c47fd80bf00ce06e4189826705ea0a8c1614313807e033c18c41b9807e02dc01a814f019e12c430881b909910bee210841d05eb35246a690e085e70c9c194828283731a3c3558ffd0c69053e1468285016e00fc06790571ff6019c0a782850c5e06e2161c4210d560c520a7c14f0d563dba065c3e120dd02de01f80cf016e118c9ac40b7807e12c4065803f0962033ca4480b6829f0c54189841d04e102de0a780b7007e12c40678d411a8a415c7fd80bf00ce4384133831881730624ade40b7829e0a8c3d1803f019e053c8d080b7242a) (ReplayFast.packedGroup 6 0x2aba2ddc4f71b6a203444b90010962020c7b2891128ba118c2388f592666163c2c580d102b647c478245079eba50448d644f7819a4c62259c55d2a1901fe2218f512316388c01a807f24723d24a048f6a8893062c93542a18a3a14da0ccd05b033a49541e0959481af00aca9d40838892020c0728f4881ab170c22f40838b76020c6da80e10891020e06a8f6b0516442440680831ea2400c2248911095a03447389127239206ac7b6862901ae130c0cc84651eb2145c8ec867f0b4d066606a8f6b051644244068811100e223c0418f510892034473889112006437c1598055224e0f9c21280290116336466e84b308764e2c93c85cf04b604946aa834f03ea54ea06bc91108c6130423890c51eb1020e21680d51ed60a2c8848813205e203444b9003102a1a0c2248911095a034473891c921be3db4158911d24ea18a429f854d1e0a23fc7ae8f6f030247b43a785cd0af2020c26e9605115250547ac40d58892244406a880d2006225c25680d71ea203440708bd51ce236d47a490df23920ac47b6861d0d3a1a2426185f308c611ac68b8f5881af112406b80d11ce1035e22480d701c236d206bc2a11eda1a7430e844901ae12b40cc8f0501aa20444478807101a400c4888cd919ba01540568bd5035a130c7a48463218a4e2c93c8f5904b63ff4217882b2b7e53247ae42a181aa2034801844901c236d427b846308ca3d649b882fb1ce21aa415044f7889203540708db501ae336466e80db01a2388c15c8e7081af00d406b44b3a82e10e406bce23005e035c6da42a1a3923d220ccc62303323d642ac80d5101a112425680d101c248fc7388db52106461a0ccc559085e12ca06ac50705423d7406a8e23266a00d401495f281ab13dc28380270892029406a8199124113de1508f5d050a13dc8a149219b6a00ac75f42a18a0e24849128f5105424372912c03522870a8471149218a0e24847a880350072388c96f8ebe9243141c49090dd9c4600a4afb4921a5be3afc01595f68a0f141c2ddce2301b61122283c09302f6141c2dd8f5c8a0f12b466f8cdb228513de2dd80968893140471196011ea211247b6891119b2337427b853f0a9a15647ae8f052986527a27bd6011ea210942808e23244a3c1497384dd09ee3d740c094c3124113de97384dd095a455cb008f51084a43742808e2319be336c9ed850709ee118c36d89210c5a05eca3052e7a44a3c142808e232c023d4486e891125ce183c8ce95291eb9467601a84250116151c8ce52e7a44a3c1425690dd093614047118efb03363d740c0893ca44b4cac86e51b7a1423d228cec84b101a5762871c01100da487422250dd9d7e43747ae960129863d4418c8db50a9a1404711803108923db44888cd919ba569c402881b21c639c415c9360a1c715342808e232b4e22649ed937708923db4a21850b21c5437675f85011c465804b038f50927711e49ed42b9901a400c8e482b891af18ac2f4465b8352515a280c19f28ad11262248f490d4650ea224c4b919be336c8ce8f5d0cb64b9c711936f0b76112455588d71e0a151c49d861d247e4aec86e93350a023afa86ec61d102640bc2bc869d244924ee8ce8f5d11ae3c142a3865b25ce388c2dd844915563dac1458097102640bc2bc874b0e9e3dbc3c7841b03e214bc3f448d7a6de10b493a4449a33a3d749738e23089216ee0c081831e0a414c75f4449a6de10b4aff84dd26de46747ae92e71c4612e42dd880d012e576414580271ed6112430e9603247d16ee8ce8f5d0a8e196c49d936f085a4b9c711808b0972244466f8cdb2002212c307849b0b76173495d8f6b0516025c40a868323da24147b745bb89ba10d416b8cd919ba2ac422490dd236e1bb42dd80111b6a09bc75f85d725a62a8460f91f511ae39c412d825507c606b4435536fa33a3d749738e230116196c4888f51084a00d4b0490531e0a151c0c09331101a2044409884b111e40bcb0584dd02a62abc0f8811d0ad64dbab05c60f087a15e42e6874b0c663dac34e8658ac133d447ae8ebf2c0f530c8d652e78cb646747ae89112092027c935904d1d7e004400a80171b6a3d449698e7100aa4b9c445900320024064158927522223c14aeec393183d4b9ea6192268cb7196c0cf8e228cb757742ac8f05093246747ae8cdf19b64b9c142828b1ed6066c75f9335101a400460f869d07264bdc32d877725764d3ab02c5cd09ba118c21b84411ea14b9e9738f6b233a3d74aee85591e0a023c29f891103363afc99696011ea14b9e0bd8097102640bc406829f25cd580e66f8cdb0b9a4aec7a894c324ed528e0a994c4a5cf57748ce89430d3a336c66f85591e0a023c29f849902f63d7448892e70cb64aec7a8819b2945577625c919d1eba05ec88e842f003a10b424a8f5925a63d4473894c3230e2034445932f244e388c8248ebea33b12e42a68629223a455caee919d003a005c7a88f5921ca39c48858e232c0605ec997880d2986461ab01c43119be336c3b39150ac0311dc9ed55ffa4ea3c12afbc4431b6944863b8869a922357fc71191211ce2129c7b284a91eda57dc9bc8f6f093a4f6c26180e101ca1a3c34e8db51e923dac488874b0e9e46547ae55ffabee448473884a71eca57f606d93daabf71a7426155f7a24239c42519376a6bf154c7825121a24201a49af80d11ff54d7eafb8f65094a))))) (q (q (q (ReplayFast.packedGroup 6 0xb52136c3fb0d3d08e63d287af17ed030e070815d08fa021c0618357071a14f429d84cf27da13120dcc035276602620b5c28d05163d02079c035240e10f2064cfab1c4e0a2470d40c382ba038423e808709960bfc11f80c300fe032416a84af0989030e1f783fb22c9020e42c901880ff0bfc136406180fe388c0308491096212ac7388f5901b6514c75f80c31ea200e40418f5d23164c546da84dd08ca4b0c82d408381863d4403f8e2328a63afc03084ab1eb212c4738849101063d941858f0503161124a2a8db5002611940b9922703564b1a061c07f1c46514c75f80db00c212ac7ac84b11ce2020c13c8f6480c301fc71180831eca244466e80db28a63afc0798f5900c239c40618f050a0a3d442838f5d221a462c26281a1223e4f4426480111b6a118c0d582850d1e3fec15882f91e92015c01c80e90a96023c21385732666502c28681b900ee20144048837111a1fcc42e816b087208e427588710b7e1cdc49841b9807203a409d81f108020bb442d8837111a06e22b9c03901d2226444e8837111a202c8c981648a0f01fc71180c31e0a023c21394531d7e2444a2e846323c623fcab8450580fe388c18bc0db062711dc262406181e63d6403f8e2328a63afc06d80831eca01847a88279a09e41347ae818b06163c12030c0f31eb2016c03f8e2328a63afc06d80831eca244401c82791eba0c2c782818b089236d42329227111a0182185c1b123ea3ffc95b427980fe388ca298ebf007203cc7ac805b01b6020c7b289112316442c26281a127a236d4009801708c6018441b888d04f23c142a581b101d24b6c0dcd12d02c903ce238807f1c46036c262407f80fe3d740798f51006a15cc1859331012a3c1414283130372131426180e51e9250247b5869d0c460e842f8828083730c4c0798f51061606e42b98f5908ca0c5a189c07f1eba03cc7a8830b266a3afc9988f0509224caa185c57301e63d44212807f1eba020c7b285410a0e39c40458911101a400c44b884b0a0a0c4c25784ab1eda3d64aa3846500b6401c95b90a11ed636d43328f49061603843548b1a862715cc18983179b6a03842624313901a141480188150d0615cc0798f51006a01fc7ae85071ce2020c7b2891121be131426180e50d1e3d2415b8f6d06261a749bc8f6b1ede0a2c2d686492c0a0c5a282ccd900fe3d740798f511022223ca0b84df011624440418f650a821094406884b09ca337401a843b248a3db425791ad100e400c2b985071ce2131407085048ae703cc7a8803500fe3d742838e711222336466e8463235a06e440688112006201c23e85059b6a015423dc0791aaa49e20dcc0f31ea201fc7ae91ad1d7e141c0558f49006a337c66d9331265e0254a048f0502f60a147b580ed0966188c0dc83a12656408c140855b002a09140ff910324ad03ce23b80f3250a3afa18bc0831eca01fc7ae8541095e0c4c26284c30ae6039434e88c51e9218647b540f38a0e39c40798db500fe3d740418f65266a060c4068813200640bc18b84ab098a03947a491c91eda4de418990c31edd0c5e0418f650a0e39c40798db500aa01fc7ae9335101a400c0c18813205e244486f94c1112e15040458f5929aa0c2c9b4857709ba11041898f6d288247243378f4901ca2c62189c4af26f2130c7b7869d0e9e3daa185c0831eca24442d6858f1ede11649bc866f1ed903ce03f8f5d01063d942a085071ce211e4021917f09ba038423d8ebf266a4da440685ad200613147b784af095656d47b691b71eb101fe03f8035006200a47a88ebf226236d203fc5071ce2020c7b2891119be336c7fe85051ea201fc6da8055061602b49e981ab1e0a063c2a991852a3e160c2c08019004203cc37e873f09ba1b6c18b8811111e505c2328f5909560c4c22f43178a0e39c4488807f1b6a0c2c0418f6527a63c140c79109050a0c5a185c5051ea201fc6da85071ce2206c40788371ffa020c7b2830b1eb250340728f4928123dac90b923926b63afa185c81d1136201c40d888d08ca497ca0b918924f101fe7fe85071ce2020c7b280e10c3613142658f59095e016c7b6819902ba3afc043830b1036203c41b807f26b50c2e48880ad203e06ac7a4830b22c91416afb85071ce2020c7b2850527a6420a282c5071ce23ff42828ebf01063d9440d88372492420e8ef8f049ffb4d5c7fe80e11b6a118c2838e7101063d944888cd919ba420cad3881b267a4f4c9c98f0509ba4682841cffd01ca3d240708db50982118c2838e7101063d9466f8cdb0a9e154c78293d31036203c4469109281210ec1428f6b0b9a492a7fec4630a0e39c40418f6508ee11f47a88db51ffa3afc82d88372b4e49249af505b80aa020c7b28911103601849e9818f1e093ff628391531e9239c402a8911033a0184407888d2b4e4424a04843b09320a149c48f6a8a0f141c7a88aef88ee5172283c50715de3d7425880d102b63c140be81991d7d2bbe0bd84b119be336c0c181811d7e3c140688aee924302ec05f80110492440cab786a68a0f109427b8db50052022c0418f6512224cbc40688111026223c81785071eba150442580831eca150466c8cdd11fe15d42bb86e909be57c4a08843a91ff12c40418f650b5a3dbc068890509923db435286111ed5141e2838ebf0b7703440cc41938aa6064c2c04507a65e141c2dd80d10346) (ReplayFast.packedGroup 6 0x111c08a81f726c239341df8ec71dce2b6c14591cb1c112b6e1de8ae715c60f0457483ab15bd186e3dd8ae0888f07941df83c11612111a293c17f1c1d111e20b81e5088e149c9b08e4d077a0efc1d5861b014638ac2248ff90d3d186e0f284470a4e4d841de83bf0146186c2208e348c372b6c30d8ae2888f07942234af7851a0182086c0310219111e56e83bd077e0eac1e0844716862b9c5718ae915bf2b843dd8adf1649111e1df83c11612111a56fd49526452aa634f913b155243ca55ecceb16921a7c89d8aa98c520fbc11f916905a916ae2248f44888f149c9b08e4d155216ac2238417157916ae1d58e4d26c2149c5548adf051a0a2c0ed8add077e0f0400981710b562af478d8419263a4d6c7d145ab8b56105c7a24adf88823e82554cadd0a4e4d8472683bf07822c145548b0703b62b161de83bf07562b1431f8adf02ea05c424c933695bf02441df83ab1e5a2b5c98e833d0f76112420b841b1f2d2b165918af7158a1eec36f873107324e54a5c4add883641ea56bcee7296a3cb255ecfa105163dd2293c531082e079429348b39a560a2c63b452787820efc5848b4b0a4e4d8472683bd0756076c05188b31fa20a2c72348b395be2ba456b8ae715462b745708abd0e621eec98788b329652d2e9b083bf078207945848f8296933e1414690f31e892c5658a8b6696872d2c5a18bc117912d0e2b8856f177d2b2e5a48acb0ade15ac5a14b4997322e9c2b68b488893112472482891c3d2d16a1f84b324652b2e5658b44978315b45e04b2595d22b5c57386df29712c1e5868b25086e2c1a07ac5530a9e03d29b0c3bf0782161c0fb83bf07820eac2c184990d3d1d5e3ab8ac307c62bd23abcac3163e2c7457a8b2102c61b7c3d28756a6bf06c4ab942bb894e0aea775d35b263939361e083bd27492da61b3950e969f019c5b44b0996122d3a706ce4d030205fc7064e4d9c9a05f4775535ba67a4cfc0b19357955e1eec55b533f95f61eec57a533d95861eec564531d956a2be40b18ac6a4c72abc3dd8ab496d30d841b38b6896e3125c32f4b69a63a02f2086c183266a498c0864b6796e22d9c2b58b6887330f8c1cc53199246243c38e51598b220fac8f945b3a2b216ca849c999004926464c88024981f2aac3718ab4981b431c39a4c0ba1261c6a2b3c2d90acd2e561bd93ca969b1eec3d48b74962b2c542b6856f18192c566058571181d2c260bd8b0916992b2e5ca8571174d2b0698c8b15159616345604b158b1e164458a533387de092417a4b778f5e2dda5b6cb6b16da1e945b7532d892a16022b3c2350acd4c665908b0f0b2e2b0a98ac42d0bcd4b9e21692c78ca6179a961c71307e60bd2959c3ef0e2a092c17a52ab892e008c14152a58ae215bc52c52858052541a845c56b1fa52c262b8856f1611097612e86df21161c6a5a7cb4d155e15ac5554b4d956e2c342b68b1e96972d345a7856b169509e6293845f0a3902d611f80b504f1495e01784a7251646b40498811100e203480193e8a4a31d3c861524b811a400c42580ad0a7e4dca91fc4b12bf1354e2a68d52a46b036c82252258aa64682903c02f24a24422091c05b0946048a8fcc0d30962409a03ec07d07160bfc13951f18e821e628ebc6a505f52f2e2e98bcaa38f139c9b451c38b5a4da2404c23f05a9086e0bf8808842b1b9495792a51219001610d80050429405e0308f8304b2378a022c045202d415635f9054a36f1b54367855ea34310bc255849aa327083c030518983624f023bac7630c9a1dd4a6d5165805247e468b51638bd62c5a8aec0d1267d454e83d853c9fff49247ff93d288271564209514382ba07a2898c08b0a82129c9964bcb851a06e241ed1ab107a55b25e2c67f0b95134e26984d102ed2f0eaec818127dd23f62d285a70aae15ca471c7010a121b54825488791c623f23adc7c1080a221ca5b47578e621d4c9ca90ca8d5f083caf5426d847e09b2206c7570d5e1d6a204c3e3072d0d16206834508112df63eb857296f71b9485392ae96f32de45e18b7b0b2e2f2a5bccbc516f216345be4bc58b1e16445e2446f808611bc0318084a217096403051018ba6018211cc7b10471437625795f484c70a3c13150c5884e561a841c4fd2b21236e14f88daa08f12a4823505b81b650ea66fc4af19bd413e1c495eca09b1bc4af440af894602ba80dc1a728c1232625288c89ffb023c8eb4f6f806e44027b6c4b9238505560cd81549ed717448e34f65855650727aec49925553d663a0849a9ea311dc8094f49901a4cba7a0d47d0cfe168a782c81b101e51ba75fc54d2629048e3458687056217cc0914e7185a20b4c3534e27883e48d2711c611094a166a6dac4272a8d337e216911c9277038449d486987ce0de411a813d10d1337607791b490df18444379010916b1b542f444df884e00bc23284390876406c45a84df09ca49144564cdb8c224dd266cc46529152fde279917e9637118c8d6493189ba4b92488c0e1227d23fe25492b2918b11dca63489d8d0240ea42cc0d31ff5056e25880d102b520de84c853a901300e48ae47378516560234fc29722c51996273818326ce46e21c0c3250702438230dc43715b918661e183af050115dea9b82288ae71a141fe879a825f04bc7de450787f64eea282d37f11d11126143828b1ebd05ae0b58faa86170fd4140427987f6)) (q (ReplayFast.packedGroup 6 0x1240e582850dae1b141ae83510db200f41398269073617a49a580c701460a9482481a919960e542848c9319a2139c5cb428fab5a0122138c0db24cd072e02482850d521aac0e542698dae1b141948325044a089c02785e68397105c0e54049809256a20e5c6d30d8a0c9c19283d1079e068c3be404983960124147835106ba0d7c1ad81cb04d20d240248271262231e4014830705f24c3468c86ab1a920a6414983951a061194a9342938c5e012436286d70bd209a40e582f910b2004423b844484e30a4c0e540498c5e072c36b86c506520c9c02485e90bce013c263404986a21b140e586ab214a09a4258834906ba0c949938271060601246a44303979e2e2c8c98bb68093072c134834906ba0d442588325264e09c41ad86d300921aac3cd830317a22ee48c98b8e8607072c134834906ba0d442588325264e09c43d7832509760182134c2990396012436b86d30d8a0d6c1a883030d521aac366879b214a235c13485e9115e34e46a48395179a2f445e786710f622ecc1808bba91af0a440e54395872a018231acff52211131e26382ff04f50c0e1ae81cb06a20d6c181829906520d7c1938c87262231e425480552212203480195d520310c0e31a81cb0526072c1948327054a0c0c13d46359a06072c35488d70532072c34780dd00760d741ad835106be34e498886110ba618d4488c465281a346246bc1cb116709d403045018ac636d214cc0491a81072ead58d390532012445980491a820a642808c7909ee034425883130c22022c67982990d1e0d741ad835106be34649888d030052444c232880d272643c46da81cb09ba1d2c29f857f1a4522ce36688408397184404583271a3236d4a6a85471a5e072c66045018532031c280487d833e028a420c4712ba1186e23595d088c300a430d8094853333cc14c80490d990a66024868f06ba0d6c1a8835f08c235046439311056e12a48e480550106206c1cd880f22120a6463c4831833e5162282c0db20851186a22846106ba0d6c02482d51a82321c68c95bd056e018436b86c50bd234e44578d030a0a4a4a230c46100820a5c26344618d1e0124128835106ba09cc366944519e6350464384611a311d6615b84a90105186e8be958a8acf36d4406446180b6128c15b8082858715bc3aa404988c243b469c82c3009211841a8835d0ace09cc36b86c519e6346430d9043073617a40308ad10ba6340c235903e8c37036c23043958ba6340a024c35106ba159c13984610dae1b141af844b19e6316430d80c700de01242f38d03072a1b4681280608c37410c36b86c50bd2018481294d91a05159e659846188c212bc48844618d421a74ad9868f08c2159c69c45a181060bac24192d110b5159e643954f06520c9c63c9113102a203434190030ace120c9de90de8acf400c322874b1a92476c691952f19824f4c8ca8d2e88c31a8c679439ba216553a1cac0472a610e0e0bf8578822720543ab868309ba552c324410d8b420ffc09a879d0da2147204ec3e7024a21aa013c1e5004e0ef41df8383021a410c04e8113106104360ed936115ba009c1c1815310620434291948f08360efc1d583c10ace210477583c1077a0eac1df84170836523c2b388410c362c241ca95771c290e5658483952aee3c421cac28b07362c9c57d8ad3161a2b241f1839506f61b8ca73871e87371d6499f87bb0dbe1cc41cd8461159d1d6657c8b0b0e620e6c37493950eb1186e574861b15cd21065848e0d2aee3cba2b3c84124c62ada086c0270706054c4188201291e106c0ed936115ba0ef41df83ab07820432223cdc11abe060c6c3410d821a2adc55a8aa715422ab454f8aa30dbe1c241bd831f02520f8c38f856712162a9443592b3046e2aca086c10d15ea2be457d8af3157e4cfc2b7858f1c1a3cbc8a58fce821b04345618abb158e2b2499e837b0ade111a086c16307c622cc086887d163d22ce589887d8e62058c1cc8879121e21f458e8b1f159e0dec36f871e90fb0f8c0868acd16222c4c1bd88778f761c82421c491098921065848aab15422adc6078ab5154e52e4a4a8b94904b10b421985ec8eaf00d4860843c89a710c421685830a11133e32588d688c321e4487837b0e3d111e36f931929710bd625784c28213384471a817f1c09009e223852f082e111c0fb8201022a137472683bd077e0eac1e0813b03ca2b8c013852303b6106c08442439c621d3c717410d8252163c1214109865a04240868b1f15f62b24589858f02c60f8c0948243836a210c42088b710ee144435a8398821b15bc58b8ac315c22c3c57a8b1d0dc218fc0b183e30e1e04a418f87310eae432c9618879046221f442485d506f616e45678243163104265588aa3156e2ad4557863f0f763be40868e5a804f0efc1de844703ee079457193611c9a0eac1c18325004e042417a8abd11662aa217ac109004e0efc1de844703ee079457181150e0a4d8472683ab0782013c28481db0836134c23082f505163e249ad8f1088c30efc1e08ab5164e2b1458e42f595ae4d5c7ec410983ca2b6a013cadf077e0ef422381f703ca2b8c9b08e2b26c231dc223870503ee13741de83bf07560e0c09d832d064a44ec34f83ef25664ccc8b493b7092618ac31682f51bfe392c36d823f09a6133c8798e1508c2009c0748e3f02124284801882495c7011c04e4adf83ca) (ReplayFast.packedGroup 6 0x2745a94bcf992e42340a14b2f96fe2e1459f8b2f179b1b9407f90a7192d1c5638a824b06d12f26343824b0d152e6694e915e8c13091c304843300492e3e8e482b709524a6a5b7c819271517a634e85e883cf3034466415d8b5a4d7a061c47d01c23fe40ae81e70186557a021c04322fd2d3e28e93ed0b512aa629a90cd0a7520de38b9550862b0c5441b419981ca066241bc05f02f6039401f95c51d690c560bd86a901ca0aa420b831517aa03945b7460b8d52118ca0044f78ee20cf4155942e863308fc55442a385561982043c29f0cb9020601a940880f32bcca13405f80f205f40c1817b0546367c0708cbd1976057423e808703d207c426582510802105c20a83f10d1e3c4402f808100823c04143916f28dd0a8e03c817d02f6368c070815d08fa450c27b8319227e021c0f884cb09220fc42c194af106d04b680186111096002c80f40f58c1641a41268ffa80f305f407b817b16d601e407a8e6b01a212c49ac923f007a04b415182d305a2330c2dec6a725ba5552151cb7b0d5a5394ac1412da47e00f406884b1082e43fc0f6812d02be07145b48cc30d4d03d6735877b2b0613e42c1849109321254038809101a24d6429681e903e2070420a80f51986070491f803d01a23d948708051169d01e60bd817d00622dac03c805501ee0a8c2de8cc117921b245c7957f1e4a128c5cc4bc999862f069cd951709e21d9a2dec17b16d616f42558b8b05f600f403c8b8f0d1e0a8c02a817d006203dc0bd957f1732129c8838f310e9645425ccd409101a400c80f8f392032141e158849d852e445a151c5bd02f605f40188b6b00f23d445cc8bc100aa029c24e8bc901ca0a8c20b90ff27b607b409d81ab0a0e02b4188881d04a252125e4cf0d08ca3c3a5cccb99178350345dfc0e51e252e6624e8f1301ca105ca2590fe893b127425184c501ca3c3a2dec17b02fa00c45b5846317323c4c0729029082e43fc0f6813b0a5a06ac8ba85bd25b6129c79a4b9988c605f45b580791ea22e645e08cc3177d2f06adb8cc4977f05ec0be8b6b00f23d442318b99171e3cda5ccc05502fa0a2ca36810127263c7a03ccb6b02f62e6403c8bb9225613e423b849119524ed49fe831297771c5c2994bb98ef62ece27c958280f32e64257807908ee57ea03cd0292b0a2dac5cc8cdf0a9a18a40bd817d00c20154143825900f23ccc27c8477094e45fc6549583002a1a3c04182b104fa0ee4141407980622dac0308259050e2e6402a8ac5102a2044427880700f201d423180ff000a173427c8440973305ec0be8b6b00c22e645d98f1e976f188c14f9482976705f40308bb31e2648bc7924bb382fa015401884ab05f611c43478f13050e0964a37875910223ce4403888f2bf601d479b810125712e6607288b9082e07b40d5940d014e2e6479084c71e4d2e6601f8ac5258a3c625cac0e506252e3e3bd94191ec92e2e38b871508b52dee3bd87730d592dd6a049005203d2dbe0f881ed23f2141a5b5c18302fa3caa5b3cc1718321ef45fc4b63820a0cca5b0c7bb0ad654525a5c38b071a14ea5a4d21302351a6e3b8829f0d350fb624b802307da0fbc1414b45964a1972588c03516212d0e1d98280964f2c941558b708ed30dc45bd475d8eba1da48a04b258eca1ddc8a04b238a821d3c9364b1d83fa0b1ca674b1984b200b45644b1786c20d4c1394b13806a1deca41865916230a149294845847a19c47f44279826209e20dac3e3219606d4422887a961f0f7497d4b0d876e4e92460c4e7084a15d445f88c11096223c307921123192c2e2a0889285f3004417c80bc91e30a2c80888e911e2400c40b901f00025022563c28904b22b1a583c73107312c16256849a95f706c49e9854b22b52be647c93d295eb09f413f81ff0746482241acc1f106a4632579c62d07461a7a571c47721652b7e1d0828103fe2d1256ecadd16c62d943d78b6095bb2b745ba87b716d52b763d887c916dd2b6e2329446848b091416a4acd806a2b32569c4a7056e1e0433d4ad186a60b52301c06d0c06117a566d48b26f52b2602a938b1032407a563c69328b52b1614691089587015ca6b8078912702344494abf81fe050c84692ae957b15bc276c10509d92aee1be8ab78dbe525a55ac37726052aae3e48aaa95670e248524ab187e645c2556c56f21764c1a555c37725f24f2a554c3fb2a590d1e1a3834b0f86101a553d04d20f24bfa552c5570b452a8e1f087b702861e1c863882a9543049c0a3414180e6050254fc6f9070a0d0a09bc137275504ae095802692231bb482685d711ba2192458c12525fd215e09381448d6b1bbc107885704bd13b6374833310ce1ffc458892509da1ad43aa48d7819a575a42cc2a504ea340a36bc74b2409131e23280aa872b1194a0540dd81ba50ea13ac2752af633ca181c47108bd09d6181835d06b60d441af931119e6131c06e8911007a33cc26380dd060609d41528395008a30c436b95c91a811b5e01e947d1a3210ec4458611287634bc26490c5092233040c58cb4898f33cc01f8c788977184425488ac860f522c406430399e600f483642a5851e33ca14cc03d09850a4e80294c084d70394135428f88ee039401e84ca84d711dc26541cb857e574a024c35d06a209cc135403d839633cc0248285269200f40248d390512018201ec20100920a3c69c828b18f2))) (q (q (ReplayFast.packedGroup 6 0x15b4ae58fd490db00d4217886d173a015c2328a4514922e1c402889900ee04ec29a850b27aa510c7524b9d9d223f1c7e4828b012a40148e4486d806a377c6c18dfb1bfa0a2c15b924e85b3198c7c9842f10da0b648d2842f148a29245c3881b11323f147f28e9f1152566a5c3c035092a203cad39409265e15b47ec42d9806a125c247842f08c613046fb82d9100a200c40794091f8e336475142d9806a0b6440d880f28123f92436cf93091e1a74afd8463170e201440d8df705b300d424b848f085e21b47e28e9f200e0b645664b87806a203c44693b908762e1614285cd20412e0e8e4828b200a4422436d38b10da3a42056c0ad1703005c72c819f28a92d7e06d8e58815b13740568021002e55945af4b6b891e0394813803f1fc92d7e24a84330862068c2c1877b16d62d7c7c98859007e35443b34b5f892a068c2c18b6b0ef6030c2198431085e2d7c3b38d1f18d63544232939896bf12540d1858316d6030ca888c691962017c5af4b6b886610b42188d0f1a221d9a056cb7f012213740618495003a123c010842f16d605ec5c080ad1f761194a0b888b20062e0c7068f2f02e645740d592b71d292e0e2178fbb002e00840a98119067a3d8c9178f93062b03945e940ad82f6005c010842f030606040568b5b1e520c540a981191f260cf49178f0a815b137424b8495003a123c010842f196a05cc8ae914d035602b47718e6708ca4adc85f9416815b0084a78842f02a6140ca9091411a3e34d46728c8d00ae127c8fe80ac970305ec24b848f1bd231ac6348183030236546d48503229a45025bfc42d1f5d2dae26e8b5f018637da5afc42f228e53da5aec6fb0bcd2d6e02f8eb896b3008c1404b57831a2d560dd88da8bc70e8414f933881df178c71c85cd01de382c5aa8e470636188c65c8393106a385a5aac5e30bb64f3c63d85e118f2460457995a296a706fc8a54b418d4a48fa59fc04b067a0aac0cd9076967b0bec7204b3b85561972077c15301dd2ce6a3b9324966f38b48e48e5681df012c63d8c79067a066c08c80ef00f12cd62a085ad280d2cce5b590af1da12cc65e490750d0d2cbe65c8eb2965b402c2bc4b05a68e463255dcbad0b1a2e7226dc0110026145426d849108b92ad62d6920490cf155ca1348578e2214ca416ce7b01563a1235ac7d120ce0d4c83045279a46328c63c91ad1a050fc6349828b0eb20adc000903687170b34314839d05050c661c58318869b2dac2938e2a85871b7c39582c2866b1bd42f3414186de1bbc10783350d6a219c1a687fd02810fbe1f883ef017d13be2668857105a13ba480c36f01fe1bac4804ab18fbe2aca553d4a912150e5e1ed8396916f1c1429e4887824e2a9a34cc6692962221c34c45118252163c3e48ab506ee220c48788b70a2120fe37a904e8d6313e42c345118a221ac438e4185a93a061441f887a930b1f6c0ba8ab10b3a0794260853b0a6a258e37b8ab291633d6498047099d5e017c70a4187907e061402f81868b670df48d941b582c606d2060d287018105d61de83ad07860f142d981dd02ea19f43ed83f3077a0f0c1d683c50b6607740ba95450f361d0458245b186de52920bac17507e61f6c0f284010042005c08c85830e1255143cd86bf0e52134c2d88977135e265c53e8a590202058c9528eae8b6316242c18017004204640ba88b1130a15b455d89b512c6269c080836f294a219c46885b0957715b4848816312d604047574985935625cc491c16317f122c64b089851316267c4c9836f1162040c83c94a48e13123c89145f9820a04044b545b383ba0f141e183ad07e61f6c1de85b30bf21c245f38a2d170a2d745f8831d06de03fca52885f15761d0c3a08b2d17b6248c5f78b0526092cb63ed8685160a551255dc5730f362f6c33f8bef12471c345ac47098bf20fcc3ed81e5078a0f0c1d683bd0e12248c36e86bf0dee1bd42b9879b0b0e04743318abb165a2d545f48be317c215bc0808ee4965b0f0c1d68b2d165e217c43388df0ffa3fa411e88b117ad2cbe1b78333216203fc5ab4b2d86de0c743868beb17b242c411e8b4095771bdc2c38b7f17022cfc5c3856f01fe3b92491c7db15651c263ed83f315661b7435f86f70f3619fc5f28b8317da0dbc8589079116117e61d681e5077a16cc59d83c3078a17e459e8b2d166e2ccc2c3811d166a04142b78ee48bf31bdc82745b387e61f6c0f283c507860eb41de8abb0f3a15cc3cd85890cc619fc2d98b33165a2cf45988b39166e0dc43dd823d0bf2248a2d9c70906fa16cc5aa8b5b167e2f445a945b386fa16cc0928b2e8b670df46068be917c61b7c3dd856f0b661c725acc23d013917e635992af2a7217e255dc3ad077a2aec1b8837d16652cbe5e68b7e95770eb41e183c5061e0ef45978abb17c62d646078b8095772aec5aa8b5f165a2cfc3dd92af121a245443087fd226e1cf4100807104dd2aee394892395762ccc59e86e50f7615bc3aa8923121e4aba5a0c09d10bd2aee55d8b87179e2fa2597c7290e320f141e183ad061e1f6c1de8b2f182e30645aa8b5f165a2d0437287bb024a3e4c38e9085122a09648e64c1998322ccc59e86e50f7615bca4b4c19824a30345f48abb8f7615bc55d4c1787860eb41de8be316b2303e59b8bcf81fe04945e74c0d81fe2f3a5fcc12503692f4611e831d024a325c5e7890b01fe) (ReplayFast.packedGroup 6 0x10b42f7486580f210cc21683350402008c00b907b045610cc216842f0e4e42ac37b8a8f10ca14c42948bad14a5219654385b914c6286448889808baf008c00b85d7167241ec11645d796b201e4219842d10ca175c2f7c6f50bdd219624b80231685175e5f78a8713da01e424b842d004628643778fed042221947a988dd0c762a5413e860d151e16e42eb4bef96b201e424b80230de61df439f83cd05012fa62168faa97c710cc98a4b59814a01e4056898f16b22f8c4ce89970f861edc4cf89a10de61ce43be4be3814a263c05687c9132d2d66052898f015a10cc218861917c626743d887c71342266c3898b5897c702944c78619015a10cc2188711132e1f2c4cd8b59807a1d9a30cc4950b0516163d78a928603125437b84d285b302b400b8021023204842978b9c82d7125c01187b8819318e44f240a1802e0282052c0ad092a008405282d902d6186406483bd075a0f140bb84950b0610b400b80210602426c0844301933e26743dd899681930c0403c84170d5a10b40b580a505b202b424b802317c6032413e869f0d0a0ec43d243018b0a0ec424b830116b11616056816b17390c060b580ad078a2e720b5c38920ce05ac1e1842d15661bdc24a8585014a0b6401083ad02ee005c83d8121021224f20b5cab30dea41ec05282d900f2125c2168023002e08b45f195a504fa0c04064c16b01912f8e052894497b310cc2178bee9713274c543919314312cce541863f152920fe219842d0046005ca8c85ea82132ccc08440a580f202b424b8495085a005c24780211f56341c681841703c607740f28f7902e63c7c41f80a51c720a2c4c3817d03023b4c80d8f9e907f1254216801700420ef41e281190b063b4c7cf817f0e9e267a30cc4970046186203ccbe300f210b46818d07015a125c592829f17122fa432e83a3107e15cc3d24b89892e008c14f82808f4b2e245ec8a7f0f4a29f25ecc7af0f762a725c4ca9915361ea453d492387560a021c7c9af132e28944918976814302940f180a085431bf42844079853e0a841c7807904a202b421689db05ce28f401e8d07164a2dc45208bd918311836219842f0d021832150c2a1085a3de2105cb8904160834509438f854210b41c78f7896ff2dfc5294b8198ee2a743db8a7c871f02b45fc838f07db0fb4607438f970202b403c82e505be2fe483d8bed18d21f0c1c74bed892e10cc216865d0cb20aac5eb438fa0f60e3c5f68a10871f0e3c4fd90a50d7e15ca5f6d07b00f209442168017003a2fb42958085149225dc0398dd097db10b400b8021023e3b4c52c810312ed2e06056807905d20b945fc8b8117da305c83d8c6918ef1f0c3d58a7e98d327b450c86550556464c5434bed8f622fb44f7414b8796052a60bca9b0f562a625f6c7bd0f622a7432b8a9696d70ffc83047b98762021e1e2828080f302b403c808717f22dac2008389070e305c3dc89d296d702b45b58bed139e26fc3e089d2982f273c1c38a3c810f10b46818d07164a021c14f8b71182e30c6a3b8bd8982f02b403c8c1707da30666068a3e982f274c520838d181f2a643e48a7c981b1eec51b43ed8f7a1f0c53d408780f202b41c4838713a22fe44e987a513ae021c4c28940810f01e41c3838913a202b45fc89d30f4a275c1bf842d0046005c5b8822515da15cc5f14079885a340c6838b25092e021c1f6842d1a06341c21880790542030c1374bcf948629043d48a3687db10b46818d07015a274c1f68bcf214a1bd45f443ed815a0fb45f18685181a275a5f1c49700460a7c13e43ed87da02b460789d70f361afc8528be2981f02b4606c7a913951ee63dc89d097f310b46818d0716492fc652690ab13852fbe33f860480ff08b403f4bed871a2f425f5c7130e724502198c36d06612fa624b8b25053e197a5f3ca1314b625e4534836f09dd2f960818ebc89df040c2774be393a21eec4e54be18ad6265a5edc1e307ad2f3e5e789d297b310cc2168023002e4c945ebc6f50bd92ce6011801716712f4ea3b822497a3125c83390a50dea1962362c3510d8a4292150c42d1a0e1aa41504bcf937e1ef44e84bcd951e2eb6538844f1f310a8616b885905412dae5b58a9515261ef451e4b9d973a29ec53e87b914f12e765ce8a950f8a2a625cec7bf0f762a4a5c3ca110f6e286a5c0cb810f6a1f0454e4b81952e1eac54a4b7f80e626025b5cb6b14821ee451f4b6b8f8e1f0454c4b5f8f8e29ea5a2c25128652c9e01490d690db0eec14044dfa51a28ca22ac49716b10b6600b80a10786027a150c49705522d1203cc079164d02b60618df708aa3e4c5bf8b81006a123c16c84c508c602b4011801708620074010842f129e51fc26f866321ba2e1c402881b11323f1402b958b00ee09448858fe502760a2c3fb85cd115208ac74f907b01764b4c0e082a089bf2e0422a8b7f091e0b642628463085e137c16c842f091e005c010801d004651fc2188ffb01764b4c0e0949b1fbe14744af858d12a111565bf8b6b17010c6624784c9007a10c400e842f1ff602ec96981c1058e0c6486d82a085b32d7c07280d116fe02b4061842f05b211542318df709bf3f147c98fe7011612542508d4b1a8e3a7c8e4881b103a208c44695a7100e226c26f8fd488ab030c6fb842f1f8a10bc06180ad16fe034407282d91f2621b48a38a49148a00d47f38455265e)) (q (ReplayFast.packedGroup 6 0x1bdc29585090e4e28c407b89bf014b01cc0a040a1813e005c01080a501420f0c1de87c10786027c18083ad141e03fc20b86ef092e008c141829f021a06149528172830b01e42478a65130a13120b9c53107a63b92086c865134103fe24a95928143027c20b80a101fd041621684310dee142207fca0f16e21bbc24b849500460a041d583af0f4e2f4c2c189a114fe27bc50d8a890ade08442d540a5892e125401180a505020ebc2c184970046248c24b865d014202b437780ff013e00841eb8bd305b241c42f7830129e204143df89e913362a0c952863f15ad029604f849507860ef42c182d906020e240568ab317a21bd408287bf133602942fc410594f2265c0828a75254a18e477340ff952e1efc53f409f815a027c3dd831d146e02b404f87bb0046005c00e802101fe05ec3d28b9d28fe0fcc0ee81e5135e25dc3d38a25063e1cc41f18b07071e21e42c493c52a8a4c143428a77047a27ea07fc023002e0074010899703c651fa04fc31d092e008c51f809f077a248a04fc31d147e285c086809f12fe16c407f899d03c6256a04fc0ad173a29ec18e8a3f0dde2a6c24a8017004207940ed81e1136605cc4ce8583013e15bc3d38a2d07c6058c38480f703091e9e24b80230f4d0436056831d147e1bbc54d8b9d092e008c42f8875021a25fc0ed81e1136626745838a2d0f4f1d141d685738ae609f2086c6ef153610bc3d38125024e26cc0868a6e8f4f0c7451f8a1712b6078c480899c8ddf02b43bf87a5015a1bbc3d348d3864a2a7a3d3c8d30f4e1ea453c48d3952a1ecc53e46ef8dde2d0c298852b1302149453e907b14c629c450c858d024e040c1b788bd91a62ef445e4b43941e1bbc5ac8a528ddf283c05687a914ea02b43d48a0f0dde125c24a842d002e00845a185310a5625dc83d8a590afe284408f81031dca4a943a7916b132e0f0c32f4b43815a1ea43778b4312c629625a1c0ad0f5201e421b8a48953f1c4424b84950df245041d587488ddf1dfc54f80ac863b02b4200831d0efe2a7a372ca63086e2a1a18ec6ef015a0c7450786e4863b02b43728b43153a2f64547870d20f6286418e836d16b2294c2958a6317021c9c29285310d7e29c44c08b7d024e281497f83dd047a41aa5c0ca19150e008c00b89d30456464a5acd07b150e01e40118017086e298c37b872704562e225a1c0ad0f861bbc5a18b810dca15cc35f872716b12d0e3778bcf1685299652a8a89086e29925e7c0ad0f8601e4219842f170227ec08683dd14ce1c3c5e7947720f61c9c8558a7514221bdc53b831d06da296411e8437149214c44bb812728052f3e0568b590dc92d0e37780ad0f861b944fd89af16862d665ac8a75141f283c6184b598b9a272c011801720f608ac8c98a1096870f7405687c300f210cc217947720f61c9c8558a7514221bdc53b831d06da2964386823d086e29242988977261604948074a0f8caa0cd24d8c9fd086e27da4d5c9b1086e26aa3e3c433085e2fc2377c3ed0159186621b8a748bf34a9477245d7885a10c43828508820b28440828a5887a717e450780ff12e5029652f8105142901e603c85d702f61f1c30c86ef014a0f4c1d08c18953f2e045e742a18f6a290c3d98a3c80f301e4150871116b101e615086f30f8e1bbc2eb817b014a01e424b842d091e1df48a6873f079e0a7408447c78dde0a842eb817b002e00843e0c1210a5e0462362c6c517d51bbe83d82a08dcb1f0454a87cb14f90ed68948a9e854302b415083ed0542175c1da8be501590ed615086e5076a1f1a372c2a10dde02b2150c0a5015a28fc5a180a5147e305c03c80ad181e2fac37f82a0876b175c0bd801700420ed43724c17814a30360568bcd979a45da5a1cc0d14810a862eb817b002e008415086e5824213f437247398e261ce401e91408dcb175c0bd80170042048437e80a500f202b43be8739179a305a150c5d7014a10b421887c714160dc43728b43192e24344308b63054228ca5a1c0ad00f202946078b43182f290c3d78a36981f10b401e8d09147a1a5c42c4b438e262d0a3e3c0ad086610b421887c90f8e303c37e8509179a29e43898739007a427a607cc0f0bae05ec2168017182e175c0bd849500424ca260cc42d02f6005c60bd4550211303e2eb849502f616021dac3b5092e008c5f7c3cb05012f960bd8495085a005c0108bcd14f61c4c39c8be5007a450437e86ff0b0204845308a170ada04147684bad886610b4a844335886610b419a47b5975a1f2c3da8a7e97a7008c00b8bd304591bbe3de86ee96bf2f945af8a7897cb1f2c3e48a92979b2f3453f87b114f52f363e487b715352eb654b87b714f12d6621984310d8a1d9a5a1c43308621d9a3e0c7c30f8229e259cca750f922a12488c3fd0d0a20222ebc5d703462d622ebcb590bae125c052891110da29022ebc5d7122301e4056842d1f561d3c2168f9e8baf125c2eb8b5910db0f34011886c8baf175c37748658d0a1ab2377cc0f0159175e5ac8bef0bae0f244328a190dde1c9c216801700421bdc531891113022d248544911886610b421785310a5242ac5e68a528ddf286403c85ef150e1bbc21689d3041e3d3448880ad092a10b42478a7d0a5216b47a781d30b49244621684311302244429086f70a1229c407b81270a562dfc9744911930210b400b802114c62d245f245ef8866) (q (ReplayFast.packedGroup 6 0x1c6c485890d218e23643d389a90702162439a82c3143e0ebc4c8402794a62954395809f0f462924128838710da293c01e87e30f8e294436f8783004e242c8638b330f4e27d413689a8804f4abc05e8a0d12e204c4013478394a21b7c04f87a3148e1634605872b013e1e8c03e8b3304521e0c4fa89a90cc602d2436c48f0f971a3c261422987d6165c8f941739386292c0118017045205cc4ee47c594c21ce6528843715090b7e4b8843712f105ae21992e680fb05ac4a68023002e0074010947f0f8a01f439c87c905bd1f16056807d0ee61f2a30cc6190ec11ed65af8a37147e1f1451e42a185421ed451b47cb8f9601f424b886c928310cc21887608f9705ac0f887cb007a56923e5c0230042005c00e947f12821ce4056816b129a01f421984310ec22fac388895f12b60f84555894f02a6175c3d9473982d6253403e87cb0f6e256439c895e928305ac4a6807d0eda1bcc05687c912b524fe51a858d1485032e06589d68f6710b400b84310042426c28447ad823214222c2c5850f661eb453d45858b0a29e249ec6f317d5244637e8bea8dd71eb43e28a7e8cd710cc21788cf0c090b7e379895a84bb1bec963416b82d601f2086c10d12222a5a086c66b0ce22a2a065c9c70b22268a03ec10d04ba569403e8023002e007401087a31282257406587d70fc60cd4a3f895f129a25541b986e70dd624ac46c88610e562ab416f893c8dd71e9c5838d2c85bf1d547fb8561129e041407b8117294a2522065c07d1282032cad2895d05be251c49f894d05ca251413b895b0dbe1baa49fc7a312b6257436f807d12820dec38e890b218e56940118017003a00843ed895f28fe1e9c49f89510e6a252c13b89450dbe0dec38e890d11b242241618949077e24f216fc7a30046005c00e802105be25343ed87e312be51fc4ad83e906f61b7c38e890b218e1e9c8f98b0792a224fa4e3c5890b1a0e044e349ff8b1216341c08a6a92af158c438425dab4a1a9408640cbab4a01f44ff8433085e25044ae809f0d4a1a843028957046e2c1c5ac8201129a027c3d1825d12b61f5c065895e96b310b42f589551f1e44047bc4b0780fa25044ab823712ba027c3d195a513fe10b43f1895b04ba3e3c7bc82010ba617ac4aa49518b1216341c08950954f298c31c8a5e904b20944cf4aa18c5e08524d2c035251d25a61db8a2692a7254c1078a150c7228624a9c9d30c72273a467c497002e00742478021085e2f243048686919b276484289ea904b008c00b801d0042424c31c899a8fcf10cc218832529d11bae04f87a3154e25321fbc7110e261f9a18cc2210e06209203ed5a500fa257203fc35727e101f624784c5013e1a9403f853100fa0c64296838d129a256c1fb9261161e074c4d243f7813e1e8c1bb871d122a2344587809f0f4627ec4fb89890ae216da1c6c41b013d0e06218842f026a147203fc09f083601fa18cc433085a1b7436f86e70bce2a1205ec37d0e3901fe04f86a1086600f44ff8431003a07bc03f87e90e260ffc05e858925a61e3440486db0dba027c3d1831906d6256c38e891511a216d44a940bd93fe027c350807f0fd207bc5588951243e02f4955436b86fa0dd451f431992de25fc5878968817b027c35081ef25d61afc90f8713007a08fc17f90e107020dac0b680bd12de25fca9a896c82db1bac36f8a16817b049c583814301ee10b42188aa100e20c642848561013e1e8c05e816d0b6e28da0b6c127013e1e8c2168431160e2a840a1807101ee09bc18c82010a12158405e85b714f657ac50840bd813e1e8c46788cd121e21d438e8ad680ff027c352803d13fe125c24a843308621c443eb833500fe1d24874407f871a1c440f781f1007a125c2198023002e10c41fb816d017a1b6c37c955d00fe09f205ec38d091e131424a847d0a4a09cc2d18365003a123c83281d1047e02f25a1c3f506352cce338931a960f027c3d1882b106621d448b94a715af28fc1cb8a2c954f256c4a583770e3a0f6c553440b86ee102c441890f0e3a1b7c3708a8695630c74218842f026a549428e4a9f950e28e454295eb14250c7618e809f14811bbe04f86ef1539087e24b8433085a219437a821f0cba179a064c63b13da03244f4463b966618f431d8a869437125c216865d0bd62eb4100908514291d6e1ed875a93ff257404f86ab2b4926e62c78a72922319a454849018cce27fa202c3db08092196219842d17ad178e31185e290bf00bc9f147d583465242378c6f116c51f061b790b085b30df4a5542a585b20a923dfc03508751e9e3d49158860712ac18147a58962457203ec23f00f91e4625795fa816b0bf405a44798de62ac2021c4790085180e25a860287e70fcc3ea461984ea339a04fc74b013d0bfe17f8910815f00a405742b980520ae22fcd45f0f2117be24884c882a30544ab745b1806256622d5c6111ed51526a9790b8871f00c4ac742d9851631b2105c4a50a910786213919e830b054caab4173841a01820a0c433085e42aa086c09f12b903fe10589cd137608444dc40a18c32296204fc31d015a125404f80a1146e1efc51e810d0282160c83d80fe8283027c83d831d013e02840568a370f7e28f408681a301fd04365078a3900f214bc51984370a6228c207fca0b015a1efc51e8017004225bc07f8a33023e15ac0818ee481ff283c51c842d0862) (ReplayFast.packedGroup 6 0x114451188ad0a461fec07d896c868f245c840890b11be0d1ca1043458412174c01d8497086610bc32f80ff2156279c7e089330846113c226845113c2228c3fa852301f6259a172c8d910c229d45088fed0662278c2e987530e620edc512426191b221840b6803d03ee02b43e9868f0eaa1034a5c872d04422a7c198863f14120edc4664221a5724104a8d411580fa077c29e410f8452009c01e820f03ee043c08a822105ca29841bb86df04c10b9601387390dc60ddc130c71d121621d41cb83b3144210dc51342218e2610cc2188705022e418c36d85d70e5215841108377156d088608b85d70ac22a14373875506e2247208ac10f0452009c01e820f03ee02b43e984950b06088453d899d04c228b439c8a850ade0f6c53086e729720454492897f210209e61b584068443009c01e820f03ee02b43e9810f04520ddc36f871d122e420411088b7007a1c4c219843120c61b6c39482e484430ddc24a8583004e04549818220821f08a4013803d041e07dc05687d30e2612545ec87e70e521e343a2810f0b060b9413c4115822a175a172c2e52a6a2892172c6df06ee1c8448688d90eaa15bca9a898c84f329ec4ce8a2d0ade0f6c1bd8a8d00fa10c400e848f085e09e4537844f1f6607642c789b2821f009c01e820f03ee1c4c3f387450452053c1a28381021e523c1e489d105ca27aa1c0ca2d07b60dee4bf836b080e21fc1b8c87515ad0d1638987e70e52009c01e81f706ee1b7c38e890d11b21d4c3178bac8453009c01e820f03ee02b43e98a9906ee1c84486891710c24204114834506ee02b43e9871300fa10cc218874520c61f9c36e87011432298c37887c1133e077c4c04229804e00f40fb80ad0fa62a641bb8721122e42044868861086610c4543843714c608a450c870520c60d1651783db080d08a61bb80ad0fa63fb44f6840707ba0f6c5028277145d083e01e8027041e2904488826d09bd083e51b8027147e053c36f87bb068a28e4991890b121a218446c820f143a0e04114420f91be28e421b8a330f761b7c49b868f0866108c218842f20c61c145058371245a276c13b89f3226e083c2e989bf05e21d4c20690ab10b61cb451d8957047a19cc7f44345946e1eec36f874b0e2610cc218871b121a218446c837b0e8a418c3f38701141628cc1b8856b157a263c89b840d05120edc4ed414f807a1c4c219842d0862053c51b8a3f068a09b418e8a410f461b7c38d890d10c223641bd874520c61f9c3808a0b146615ac89b840d040218bc2f5437b94821b7c18e87a3143a0dec1c0c7311fee52e451985610ade175c08b898e86f728743988a0b1542282c50e8433085a2d8489b8a33040247a21a2c14f004e28fc01e8a39086e28cc488831d0f464c8c48688d906f600f421b8a3312220c743d19323121a2364430834486f700f4488831d0f46290451f86e1146e10cc218870520c628749cb89db297215bc1e4898e868b00f4488831d0f46290451b8a0b04520dc491689db226e174c1db840d0ade263a114ca0b143a1cc489b85d30429088611489aa83ef0fb45f589110df62ce421b8a590f9229820a7c03d004e053c53d837703ee088452c86e30e3e245c840834507da09b637d8bea844329ec1bb84330862244438083ed14fa418c36f8a250e3a423c20241f794f60ddc01e8a75086e1b8452c891107da102c38e834b07be0f7448589af13f6237c558860d14ce417c53b414f807a053c1f687c917d61bf437d87c4829f02b43e9814f06e60ddc1b5836d13a22a644bf8a1704c228b43988345110223647fb8a6103ee087411089eb272e2a12130c713086610c43a290630fce1c143e2414f868a009c05687d31106243c3908a99110a234442a8bd9151a01f40a789d1046e09844bf81df0b6e15bc4ce414f80fa10bc1868f7f01c211946e240bd807a09b2013c131007a009c0a780bd04db1f5c49e831c817b009c098814f1462292452887c906ee02b43e98a5310ee245c84080bd260626a205ec0270262053c13680bc858715bc2db426d83b201f2114cab10a6505ce2c493e4817b14f45248a5114621f2405687d314a61b7c4b880bd122e42041bb807d086610c49308b0f080e26a44fa83db21ce287c05a906304ee1c040b9414f807a28c45248433085a29543db83e1015a053c52887e906ee08a44b8853d0dfa101c4418837121e1d7405e86e10bce292a114ca4914aa01f41148a450a46291c28881d9135108a61f08aaa829f1edc05687dd14a6053c4969081125623643958ff7148a4c1c1ba852f12e1053e69687a70b1216344d48381148d009e03e848f004e053c0f284c3007a2fac37e86f30a79053e0138a4914aa04c43f080ad0f5e11e4528402794a6027c01387db0263123c261402794a6027c3d1807d092a123c52a8027138604c42d18a47029e09b452886df0e36242c863822903ba26a2136ca4d14aa29242c68497091e1f8c52786870cce3f720a7c13114a6027c1368a551492291c2c68a530e56027c3d18a510fca0dec306887713ea242c1f4814e8263294c52a872b013e1e8c5248131149a09b452887e506f6183443b89f512160fa486387870f4e16241c089a884db1f8c335413194aa294c04f8a49092e125424785f302621f8c2908a4f2a861a1c5228667211504c65298a55013e1e8c5248023002e00740108a510dbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5145218a891306275c0528bef170d051624a848f0b461c2c0f38a25146e299c4bb89cb063e0f940398375024e0514415886b046a08dc4fd860d14ed079e3db89bf12de24fc0398dea829f053c01340cb84ba1c440b5843308621f743b0827505ae0d741a8848f09861e8c24a842d002e149423e866b119e09cc2d18049042a0e6c4e789d701963f743338a2903ce16d210aca79146e0ba44e541f793fe29da0b5c16b0e2608520b5c77100fa02b4136816b098207da136c0ad0046005c247826d0986195c329909920f64c94104426d80fa130423c82a084bb0c9c39f825c84c31c444a0425d8e221bcc8a0422d8de61f44362414f8142053c26f4229892a123c3c685a2842b56ac5924173885a005c21880210a5e1eb20a7c7b714c900ee219842d02e6085412e816b02e600ec24793fb175a01f400b80210fd207940f1814e842b05ac01d82150fc9088e50d90850c7a28620b1c163153108560b58173086610b437d87710bcd05ae01d80ad03ee05cc01d86ef0df605aa0b9c07d01c205ca108c2b7041f00d49274173891e130c01d81730dde00f41078027086610c421782110ecd05ce01e820f004e05cc01d8497092a10cc2178211213e1d7c3f4939b075e1d22108cd1b08ca3172107c02702e600ec10a84650262083c3558dc50d4a37cc34784dd0d4208446fa421582e600ec24784c300fa085418786ab181908562178d1b007a08543528b250ddd08562178f7f0d1e13747e0820f0d423f0c108c6110442018414b8023002e578c2eb822c841f02b43778bcd0dfa0f1c1e087b2841303fc03041f78b0a2a6c3758a96836b1ed43f680ac830f061c53f89b9136d061e0c389af0b1a26b20c3c5910b2e299a0b9c02700761f145328173030e06d421b86ef0dca1b7c39587a300fa10cc00b842f014218149918a5d1216243446f90c711b221143d389b1135602d487991010ea506d63e28027030e1b9436f803b0dde1e8c218842f14b602842b585330e36246c48a85890b5d061e0988187015a00f4219843117761d820c3c03b14ca1f1401387af014105ce01d8a650f8a125c0118187036a05cc3d887b9147105ce0da87c5004e061c52d86e30cc604c401d8a65086210bc05687e109be0ddc0b941b58f8a061c52d86e300761bbc3d18c0b00761bbc0138a650dca1cac3d1866300fa1e141f589ab03b214f20c3c663026200ec53287c5004e10dc0c386ef0dca1e8c39593231216237c863878526360d2c4fb8fe90c1a29720c3c027007629943e284970046061c3dc84de830f1b843318431085e0ddc3d8817387c21c7448590c702e61e220b6c2df12e5058e549863d13d5053e08c853d022b1254108403b807604c207dc703086610b407d411188ca3dfa07dc2230bd900ee389807d092e123c01e803b0fb60794056809f01f609b44c0811114320eac3f38a2f0e5207740f1914d14fa26d44cf812502c60e640da887b0b5a061a088c07d0fb600f41368985092e008c08887450ae50446196807d130a2f6a07dc03b0fb6027c03e81e5130a03ec4f6898115322a1c1be85b30dc22434430810f1fd62862087c07d130a125c011892281f701f401d8985092e008c984827c807708a4013803d041e07dc05687d3029e1a3c087816d007604441bb8115132e284407d92a5041256c424a886111b20cc419987530ba603dc53a82118e02134a104d2a506ee00f4389843308621ca439886db144a1c0453a871d2bd6084448b89e32102101c13b83dd13f503ee1bb92af09da243443088d901f504561078027029e08a4087803b02220ddc01e81f70e42245446881150586262a08ac027007a083c0fb814f0452043c01d811106ee1c844868861092a02b43e9816d06620ccc07b81150ade15ac4c984d30e0226647f685d3130e0854398898d04ee2c3c4c4411584021c8448688d902da02b43e9803d0d1e1c4c219842d08621d5420687290e5a18bc36d822109ba17ac3834111807a07dc05687d302da1a3c53d899d142e15bc1b68111080e0f74aac8a0282230db4441888110c6236437880fb86621d54206872d044100ee114810f02da009c01e820f03ee1c4c2198431022a00ec50b836d01f628b48318701150a0444203888310c63fb41db89ea8223083c03e83df03aa26ca07dc36d07b61cc407d8a8502221d4c2e9833110c22204203411186da2494840840681f70f6c01e8433085a10c438086db15da080419888610ffe22044928279297225fc2b081110a1100ee114810f02da009c01e820f03ee0ddc38e81150452043c0b68027007a083c0fb8713086610b4218890d122e218446c908100761c0483186db0e522bb43aa82010ac20cc42848a0902220f6c13c896a8077245c840890d11b2244c46e820f06ee045426e8229021e05b4013803d03ee02b43e9814f00fa0984172803b142603ec3a986b30e62175450483b701fe276416d89f121ce02d498189a681f7174c31f88cd076e54d4504403b8ac6243446c8861121621d41bb8331066600ec932918d111603ec14489e5072e25a207dc939015a1f4c03e84970866108c21787530e5a1cc44258a27076e197c4f280ff05b642ac4fe8a8105fe11340638e4280772434430837706660cc401d88d9015a1f4c2198423085e1abc7f685d304121d4c3968731068a0edc49a89bd215628a41a3844f089a) (ReplayFast.packedGroup 6 0xbf4acb40b58866027c043803b063a1fac21887ef0e46418c08787a314ea29e453e8a7714b2299c51286e70c721c342dc84cd063e1cc494440a18076043c04f8a3d0c7228e2042c43308620f841ed8a9720c628aa013c0a1010e027c18e803b0fde1c8c3f58495010a009c9d1857f07ee02f405a878b228209d46918ca309ce079205ec087013e0c7424a803b010a009c9d1857f092e043c32c89cf13a6272c4e689c50c7215ac7e840b5886610bc302809f010e00ec18e87eb08621fbc3919063010a009c298810f016a2a2c4bd8a3b151e2a0451482e906f21d6a05ac0a1010a009c01d8087013e0c743f78531092a4e8c2bf8497021e196403e8237016a02f40668fd10192026c0b583b507a505ae01d810f010e2092066c2370076043c04f808700fa0414273809b12e6296c53189df03ca03241bc85b90dce083442940bd892e043c043803b0cb201f47788ee50192026c08240b5814210cc04f808700760c743f584310fde1c8c8318085004e14c424a93a30afe125c087865907ee10b401180170a4e4504394878d016a02f47788ee51c16241c082857700c102f624b810f010e00ec32c80cd235a02f431d8fd0819b125c08780870076196472a8e4709ce05aa05ec0390e1a125c08780870076196404f831d0f4649dca7b91ad0dda16e42718fd11a4216ac01f80ff29ba43aa05ac09f010e1254010817b020a05dc1ea81eb1dca391c7e58709050a2f1a050c433013e021c01d831d0fd610c43f7872320c6021401385312746008400b849700462d2414040858076118c098403b810e027c18e8433002e0074217803b02da04ec05a80a10a5614840139379010a181406680bd14ce272c84a8a76819b005c00e8085085e274c5bf8a7120e62a3a05ec0cd02e6021c24b8495013e00ec05e803d0e22028437b91410e9202d40b6813b063a10cc00b801d085e14ac290802726f2021430281e70766061a0f3c42f13ae29cc84a8a90830f008c05a8017021e08ac219842f010e027c18e803b014214ac9bc8605092a02f424785210b46009c1048187137e464c5054187804602d400b810f04564404373816d06ea4bf20b9c03d00761c4405086f722821ca40b68087013e02f4180898f1342148407b8375132a049c2c68aa2819b00ec0508087092a10bc0bd856f0b0614ac06680268143021c04f831d092a15fc05a816d0276043c03e8023002e007421784c10d4a009c04286e501420334082856b14b627140398df30aee440205ac16d0276021c04f803b017a01f424a842f061a02d42bf8145004e0334082853500fa1254218842f0186075403f8b4e819b3ed406184651bc502d6043809f063a00ec24a80bd091e14842d1852b27f6009c37b8433085e42ac087807d016a2a745448a9114e6113c7e08fbd220218fc0c381d513de160c10e8172816b021c01d803d0e221bdc8a087290a4210cc21790ab013e0c743d180b5147629dc53583e10b1a249c3c340b5810e027c18e803b092a02f424785210b46125c01e87110dee45043a4852b26f2009c03e830d085e03340c380b503ce3f0c33889f90b1a27ea0f3c09f007602f403e8465089e27e407081f6819b01f42178fdd1f7a19c4232844f1bd627e4066927082db021c04f831d007602f403e84950866123c21784c10d42009c302816d0a5e25dc4c1897b0a42168c0f3897483ef125424785a3086610bc3028df51bd619c40fb818682db10cc2178087013e0c74350860500fa1304013803b017a043c24a848f14ca05b405085290b46082421b8a5703ce2972104c42f14d22a040f3c44f0b1a3ef20f2ca5f05d228ca01dc03b028b130403e410f80fa043c2608145010e027c3f7831c82eb2fb45f14145821e021c04f831d0e462f8c03e84c117d9043e043809f063a10cc216848f00761c8c9fd85e6813f0e3404f8087028a2a64087852b0261043e043809f0dee1c4403e8495007a1f8c8a086ef0e8a05d40f1810f07ad051603e87190076130438c803b013e021c24a8b9d0a5a26041be872103ca160c1df814514310796043809f0e3200ec29689810a3e29c448a87fd03ca28642eb80f705b1079604387190076027c28f8a710a5a26040938b9d065a07944cf814583ce0f0c04384970cba05120f3c07d0e3200ec03d83091212080413741e586fa2afa0dac99307a62584081898a82d72a9c52d414f92fa18e44bc4145885a48342f58208823708fc3444105820a298c4cf856d14f904169528be1132503fe7c186931fa502967c18fd30d263f4204fc08700fa125400b802103ca078c2bf811b0836027c5318981133e29f4080856d1dc9021e03e80a50076130404383250dfe2fac1e081b4810f029401d808702d602b423e8023002e04140a2822b00c20f1407f414580fa10cc216801708620c241c3826f04e601241b38760820b01f4052803b098206d423e8105028a2fac1a8835d04ea0b5c13941458eda021a082c07d014a00ec260808728be05ac05684330046005c218822b00c21d84052803b08fa05ac21782751a3234e48128c5881970b8c34c40ad886610b45ae4087814a01f401d84c1015a1ed41d8807d014a00ec26080ad0f6a125c0118086814b11e411680cb015a0a8406580ad04ba1c4403e84970866008c00b8431003a00f42609099141e1d9c013814f0a5e1484082808501ee)) (q (ReplayFast.packedGroup 6 0x49ea064c473288a22bc0218ff10a4611ba056c02f087902863088693171d027e00b91711eb21e7204dc03100be0262043d1010fed02162e6857900fb1374220407b8306363a03cc47726f100ee00b84ad0936455c8828f5c804f0e840c693df0505008e8858f8a804311c49ee401d84fa41649234017819a051400b86dd004e10b4010862f17c601e433588cf003a2a0c544809f1501007603c803b004e0074467866b004201f42168fad0046028434981408077005c36e80cd010e00843178be30a5600ea03cc0170dba033404380210c5e2f8c01380790fb21f449d1803b802e00ec54386ed14c500ee00b86e90dce296a011c017010e0334376852b14bd0086043802117da05b2010c42d004e56a4043871100f21d747d54017810e009c03c842d002e00843e887df0fba290c51e866b119e027c51d4021802e021c066802700f2125c216803b00f602143ec852b11a600841e18022810b005c5208087019a009c24a842d0a5615fc519907d146d01ee04380cd004e01e424a842d091e1f8c3eb8a37148214ac292857f146624fc2d1856b1f3900ee04385310199005e00b837306ea0db403d8087019a00ec29889648077021c0668027092e10b40a28531043e00ec32c8faa80f7021c066801d0a620f2c4b54017804e10b46818017004e01e41308086803b021c12e8454802f021c38880cd004e01e424b8495085a005c19286f9228200743eb87490a5615fc1d9810c803b005c19280870e221be48a08729080203340138079092a10cc2168431085e14ac292857f0fd608a404290630c0a00743878f991a023eb47cf8fa509420414286850f02f601ec53b8a250bee17d4117407b885e009c2168f99019a01f42c7847d01b603446e88e391d0a015c014927a803b12542bf8027085a29c452b907d14cd005e0438027092e10b400b801d015a008e32e833501923eaa00ec0ad010e007437a8174803b00741428087019a01f424b848f0cb203ec03d85310a560c1405e86890042043c0bd809b0045043e04380cd092a14942bf8a6714da29c452b856b01fd03ee24b8659010e0334087852514d1005e2008087019a009c03c807d086610c407d84c10e461fac83180168047009c21681731c75005e043802700f210b406680710e4601f42608bed17c6008c00b80e5022a043c11589cd22163de208ac07d010e125c01180bd050503ee07d80ad810e009c03c8497092a1f5c01e87110e4643d48a040218042005c08f84950afe009c21680ac81f7142c04380cd004e125c21680fb0cba196410f886504020a9c2958531022a04841748f788243009c4be8a1509de297a08ac9651376221c4e240fb81f6033404386bf17c6009c03e842d0a5614c45f3810f00f63742087c027085a008c00b822b1f56254c03040fb810e1c440138079085a1c8c6819140803b021c388802700f210cc00b801d004210bc33586090c0a0d743c5810e815b04540828ed0810f009c21680ad1f56058c066807d092e579c066807d0982021c24b816301f61962043c1210262033403e84c1010e053c013816b00f105ce216842f004e3e6c066846300fa094403d8dd300ae00a486885c8829f02b4013842d029e3eaa0b5c3c30fdd058e0988121815a05b2043c087019a005c01081210a5a046208ac3d30369021e05680cd004e01e42168fab1a06341c3ae8115010e3e7c2968104822b02b421680271f56340c03c8d070eba033403e8497098219640138495085a005c010858302320454086414185ee3de2065c029158502b60138079086610b421880cb028202b40b58163004e125c216848f271e34320b5c141004e01e4219842d08621a4c0b5841902c6009ca2f807882d7009c03c8433085a10c46748618815b009c03c8773015a1e8c24a8021152627a41e583cd077228544cd81770ed203dc60c4141804e01e4219842d086200f468387608197032c013807908361fba056c0cd050a02b40a0816b02da051431d416d804e2fa20b5c02700f210cc21684311a0e058e68187608283009c03c8497085a18bc32f95a90281053e066807d092e579a056c0cb029e02b4142802700f21e8c216816b06323eac2f581630402088a0b5c14f050a20fa0a7c285004e01e424b842d0196197468181419a0e1d72098c02717f1043e3919140821b04147cf40cd8262032e013807900fa10b435286a10d56030c06880db1f563eb47bc8dd11d0a2e0c71c4087892a160c043932c816b1c5c42b40a1821a28040868901140d027e3338fac810b009c0428078810f009c03c842d08621bf4284875f228102163c588ce8077053c4c0402780fa00ec013808500f604c2042c03b0262009c01d8087013e0c7403e8497091e05043f7852b0a4a02d405e80a101961a242b58084819700ec0878087013e0c743d18a41152a2a1c54780cb1409028601d810f010e027c18e87a314b6297c5198a5d019627da042c085010e027c18e803b0fde14ac24a857f1fa5021603e80270076021c04f831d0fde02f40a0852b0a4a02d421987eb08621c8c8318531092a15fc08787a3019a05b42b5816b0192053c050830506ea436c07f85b7046229b40428a2b11aa1c3c093831f10e505b652f8a5d0cd227da066c03b010e033454a416b810e027c18e803b0fde14ac24a857f092e043c32c8fd0819b2a3c3348a04817b) (ReplayFast.packedGroup 6 0x2e21a9c499265505e6ad5829f0c460cb41d08281003e07f40ff82d5184a0d8c1a983fb02f21ddc954865e87d70fac74540038362000a2eac59708e904ce7f783a7026515a614685d4875315a495c4205a66e0ea2054c28b0ead023e074808f0216059410280a90ff50fae7db9409101a400c40a88fb10ba344c1f58fb6812b0a2c2cb8094882310443f44597902a165c40640f38b9a03ca284c6bd0d9614249d845e78936005a2f1d3b7093911fe0c1874f23720e3c409848b08fd175e0d185530742144465c862b1eb917562e981128b93017c64d92488b8315048e145bf8836086a2dbcb4328f50fae68a83ea8813151c07491f5183e15e4083810b08120dbc43c882f0e790fa620a840f06d1000e0c092d500060fa21f5c3eb1f7111be22e85f108dd16ce0c681ec889f109c2c2420d894608321a0c341089d16be01991a68227044c9dc45aba9c6444a2cbc85d11f6400c1f5447585164b22132c26508e907469ce81d089a7152c0d884d28443184411045958b9a0862170c46105c2083a201c425080647222c6d0710501161620190a08ac7158c0964577831207a22b9c80d1026224c81783c78c6653420b8c3c702e1158e823859511fd15568858d68868b013c1a245398d8622d2299c2b10356009a09bc01f026d14a627488008a4f1d2c292c41b0bf10fae14586930c220adc25488f107e2407c82390a111fe51cc33b8237284a01641f5921889a723fc201c823097509163bd82a928f20cec1224257a2e63472129d1f10f321d0c0b141b3856e1a54252878101c60a1ca3794ed041e2054406825704a6217447d900305da134c33c88ff08061c342df85fb0366486207cc29f0c4603e2149c2932211148e25490030d72224a28acf9f2bb23c7a0acc2a902b110ceaf284330a2a1f243db8c1a8a2b10ccaf28bfd0f5e2fea288c18d23c9143e28a845a844f1bcc113443184a210c2280c623167513be82e84ed96862022268c79f0f320d4c35f90a486cf13441b3805f1db512f625e8e7089cb442c6fa403b8a9a00ea26bc08f09ad12ce19384b2826f004c09b44e380d647fa1b2c35d06c90856316821483f7176c0fd412d811a04b2179c2f315e9137e01e877489af10948f144d58e1a16aa269c69515a512ee04684ba86cb0d945b4436789a2060402f8eac86b30d641b3827286630cc49c144d19c7e381c0bf8e1289671d1c26c86da826f135c09b851c88eb12d403183db08ea180c851449b8aaa219a24bc02f007200d46ac4493896a180c5c58492816f2bfc05b95e10f922ca2113d07b0e4e089a24ace0d16b63862249d281256a0da2247c4d509a214da03fcb17070e01fa237c133004911561ff809e88a700d4a75445196da2d345bb8b72889f140c08e40b9809603b48df80b884732d9c11c8c150f562fd21edc7172931046e7c18e2d1ef20f6c73d407f80fe046c139444d87fe0fec345411b9fe6046a219d5e5182630443d88bf288630154253938b10324062217c1d50b4d10b60e487970b4d106620c8b9088470ffc97a4419974e1eac5d4440d833653fa205d2171b1d101602a923687ef00548bf43ed84a201d21f4c00724f50f968c688c302410f862738b0487bf52bc0f543db9e263e2c1ebc18107ab4fbc998414980960cf40cd814927010f4e2d6854126810f2e35e93e087932bb4133879d1661085614f8214876b054c1ce43afab5e49540a984fd0ede454a13fd4f7251649dc13f9164861f1184942830f10190e76155834b003e578a1ccc18d0bc50406080941683234cac56f84b30ab2140c0c8438195da0e021c6c3cd2b110e068db855f0d8617b20c8c6c30682157c076819086fb03b4012437ba9160a821bbc01902e10dce8858e2c86e311941b0c02f257e10ea133c36120ea40f2131cfe120a63cf206fc41703f20afc15e80df04c642d413384930d4d07962e695e281830794060436d82a654821b5c28529bd0d2e19e819b27050a8e3bd82a2868f0aac611434583f22bcca828cdd0049087610e86da866b48243ca8aa4866755f46ad431f863e385a198c01327b107ee30f81fa865b188c14f9412864b4a7c22043238b9a1efa0e1c1a3225504e60a681c302710c7e8298e0a863b068c5e0431985524d42187d0031aa90c260748130860b12443ea4301901a4cd217fc6292289083602d9003112e406410692b685ef1d3c2858b230b2e13743e687190a710ba61468f4485cb170485b42e39006217a16fc625213d0b6e3128bc085b34cec6e742c387762c32098c05b02610a9e0c5914e8543222c913411589720452141c629197109fe272923084f312f40c342778c460a7c611426d8aa6061a130c54d030d09763148172848b49342bf423185220e84a1c422f8972061c0b6902a845b1c34387845284531374591422389724e44882421f811e4b2a10ec4b902d908561d18280841b06ac1588f6c841305d42af4017802e193a0fbc0171731079e00b88b083cb005c8e7412b802e04aa09bc017026d06d600b901c830f005c88e4177802e49d20bac0170e7505ce00b92f082db005c94e416b802e19f20b1c0170935009600b8024829f43c4280880c828b0e74165827e8283005cadf413191f248aa090c4e70ae9047e14083fb048904563c78b30821f51c4030410d831252fa082c623050503ee19083230fe103360d884a70302))) (q (q (ReplayFast.packedGroup 6 0x35c12d91ea821f010416f84af021e0bfc705410f895e010416f810f02620bfe06d84c528e2118c10b8060826331e463d8e4102d6393c70b80e918f631e43148af915f605ec1c98bc10d3e17f42f58218821f010416f9025021e393c0988c7918f605ac70b413188ca128c01780e927a606c4098881b226a4b6a16fd0291c5a05d606d865a82d712bc64e88cb0e1605d416f4041818637440618df3018601040b583db0e3a376c145820f056209746c78de3078e1a8417f43db82d6030c38e8d8f006a50242b984251bd60f6c6f14573851637ac92e85728e3b05ac0618dc5095e029c35180ab0b93118c261416b906205aa2b9c26d1b450e0e2a383828ad312bc8c3850788c653ba16dc1a105b605ca239c463291510de591843723d90f6e0c184e724ca15042b942658e4a14f2020c0c31ba2030c6f9826507b6030c02085071b1e4404239828d283d11ce6d584731b61141e01f826487b7030c020826507b6374c6c48dad00c60a346e7925d0e390f6e06182650a0e364403183db1bd9141e06182650082363c25a847109861a3c28381a30ad1141e25a847109861a8c0318dab1b660a2c92e826d1b2d11ce27380a884cb04cc0b5c0c31ad10106989816b008237441328df287b711c4166826d1bca15048e385ad26f237ea166c5c91b4909962388dc504ca018c1668de31b1e0f1e14584e71bee0d1634b847e859b1a84a7742659b1e37ac6e28081102640bc406842504ca37146f18081101a400c28342658306139c93283c71615018e03182fa848347644218f4082d701046b4813381b65032031c54d02d64faa020c4730a3612d403183db00820bec01e82650c520b3409990f680df0524a958345048201ba133c4af0d3a18745988267013d1cb69bc8df68e571a8c072943a881b004400c840d25011ca62518427011a212c307948a8e473bd4a328f3a8e430834406471f806203a493e91e10fe11c761368d9a8e371c6c7bc46af8d5e07c238dcdd11f4a0154889880d200648ac1368f1e8ab73bb49e98eb28a0f09b46d18deb0a0e496200bc55b002d037635180dc8e331094960470f970a1efa385c55302c51c2615595488e0f1a7430e9021079a19621e4c4af0d3a187438383c905564bda104c20902c51c1e598826725e91c16256944c8e0715648c344218c522b32160d37902ee3ca2123c4af058218a485a8247084109b6257826c865b533c185c30b28f5047e311829f07420cb408f88da8e030a247124619895a1862118c2b1035608c237fccbf234115766f68df10c224bbc14685d30d2223ba2adc55b0aba509c97146fda36a45e20b6c4ad02d91be6256936a8def222ca0b419f833e4bca361c6c30062362235cc3930d3d191615b86110d26411c322947305da4c1c8648d2c8b3718442cd44099a0a1ae2047c17f081100de01b808e87f71c5c1fd45638952158a0bcd42902f11a260a49422874f573c1d345d7aa5e175a0e5c5471079037e0e580de8a2307f492d43658ab614421aac35506c906466108190825b12a409642bd83f2105c57982bd0f3602da2c2c4270b0a14fc34446f39e2a57647c246f182ea1df2377d0970f321d0c2bf46eb80be024a118d3f9093208c21d4d4651b2100ce21280330c220a342e983a88dd3096402a84a9056e0a1c58c80830c4b118c3e540a5a02e198c052862500661b9c7c1828728b51b9e6e08de5189a312c04a46259ebe3d146698ccf0c4a36c2372cfb320de3782371d10923723612370c427095202342a381812bb219be8b2880d2006212c33790de8dbf3c148e446dd9e0a4282362cdbf1bba312462380948d8736f46208c43012a374a357c13b035600a496d45d5a812205440688fb200612a4823856311fe1dfc35785d48d7f3aec7608c951922025235ed10b15911ae668080951f551ace35284c88d5f06aca35427584ea31ba34cc6ab0985088634982208b7316e42d24593a392208447d84030b26411a344c6930c220adc02d90a1289220743bf889b27ae168a1f9c58316d60fcc0f6467d8b06425c6034679a2aa468233bc6ab297916e65b585a289df13bca9544ed8dda16e2112c31b20ba07e41d984ed044919ce05380aa8cd706c4905423d847a2122334c6412ace10f232ec4fb0ed5195e0c691bc88db105c148846c87a308541d182f303fa30941e8464fabc63fc4a19463d8e0207da2eacc531af6313c2ea8d8c8ac7400c2b1463b856218e6314943c8c4b165c88946198ab2058a1d3c1bb021a47140c483a7092224820a8c0bb00220542306c29f05cd1826311829f285206440bc4605853e53f4173c623003601b4140926f299d0b7616e82e716de437a2dcc605248a21c433c86770e6616e490d46058e161c3433d45fba532463a2fcc03f1be517de0558d68832306441d09386858b0b1498b45f58a2e492a2f6d3132201037e06780de8bbf068c8ba45d9834616f22a4c4170522152206ac1a301a9136e7ff8f2c81ab02d45e0919901a90fee02793c3236a147c222434d8ac20d3470143258c42490c1924335866a0fea1e7c5df0bb2005426d82150db508160c6841705220e8423683cf0dfe1df431682048b3307fc13e446d831a54721fdc46d27ee438c8ec42f785ee166219ac4b9066a11b45c5433588da180c25a851723b210b42fe92dd066a531210ec5e50bba13cc10e436380d6) (ReplayFast.packedGroup 6 0x4422080c69d05f63b7434e802f29de118c11a888b1c1610ec2e682af20410106007801702e60a8c0da805f265e1874257869d101a3364a7782fb08c646b40a08fb4802f04040208173001e12bc65790dd0f223bb42318261005e015476592370c3a1a74257938f19463b9403080cd05563acc81080172bcd098634e861d16250406020800f095e1a74a5e8e0a808305cc151800f0d3a01043c882fb08c646b47da84af0d3a1874a458261101a222c080932e808312bc34e861d0e160bec0208fbd1ffe3c92151c173005e003c257869d297a1e4465782fb08c60a8c72084af0d3a1874a45888b2aa50a8e72084af0d3a1874a45880327161a74716910b01de0a8a130c4af0d3a1874171417382e6003c13084af0d3a1874061879105f6118c6c582a1959a522c142888b06464082130c00f095e1a7406194bd1ab1090623e8790842f11f42614173801e12bc34e861d048206d4a1d94ef01c2118c0b9805f235a4cbc406948b028211c46eb41738c3a05cc10b4241801e0984120406380c646b2130c26101861e4423191ad1bc50986257869d0c3a130c264870b08c6038402f932f101a522c238825d9bb2421c6ce4241801e1a745db8217895e1a7430e80c3297a0bec3c88d651ac6118c1bd406388c61e42020c4af0d3a1874261870b08c6017ca458f48801f003c7d5800f1da6010403182170972003c395825d04823e6423885171716180c9bc842d1ef2340c7cf8faf25ba0d1426e94c4848300ac120880d112e400c40a86830b120154331808d084e08d480392b701f61a842518f791a0a3e7c7d7828b05660d148ed91ed09c213a430986150d76229445d88e527e63fa422c4241a66a50247ba4235897215a4a77849908e5085e0078ed3001e085c7d2422b8a8e49f438f8397091243c210bc041001e018c81482170c523ffc2538f791f3e3c7c14581830c6a14cc8d4421780e21c6a098c6af03d903767cc8f9f29160c02031c00f106238e2007c00f1de204c40078041042e03748d68fd101ba085c0318d531f81037610b822b1caa03740178fd1244e2254405938b1f1e1414885422b895e15348828e5520b600f416d4217884a01540468463035a180cafe8d3d1a72145c031841329fa39542168fd100be3cdc24992dd09ce4cd493280e9169614ec40688110b9a0e1441392831ede0182098c00f1de2003c02081311caa3f6c7ff84a7084a34f469c8f3702d63f4499a8183101a46a480181f5961606ac91e860f05fd04c67ed84a701b600bc09981ad03ea3f449138131111a3cdc0c594e083eb036c25784c90d4600f409981ad005e51c42538d3d1f1e05ac88591891e6d06b62328fc0801f003c0d684b9008200bc0fa803f042e3b74238851700c6104c5c58603085a3b94765940919463acc40992dd0a8e060481794c526f213748dd8ef4842f00bc25184651d9650241458ca1194a0c3a0fac2a101ba382a0d6c1ad007e003c02084b900e207d42739265235a00dc2e6910108c64de410b851729fa180c5c5842d0022006c035804906d24b745a5853b070a08aa10bcf7f068a3f120fac1ad007e003c02084b9005e01540fa84710a2e018ca7e8603171610b46918f8325024b74a048b4b298a14ec40a881111c60e14427880725060b7a0fac03f04ba3ed40948f82835f11c428b8240835b003c25c8041035a06bc238851729fa180c2098b8b026610b42b08e1718f2151c0bf928125ba2d2c29a853b11c61c941c28e5925061d3c9d083e0835f12e408792271116224444b902f035e037406d8903042e139c7bf8f9324be1d3c285934d07063c4a0d7c4b9006e39020d6c1ad00c604cc72341ad821e06b406e905b01b600f410b8f8319ee0b6a0d6c4b904c2391a087c46308ca57f4720403788ca489c445889724be142c251822d112a202c4488829005e0154046842501f6400480184e70b12461c95b900710be4e2c087924b0a7e06bc0d68235027e03a40bf8613006e0d3c0fa920e821f4adc803927910d24e2a007c00f1dda003c0878041005e015425383c71dca033401f8ecb05163acc149863503560ac43148026878f40a4150cecb1c1604cc06d90430da23b72007c10f084a010402a82a1078e3f2c273933524ca46b40c1800f102617442e7846308ca40bc7de8d311a5e0f6c7c583451fbe1a84293857b0af216d42a28543254d0f6e7e585ed24c90d161458344878f0a8402090291c9e036c25784c508c6085c7c542e399b20b8a150c10f008200bc02a82a11ffe44c401f8f8328120a2c795881510220a4c4278807035655dc16f42a190620a8210bc21720860182150c10f0082391c1e386a105410f1e27384a700aa396431485ad16464d7c45f8e172006449c299901885ff0ac401342a18082043c7238541095e2cf42328729054104c60d894ba821f0104017810f02620bfca04880d200609b42ad42ffa0523b2a098c4af0082043c01780550262502440a880d1022213c800880705fe34cc69782df02d6017c7988629030e14fc35c91aa85ff00bca048811100e20348018815109e015491e82b1093a0b7e145802f2202442c03091ef015104c6020810f205204c47ff8f8a826340a41368f12825300bca048811100e203444b90030516015404684a3041e4adc92f82b5056604a4017842501f6225c1458465245e11849039393045a)) (q (ReplayFast.packedGroup 6 0x37ac05c906f08e203ac0c980090196020440690571b45002683780cb01022034801828b0896367c372922b24b20024158849d202e44044268db08197370c6cc83d71b8102e60a9950b096a11c40c482991716124c1ab80b901d6180c837840d082a0ce408e826f26ca0e42043d52f02d5016e02d8f9900fe016c043869d1f56030c007819302a6032c7cf828b09461a8434786631ba23ebc01491130c6a1d3c31490f1102a203440982b109161a0c8018897205e47b495b81ab004e3c7c0c095130af2137445484630a7a41ec0cd811c81971a8c7bc405b810e1a7403f800f00b61a8c35081931f823dfc01a9409102a1a0c1458fc51f6a47b42e695052201016e043800f00fe016c829869d0d46064c06186a10cc606d47c781871fa237cc0658f36836b003c829868f00fe198c01a82a3012e0a2ca048465102a204c6fb8de31b4623d4341902f0e9e151c157405b8d3a1a8c0c980c30d42198c0da8f8f00b600d47e88fdb1be603349178f3703eb0db403041b581861a3c01a82a3012e0a2ca048465102a204c6fb8deb1bc61a0c8178436830f11946f94123a0a63c4a065d22f030209fa04bc05b094600d4212808d051650249c987f7041e203437685cf0566225c07d822d27aa345c2668fe909aa2384878884b0e5e239a043c0cb1a06032c7cc80cb0186021c30e84af271e01fc0078caf0f22118ca45880d024606d408080970052145204bc1b5095e36f46e688f5012e16bc14281871b5a126c8104123810e12bc30e879108c6048c00781530d3618741e490210cb2108c1c640cb8196030c043861d095e4e3c03f800f195e1e4423181f5022a3dfc6ed840500c107d6043879108c6003c0a9807f03ea18743b89121162219620fac79108c6003c1e481d106d640820e8c61d0792408432c87072a7d032e043807f0f22118c257861d0541021e0438f99010e3eac03f80cb010e030c14584af1ba218a42e4823a8197091c7bc8087848e01fc00780c3010e3f042578f8f1be611949178629159a0184065828503f22d120c9c10103a1021e0c982411f6a3dfc14581f50a0e4e4c04382d989ba558a157d52323d907d67bf8ddb22262034801828b084a3ef415781f50525064e12084fd0202064c157c0a71bb63dfc7de812f05160a4a120c4af04820a2c2e4842084830904151cf8319ea33c46e28465120e0184057880f26620db47894241895e054c0ce925509fa56bc08084c325c2118c09183c103d6080c211423b860e442211ac28b051a3d0a10bc03501221bcc9dc946f08924cc478341af806a02049778efd1e8a03347a3414185160ba2073cf5708ca36c203fc00f02a612bc0a0954100fe03762388b8b298a47642fe850301ba155ca77803d0db5037623894fd002200640a985170a7603748cd91f703aa41ec08c407f80fe003c0a080c328a612bc073869d195e1e442318261035e35a4017938b100608d472041af801e514c71c40e7801e054c18a807f0186514c6b48e39018609849d793a1042d01fe0a0800f02a601fc34e86a101ce11c428b94c523b253f429d8aa90a0641fc83d928281cf01fc350869d007a003c0a081010186514c0a9819b06820cf40a4824101ce31c40d740e782a60d2c073956309ba4ebc100808d005e39042518465241e10e44458895112e202c1ca823b0946225c11690030642401c95b807727160f9c092837905c909060078149067a066c61481af95e6178c14b877d082a0f6203fd313001e012c0a080c3044601fc23885170c061e44a7e842d0092103203fc1410446003c257807f022b012c0cd82ab076a57342f392f680ff4c4c007804b0282030c02482232a82030c2578153033604041a08627067a54aca82849d15e601fc08a877d2ab10506061800f28a612bc0a08241035e09841518e3b1ac2386c30e869d0f2200b417d84632716535c71942a3835e0504061800f28a6098425782a30c3a1a743c882fb08c635a4017938b1006336472042a3801e514c72a8241801e514c71c800f033618bc0a080c328a612bc0d785eb04de4e840e88e47048211c45c58261168e2e7c2b7856d17562e5c27a8e4f0b5a31e472c86470ec109862aa8e2c848318bc9d093af1ad20dcc10bc3711c8107460cd815324aa13f48929083040641ec2a785370a7a04d4238851c835f003c0cd81410186054c053952102920d2c00f832b093a54ac0e882c906b20fa40f5417382a60d2c195801902920cf4a90819b0682030c25784711716117c301907f07d20cc40f590d304e50506ae3800e820313f477d40dd897206ba020c5cd04a20d82011c5eb04de44040118b46802f10948e0400f802e3b4c007804102021a74a77846305f6005c257861d02820372080c00f00821a7482d81008283003c0a08041802e003c257869d297a1e4417d84630202085c7698041002e003c257869d0c3a3ffc0b9870b01b9085e00b8fa482e7005c78f4101802e38e2020c00f0082162400b84af0d3a1874a7782fb08c611f46e58d892916203482d8d61266a0b646e64041802e003c02082411b11010600b800f095e1a7430e804101861e4417d84631b960404a4583011b99040638582fb042e366c02f8dcb0612373a020c017001e12bc34e80c3297a358200bc00f02e6005c02084af0d3a1874a7782fb08c604041308cd91db90986406888b0e1e) (q (ReplayFast.packedGroup 6 0xf418980db01d6013403f833501ba18a466f81770a7e016c0a081b500aa00a4041828505160a3411a8efd069a3aec21380e92bb23ff440686850419020e0a081b50052015402d807f000605dc0b580dd095e11dc261868f0626036c07580c300f201340468243102a2034408868310ba201c09c80830c92190c158874f090612247c9849524f603ec88582f1056a0acc03a837526060494441887f105e212443a81430456332209cd001036a016c0018cdf0a7e01fc0bb862902d6030c23b80eb01ba09bc25783130196130c01e833501b61e4403c804d0b9a40242208445071613fc11781390de2172c340867f0bfe444413e820d25ba0fa41c983b71efe0d9c0f5910b035608b40b382c0836b050402d800319be14fc03f817701ba12bc23b84c30d1e03ac061804d11ea06d43a78283048620544098683205e02160428648836b000c23b80c30e59050602d800300fe05b4314816b018611dc07580dd04de12bc18980cb0986036c3c8807904c2050414281b509fe0bcc37886851c5a08b438041b58f2203ac06d8241095e130c8bf8441002a4274a658acb1c5a2e9c34281e305122ec45c987b71c49050600184af0626036c03f84770196037406180eb04de05ac02d82610282130c66f879100f206d427f827f0de238b472c868f0e9e08b45c68ba722661a142cf89850f9244445d783b70a5e07aa0dac003095e0c4c06d807f08ee032c06e80c301d609bc0b5805b04c20504261803d066a4ebc0b68cdf0c521a3c3c880790882427456581df0a7a14d48d8859d0d1a0ac42d08e2c828318a42578477098600f43c880790b9a396480484410e9e13fc11786f10b9619fc107405b8006337c29f807f02ee05ac06e84af08ee130c347831301b603ac0268ee51c8e00c402f8093101a06d410e8f2b02820154046808300b64b3a10ec00308ee013425784c30626036c01e807f066a05ac7238ee5006205dc02f8093101a18a406585cd1f6a4024220820d09fe2f1411741b58006030c03f8de302d713e42ef40dd800611dc257831300fe032c261803d009e45e410e917e819720dc0ec956a80ff000c23b8791019618a466f814d09e613e413f807f050a0374140407f8006013403c80c308ee03ac25784c30d1e01fc0658cdf029a13740b581b50f2209fc27c8243102a204c42e902f047506d60da828385160a346d5427fa01207fc8ee423b84763e4c88582eb0562091e88883a30742460a11dc4dd08fe2c8c77641b58486204c817823b1bed05ae00180cb029a13e403f847701d6050412380030196053427c807f095e11dc261868f0f2201e4026816b0b9a10fc8ee808327fe171431d416b80fe091c884880d0186000c23b80eb0196053427c9017095e01e43c884ff0de213cc66f853f04de130c3479009071645c40da8083056205aa0dacfd5041e18cc0da89c90f522752123c0c30006032c0a684f91bc5053631484af08ee130c01e83130f2201e48bf80b502e600540af814d03be4edc08d827d22220ee42c34243a5de1b8a11dc47f164636320dac8931f9505ce23b917f088214f429a80110a721bd485291b106ae0c0c28e4083a59e120c31a407f800612bc18980db08ee03ac3c884c3018601e403f80cb04de09843148cdf02e606d427984ff0de2020c142823b04822eac82a91dd0abe1714a07424184861d3c380423b850a173431f8e59201216341074083895e000c03c84770f2201fc075831301b6032c061826f04c2130c6b48cdf02e606d427f86f100aa1a3c026823b087e47749ff85c50c720ac4342822d1ca63e4c2538082847712bc001807908ee1e4403f80eb0626036c06580c304de09842618cdf02e606d427f86f120120e2c8b88e59045b1d3c107d16d17622e9c4b187b7172506d622090550a7242742af818d159505ce00184af0626036c03f8e4682d7337c804911101bb0e8c06e411b99be45fc220801520aa14e488880dd8742157a065c07f000611dc027917f09e6337c05ccaf30506157a03fc003095e11dc2618079014e13e48bf8015007a13e422080b523be2ecc0d187791782170c1c5863905924b7429e853515660f7a02dc2b109121c7a024c54103061d3c55a400f82760fb2004c1ab2351000e007805b096a054c024800900b601fc00784710f22064c00180550052032c7d38fa1019a02e479040cb80123e94065807f000600a402a800f00b611c40758193001203740668f1e81bb3dd42d58f1a8197003c05c805a8007003c02d84710f2203ac0c9807f20de00246e78dd31b7a3734253828b0172000c6cd4009801e054c02d84b500120126aa080dc80474ac40258049081a53f2004c07f00b6003c2388791001202e401180cb00aa00d479b80cd1fb5032e238879103263f42011c07f0012032c007805b014e02e408d8f31030211c4075879120de066c0b98022823701fc004811b0102203480188150d060a2c065800f00b6029c02a8035019a53040d5847101d61e440a980f702e64db488091ed0e45046e007807f00b6029c23880eb032602e4048811a8197003c03f805b0326002405c80cb010220348018fcb27a63caa065c00f00fe016c05384710f2203ac0c98009017201547888f8127a6206c4078173035d0026007805b08e21e440c9906f00fe02e40048ded1bca369447a83d48013003c03f805b20de) (ReplayFast.packedGroup 6 0xe841f5957719720d94a0681dd22aa0cfc32b40af85ae016c07b80a702f1009e1d09575004d000e23b8003015e118c003803108e23e647d680d71f3e085499a86e1095a20343818f1e81af02bc2388f9908c6001c01880d700be3c7c0498fff101a40cc7d240d7815e035c01880031f5a10247bc8463000e105c07295c3031a465c09884a9094e3ea2057c0d7000e02bc23180a7015610d40018fe31f2204a42388fc2815f07ec23180a7015602342548051056e3e3c6788cf508e2241c7bf80af03c214fcad341fb88c6029c05591ad086a000c7e984a900a20adc7c140d788c6001c053820b095207ec8d68051056e035c0558f8281af082c0038463095207ec02882b1084a0154046810720ba53dc9979277251601844068811040e201c06b41fb841611c423b8463043222e400380311a0e3e646818f7923921af440e889b1a2e17cc0fd831c8433082c23b8463000e08646828d011f3e3de499a8b1905710866105847108ee118c0038bd5042b12a40468f991f3e3e942138183266a1504337420b88ee016c231820b0ce63eb2105c47108ee016c7d6805b08c6001c02a8f91246e01847e184a323f6014601890df164e206c407888d225a4cba003c0c300a2001c6e8411b81ca1aa418c4007800e2ee423b8141041631746f184770882016c07b80a703064cd440690030c4656ac0bc807d02361be4158900704b9082e003805b15c611dc0a08c5d01ee029c0da41fd83062cb20dad5ab053e188c279807d036a482494f821903fe0c2a0dac29f0c4613fc3b2821507a207f45688342823745fc1e7844080fb0a7c31194cf05e60fda003c00700b60162003c11b0952001c0288031018631846e98477041606d41088dc703060adc99a8815101a204c47d9003205e428480f88ff1bba014c19a82fb060637b434785f30a8219ec2c88bdf0aea227403e411b80a200c407b80c304561b0c23b820b02360842115c0c300a206d423b8dd0836b082c0da40078186001a0f1caf30df9001e2318051000e082c0f1805b1baa477c80984f91b4e36e4146925d0bbe37ba105c03101ee029c10585d51b8a039426284ab27b6082c30880510386373c6228dcb084e0aec2a48d9a8387039442181c2841701446e991df09f2017c6d280e90416371c0728313043b068c8cc420b89f2477c6d282b726fa177c6f6400788c6014401880f7011a06d41088183041a1b0c08d8dc718be318c6308093101a204480188272142407c6ee846900160cd444f88a11bda20cc585820b000e185c10e411b81ee0144361809102360a2c14682a5187e05dc6d5411b8236184425481830062026448f88151022173447d88270882567c26e95010b2e371210ec4e10a510846373805b1bcd06d602880e52b6a06d46f28dcd00b658046f3940d1bc218446eb8427057608146cf41b5ab6a06d41068df30306023430880e51bee494445f940d29aa376a106c05b1be9078e02d8df8836b050c6f54177a2f2013c57985dd241245fa0a1c0e527b5014605380c300a200fc0a180ab01ca061ca068ddc8287014405380ab0c1601420a0c6a92801014606180511b89041e91c805e80a3041c018805128120a2c40a880d0d06217447d85630c890146028814120ba10d400180a70286051e2db829b05ce0c0a0a1c14100a20c6c1c980c3020e50a402f810b265e3674406900104ba307c99d8dd68283014408380c3006231940a08ddd0216060c0a141418062041c0618c6500a211c40a0881b101e4cd499781438dce175c02f4141820e030c15b84a9203223fc02981ab29fa55dc1668dec80a3030c6f980c3020e01440a082111bb5050621a800301ee029c1438daf02f20502028c43501ee02440288003014e11c42558147050a0b9c0a14147856e12a421a800301ee029c9dc880d20064064029814382f211ba0a0c05f021756848504107818610d40018df481e7017c26e80f280b3030c6fa4007800e0164083810b06de051a08dc6931b8903ae23b917881071a4c1768d2d231d01fe66f811b04fe091a02dc003095e11dc026831309861e44075803d00b601fc0a08629010604e419a80cb1f1e06d40a18285050e1cdc1798ec10d0a1c8499a41438282000c23b80eb095e0c4c06d87910986016c03f81b504fe020c09c803d0286013419a81771f1e442c01480550c5215843479109102a2034408885d2006400440382eb05e201d41588401027609f488883b703d606ac95b91271dbe0d9c2428f26836b050c0a0800308ee1e4407584af0626016c03f8083098600f403c8139066a3e3c885802902da337c31480c304de15843478441213a2b2c0bd81df012614f429a880d23621674346820d056240e47ad4143800611dc3c8805b018637ca09cccdf0a7e1584257847709861a3c0758791018601e4026814d09ba09fc09c81432216091c15890391d823d9c8e18f72828736446fd91c31bd9050603f8003095e11dc261803d0626013c8bc917f0bca17742798cdf0282032c11741418ac202e209ccf8d1f2617047664083800611dc3c8805b095e0c4c06d8e5480ff016c00184770f2201fc0418fd081bb03549f2408389f205ac0a6407f80b6000c2578477098600f418980db0f22030c026804f1ea245e48bf8e491dce379469585e50bba13cc36d8cdf02da32fc26d8fcc80b7000c25784770986))))) (q (q (q (ReplayFast.packedGroup 6 0x7da024d0670a5e15fa004c47729dd001e2798c388007001c02d80d70012012402881dd266a20348018003247a3f72001c0090092014402d8fdd0006001c06b804900a202740ee93351022201c02a8031014e016c8fd910b00ea04ec41b82b11ffe56f416b86091e7102760248051015e027400380491ffe0144889880d200653040d584a7051618d4158805b004e3ce204ec05b009201440048fdc80e7016c7ee40498012016c0398fdd000602740a095b500e6035c02d80311fa63f9c0248fe2813b04bc039c073013a00247c58073013a001c7ff8f1300e6001c2549335101a400c86f82b1030646a40d58026813b001c2549335101a400c86f82b1030646a40d5800300e203947fc91a3082e0a440f783110a224d4a039c4a901ae000c003807321be02740a08fd101ca0ac40018ff90242468c03041218c22000ca00868f0012035c0038031051a3f2c8788fff0e9611b4795409d81ae3e0a039c00301ae206c4078f83006256d40a08093040a017a004c007013a12a4090800900e6000ca77803d066a580406584ad025251342ab92bb0882402490495df20d201f2028c051000d04a6001807329de00f419a96010196039404e80d7000e0154038808d025214fc2ab81f7014a4cd44069003203e3e3c6da8f7e825301ccb0080e500b6000ca7786ad007a1a3c065809d095212b406b800700aa01c42d487930efe1f5c3c681f7014a09bc99a8815101a23ec801901f21be3e3c15886110cea17cc951917f0a7a004400a824f25b9004ea77803d066a580406580e5095a4d342ac85130a322d3c35687d70252004c88781df254614f2094c4ad088a18f48bf412180e6000ca77803d2c02032c072809d095a035c003807102f6060c02f8b53269a18641d2851307f60c9405240738006050c0398128813b01cc09082d70252016c00194ef007a0cd47e180032c02032c06b81dd266a20348019007056201f409080070062000c06b81dd266a2034801900705660ad44088807256e53bc01e868f2c02032c40a885d05ae016c69f80550d5a350c7f187a3051605b40fb910b00ea0bc409f809d10fe101a0fbc04f17ee1bf20eec05b1fa5048602d8073095a3e4402d80e506263eb2039c003024201cca774121800e0484028c051286a4722090c4ad000604849fd81410952035c02d80071f06060c99a91ad2352203423281ab20063dfc86f85170be20ac40ee4121800e0154018812116ea07da090c4a90242035c0fd80511f0907ee0038055266a2034801901f03ef12a40908425095a035c00380551f063e3c99a80370c2220342fa8f7e8243035c0018007014e039401f80ab108606b48cd8fd10356060c8d4407380b6000c0398f910282041601f8fe280e704140fb8072820b0b5c21a84ad01ae016c001800727b6032c0908fd305624cd48d6880d08ca40047e184130be20414aee8f3883ef001c02d80d70562000c7e99265235a11947e18fe323b253f4880806d29f250c2090c05b1f2204a425680d700b6000c03993fb1fa600f425680d700b6000c00380f703064cd427391ad101a204c2329003205e3f0c7f390df273e4764a7e8517090206ac008806b00da04840fe88fd0c0e0fa43e193ff17b901ce34780d700b6001c0188fd303064cd427391ad102211944138fe31f860a2c20994371e7201cc93f412980b604a47d680d7000e12a486f881b101e4cd40288f74825304a415b8f7883bb169c1fc81048253016c7d640d78006035c256854d220a53bc01e805b025206f627d813789e207da094d3db22ea53cc0ea81df28d61ad429e4107807a24bc8ec93eb020e0724088c8f32ad103c62328d5281af03c406b856100b63e2c0288fdc820f24bc9f5851703b2433a078c0d7000603940a081c327b63e9401f8fda81af016c0018007094e035c2a9818f1196477c07884f1020e044407295b5028213141f98fab27da2b040d591271036203c56285490e22344415e8ccc8223041c09480d723be3de2083c003000e029c08380e5028200fc055940d0359041e06b9221026e04a406b88cb09e213742a9818f01e232742c4805b0006001c84b8f930f02044435681070c9a2ae425f870a8223130c17d93ed0222109402a9417180a3024603888b0b16148a09bc129025f016c7c8412981ae54bc2b080510251035e0038fff094e1624053805f026e137427c80d71e3e53dc8d484651e2604bc0c6c0e5281904de0038fff0ac2016c09b80511e71035e2b0805101ad04de0038fff000604dc5df8842826f068c2c04129825248e405741299196154c0c780f1193a162402d800708ea0a2c4069003298206aca8f9185243e1cfc09483b916f104a600c84f10e2e4fb409b909f0e16171c18140d780b63ce2057c05b1fc501460038055006212a45ba901f056e206c407888d015e035c88481a305ae016c0038031014e0a14143812900a24cbc232805f2a5e327446581bd0ef21374278843d0b9a0634671873722aa48920c6c5531a4a20248b041299f56001c8ef84f91ea2177c7b38fff1e0d035e0038055203e206c407803124721baa057c007015e015480f881b101e017ca8140af8062001c02a8b75000602bc06b8fa11a5234ac16b807107420d940f180a481af00c4003805516ea02bc6948d2b203e206c40782b70952016c04880a700a2442423282850892) (ReplayFast.packedGroup 6 0x3b4c34184772b6a3bd4759828d23be1adc77240498082003c01386630006029c024804d00e605e4754407380e60122049c0411f15012602480b1019a06240138663014e024a066c041027d02de01480550006201440d847a80930124058c041001e3c4c00780030162571c75840b185521aa404a80290282046c5788463056210c2049d5c7023d012635480f88083003c04a8029004e198c05382d72392206c4078041009202dc0588092816f000c05b8eab15c61b7c75340b7809a3c7a024c05500522dd400180491e42013475a4049a392206c407805500522dd4024804d1a163424884828501cd01268e4881b101e01540148b7505ae000c76a8cad195611dca3781770d7d01060208095004e472440d880f00aa00a45ba800f221251bc02480b7019a0db41428ce319c2039e1a98190819b009c04a80b72392206c40780cc816f009c04a800f00aa00a45ba8f37004e025400780410092472440d880f28de0b5c33180a701c602dc27781431dfd02de8e4881b101e51bc8848425103a226c41088fb111a01540148b75056e12a404680b68093472440d880f28de4424212881d1136208447d888d00aa00a45ba82b705ae12a43318003011a029c0248ea71d6a323c82e85b716860b5412483031d5a02de232925f0a1a1efca0b82dd09d901268e4881b101e4cbc0bd805500522dd43318003014e3bc416b811e8083025401391c91036203c02a802916ea0b5c00786630006029c020804928de0b5c05b8f3309de3c0a05bd32f02f651bc16b836d023e3d9a020c095001e009c02a802916ea0b5c33180a7016e01340208fa71e3a33fc67e85610c1102de0018095001e009c02a802916ea0b5c33180a700933ac40bc8eee8083013478e8c211f39007e0cc8f9e801f02540148055004e12a400f880d1022400c40390df224e0ac40d580410522039420b8311001e07ba020c041012a009c00f880d20064f4c8e488170cc6000c05381471d9233bc6768547009a3ddc212812909763df40a18f8c8083009c2548095003e2034801912703564f4c8e480030082420c7644041812a009c00f880d2006472442c84a921be0ac49e980032b8e327c18e81ff0c5642d200fc161012a009c2548003014e007c02080e701ca105c0d1940d21fe04c40f6815f08c64eecada884307fe070c02480b7228e3b62073d5c7003d010600f95c7012a00a4aec80e6803f025401495d90006010400f8ee481cf000c772401f804e025401495d90082051c40d888d02c201347cf8153012a442407382852ac60d2c26e801f03ca02b20a3d1c927a63e02073c09500aa009c33180a7035e085c0a180291f0651bc07386bc8083000c0d180411ea208cc0a38ef10ef6572c15595b70b0613c42a89363194e509a0a3c0950052015401380030c222dd476487191d8901060d18095004e010409f910b00c2000c14386e928b60c1434a8ef4827f000c76541118a820e7a066c2d70cc6029c99780b182f6047a04ac0270cc6029c0668095027e02c46ec81431bd902c60668ddb027e054c04a8111004e051c05883151b8d02c60a98471106e00d42548003056e052c6db946f101a400c92c80b11b4a06ac1d4414b98c2054c0fc814b1b4a2f0c9e68de48297012ca85836306f9051e09f80270cc6029c0a1c157095611c42f883af0282066c306811f053e0c0c8db931f299d04fe04a8111019a009c3318003014e36446c68d8b08e2475c6ca81411b0e06cc6c2814720b902560888035004e000c09f8c2f1866025401f8d86827f04fc01381110c5e00d46278c53012a370c0668dd9095611c417d940d0d320c342ae952b1b6504fe013862f022200d4066813f09fa00fc0a992552b5e1b1423882fb0a7a1f7483d413f8c2218bc01a84a9011a00fc10880171786205c04092ef1b460db46d540cd819a0446088804d1ba1033601380cd006a17e4090cdf318ae371462d8094819b044409f881b101e033490b8091014e4cbc0908de328de07d447a40cd819a374209fc0cd1ba2009c8508091014e04866e2860b0bed04460018d8e819b009c001804d15c6361403986dd1b0d01ce23b8140804f016c0138fd300b6064c0884041a24a56bc3bc84fd034e4b840a9925527624ea40a5402780b6000c779805b019a3ce4106805b024203340398041027e00a41b68153004e050c01f92ef28123d2a0a1cf7128de0c547ca4027901a400ca60923d03560ac4013413f9f623c8c09f836d1ea904fe0c4815300aa2b1440a880d10ba400ca6081ab20a2115c0f584911ef6100491b862528cd0106066812100b6029c02084ab027e3c8c0c48caf023d04fe066805b1e720104106807300b6109425584710a82129c04685f1027e06ac893829310360a14438860f234205bc140413f88e212ac0c4829902a603b45c5905109c652fc0f584990756321408e80110a060c0c37f860107d1010602d80411f8504be0d582928083083402a8073019a048402d8d3f025e04fc232836d198e495c0a9817b073a0104384413f86da3c8a097cfad014e04bc784922f098e3c5a097c0a702a6062418a811e819b083402d802900aa03347ee4129805257644088807101a400c00184a310be3554ac5412180b60134088c0031de5035e23891d909562e2c01e86ab022102be950845c813b1aac17d40318062060c914405188ee)) (q (ReplayFast.packedGroup 6 0x29c0728bd50d52056479f86fb052a188c135934f003a17bc1fa8399082e0eec0f693bb03e1011e8aa85990db500de232843a805b016c05382ad208a49a40238623227a0c6c11283b305fa446a009c01300b612b4061802d28a657f409980db08c6003c049808f005e00dc05986bd246a3b742c28ef08167514c7794037812657f423180db001e023c01784ad244e222c44a9003101647249c58fc309ca00dc91a8fe2811f02cc6d19227112240bc414888b200200e4273808e8167514c6c7409381b6003cafe846320b6024c059827101b6067c35685bf1e2d02cea29819f1d9d024e06d800f2bfa118c82d809324ce514c7788f3701b6086c20d819f0d59024e25495fd08c6514c212808d0c22024c2a384d71146223c81688b31d95024e06d800f28a63acc30884a901b6003cafe846320b612b4212808d244e222c44b884b0a7e3c949ea8f130a1619dc2d285a30392079a016c0a50126004c016802f00b616240008e2d012a206c40e888d100e226c0598e41021e4f5442f8ac90872489c093825b117902ce02d8093005a02940008e2d014e11c48ec94fd0be602843068e548157000472b40a58002016c72b409380b6000472b8bd500023954254805b010600b400984250002184404b846501262264446821f244e0c7a04bc0011c81024e30884a9002600b4256800108ca497c285934d1c2e135cae38e0a8107039425684710a2e51f4421919b0b46072406b402d8186007e0008d688027000400f893b08ee57f46b4805b003e001c23b95fd000224ec004803d066a4ebcb0080e50196004c1008009007a1a3c23b804d095a016c00080a7005a39147148ac71c86513495d81b5088100b6000820106e600b402d808d084e020c04a881b103a208c40380750276382c70b8e571c5a024c0748c1f0a8e12ec3ac87f30726395414281f3064a0a0204ac001166d020e000883b103e401c72b82b71c59004e00f84770012580406584ad0026020c0ec809522fe110429e804f0dea133c0b14095807a4a8a049c4f30a2614d2009c009007a11dc2ab8012810758040728477019612b402d85a90e0a002401e84770d5a1e34009c1f700c1001e004803d2c0211dc06584ad0ab206fc0038163064a004a039c4a90bf602ca02cc055056e5122024c15f21f9007e00f8041800238e200fc05b0266036c007801f033e3de200fd5fd08c612b41388fab003e3c8c2c28f18803f3eac2a38fad089e3e62007c18b26aa0a9a001c47123b1000600f8003009a0004061800f095a32bc0208f78803f007c00080490952029c071804100e602ac02c8cf5265e203c05b40738186003c0008041003e12b40248663014e118c2328caf0c0a3dfa02cc0c3001e000431186192676010478981811f050106024804100020b5c00180a70cc613ba001c01f00520004061800f095a01243318003014e32bc02c91c91036203c99d81791dca576475940598002030c00784ad195e04fa020c01f0186003c25680490dd2018200fc0c30006363c00080c3001e0124331801f08e2145ca0691d729fa4764a5181530032004428180730a75007e00f80410002030c00784ad195e414c0618ddb018601246e28de311ea042a020c04d0186374200fc00101864cec00740018002010400f40018092000402a802900b22dd47e8801f0186003c024800100b200a402a8b752392206c40795d920a63cda02cc01f00b201347bc804900b2007c0418f8f0c22030c05284a9001e4674091408383f2007c02680590092198c053952b2a0a0a5c939862b2096558a00fc05900063b2c0008029009201540018b751de1000606180031b1e0124061800f0b1201340418093000200d480f8c431882374c40d88210b2e23ac42e88fb003d024e02c804901860482041c0c300b23712035c03f1ba10166ae3805900063bc202cc0c3001e000c01f95c701ca5804769404980b6016402480031f5a013477940498186003c2568049195e0412024c04900063bcc061800f08e253f4008801923b2145c0a994a30a76140c03591d7281a01ce83d90a5023223cc217406b8186003c23894fd00da476428b81530a764874a5184dd095a2e2c21a86cd21b6008c7f192ed00c1008e28b81530a76528ca7e806b00da008c94181c9022e558483d40498186003c25680a7009232bc01f81ad01550126061800f000601cc7678ee1009203c477b8ee90c46024c30c8eb680e7030c007804101063f0c04a905300e502567e180c3001e029c91780970126414c04a4097814e13bc7b0409589de3c22049cd3f1a8604a2041c0411f8634fc061800f0b12414c03980491fae098c6a7812880e734fc7c38cfb02523c5a024c465012e0a2c1704041818604040074027a55a044200fc2b709520fc4145869325de336c2cd823728e6097c4288082801f039c039804d0126003c01f801e801f01040078f1300e6024c013804918420db40524093812a0334049409580e6039c0208095004e571c0a9804d1ef2066c2a08611095202342128017091a208c455912703564db40f58f9308021e04348874f0b5a1f3a073c073009201040078095019a33cc7c68cf91e2a039c1d08285025e0432066d5c700e701240018ef100e6003c00180cd01ca00fc76984771ff22cbc03040b18462449a039c027012a003c02480cd00063bc4562803f102a) (q (ReplayFast.packedGroup 6 0x47304147800235e20a0c0011cdd04fe0008c2c826f00046b941318002355a097c0011cd904b60008e5e825300047314127800239fa091c0011d1104860008d76823f000473c411b800235ea08cc0011d05045e0008e98821f000473b410d80023a02085c0011d19041e0008ea0820b00046b7410180023a7207cc0011af903c60008e8481df000473940e7800239d2071c0011d45035e0008d82819b000461540cb8002320205bc00118f902ce0008c8681630a2ca568648814f128443740a182be10540f740978032004408c408d80023a7a044c0010c2236d442584251d01016e0008e0080ab000474d405180023a5a020c0011cf500ee238945c805b03441d340139d2600060008012803b036cb00400180b60004020801d005a395a00ec01d0a9a12b4882805b08e2503408382fa805b010404b8041000202349d78055056e00b43498611003a1534256808900a251242c2877f08c61194a3585a327b6309c28981d50075023600e854d005a016c02a82d70c5e11f425684c30d5a197401e910516f604dca79401d803a00040208e4e8113010402a801d005a016c000844302d639446b38f51158e3882028c0011c720106028801d00b60224020918b1bdd01060448055003a00b425486110d2623140d4947124d636cc6e782890081022602a801d005a016ca3880891ed223147d4902502663efa044d4710352015400e802d0c221a4c8e480a1158e206c2f98cd719aa23ac44688c51e9e2f0401785950cd101560448055003a3e2a02ac01300aa014602d80508113004c06c8055803a00047278013095a00040b582750a9a44142ef80130a9a06f2009c013000220c4723401d803a022402a8001009a38e202ac08900b6000472b802d084a023402a86112582022400980011c8e022400e80011842385a046c0b1014e0074253802d00b6023402680450166069461092df09fa49ac1428dc91b3236f4308842525824b949c6868f05f502ce058801d008a029c0098f828163004c0008e47003a029c00080c30332357a053c01d009a0074016805b000202240538c21018635846b58d5b084a134a044d453003901ce3ea9345276a14b44214041805a174c212808d25ca1374321904125710076418801c8057030c6f1401d80b6000472b800100560074716800101864ebc0538097056e129c80c881d113600b40008d69158e01847a88e390b26497a015c01d00b6000472b80011c5a00b40618001005617cc0508d68805700b4308805b0c5e029c17d86ad007a11c42558b8b094e0234181850f0022014c94b901f1036010421288710a7e197433c401d800200740098e46803b56ec02d80011cae007406180011ad202cc0008055005602ac05b80e51c721094adc802d0c2202c43c08691094e000404688cb0b024b849728e170a7e0a140d880e9097601cc04487fa816f02cc055818d005601543c0802d0c22129c2c4805b0002023407288431c72390421284650162160433e84dd240210e42c594808163129c000817b031e19ac70b40ab88ee070a00ec0011c16007405880aa803b02ac02d80b701b651c49e8801d1d8502de05b80ab28e200b45638060816f02ac06d918b28e24f446c2801d850a0072055c0131dc90076055802d00b602dc0618133118a00746c940b78156129c016808d0c221a4c56388c5016e36240d084251262088205bd18b015502c676580d90157000470540a58932187c310864d2b45024e9cd87630ca245ec84f9198805b024c13880131fa200b40998092805b00b4049918b1be500b601680a51f1d00b604988c500b63f8c0168b19035a3eaa052c093002603647e840938002395400980a5005a080404986a9000202ac16b827524760f2c12240ab8d520a3c23b84f9016a0912049c05b0002395c06180011ad2024c15b80c3005a0804137800104c2029c0d1877b0b061244ae5933b00b62c648e484631042130c9fd885d0d1e02cc12982ef041e10043e18418814f004c052c0011c8d016671c84651c8100b60308059005a016400994711fa102562558471171501660008e5500260004723800101de09da028c54d095a036c9ed905b03423afc8a8851f0a5a51442dc401f8aae1d040b140139062004a00ecee1204a3b5a009c0c300020234028801d00b2007c02a80a5095218440098e391c9e109400b92c11046385c058901880b300046b48013003a0144020805b0002393c2a08e570002100c716405180a2007600e80011ca90146000805b1cae004c02884ab172a0162036c4772b6901660008d6900a2029c0008e2d08ee12ac5c585410c2200043498ac70142016409685f30efe23a422d8303270a143c17d801100da00f494a84450a421734320874b0822078c9d64051800202ac04a8d6318e631d47148ac71c3a2bcc0284095815600049d780a70a82016c04681e110360254000901f1abd025604681e110360252055c0a70c2211dc000808d012e535405588bf0b9a56d422082291cb102ae3088001011a5354474942b2b6a396200ec05b0039029e0008e4e803b000400e80131c9d007604780ab15c6007400080a709de50a472c8e391c16057470b40ab811e007406185890156000405987810b5a09bc1308ba909a2425caa28ba5174e1ef45c840b380023962047c6a5011d024e0008e2c811f188c14f9486803b) (ReplayFast.packedGroup 6 0x1c59a40e5815e371435480e528ea105c393843281d302bc6fb40e185564e9415580af03e6374441885cd0bb61784280803d0d521a74325802b01ae12c4068803101c230a465f8d5b06362c740a2839309661a9c41a835711da3562070c0af0a021a7400181f31ba21aa401580d70962094c325803101a200f42e682ab2852417418d8af3163a05141c9855f0d961a9c20a83372ab2066c0708da9106a3652070c8f501a215040f98dd10b5a0f949668d9281af04c406b85ad28520c6c277816b11ea0e4c0e58104815f07cc6e880a10d4a1dc45a08131026e0aac27b833b0cc2041485e85cd24ca00aa050c08f106235a407c800301a212c46f584c90142038401591f91b8a02bc2d7880d114e1294074900d035604446fb40e98142038401591f91b8a02bc2d7880d050e12c43318253011603d414f8ae515d6250c336929081c301bc6fa40a181f220c46b490bd092232bc0378dc5053e028206dc8311ad102be0bd8b5511e90286143815b0142017c20540a1a8ba118c91f8b41000612c412981f31ba2269422985cd1bea31746f58df709ba07ac3c093630afa2d42037c0f901a24372018c4b102c500763bd84b10d66000ca2e81a304a6572c295845080130b3c8728629053a4af2003c4e71b1d000e050800701e2002405081290006007434e822301860284138805b021e12b417d80f9021648bc08a8060803b030c05080f90006002408780a104e2016c0cf812909de0184917810b08e21812004c0a1000609c402d84ad038e00240e380a1000609c402d818309ce03dc01a8007095a1584070932f235a204423188270f2203e40e1810b0a2e104c057816102ca03a48e9853480132c6c2624003821e0284001800900b6414c00381c70186104c011818d003a05da011c28b01e2008c44a881722260782011c1af01f21194085401d8322003e0e1818e8013036c0074003800602840b040038012028400380f101420074a29805b00de444c408888f005201c40e381810006042c91791d105b20182001c0a102ba054c0e4945300b6001c0cf8517000611c4a5194fd0a761374281824d21b62f2c83f802300c100760508055038e151c00380a10b12002400e80e91062016c889828b24fa246440883e3104e03c427391c700620d1409288470b6900760508128801302840ea40078142001c00e805a800f24ec00381f3021e02840ae8ae3001211dc88580610d1e40e4158807c821f02840cf8040800f24ec21a819f038e0284003806f001211dc02680790d1e03340c4828b0241033602080858516444c40a881302520234341902f03060e3c3a7808480df028402a40078142015400380a10201001e03780070052071c045819f0142072419a80cd02da043c2a385672bb1033623b828b2226205434190110b9a110426e9113102640bc085814f25b20582037c93b033e071c0508189019a06940cc8007066a05ac2a388f5051604fc066808b028e36d440685af237204dc0378104833f02840cf84ad172a02845ea810d01e1064606181a4824b04940c841cd806a00a46e841c7838e12b42a6910522ae072418e41c7802602860e380d1039a48540e4956b014245a20ffc02f08ca48020fdc4251022223c4068029011612842b291d083ef1c3411e40778052442440a881110ba201c17691d500ed07d632a85ea82b31b5c0ac41f395de03e20f5c4b109be15fa0f2c41501a2479a0f1c5ad2599073e0688073247d04c61388130836b1e6c0e781b483b344841e49020839302cc01e923e837b06f41948327248202ca0dec8591a820d741a882d7007a02cc46b82730db20d7c36688410a3a0d6c36987a1064e34bc0de81d903922aea0ecc6932b5106f616b835d06a200f405988d704e600f4366832706b61b4c3d081bd03930e6c18d829704d106f65d18ba10cce2ea2090c0d70242078c3a7804d102a204c0828683205e060c1c780858916021208cc47701e1020e08c8905010606f408c831301e104660458001037a038408c80f1008203e4059804d08ee01e414591130252130c080880d03061a3c308814f123e042c2e6833522f20144137910b1382553208cc0e10002010414594a101f204a4903939305b24402041c0c30002010404186930201020e07c828b222620549c986830ad654f40804001837a0b5c0418677000256d2041c1bd01ca52240cf81bd195e07242d681d9172a020c086c03f00a9020e08c8083021907660de8caf172a030c07884c70bf107260718b95007e048a0dec1bd039212c4047808c839306f425881c91062016c0ec805483c7030c0908189009a0a2c0f0d1b902090776061814683b312ac25784b10202042c020814f03ab030c07c419f833e016a0e4c08d05ae56d40cf800180b6118c23b8000829f0a2c3498611011600a40a741c388ca46b20a7c14f222506fe34a95c0837b12b42d684b100a101ce0d180730d59027e1fe809e836f4bac3d081b587fa02fa0d9c04d01e106c631185f1065a117a0d7c129244e03c20b2c6d50d8104b60c1815302590036006848702c90006000882c835300049e341a78002322a0d2c0011afd06660008d80832300040db418f80023a3a0c6c0011d0d062e0008e7c831300046ba4179800231fa0bbc0011cc905be0008e5c82db0004734416b800235c20b0c0011cd505760008c888297)))) (q (q (ReplayFast.packedGroup 6 0x68c08940479062016a01cc2850072533402d403980721094001828b050e045c0d3817701de175c097805f0a96011c083932f101a4004abc91ab0c1e1ae2023c1a70bae017c09780350c521a7c1c993f5235500e61428425000605e40b7818b023e533401c805b051a05042eb805f02da480c2a5900123560e4c34f860f0c5255e409340178082030c003812904e2016c01a808b0c5e109400b805708ca48bc023910908c251b49c99207101a095407e84eb0ff21fc2023c12904e2016c14290bd0ef6572c91c80f326c5005e08582fb0d3a01ea005c6a905f609c402d86a920da001c08584c701e100060358101008e1844418805b000e00a40458541094a0004889828b0d2643c440a880d102e1d443a6868311f636d494880170c86567c215800b085217340369469019603ac05b406da2262054427828b042601b491b4001820220c402d804700fa00040789335009a04a2000c05b00fa0004020406d9002026a000c05b00022034252854101160224238806d013a048a036c813205e20344538815118e12942a092510d2216b43c08111025a0bda000c05b011615044068db5009a00040a584ab1729000623b805b0c22204c81788150d06060c928800109ba11048bf85cd009e01b414686430d1e09aa04dc89f08cd01b603680e68003016c0c18541000215d203ec03f008101ee14f84ab0135011e02a8007020220c402d806b008e05742a08029011e2b8c04680610b5a11dc026807d02520ac40c181bf00821aa40ac404781e2011c08584a50a821624045808f053e055c04685ad00f601840a181290306199446082870d52010204dc4710c1a06c203dc29f0c4602cc0ae85890ac2416418d942915e60fd41c981610abe06040e584d902aa04a2023c4c7008248bc0e1804680d7000c028404780c213bc0944007800e03e2019c1bb0b6500ae25880d121aa3fec05d84152ab5001e4188d69000e011c6f1400780f6028401593bf000e374421281cd0116000c04c880d006636cc61e8c3b2a9a36e40688080806701ac0508007039a00ac9df80991022223c40a86831ba2011c2e99293179653d481691ed0066118c6ca93792b3901ae0508007039a00ac9df80991022223c4068dd1084a022c001806b1b8636acaa694f51b0e00ce001803318a2315403f8dee806701ac0198c3f19e601fc6e44033806656cca27807f81a2079425e40338142001c0e6828b0132204c81792511bfa0344070402b800e374405080470066000c88c81f9052e00ac03f941b0c9e54146d088410b9a368c6fa84250116000c035809b1b86376414580a681371844252919c80ff01ec023802b000e374421281cd0142022c001806b00fe026c2738d871b1a0a2caa692228137000c072407fa23237d2003c0a1008e001c015807f015e01ec6fa803301360304030804f29a50306308808b000616bc4068ddb29aa37aa03dc047005601ec47a409b81ae505203fc03301a23fec00894d2800f001c001804722320b3c23b807e81034394168801b00ca459c920838b06d2057caae407ba74e01ea023c03300d6001c02381a30b0e16043bc93a9039e459c1dc9240808f16ec5778dd1084a00cc001806b000e20c46148c65289e319c62a8c3f186a022c3088693094a0a2c97285b1032e30da019c0db006613740748dd1008e0a2c9c9941101f1011e06d80e91ba2001c0e6804709ba02040c384388103001c06084fd1b2213c427d81a50962319463080db0066222c44a9001102e020414391551b6e00c4385869f0a7e369402f81688103036c060815b0135011e6ed80ed08c6036c26e846b1ba2505c44a8817018200cc023806b000e02040e781a481db517407c40e989f2030203dc07b0055030606081f31ba103060238df5000e37cc01584dd0006030406d80e581ca37aa060c4dd006608840158003106203a40608d670236315401688f481d300ac41880e901da35746ac817f066503b601580e9030623d4abe8d8481d320c402d81830209030607c80d1094a18440608831185200ac21284dd074e356ca1688bf164635b4070c41b23cd0306015842509ba022c01a92911116504421c4033808e1374001806b000e20c46e18189187e357c6798dc71b9212c425280e1005603a407a8dd1006603946d5817b088e012c07680d10376408c0a48151018103d60358aef031103a6001806b1b86001c6e388311abe062447a80e515de3742072c541094a18440458425006a005caa68637102e222c04c863f08790386001806b1b86011c6e484a5000e371c30884dd09f23744212883100d6357c0c480031b86056ca2e8d9908c650b437b404781f2072406d944f059e038427e84fb09e209b413c85512302011c8a48285072614fc6d1927d1b1d038600180e10036034487240e1859e18a4123803081af40ec30d40af80d63712050c0071be501ae003806b1be501be06990ee80d7036c07c80d326b211dc0354007800e000c6f54007906202bc0039239217a12642a7855100de0284adb8347284e30a409f8c6b186e034400e817d242e30d2050c007217a124403784992472068c05780a1106204dc6ae8c3d187636ec6cb80d1003a05f46c2829f163a051435391032aa9001e050806100de03843bb874b015e07cc6e88003106200ac84b80e901ca0b5c06b923f0ca651741da8463092e) (ReplayFast.packedGroup 6 0x39e002834c81cb095c00040e3897a000206fd12f0001008601080008013002400040dd800a03fa06dc5bd000103661f7800081af1e9400040d5a80a0002069c0051f2503460ad8000819f576c00040cdaafa0002065d0e5000103263538000818f53ec00040c5a8ba0002061d30d000103064648000817f0b4c00040bda01a000205dc2d1000102e64448000816f438400040b3a21a0002057d11f0001019e033800080cb019400040ab800a3c3a053c0051f1d028e0028f8a81430014789409f800a32da04ec00519d5026e0028eca8123001478b408d858e0002044c0051ef1021e0028f82810b0b2c0004083800a3dfa03ec00504e5017602e800080f70014137407981a2000203bc0bf000101d605d800080df3fec000406b83760002034c1c10001018e0e2800080b7031c0004055896e0002028c4b10001013e0348000809b2bbc0004049800a1ab2023d359000101168b480008087001467b40418002019c11f8ffa807f001471640238002115404f80be802f000426090691ff5004e8b38000801f08e400787bb0f5e1f24601400f801e1edc3e18c1c801f2ffc3d48c00801b000414591910356445405d80bf000e014c1588076800b00040028013007e12c465780031fb6000406784b1057e02fc0068285202a006c13d8349002e0d5420b92d726a643fcae3827d0c1e0e4c0028013007e32bc81488f7001e06ac00381ad008e1094045854b02ce20e441d888f091a505c7e884a509ce3bca00bc001000a004c01f84b1195e34f406f40138002004c2588b951a0e037a009c00d000a2bdc021400d80020014009800d00be05ec011803f019e12c41aa8b9500820b5c42c95c7193216f2006c00100920014011803f096240a40678355172a010416b88590692001c0148091002602644068fad1e3e005c25286110d4e0114800800d285901260008005004600fc2588b9500063e92011c001096232bc0018fdb000212c465780472052008c7f1404780020014009805f02f6033c2588355195e010416b88592b8e32b42de40238002010c21280050692001c0148099101a00042588caf00263cdc0119578808b06ac0244043800212c46578b951f55009ea278000800b00040628004801f004c79b40058002001425895ef1ca9001600082bf0072003c00084b101a602fc02082d710b20d5420e81d70d4e001463d400f80020314000804301a607c40bd90ff000200e40699029000612c405f81ab004e391c3a78e4f001e395a021c0010962034c05f804100720b5c42c835503a6001463d92dc8083000406984b1058900e691f8000804f1aac72c40238c1e01ba00bcd07007e31ea009c00101a612c480a801b28c5003e25280272185002e1d88170800b00049ae82f901450006023800f00aa002c080869d0002001402680f10006054c17d879103b20744231836a8017002c3318038801f002c000808d0e9e18bc002804d01e2003c020828b0d2e46bc2e695050351003e002804d007e03c2000c001011e0152000c0050c5e0004022805b021a06cc0024001808e030c005800126f2003c00580010d4218bc002804d0336106c9d195630bd606a458a400f800a054c00580010d4212bc317804d03360d049b6841b268a517c00787d10c5211343458687017a41fc344937908c60464009890705160502009c74b000a054c317800b009a118c08c80830fee40c40d4952102c1003e00281530006002c00084af0ac218a49bc84630232241c0b1848f01720182005c00500264954005820320f5002e0098005033a44942a78153000613f429b853d08e2147409a9082800b000c00580f100da0014418805b0086005c005812900c6043403880410046003a021c13300b611c40028017001606f407880510252139c2a093690b5a07f4046874b0d42149201cc0c30001002e028800b000a00e4257806d008611dc5ca831700f2130c3c8805b0d1e03340c740438016001401c806d08d64de404685410b5a04a4099805b0052060c9b4920509ba1d3c94a804f027100e6000807101920772002c0050025002e0028013002e002c01c847700f212bc0618b95062e130c3c880070316016c34780cc8073150423b8079095e137401c80c309861e44003868f010a038c8e18176807312bc18b805a802f00140618016801706f400280430016005e00080128017002c36486d50d9e4f0c0a6400ba7ce112c257807908ee099c8bf84c3009e17a429c86f527c90016001800b000a12bc0e48f5100f213e423b84c5088245fc3c881730a7200440ef815f0d62419c06e4005800a042c005847709f245fc008844103920352002c00b08ee040400b800b000604a4462805b23be017c22184f90882001c7a8806100821734045805700521284213828704b216bc40a880d10222174427889701f6201c0028075065e04ec09e81030a6a14f428584590072519c17583dd0ce207dc44184070f461bbca3b8b9a80731a3c10e84c2802f02ac005c017001603c400b810d01b2016a00bc0f10082005c01c804700aa01ac01a8425000601b48898101101a184434990f100a21d2cabc8c9d02c101ae00b804700aa00e4001806b025101b6061800680d7030c0039113101a01440ae808702c201ac34782f505f6118c08592070c624312035c15d010e0584ac683930c5201ac34f81a880d7)) (q (ReplayFast.packedGroup 6 0x1061e18014807b038c00b401fa926108c03b401b80362c0c58087a915f9006e00d8b2b0f862c8200dc7ab0f6e2c7a00cc00d0002000c0e4804d18e238dc07187811c79002e03a80190015005600a80510f46008c028801f0f2e015c0f386850b3e01da009c0130036032a01bc06b06ee031c035849100e900a60149034806b012401c401595c22bac3d787b70f522b9c56c847915d10036026800501a2064c03c817500a201b4021801500ae011c3478fab08c6000c71c8f1f1f4a0034769403181122ed471d82871ea500be0268faa802b0054013c04d000a341a012c04d1a0d00560d18015000a013490b8ed2802b09c40038005176e1a7499d801509221a94129855300be0086026807915723ebc7d287811f5900565db803d014a00c2003c06d005e013471c400580da00540008039004e0012000c06d002a001c0008fd0800f01b403c81c9009a0144003804f012a04cc061847100e60084a3e851b019e0104125871500f64b740779321009205941324007804e01b403c8025032a001c0208037006a054c00e403780da00040d691ac806b00040368025032a0104778402580da000401280151fc5009603680430002000c00a8d3b1a6e3cdc7ed8fc1035a12940128007030248bc8ce927721f253da012c0011a7a01e40e4805128a60194778804900fe01f410d401584e20102000c0010a0a001c0228025004e0052012c06d0086444c40a8683101a0a2c04580790006109430886932a7a553435b81fb1fbe106c01991e71e623ef4776854701ea246200ac0450002141400380151de60b6403c8153003a012c036804322262044447880d200200d4317843923a2118c03c84cb01ca072402880491f863ce406a804f00aa06ac4948024802b01b4021828b00f2000c0e18fdd1f86150405e80cd0356246479c4007805e01b2000c00100a601b2000c01500b2440406b800722262044447804f051600d40228c83240e10f401b846309ba02d40008edc80b3440402280150516016402d89a50372118c3178079009a132c34780b10ad6458a02dc0450302060c7594059802a01648808045051601e403692070152118c2b884cb0d1e46ba02cc045002a0a2c01a80991022223c0369101015a481c23184dd00f2132c34780b10e96066c584401580f20054036404580da0114029c831005d011603680432226205447d807900063f2c02284651f6a030c039947d056217cc3408e231fa50116036804305161fdc88085cd084a014403c808500fe349c0018fcb0086444c4088807102a2174406828b0392009c96e80dd1fa60114308957904a23cac03c805101ae01ac941807700b607ba022c2eb21f60ac4029806e808301e4017800300860144047802300821a7405c404180a201e4047802300824ee440a885d01da481c2e6808f00f200ec01c868f008a442c02e8ad508c22b3c17887b71f89011601c868f00a201e4042807f011e072418d905d05360b0c1588aeb15c2036c17687b71a990106076805100f2021403f862f03920a1c030831b2852016402080db1a8a01146618adb194d01660bd948d058500be02c80790006020c331802f011e0144042807f039231ec7278e5900e203ac723407180f2078a02cc043010600ec02680591caa54cc030807903920144042807f18f603241ab80eb019a03bc1f48070810b02140318076808301e40a98b3f030a0102041ce57004f009c040c07900d101fe033808d00dd00fe05b803f019101f606c841f019101c67058e470436385a020c04100e101ee061868100e501c6038807c80bb01c403d400780ba001a034c1c9010100ae0e4802a800b01e4002401f803e094a032c0512979016e032933280ab01542f8405780a21322022c0951a35010e03c8015a81a002600a80792092002201fc08500ed00be02880f30c5a1d0c018401f803e03c200ac015007d0026004809a802b002404d80150006028a00ac193010e005403c815301da00740178181014100be028808f01a616b42a0800300460224017934309ba054c0cd91e70682047455983c108a100560c980790106054c00e80150086018c0cd809d00a2216406d80670055010e0a9819b03d100760358576802b029c2a0815300a2216400a817b030243549a2809f081e034c03f80db0b5a024403386110d221e04060401581121194017801d23a21374ab18014803b2244817925101c2034a004c057010e0024069808f00f2014401c90d90009002603c8057001202fc05d805110b2010c07580868013002402b803f010e1e8c02884c901a2012402f801c802f4f24a4d8076802b0224030902d014d002602b8089086a21640218087018a00e4a6680b3034251c40fa8011002a005c02d80090089016eaef8092808b012402d805110b202cc05781a1002201a47138043008a01ba02bc003014603dc0ca8057015603b40bf80790112086c1e9841b01a5015e07b81950a820224273846500ae127c0ff80e72682163ca5d80a081ef022404181c3007d039e07b883101cd0226026808881eb06ac05e402d8c4600c2004c05b001100060168000806700cc00040f3836e0002078c1b5000102060408000803b0074000407390820002018c031000100160028072807700ec00040ef83ca0002076d411000100ae015800080ff01fc00040eb8bb20002074cb570001) (q (ReplayFast.packedGroup 4 0x67d78079001e002c008800d050a01340018001106200c4311802d01d20e0432f401180161e8c021801b001a01fc007828501be0724026805101b20044009838700060004064808918e21b1c36580cd0516157c0168d0a80271e8c007828503f2010c06f913906fe04aca1983bf019a0052008c7a30086003c14280df00fe004402580130712003402880750016013400080d703ae04242284013801a014403a80d9039201340ed85090191002e007828510fa1e8c0078285002e057c00580130069002e0068051001600040448003050a013401c86530c9a058c104848f044e01841438e38802f014401381c900fe00fa00ac00d009a0724000800302121424010400b80d6002c019400f8f46005400b8043078a005c00a83bd001e054c00e94530336025c00c8711005500660068001009a42b42284017a3ce003e00680370002000c00a804d00a21e8c14e80330212003c00f83cd002e2ae43db8aae802f00340e481f103da018c56e871125ba019c03782b10a62132c347815f000202240368b6500520062007c037000601443d180170046003a00bc037000601443d18711003601a400b4037801a000400180150392013402887a3008210541e283ad053a00dc084803d08a21c44010c0e3004100f600187130079010e00180510045) (ReplayFast.packedGroup 2 0x6d1062001c001803b00120004889880d011600140058013004a0054213954d01020042005c0050019000603c8005001e002c0004015809a3e92009c04d1f310036006804d1f3d00460268fac80030134000400f800a00ba005c6a500ad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33878 : (runProg 6 (evenMask 217) (s33878,get4 s33878 0) p33878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h80 h85 h94 h102 h104 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z4408,Z883,Z883⟩,⟨Z1606,Z5751,Z1606,Z1606⟩,⟨Z2636,(R (R Z6897 u52 52) u116 116),Z2636,Z2636⟩⟩,⟨⟨Z189,Z3615,Z189,Z189⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4676,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z6129,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2839,Z7128,Z2839,Z2839⟩⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,⟨Z1236,(R Z4857 u8 8),Z1236,Z1236⟩,⟨(R u108 Z2158 108),(R (R Z6553 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2980 121),Z7314,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z680,Z4116,Z680,Z680⟩,⟨(R u91 Z1422 91),(R Z5251 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2377 u102 102) u112 112),Z6746,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3219,Z7673,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z4480,Z924,Z924⟩,⟨(R u80 Z1652 80),Z5890,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u101 Z2734 101),Z6954,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3660,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u85 Z1131 85),(R Z4752 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1970 37),(R (R Z6217 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u104 Z2893 104),Z7170,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z510,Z3875,Z510,Z510⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4888 u8 8) u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2252 108),(R (R Z6657 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7359,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u80 Z712 80),Z4188,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5398 u112 112),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2427,Z6774,Z2427,Z2427⟩,⟨Z3263,Z7756,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z970 91),Z4548,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1759 u102 102),Z5989,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2774 u38 38),(R (R Z7005 u52 52) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z352 u69 69),Z3745,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1178 85),(R Z4776 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 Z2056 104),(R (R Z6278 u52 52) u116 116),(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R u121 Z2932 121),Z7212,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z586 u16 16),(R Z3988 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u94 Z1352 94),Z5076,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u37 Z2278 37),(R (R Z6694 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3142 121),Z7502,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4275,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u94 Z1539 94),Z5479,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u57 Z2503 57),Z6823,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3279,(R (R Z7791 u52 52) u116 116),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1014 u52 52),Z4612,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1817,Z6018,Z1817,Z1817⟩,⟨(R Z2805 u102 102),Z7044,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3786,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1208,(R (R Z4806 u8 8) u112 112),Z1208,Z1208⟩,⟨Z2124,Z6390,Z2124,Z2124⟩,⟨(R u57 Z2948 57),Z7263,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,Z4052,Z618,Z618⟩,⟨(R u91 Z1387 91),(R Z5141 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,Z6721,Z2329,Z2329⟩,⟨(R u94 Z3188 94),Z7555,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u80 Z815 80),Z4340,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u27 Z1560 27),Z5589,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,Z6869,Z2585,Z2585⟩,⟨Z3305,Z7846,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3357,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z892,Z4424,Z892,Z892⟩,⟨(R (R Z1630 u16 16) u30 30),Z5785,(R (R Z1630 u16 16) u30 30),(R (R Z1630 u16 16) u30 30)⟩,⟨(R Z2644 u116 116),Z6911,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z193,Z3620,Z193,Z193⟩,⟨Z1108,Z4692,Z1108,Z1108⟩,⟨(R u37 Z1883 37),(R (R Z6156 u52 52) u116 116),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2855,Z7136,Z2855,Z2855⟩⟩,⟨⟨Z483,Z3854,Z483,Z483⟩,⟨Z1244,(R (R Z4869 u8 8) u112 112),Z1244,Z1244⟩,⟨Z2168,Z6558,Z2168,Z2168⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7318,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z698 80),Z4136,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1427 91),(R Z5320 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,Z6754,Z2382,Z2382⟩,⟨Z3236,Z7677,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,Z4496,Z932,Z932⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5956,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6973,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z317,Z3666,Z317,Z317⟩,⟨(R u94 Z1136 94),(R Z4758 u8 8),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1974 37),Z6221,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u104 Z2901 104),Z7176,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u27 Z531 27),Z3881,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4902 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2259 108),Z6662,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3105,Z7369,Z3105,Z3105⟩⟩,⟨⟨(R u94 Z717 94),Z4216,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u85 Z1493 85),(R Z5402 u112 112),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2432 u112 112),Z6778,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3267,Z7761,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3477,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z979 91),(R Z4564 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1763 u102 102),Z5995,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2779 u38 38),Z7024,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u80 Z384 80),Z3754,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u85 Z1187 85),(R Z4782 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R u104 (R Z2061 u102 102) 104) u112 112),Z6291,(R (R u104 (R Z2061 u102 102) 104) u112 112),(R (R u104 (R Z2061 u102 102) 104) u112 112)⟩,⟨(R u121 Z2936 121),Z7233,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4000 u8 8),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1368 27),Z5086,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2290 37),(R (R Z6698 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3155,(R (R Z7508 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u80 Z760 80),(R Z4287 u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u94 Z1543 94),(R Z5492 u112 112),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u121 Z2529 121),Z6827,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3283,Z7796,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3570,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,Z4628,Z1027,Z1027⟩,⟨(R (R Z1840 u40 40) u44 44),Z6026,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2813,Z7056,Z2813,Z2813⟩⟩,⟨⟨(R u1 Z411 1),Z3810,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1219,(R Z4811 u8 8),Z1219,Z1219⟩,⟨Z2136,Z6456,Z2136,Z2136⟩,⟨(R u57 Z2952 57),Z7281,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z643,Z4068,Z643,Z643⟩,⟨(R u91 Z1393 91),(R Z5172 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2339,(R (R Z6727 u52 52) u116 116),Z2339,Z2339⟩,⟨Z3195,Z7559,Z3195,Z3195⟩⟩,⟨⟨(R (R u80 Z825 80) u112 112),Z4356,(R (R u80 Z825 80) u112 112),(R (R u80 Z825 80) u112 112)⟩,⟨(R u27 Z1571 27),Z5596,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2589 u116 116),Z6873,(R Z2589 u116 116),(R Z2589 u116 116)⟩,(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z901,(R Z4444 u112 112),Z901,Z901⟩,⟨(R u80 Z1642 80),(R Z5847 u112 112),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u37 Z2703 37),Z6922,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z247,Z3637,Z247,Z247⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4708,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 Z1895 101),Z6177,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2861,Z7144,Z2861,Z2861⟩⟩,⟨⟨Z498,Z3861,Z498,Z498⟩,⟨Z1248,(R Z4880 u8 8),Z1248,Z1248⟩,⟨(R Z2193 u44 44),Z6568,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7337,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u94 Z703 94),Z4152,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1446,(R Z5366 u112 112),Z1446,Z1446⟩,⟨Z2392,Z6761,Z2392,Z2392⟩,⟨Z3246,(R (R Z7683 u52 52) u116 116),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z4516,Z936,Z936⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5962,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2754,Z6981,Z2754,Z2754⟩⟩,⟨⟨(R Z324 u8 8),Z3713,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1148,(R Z4762 u8 8),Z1148,Z1148⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6230,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2917 57),Z7183,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z548 91),Z3891,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1329 u30 30),Z4967,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2269 108),(R (R Z6675 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3112 57),(R (R Z7388 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z739,Z4232,Z739,Z739⟩,⟨(R u94 Z1530 94),Z5417,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6800,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3271,Z7766,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z87,Z3508,Z87,Z87⟩,⟨Z989,Z4580,Z989,Z989⟩,⟨Z1775,Z6010,Z1775,Z1775⟩,⟨Z2788,Z7029,Z2788,Z2788⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3762,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1193,(R Z4793 u8 8),Z1193,Z1193⟩,⟨(R u121 Z2096 121),Z6378,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),Z7251,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4020 u8 8),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1378 91),Z5101,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),Z6708,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3175,(R (R Z7527 u52 52) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z776,Z4304,Z776,Z776⟩,⟨(R u94 Z1548 94),Z5498,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2558,(R (R Z6844 u52 52) u116 116),Z2558,Z2558⟩,⟨Z3291,(R (R Z7837 u52 52) u116 116),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z141,Z3577,Z141,Z141⟩,⟨(R Z1039 u116 116),Z4644,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6064,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2824,(R (R Z7091 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),Z3817,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1227 u8 8),(R Z4837 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2144 108),(R (R Z6477 u52 52) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2956 57),(R (R Z7287 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4084,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1398 27),Z5181,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2348,Z6732,Z2348,Z2348⟩,⟨(R u94 Z3199 94),Z7564,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R (R u80 Z829 80) u112 112),Z4372,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨(R u91 Z1585 91),Z5705,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2593 u116 116),Z6877,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z4464,Z908,Z908⟩,⟨(R u94 Z1647 94),(R Z5852 u112 112),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u37 Z2714 37),Z6931,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z272 u38 38),Z3644,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1127 85),Z4724,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1901 101),Z6196,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2884 u40 40) u52 52),Z7164,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨Z506,Z3866,Z506,Z506⟩,⟨Z1253,(R (R Z4884 u8 8) u112 112),Z1253,Z1253⟩,⟨(R u108 Z2203 108),(R (R Z6586 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3052,Z7353,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z708 80),Z4168,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1470 u30 30),Z5388,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2403,Z6767,Z2403,Z2403⟩,⟨Z3258,(R (R Z7737 u52 52) u116 116),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3445,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z947 27),Z4532,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R Z1734 u38 38),Z5973,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2764,(R (R Z6997 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R Z347 u69 69),Z3721,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1167,(R Z4767 u8 8),Z1167,Z1167⟩,⟨(R u101 Z1998 101),Z6257,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2927 57),Z7187,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z560,Z3950,Z560,Z560⟩,⟨(R u94 Z1345 94),Z4997,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2273 108),(R (R Z6690 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3132 121),(R (R Z7393 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4256,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u94 Z1535 94),Z5442,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u57 Z2490 57),Z6804,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3275,Z7785,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3545,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1001,(R Z4596 u112 112),Z1001,Z1001⟩,⟨Z1791,(R (R Z6014 u52 52) u116 116),Z1791,Z1791⟩,⟨(R Z2800 u102 102),(R (R Z7033 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u80 Z393 80),Z3776,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1202,(R Z4802 u8 8),Z1202,Z1202⟩,⟨(R u121 Z2109 121),(R (R Z6385 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2944 121),Z7256,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4036 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1382 91),(R Z5131 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),Z6714,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3183 u30 30),(R (R Z7535 u52 52) u116 116),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u80 Z808 80),Z4320,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u94 Z1552 94),Z5526,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2573,Z6851,Z2573,Z2573⟩,⟨Z3297,Z7841,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3593,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1077 85),(R Z4660 u112 112),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 Z1857 104),(R (R Z6086 u52 52) u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2830,Z7113,Z2830,Z2830⟩⟩,⟨⟨Z460,Z3823,Z460,Z460⟩,⟨Z1231,(R Z4846 u8 8),Z1231,Z1231⟩,⟨(R u108 Z2154 108),Z6484,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2976 121),Z7291,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4100,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1402 27),Z5214,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2354 u38 38),Z6739,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u94 Z3203 94),(R (R Z7648 u52 52) u116 116),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4392,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1592 91),(R Z5737 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2616 u52 52),Z6881,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z4412,Z884,Z884⟩,⟨Z1615,Z5752,Z1615,Z1615⟩,⟨Z2639,Z6905,Z2639,Z2639⟩⟩,⟨⟨Z190,Z3616,Z190,Z190⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4680,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z6148,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2840,Z7132,Z2840,Z2840⟩⟩,⟨⟨Z475,Z3835,Z475,Z475⟩,⟨Z1237,(R Z4858 u8 8),Z1237,Z1237⟩,⟨(R u108 Z2159 108),(R (R Z6554 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2981 121),Z7315,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z689,Z4120,Z689,Z689⟩,⟨(R u91 Z1423 91),Z5253,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2379 u102 102) u112 112),Z6747,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3232,(R (R Z7674 u52 52) u116 116),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z927,Z4484,Z927,Z927⟩,⟨Z1659,Z5918,Z1659,Z1659⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6955 u52 52) u116 116),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3661,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u94 Z1132 94),(R Z4753 u8 8),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1971 37),(R (R Z6218 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u104 Z2895 104),Z7171,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z511,Z3876,Z511,Z511⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4891 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2253 108),(R (R Z6658 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3090 108),Z7360,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u94 (R u80 Z713 80) 94),Z4192,(R u94 (R u80 Z713 80) 94),(R u94 (R u80 Z713 80) 94)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z5399 u112 112),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R Z2429 u112 112),(R (R Z6775 u52 52) u116 116),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3264,Z7758,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z971 91),Z4552,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1760 u102 102),Z5991,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2776 u38 38),Z7006,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u80 Z381 80),Z3746,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1180,(R (R Z4777 u8 8) u112 112),Z1180,Z1180⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u112 112),(R (R Z6280 u52 52) u116 116),(R (R u104 (R Z2058 u102 102) 104) u112 112),(R (R u104 (R Z2058 u102 102) 104) u112 112)⟩,⟨(R u121 Z2933 121),Z7213,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z3991 u8 8),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1357,Z5079,Z1357,Z1357⟩,⟨(R u37 Z2281 37),(R (R Z6695 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3143 121),Z7503,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4276,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u94 Z1540 94),(R Z5481 u112 112),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u121 Z2516 121),Z6824,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3280,(R (R Z7792 u52 52) u116 116),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,Z4616,Z1016,Z1016⟩,⟨Z1818,Z6019,Z1818,Z1818⟩,⟨Z2806,(R (R Z7049 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u104 Z398 104),Z3787,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1210,(R Z4807 u8 8),Z1210,Z1210⟩,⟨Z2126,Z6392,Z2126,Z2126⟩,⟨(R u57 Z2949 57),Z7264,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z621,Z4056,Z621,Z621⟩,⟨(R u91 Z1389 91),Z5145,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2332,Z6722,Z2332,Z2332⟩,⟨Z3192,Z7556,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z817 80),(R Z4344 u112 112),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u27 Z1565 27),(R Z5591 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2586,(R (R Z6870 u52 52) u116 116),Z2586,Z2586⟩,⟨Z3308,(R (R Z7849 u52 52) u116 116),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3359,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z894,Z4428,Z894,Z894⟩,⟨(R Z1631 u16 16),(R Z5796 u112 112),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2645 u116 116),(R (R Z6913 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3632,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1111,Z4696,Z1111,Z1111⟩,⟨(R u37 Z1885 37),Z6160,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2856,Z7139,Z2856,Z2856⟩⟩,⟨⟨Z484,Z3858,Z484,Z484⟩,⟨Z1245,(R Z4873 u8 8),Z1245,Z1245⟩,⟨Z2170,Z6560,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7319,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4140,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1428 91),Z5324,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2383,Z6755,Z2383,Z2383⟩,⟨Z3239,(R (R Z7678 u52 52) u116 116),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z933,Z4500,Z933,Z933⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5958,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6976,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3668,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u94 Z1139 94),(R Z4759 u8 8),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6222,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u104 Z2905 104),Z7178,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u91 Z541 91),Z3882,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4903 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2263 108),Z6664,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3106 57),(R (R Z7384 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z724,Z4220,Z724,Z724⟩,⟨(R u94 Z1527 94),Z5406,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2433 u112 112),Z6794,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3268,(R (R Z7763 u52 52) u116 116),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3483,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),Z4568,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,Z6005,Z1765,Z1765⟩,⟨Z2780,Z7025,Z2780,Z2780⟩⟩,⟨⟨Z385,Z3756,Z385,Z385⟩,⟨(R u85 Z1188 85),(R Z4783 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u112 112),Z6362,(R (R u104 (R Z2063 u102 102) 104) u112 112),(R (R u104 (R Z2063 u102 102) 104) u112 112)⟩,⟨(R u121 Z2937 121),(R (R Z7234 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4004 u8 8),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1371 27),Z5093,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2291 37),(R (R Z6699 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3158,Z7510,Z3158,Z3158⟩⟩,⟨⟨Z765,(R Z4288 u112 112),Z765,Z765⟩,⟨(R u94 Z1544 94),(R Z5493 u112 112),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2537,Z6839,Z2537,Z2537⟩,⟨Z3284,(R (R Z7833 u52 52) u116 116),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,Z4632,Z1029,Z1029⟩,⟨(R u104 Z1845 104),Z6028,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2815,(R (R Z7064 u52 52) u116 116),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z434 65),Z3811,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1224 u8 8),(R Z4812 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2137,Z6472,Z2137,Z2137⟩,⟨(R u57 Z2953 57),Z7282,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z644,Z4072,Z644,Z644⟩,⟨Z1394,(R Z5175 u112 112),Z1394,Z1394⟩,⟨Z2341,Z6729,Z2341,Z2341⟩,⟨Z3196,(R (R Z7561 u52 52) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4360,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u27 Z1572 27),Z5674,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2590 u116 116),(R (R Z6874 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,Z4448,Z904,Z904⟩,⟨(R u94 Z1643 94),(R Z5849 u112 112),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u37 Z2706 37),Z6923,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3639,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1124 85),Z4712,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1896 101),Z6178,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2863,(R (R Z7159 u52 52) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z499,Z3862,Z499,Z499⟩,⟨Z1250,(R Z4881 u8 8),Z1250,Z1250⟩,⟨(R u108 Z2197 108),Z6577,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7339 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z704,Z4156,Z704,Z704⟩,⟨Z1447,Z5371,Z1447,Z1447⟩,⟨Z2394,Z6762,Z2394,Z2394⟩,⟨Z3247,(R (R Z7684 u52 52) u116 116),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3439,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z938 27),Z4520,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5963,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2758,Z6992,Z2758,Z2758⟩⟩,⟨⟨Z326,Z3716,Z326,Z326⟩,⟨Z1154,(R Z4763 u8 8),Z1154,Z1154⟩,⟨(R u101 Z1995 101),Z6237,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2923 57),(R (R Z7184 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z554 91),Z3914,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1330 u30 30),Z4979,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z6676 u52 52) u116 116),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u57 Z3117 57),Z7389,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z742,Z4244,Z742,Z742⟩,⟨(R u94 Z1532 94),Z5425,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6801,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3272,Z7782,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z88,Z3509,Z88,Z88⟩,⟨Z990,Z4584,Z990,Z990⟩,⟨Z1786,Z6011,Z1786,Z1786⟩,⟨Z2790,Z7030,Z2790,Z2790⟩⟩,⟨⟨(R u104 Z389 104),Z3763,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1194,(R Z4797 u8 8),Z1194,Z1194⟩,⟨(R u121 Z2100 121),Z6379,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2941 121),(R (R Z7253 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R Z4024 u8 8) u112 112),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1379 91),Z5103,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z6710,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3180 u30 30),Z7528,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u80 Z804 80),Z4308,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u94 Z1549 94),Z5503,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2560,Z6845,Z2560,Z2560⟩,⟨Z3292,(R (R Z7838 u52 52) u116 116),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z161,Z3579,Z161,Z161⟩,⟨(R Z1040 u116 116),Z4648,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u104 Z1851 104),Z6066,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2825,Z7092,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z450 65),Z3818,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1228,(R Z4841 u8 8),Z1228,Z1228⟩,⟨(R u108 Z2145 108),(R (R Z6478 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2973 121),(R (R Z7288 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4088,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1399 27),Z5190,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2350 u38 38),Z6734,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u94 Z3200 94),Z7565,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z830,Z4380,Z830,Z830⟩,⟨(R u91 Z1586 91),(R Z5734 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,(R (R Z6878 u52 52) u116 116),Z2594,Z2594⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z4468,Z909,Z909⟩,⟨(R u94 (R u80 Z1648 80) 94),Z5870,(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,⟨(R Z2722 u21 21),Z6949,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z287,Z3645,Z287,Z287⟩,⟨(R u85 Z1128 85),Z4728,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6197,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2887,(R (R Z7167 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨Z507,Z3868,Z507,Z507⟩,⟨Z1254,(R (R Z4885 u8 8) u112 112),Z1254,Z1254⟩,⟨(R u108 Z2205 108),(R (R Z6588 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7356,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z4176,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,⟨(R (R Z1472 u21 21) u30 30),Z5389,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2406,Z6769,Z2406,Z2406⟩,⟨Z3259,Z7738,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3446,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z951 27),Z4536,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1735 u38 38),Z5974,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2766,Z6998,Z2766,Z2766⟩⟩,⟨⟨(R Z348 u69 69),Z3722,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1175 85),(R Z4768 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1999 101),Z6270,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2929 57),Z7203,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z565,(R Z3979 u8 8),Z565,Z565⟩,⟨Z1347,Z4999,Z1347,Z1347⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z6691 u52 52) u116 116),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u121 Z3136 121),(R (R Z7394 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4264,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u94 Z1536 94),Z5458,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u57 Z2493 57),Z6805,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3276,Z7786,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1006,Z4600,Z1006,Z1006⟩,⟨Z1812,(R (R Z6015 u52 52) u116 116),Z1812,Z1812⟩,⟨(R Z2802 u102 102),Z7035,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3778,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1203,(R Z4803 u8 8),Z1203,Z1203⟩,⟨Z2112,(R (R Z6386 u52 52) u116 116),Z2112,Z2112⟩,⟨(R u121 Z2945 121),Z7259,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4040 u8 8),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1383 91),Z5133,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),Z6715,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3184 u30 30),Z7536,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u80 Z809 80),Z4328,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u27 Z1554 27),Z5529,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2574,(R (R Z6852 u52 52) u116 116),Z2574,Z2574⟩,⟨Z3299,(R (R Z7843 u52 52) u116 116),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z186,Z3595,Z186,Z186⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4664 u112 112),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z1859 108),(R (R Z6088 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2831,(R (R Z7114 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨Z462,Z3824,Z462,Z462⟩,⟨Z1232,(R Z4847 u8 8),Z1232,Z1232⟩,⟨(R u108 Z2155 108),Z6487,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2977 121),Z7292,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z671,Z4104,Z671,Z671⟩,⟨(R u27 Z1403 27),(R Z5215 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2355 u38 38),Z6743,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u94 Z3204 94),Z7650,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4396 u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),Z5747,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2618 u52 52),Z6882,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z885,Z4416,Z885,Z885⟩,⟨(R Z1628 u30 30),Z5767,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2641 u116 116),Z6907,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z191,Z3618,Z191,Z191⟩,⟨Z1095,Z4684,Z1095,Z1095⟩,⟨(R u37 Z1881 37),(R (R Z6153 u52 52) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2841,(R (R Z7133 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨Z478,Z3839,Z478,Z478⟩,⟨Z1239,(R (R Z4861 u8 8) u112 112),Z1239,Z1239⟩,⟨Z2161,(R (R Z6555 u52 52) u116 116),Z2161,Z2161⟩,⟨(R u121 Z2982 121),(R (R Z7316 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4124,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u91 Z1424 91),Z5255,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2380 u102 102),Z6750,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3233,Z7675,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3412,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z930,(R Z4488 u112 112),Z930,Z930⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5938 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),Z6958,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3663,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1133,(R Z4754 u8 8),Z1133,Z1133⟩,⟨(R u37 Z1972 37),(R (R Z6219 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u104 Z2899 104),Z7172,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u27 Z518 27),Z3879,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4892 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2257 108),(R (R Z6659 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u108 Z3097 108),(R (R Z7366 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z715,Z4200,Z715,Z715⟩,⟨(R u94 Z1483 94),(R Z5400 u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2430 u112 112),Z6776,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3265,(R (R Z7759 u52 52) u116 116),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z973 91),Z4556,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1761 u102 102),Z5992,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2777 u38 38),Z7007,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z382,Z3749,Z382,Z382⟩,⟨Z1182,(R Z4778 u8 8),Z1182,Z1182⟩,⟨(R (R u104 (R Z2059 u102 102) 104) u112 112),Z6282,(R (R u104 (R Z2059 u102 102) 104) u112 112),(R (R u104 (R Z2059 u102 102) 104) u112 112)⟩,⟨(R u121 Z2934 121),Z7228,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z3992 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1363 27),(R Z5081 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2284 37),(R (R Z6696 u52 52) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3144 121),Z7506,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4280,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u94 Z1541 94),Z5487,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u121 Z2523 121),(R (R Z6825 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3281,(R (R Z7793 u52 52) u116 116),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3568,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,Z4620,Z1018,Z1018⟩,⟨Z1822,Z6020,Z1822,Z1822⟩,⟨Z2810,Z7050,Z2810,Z2810⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z3789,(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨Z1212,(R Z4808 u8 8),Z1212,Z1212⟩,⟨Z2134,Z6400,Z2134,Z2134⟩,⟨(R u57 Z2950 57),(R (R Z7279 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z640,Z4060,Z640,Z640⟩,⟨(R u91 Z1390 91),Z5147,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2335,Z6725,Z2335,Z2335⟩,⟨(R u94 Z3193 94),(R (R Z7557 u52 52) u116 116),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u80 Z820 80),Z4348,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u27 Z1566 27),Z5593,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2587,Z6871,Z2587,Z2587⟩,⟨(R Z3311 u112 112),(R (R Z7850 u52 52) u116 116),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,Z4432,Z896,Z896⟩,⟨(R (R Z1632 u16 16) u30 30),Z5805,(R (R Z1632 u16 16) u30 30),(R (R Z1632 u16 16) u30 30)⟩,⟨Z2646,Z6916,Z2646,Z2646⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3633,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1114,Z4700,Z1114,Z1114⟩,⟨(R (R u37 Z1888 37) u38 38),Z6168,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2858,(R (R Z7141 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z485,Z3859,Z485,Z485⟩,⟨Z1246,(R Z4874 u8 8),Z1246,Z1246⟩,⟨Z2181,Z6564,Z2181,Z2181⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7333,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u94 (R u80 Z700 80) 94),Z4144,(R u94 (R u80 Z700 80) 94),(R u94 (R u80 Z700 80) 94)⟩,⟨(R u91 Z1429 91),Z5325,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,Z6759,Z2388,Z2388⟩,⟨Z3240,Z7679,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,Z4504,Z934,Z934⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5960,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6978 u52 52) u116 116),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3670,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1140,(R Z4760 u8 8),Z1140,Z1140⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6224,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R Z2907 u116 116),Z7179,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3886,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,Z4909,Z1307,Z1307⟩,⟨(R u108 Z2264 108),(R (R Z6673 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3110 57),Z7385,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z735,Z4224,Z735,Z735⟩,⟨(R u94 Z1528 94),Z5414,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2438,Z6796,Z2438,Z2438⟩,⟨Z3269,(R (R Z7764 u52 52) u116 116),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z982 91),Z4572,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1771,Z6007,Z1771,Z1771⟩,⟨Z2781,Z7026,Z2781,Z2781⟩⟩,⟨⟨(R u104 Z386 104),Z3758,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u85 Z1189 85),(R Z4791 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u57 Z2067 57),Z6364,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2938 121),Z7235,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4008 u8 8),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1374 27),(R Z5095 u112 112),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2304 101),(R (R Z6700 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3166,Z7525,Z3166,Z3166⟩⟩,⟨⟨Z768,Z4292,Z768,Z768⟩,⟨(R u94 Z1546 94),Z5494,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2541,Z6842,Z2541,Z2541⟩,⟨Z3285,Z7834,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1037 u116 116),Z4636,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 Z1846 108),Z6046,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2817,Z7065,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z437 65),Z3813,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1225 u8 8),(R Z4827 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2140 u44 44),Z6473,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2954 57),(R (R Z7283 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z647,Z4076,Z647,Z647⟩,⟨(R u27 Z1395 27),(R Z5176 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2342,Z6730,Z2342,Z2342⟩,⟨(R u94 Z3197 94),(R (R Z7562 u52 52) u116 116),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R (R u80 Z827 80) u112 112),Z4364,(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨(R u91 Z1580 91),Z5675,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2591 u116 116),Z6875,(R Z2591 u116 116),(R Z2591 u116 116)⟩,(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z4456,Z905,Z905⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z5850 u112 112),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,⟨(R u37 Z2708 37),Z6926,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3641,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1125 85),Z4716,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1898 101),Z6179,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2868,Z7162,Z2868,Z2868⟩⟩,⟨⟨Z501,Z3863,Z501,Z501⟩,⟨Z1251,(R Z4882 u8 8),Z1251,Z1251⟩,⟨(R u108 Z2198 108),Z6579,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7340,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u94 Z705 94),Z4160,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z5383 u112 112),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2398,Z6763,Z2398,Z2398⟩,⟨Z3251,Z7685,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3441,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z941 27),Z4524,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨Z2760,Z6995,Z2760,Z2760⟩⟩,⟨⟨Z334,Z3718,Z334,Z334⟩,⟨Z1156,(R Z4765 u8 8),Z1156,Z1156⟩,⟨(R u101 Z1996 101),Z6245,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2924 57),Z7185,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z557 91),Z3926,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1331,Z4993,Z1331,Z1331⟩,⟨(R (R u108 Z2271 108) u112 112),Z6688,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u57 Z3118 57),Z7390,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4248,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u94 Z1533 94),(R Z5436 u112 112),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R Z6802 u52 52) u116 116),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3273,(R (R Z7783 u52 52) u116 116),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3510,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,Z4588,Z995,Z995⟩,⟨Z1787,Z6012,Z1787,Z1787⟩,⟨Z2792,(R (R Z7031 u52 52) u116 116),Z2792,Z2792⟩⟩,⟨⟨(R u80 Z390 80),Z3764,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1199,(R Z4798 u8 8),Z1199,Z1199⟩,⟨(R u121 Z2102 121),Z6382,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),Z7254,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z605,(R Z4028 u8 8),Z605,Z605⟩,⟨(R u91 Z1380 91),Z5115,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),Z6712,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3181 u30 30),Z7529,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u80 Z805 80),Z4311,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u94 Z1550 94),Z5505,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2563 u52 52),Z6846,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3294,(R (R Z7839 u52 52) u116 116),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3589,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1041 u116 116),(R Z4652 u112 112),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z1853 108),Z6068,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2827,Z7094,Z2827,Z2827⟩⟩,⟨⟨Z455,Z3820,Z455,Z455⟩,⟨Z1229,(R (R Z4842 u8 8) u112 112),Z1229,Z1229⟩,⟨(R u108 Z2147 108),(R (R Z6479 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2974 121),(R (R Z7289 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4092,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1400 27),Z5191,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2351 u38 38),Z6736,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3201,Z7646,Z3201,Z3201⟩⟩,⟨⟨(R Z852 u21 21),Z4384,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1590 91),(R Z5735 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2606,(R (R Z6879 u52 52) u116 116),Z2606,Z2606⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,Z4472,Z920,Z920⟩,⟨(R u80 Z1649 80),Z5872,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u101 Z2729 101),Z6950,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3651,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z4732,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨Z1958,Z6213,Z1958,Z1958⟩,⟨(R u104 Z2888 104),(R (R Z7168 u52 52) u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z508,Z3873,Z508,Z508⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4886 u8 8) u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z6596,Z2222,Z2222⟩,⟨(R Z3074 u52 52),Z7357,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u80 Z710 80),Z4180,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5393,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2420,Z6770,Z2420,Z2420⟩,⟨Z3260,Z7754,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3449,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z954 27),Z4540,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1737 u38 38),Z5976,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2768,Z6999,Z2768,Z2768⟩⟩,⟨⟨(R Z349 u69 69),Z3724,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1176 85),(R Z4769 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2000 101),Z6272,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2930 121),Z7205,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z567,(R Z3980 u8 8),Z567,Z567⟩,⟨(R u94 Z1350 94),Z5000,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z6692 u52 52) u116 116),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u121 Z3137 121),Z7395,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4268,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u94 Z1537 94),Z5460,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u57 Z2497 57),Z6819,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3277,(R (R Z7787 u52 52) u116 116),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1011 u52 52),Z4604,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1813,(R (R Z6016 u52 52) u116 116),Z1813,Z1813⟩,⟨(R Z2803 u102 102),Z7041,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u104 Z395 104),Z3780,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1205,(R Z4804 u8 8),Z1205,Z1205⟩,⟨Z2117,(R (R Z6387 u52 52) u116 116),Z2117,Z2117⟩,⟨Z2946,(R (R Z7261 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4044 u8 8),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u91 Z1384 91),Z5135,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),Z6717,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3186,(R (R Z7553 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u80 Z811 80),Z4332,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u27 Z1558 27),Z5533,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2577,Z6853,Z2577,Z2577⟩,⟨Z3301,(R (R Z7844 u52 52) u116 116),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z187,Z3613,Z187,Z187⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4668 u112 112),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6113,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2834,Z7115,Z2834,Z2834⟩⟩,⟨⟨Z463,Z3828,Z463,Z463⟩,⟨Z1233,(R (R Z4852 u8 8) u112 112),Z1233,Z1233⟩,⟨(R u108 Z2156 108),Z6550,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2978 121),Z7308,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z676,Z4108,Z676,Z676⟩,⟨(R u27 Z1404 27),Z5221,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2365,(R (R Z6744 u52 52) u116 116),Z2365,Z2365⟩,⟨Z3205,Z7655,Z3205,Z3205⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4400,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1597 91),Z5749,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,Z6883,Z2632,Z2632⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z887,Z4420,Z887,Z887⟩,⟨(R (R Z1629 u16 16) u30 30),(R Z5773 u112 112),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨(R Z2642 u116 116),Z6908,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z192,Z3619,Z192,Z192⟩,⟨Z1107,Z4688,Z1107,Z1107⟩,⟨(R u37 Z1882 37),(R (R Z6154 u52 52) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2853,Z7134,Z2853,Z2853⟩⟩,⟨⟨Z481,Z3840,Z481,Z481⟩,⟨Z1243,(R Z4866 u8 8),Z1243,Z1243⟩,⟨Z2162,(R (R Z6556 u52 52) u116 116),Z2162,Z2162⟩,⟨Z2998,Z7317,Z2998,Z2998⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4132,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u91 Z1425 91),Z5256,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2381 u102 102) u112 112),Z6752,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3234,Z7676,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z35,Z3415,Z35,Z35⟩,⟨Z931,Z4492,Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5954,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),Z6972,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z300,Z3665,Z300,Z300⟩,⟨Z1134,(R Z4756 u8 8),Z1134,Z1134⟩,⟨(R u37 Z1973 37),(R (R Z6220 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2900,Z7174,Z2900,Z2900⟩⟩,⟨⟨(R u27 Z522 27),Z3880,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4901 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2258 108),(R (R Z6660 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z3100 u116 116),Z7367,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u94 Z716 94),Z4204,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u85 Z1487 85),(R Z5401 u112 112),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2431 u112 112),Z6777,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3266,Z7760,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z977 91),Z4560,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1762,Z5993,Z1762,Z1762⟩,⟨(R Z2778 u38 38),(R (R Z7023 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u104 Z383 104),Z3750,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u85 Z1186 85),(R Z4781 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 (R Z2060 u102 102) 104),Z6287,(R u104 (R Z2060 u102 102) 104),(R u104 (R Z2060 u102 102) 104)⟩,⟨(R u121 Z2935 121),Z7232,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z3996 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1364 27),Z5082,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2285 37),(R (R Z6697 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3150 121),Z7507,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4284,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u94 Z1542 94),(R Z5488 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u121 Z2525 121),Z6826,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3282,Z7795,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,(R Z4624 u112 112),Z1026,Z1026⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6024,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨Z2811,Z7052,Z2811,Z2811⟩⟩,⟨⟨Z406,Z3803,Z406,Z406⟩,⟨Z1214,(R Z4810 u8 8),Z1214,Z1214⟩,⟨Z2135,Z6454,Z2135,Z2135⟩,⟨(R u57 Z2951 57),Z7280,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z642,Z4064,Z642,Z642⟩,⟨(R u91 Z1391 91),Z5159,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2336,Z6726,Z2336,Z2336⟩,⟨(R u94 Z3194 94),Z7558,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u80 Z824 80),Z4352,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u27 Z1570 27),Z5595,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2588 u116 116),Z6872,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3312,(R (R Z7851 u52 52) u116 116),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z898,Z4436,Z898,Z898⟩,⟨(R u94 (R u80 Z1635 80) 94),(R Z5841 u112 112),(R u94 (R u80 Z1635 80) 94),(R u94 (R u80 Z1635 80) 94)⟩,⟨Z2700,Z6920,Z2700,Z2700⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3635,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1122 85),Z4704,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1894 101),Z6169,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2859,Z7142,Z2859,Z2859⟩⟩,⟨⟨Z497,Z3860,Z497,Z497⟩,⟨Z1247,(R (R Z4876 u8 8) u112 112),Z1247,Z1247⟩,⟨Z2188,Z6566,Z2188,Z2188⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7334,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4148,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1430 91),Z5326,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,(R (R Z6760 u52 52) u116 116),Z2389,Z2389⟩,⟨Z3245,(R (R Z7682 u52 52) u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,Z4508,Z935,Z935⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5961,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2753,Z6979,Z2753,Z2753⟩⟩,⟨⟨(R Z323 u8 8),Z3708,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u94 Z1141 94),(R (R Z4761 u8 8) u112 112),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6229,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2915 57),Z7182,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z546 91),Z3890,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1321,Z4925,Z1321,Z1321⟩,⟨(R u108 Z2265 108),(R (R Z6674 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3111 57),Z7387,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z738,(R Z4228 u112 112),Z738,Z738⟩,⟨(R u94 Z1529 94),Z5415,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2456 u40 40) u44 44),Z6797,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3270,(R (R Z7765 u52 52) u116 116),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z985,Z4576,Z985,Z985⟩,⟨Z1773,Z6009,Z1773,Z1773⟩,⟨Z2784,(R (R Z7027 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨(R u80 Z387 80),Z3760,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u85 Z1190 85),(R (R Z4792 u8 8) u112 112),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2093 121),Z6377,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),Z7236,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4016 u8 8),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u27 Z1377 27),Z5100,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),Z6703,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3172,Z7526,Z3172,Z3172⟩⟩,⟨⟨Z770,Z4300,Z770,Z770⟩,⟨(R u94 Z1547 94),Z5496,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2547,Z6843,Z2547,Z2547⟩,⟨Z3288,Z7836,Z3288,Z3288⟩⟩⟩,⟨⟨⟨Z139,Z3575,Z139,Z139⟩,⟨(R Z1038 u116 116),Z4640,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1848,Z6062,Z1848,Z1848⟩,⟨Z2819,Z7083,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z441 65),Z3816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1226 u8 8),(R Z4835 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2141 u44 44),Z6475,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2955 57),Z7284,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z660,Z4080,Z660,Z660⟩,⟨(R u27 Z1397 27),(R Z5177 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2345,Z6731,Z2345,Z2345⟩,⟨Z3198,(R (R Z7563 u52 52) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R (R u80 Z828 80) u112 112),Z4368,(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨(R u91 Z1584 91),Z5699,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2592,Z6876,Z2592,Z2592⟩,(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,Z4460,Z906,Z906⟩,⟨(R u94 (R u80 Z1646 80) 94),(R Z5851 u112 112),(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,⟨(R u37 Z2712 37),(R (R Z6928 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3642,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z4720,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u101 Z1899 101),Z6185,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2874,(R (R Z7163 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨Z504,Z3864,Z504,Z504⟩,⟨Z1252,(R (R Z4883 u8 8) u112 112),Z1252,Z1252⟩,⟨(R u108 Z2201 108),(R (R Z6585 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7341,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4164 u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5384,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2401,Z6765,Z2401,Z2401⟩,⟨Z3257,Z7686,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3443,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z945 27),(R Z4528 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1726,Z5968,Z1726,Z1726⟩,⟨Z2762,Z6996,Z2762,Z2762⟩⟩,⟨⟨Z343,Z3719,Z343,Z343⟩,⟨Z1158,(R Z4766 u8 8),Z1158,Z1158⟩,⟨(R u101 Z1997 101),Z6248,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2925 57),Z7186,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z558 91),Z3930,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1344 94),(R Z4995 u112 112),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z6689 u52 52) u116 116),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u57 Z3123 57),(R (R Z7392 u52 52) u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4252,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u94 Z1534 94),Z5440,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z6803,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3274,Z7784,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1000,Z4592,Z1000,Z1000⟩,⟨Z1788,(R (R Z6013 u52 52) u116 116),Z1788,Z1788⟩,⟨Z2794,(R (R Z7032 u52 52) u116 116),Z2794,Z2794⟩⟩,⟨⟨(R u104 Z392 104),Z3775,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1201,(R Z4801 u8 8),Z1201,Z1201⟩,⟨(R u121 Z2106 121),Z6384,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),Z7255,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4032 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1381 91),Z5129,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),Z6713,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3182 u30 30),Z7533,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u80 Z806 80),Z4312,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u94 Z1551 94),Z5523,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R Z2565 u52 52),Z6850,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3295,Z7840,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3591,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1070 85),(R Z4656 u112 112),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6080,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2829,Z7109,Z2829,Z2829⟩⟩,⟨⟨Z459,Z3822,Z459,Z459⟩,⟨Z1230,(R Z4843 u8 8),Z1230,Z1230⟩,⟨Z2150,(R (R Z6480 u52 52) u116 116),Z2150,Z2150⟩,⟨(R u121 Z2975 121),Z7290,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4096 u112 112),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1401 27),Z5192,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2353 u38 38),Z6738,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u94 Z3202 94),Z7647,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u65 Z859 65),Z4388,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),(R Z5736 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2613,(R (R Z6880 u52 52) u116 116),Z2613,Z2613⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z4476,Z922,Z922⟩,⟨(R u80 Z1651 80),Z5874,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u101 Z2732 101),Z6953,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3652,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z4751 u8 8),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u37 Z1969 37),Z6216,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2889,(R (R Z7169 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨Z509,Z3874,Z509,Z509⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4887 u8 8) u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2251 108),Z6600,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7358 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z4184,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨(R u94 Z1476 94),(R Z5397 u112 112),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2424,Z6773,Z2424,Z2424⟩,⟨Z3262,(R (R Z7755 u52 52) u116 116),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z967 91),Z4544,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1758,Z5984,Z1758,Z1758⟩,⟨Z2771,Z7003,Z2771,Z2771⟩⟩,⟨⟨(R Z350 u69 69),Z3742,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1177 85),(R Z4772 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u104 Z2047 104),(R (R Z6277 u52 52) u116 116),(R u104 Z2047 104),(R u104 Z2047 104)⟩,⟨(R u121 Z2931 121),(R (R Z7211 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z579,(R Z3984 u8 8),Z579,Z579⟩,⟨(R u94 Z1351 94),Z5061,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2276,(R (R Z6693 u52 52) u116 116),Z2276,Z2276⟩,⟨(R u121 Z3138 121),Z7397,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4272,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u94 Z1538 94),(R Z5474 u112 112),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u57 Z2499 57),Z6820,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3278,Z7789,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1013 u52 52),Z4608,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1814,Z6017,Z1814,Z1814⟩,⟨(R Z2804 u102 102),Z7043,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u80 Z396 80),Z3784,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1206,(R Z4805 u8 8),Z1206,Z1206⟩,⟨Z2122,(R (R Z6388 u52 52) u116 116),Z2122,Z2122⟩,⟨(R u57 Z2947 57),Z7262,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4048 u8 8),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1385 91),Z5136,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,Z6719,Z2325,Z2325⟩,⟨Z3187,Z7554,Z3187,Z3187⟩⟩,⟨⟨(R u80 Z814 80),Z4336,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u27 Z1559 27),(R Z5544 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2584,Z6855,Z2584,Z2584⟩,⟨Z3303,(R (R Z7845 u52 52) u116 116),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z188,Z3614,Z188,Z188⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4672 u112 112),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1878 37),Z6124,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2837,Z7116,Z2837,Z2837⟩⟩,⟨⟨Z471,Z3830,Z471,Z471⟩,⟨Z1234,(R Z4856 u8 8),Z1234,Z1234⟩,⟨(R u108 Z2157 108),Z6552,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2979 121),Z7311,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z678,Z4112,Z678,Z678⟩,⟨(R u91 Z1421 91),Z5235,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2376 u102 102) u112 112),Z6745,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3211,(R (R Z7656 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4404,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1598 91),Z5750,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2633,Z6895,Z2633,Z2633⟩,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33878 ok33878)
