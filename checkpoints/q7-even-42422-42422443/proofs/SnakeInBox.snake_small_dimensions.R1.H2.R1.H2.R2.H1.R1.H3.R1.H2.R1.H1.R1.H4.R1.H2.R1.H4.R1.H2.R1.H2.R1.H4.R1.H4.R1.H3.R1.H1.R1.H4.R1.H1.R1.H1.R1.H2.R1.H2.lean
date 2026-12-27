import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s18158 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 130855172161606) (lf 57349) (lf 57349)) (lf 106114751783085) (lf 59930162274341) (lf 3359091)) (node (node (lf 14161240211) (lf 8560226076996030562318) (lf 14161240211) (lf 14161240211)) (lf 1564735) (lf 139104127590573) (lf 1117002666804641864)) (node (node (lf 990879889489084564) (lf 8781713137456840015942) (lf 990879889489084564) (lf 990879889489084564)) (lf 876623) (lf 17249018089) (lf 1112503468176310308)) (node (lf 1384489) (lf 1117015867253227720) (lf 3162395) (lf 96767358402586))) (node (node (node (lf 1409392645) (lf 140752387571806) (lf 1409392645) (lf 1409392645)) (lf 134702322458773) (lf 131407277777123) (lf 9298023790048298139676)) (node (node (lf 10671562903) (lf 1044919782925107226) (lf 10671562903) (lf 10671562903)) (lf 70922862534689) (lf 62129856946225) (lf 9396215820)) (node (node (lf 122606352326807) (lf 1071984269427851368) (lf 122606352326807) (lf 122606352326807)) (lf 7449747535) (lf 141304224719069) (lf 1071984266676387944)) (node (lf 1342104577880981538) (lf 69825364451415) (lf 3408183) (lf 14765260832))) (node (node (node (lf 11208351879) (lf 8781370831999322030092) (lf 11208351879) (lf 11208351879)) (lf 2023575) (lf 66527500755017) (lf 900812291967615016)) (node (node (lf 828750302635278484) (lf 8781587015776552484896) (lf 828750302635278484) (lf 828750302635278484)) (lf 811075) (lf 2023669) (lf 2023484)) (node (lf 1008894837821505688) (lf 6107603027) (lf 140203773386943) (lf 14765096972)) (node (lf 26941055082509) (lf 70925010329633) (lf 3293511) (lf 11811651632))) (node (node (node (lf 2214715405) (lf 999920072951316492) (lf 2214715405) (lf 2214715405)) (lf 1531963) (lf 1117020816129425608) (lf 1008900882047959084)) (node (node (lf 18143888236557) (lf 1062958370958917692) (lf 18143888236557) (lf 18143888236557)) (lf 1035945575462789254) (lf 16980549861) (lf 16577790056)) (node (lf 88255274414894044026257412) (lf 14430134471) (lf 1157563659344150720) (lf 122055320911886)) (node (lf 7449485359) (lf 123709890896033) (lf 3375457) (lf 15838576700)))) (node (node (node (node (lf 286739) (lf 127557308317776) (lf 286739) (lf 286739)) (lf 105564995944616) (lf 130307766132901) (lf 3449251)) (node (node (lf 86321931657363) (lf 7674539170375017906196) (lf 86321931657363) (lf 86321931657363)) (lf 12953575583) (lf 62129856897071) (lf 1008923971792142422)) (node (node (lf 1302559) (lf 1071977671552778320) (lf 1302559) (lf 1302559)) (lf 1810641) (lf 8523849851) (lf 135805658841148)) (node (lf 97318121824421) (lf 1117015867118911640) (lf 3326235) (lf 114359544709146))) (node (node (node (lf 4630683653) (lf 130857722298476) (lf 4630683653) (lf 4630683653)) (lf 93696104730989123072213014) (lf 128108608413863) (lf 6346436652957855711262)) (node (node (lf 10671546503) (lf 8560226083593100328986) (lf 10671546503) (lf 10671546503)) (lf 141300197744801) (lf 70926084202545) (lf 12013699092)) (node (lf 87421577519247) (lf 5302181903) (lf 1139548161054703836) (lf 1153052358504087662)) (node (lf 1417261) (lf 105785658228184424395685918) (lf 3277117) (lf 130852622024736))) (node (node (node (lf 1155085) (lf 7674638245168773726220) (lf 1155085) (lf 1155085)) (lf 8120639513) (lf 62129454227529) (lf 1035920280788975656)) (node (node (lf 10404368998033204142098) (lf 8707655926492527198244) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11953940559313576148996) (lf 2056439) (lf 16577511494)) (node (lf 1008911880453062808) (lf 46734814781461) (lf 9445881518900173848766) (lf 130851279847436)) (node (lf 59926672416781) (lf 15101321437) (lf 3293515) (lf 14765391920))) (node (node (node (lf 5436219407) (lf 7231817309306648477710) (lf 5436219407) (lf 5436219407)) (lf 8254873627) (lf 1117020815994978472) (lf 1008901981559586862)) (node (node (lf 33537051025421) (lf 8560226106682844512324) (lf 33537051025421) (lf 33537051025421)) (lf 57729259987013) (lf 991351) (lf 16577839214)) (node (lf 8412490009117514285188) (lf 9076798001593970114710) (lf 3383707) (lf 140747018862606)) (node (lf 105015240155279) (lf 17248821409) (lf 3195245) (lf 114362363281476)))) (node (node (node (node (lf 1106053) (lf 14899970142) (lf 1106053) (lf 1106053)) (lf 1532083) (lf 134705543946405) (lf 3416479)) (node (node (lf 7822122132367603810436) (lf 8191291198819703324692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 17114325179) (lf 140203773452463) (lf 1144037459111051360)) (node (node (lf 52228882915343) (lf 9445732879214366670928) (lf 52228882915343) (lf 52228882915343)) (lf 1941701) (lf 17114833147) (lf 120960239165520)) (node (lf 128104984289445) (lf 6107586587) (lf 3326245) (lf 130852219371546))) (node (node (node (lf 11074183301) (lf 990869992742436876) (lf 11074183301) (lf 11074183301)) (lf 1515671) (lf 9076843046387410583718) (lf 7379472340983537303592)) (node (node (lf 31338296188949) (lf 1044956070164627482) (lf 31338296188949) (lf 31338296188949)) (lf 141300197630113) (lf 70926084186193) (lf 16577200160)) (node (lf 122608365592719) (lf 1712209) (lf 115457138711704186634616894) (lf 84671790792716)) (node (lf 7315267629) (lf 139653010940118) (lf 3178821) (lf 107763145932836))) (node (node (node (lf 94568470126724) (lf 8707754992490189996044) (lf 94568470126724) (lf 94568470126724)) (lf 16711622837) (lf 57731139051561) (lf 7379535393577343860780)) (node (node (lf 87421711769747) (lf 8560226089090658467876) (lf 87421711769747) (lf 87421711769747)) (lf 98531217821735768226848834) (lf 2056403) (lf 16577593424)) (node (lf 319523) (lf 14295916693) (lf 70926889394241) (lf 87970459942926)) (node (lf 59927477723149) (lf 17248821471) (lf 3244369) (lf 130853695766576))) (node (node (node (lf 5436219425) (lf 990879888481452046) (lf 5436219425) (lf 5436219425)) (lf 1126004372998078618) (lf 909419) (lf 1026922977138868282)) (node (node (lf 88521223397525) (lf 9445669823322025230406) (lf 88521223397525) (lf 88521223397525)) (lf 14027399367) (lf 2040055) (lf 120958292705294)) (node (lf 3154452519) (lf 15101255881) (lf 3260685) (lf 107762072190996)) (node (lf 131404458745999) (lf 15504023779) (lf 3342701) (lf 129755526299716)))) (node (node (node (node (lf 1335431) (lf 17181671552) (lf 1335431) (lf 1335431)) (lf 33538661720085) (lf 9003074085041038983332) (lf 3277185)) (node (node (lf 7822230220957885309060) (lf 7674566195271317061658) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1581121) (lf 139654017630382) (lf 1144050653250650224)) (node (node (lf 88521357615247) (lf 8781713142954398154832) (lf 88521357615247) (lf 88521357615247)) (lf 1941645) (lf 68727732019261) (lf 1112516665268830288)) (node (lf 1044936279962468516) (lf 1826911) (lf 3195179) (lf 10737909792))) (node (node (node (lf 4764852231) (lf 990876589812301836) (lf 4764852231) (lf 4764852231)) (lf 1466519) (lf 57731273498665) (lf 9371720700947792756776)) (node (node (lf 101715631349909) (lf 990900780410650656) (lf 101715631349909) (lf 101715631349909)) (lf 1153027620231053472) (lf 70926084153393) (lf 12013928496)) (node (lf 4362346527) (lf 7584096337) (lf 141304358887647) (lf 9395732492)) (node (lf 4094009357) (lf 139652943757470) (lf 3342661) (lf 127554355527716))) (node (node (node (lf 10604372102) (lf 8191291194421656813580) (lf 10604372102) (lf 10604372102)) (lf 12416524441) (lf 66527500509225) (lf 9298023798844391161900)) (node (node (lf 102265051635858) (lf 8560226095687728234544) (lf 102265051635858) (lf 102265051635858)) (lf 127008023060679) (lf 8121131109) (lf 2023644)) (node (lf 1017911383462019235) (lf 1761367) (lf 1157564759124410592) (lf 107761669537806)) (node (lf 1062946280693858444) (lf 141302345490593) (lf 3162463) (lf 13959299132))) (node (node (node (lf 10134659219) (lf 7674728318260832927758) (lf 10134659219) (lf 10134659219)) (lf 95509714830349899919687724) (lf 13429734148749317144620) (lf 1026930673720262728)) (node (node (lf 121506572230805) (lf 1153042464174506054) (lf 121506572230805) (lf 121506572230805)) (lf 15638012101) (lf 2039929) (lf 1071955127940530202)) (node (lf 15503515811) (lf 16711852185) (lf 3211535) (lf 127553281785876)) (node (lf 62125695688745) (lf 59930162520133) (lf 3260783) (lf 14765572166))))) (node (node (node (node (node (lf 155653) (lf 140750776959046) (lf 155653) (lf 155653)) (lf 97318457409704) (lf 128108474425541) (lf 3391859)) (node (node (lf 1220629) (lf 8781587005880947834894) (lf 1220629) (lf 1220629)) (lf 4228341791) (lf 16980484269) (lf 1135017065582559304)) (node (node (lf 990879889489084556) (lf 9445795924111591833670) (lf 990879889489084556) (lf 990879889489084556)) (lf 876635) (lf 141303956185273) (lf 127555362160700)) (node (lf 57727649128485) (lf 1008923978503880856) (lf 3195163) (lf 10335256602))) (node (node (node (lf 2483134469) (lf 129757942218856) (lf 2483134469) (lf 2483134469)) (lf 1098979476296319140) (lf 128108608643271) (lf 900805694897848348)) (node (node (lf 14429659287) (lf 7674737332057157451802) (lf 14429659287) (lf 14429659287)) (lf 70922862469153) (lf 70926084202601) (lf 16577036300)) (node (node (lf 105014166282383) (lf 1153049062720667752) (lf 105014166282383) (lf 105014166282383)) (lf 5436465167) (lf 141304224653533) (lf 1112519965414375528)) (node (lf 1342130966160048162) (lf 52232909938719) (lf 3424567) (lf 122056528871456))) (node (node (node (lf 13355835527) (lf 6493992581253686394892) (lf 13355835527) (lf 13355835527)) (lf 9076653869361316282518) (lf 66527500754985) (lf 9150485872852442087464)) (node (node (lf 1269787) (lf 9445669802431304302624) (lf 1269787) (lf 1269787)) (lf 1613893) (lf 2056437) (lf 13154803780)) (node (lf 8265006124671624773784) (lf 14430150867) (lf 9445881521099734106334) (lf 122055186694156)) (node (lf 59926672416805) (lf 70925010214945) (lf 3162443) (lf 107763951239216))) (node (node (node (lf 3288457229) (lf 1071977666989375500) (lf 3288457229) (lf 3288457229)) (lf 4228358203) (lf 1117020816129425576) (lf 1026915280557473836)) (node (node (lf 33537319477275) (lf 127558113624124) (lf 33537319477275) (lf 33537319477275)) (lf 126458200121478) (lf 16980549813) (lf 15839158380)) (node (lf 88255274414894044227608580) (lf 14967038151) (lf 3293443) (lf 127552879132686)) (node (lf 7449468943) (lf 141302345474209) (lf 3342691) (lf 15972810812)))) (node (node (node (node (lf 548883) (lf 129756331606096) (lf 548883) (lf 548883)) (lf 483379) (lf 134705812644037) (lf 3506553)) (node (node (lf 86321931657349) (lf 7674584206371291693076) (lf 86321931657349) (lf 86321931657349)) (lf 17114341567) (lf 110621361578709332567834702) (lf 1144031961552912470)) (node (node (lf 52229017165851) (lf 1153042464845594704) (lf 52229017165851) (lf 52229017165851)) (lf 1941713) (lf 8389615707) (lf 936856486645727300)) (node (lf 128104447402149) (lf 6376087635) (lf 3359007) (lf 14765211674))) (node (node (node (lf 4630814725) (lf 140753461313646) (lf 4630814725) (lf 4630814725)) (lf 1515699) (lf 131407143297191) (lf 9150341752166807830558)) (node (node (lf 14429708439) (lf 8781587012478017601562) (lf 14429708439) (lf 14429708439)) (lf 106115288670369) (lf 70926084186217) (lf 12013748250)) (node (lf 105014032031887) (lf 7449862223) (lf 1153060609204256988) (lf 1153057310265835630)) (node (lf 3288703013) (lf 123710025162911) (lf 3309885) (lf 140748226822176))) (node (node (node (lf 3020136461) (lf 8707655913298387664908) (lf 3020136461) (lf 3020136461)) (lf 12953526453) (lf 62129454227497) (lf 9150620980841263448104)) (node (node (lf 10404369013426501156891) (lf 1062939679261163556) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11953940565910645915652) (lf 2023651) (lf 13959299123)) (node (lf 1335331) (lf 64327135043605) (lf 9408965512754617893054) (lf 140746884644876)) (node (lf 33538124849165) (lf 141302345490653) (lf 3342667) (lf 122057602613296))) (node (node (node (lf 3288604685) (lf 7674539167076483022862) (lf 3288604685) (lf 3288604685)) (lf 94905178124558541550665754) (lf 7449976939) (lf 1026916380069101614)) (node (node (lf 18143888187405) (lf 8191291226307494019142) (lf 18143888187405) (lf 18143888187405)) (lf 57729796874311) (lf 1040503) (lf 17181335680)) (node (lf 8412526037914533249156) (lf 15101255893) (lf 3178765) (lf 84672327663636)) (node (lf 131404458762415) (lf 141302345375905) (lf 3244397) (lf 14765555780)))) (node (node (node (node (lf 1204357) (lf 15571058792) (lf 1204357) (lf 1204357)) (lf 1466531) (lf 9003074085041039229124) (lf 3359103)) (node (node (lf 7822230220957885309074) (lf 8560226080294565445652) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819226783) (lf 17047609574) (lf 1117018059967430756)) (node (node (lf 86441664234464075638292494) (lf 8707908152260916215888) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1613965) (lf 16980598971) (lf 999913478498795600)) (node (lf 128105521160357) (lf 8255135771) (lf 3375401) (lf 140747824168986))) (node (node (node (lf 13221666949) (lf 8707502790911056789516) (lf 13221666949) (lf 13221666949)) (lf 2023609) (lf 9076870068535266164902) (lf 8264916056523206393896)) (node (node (lf 1261038683667218452) (lf 9445804907121590779930) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 869299194036617376) (lf 70926084186161) (lf 12013830180)) (node (lf 8191210140627843104918) (lf 7583965263) (lf 115457138711701987074490430) (lf 87970325725196)) (node (lf 4094009381) (lf 123160269340830) (lf 3195205) (lf 114360215797796))) (node (node (node (lf 1171471) (lf 8781541968785162420236) (lf 1171471) (lf 1171471)) (lf 12953526441) (lf 66528037642313) (lf 8264979109117012951084)) (node (node (lf 837756402579759250) (lf 9445669804630327558180) (lf 837756402579759250) (lf 837756402579759250)) (lf 98530627489893313900199942) (lf 2056371) (lf 1802291)) (node (lf 811043) (lf 14832804037) (lf 116061638510497148122693696) (lf 90169483231246)) (node (lf 97318390243469) (lf 15101321377) (lf 3293521) (lf 140749300564016))) (node (node (node (lf 1204243) (lf 8707583856803861233678) (lf 1204243) (lf 1204243)) (lf 68723839311931) (lf 1941613) (lf 1008911877164236864)) (node (node (lf 88521223397517) (lf 999920076843630662) (lf 88521223397517) (lf 88521223397517)) (lf 128107132035271) (lf 2089207) (lf 806229005626982420)) (node (lf 6912598055) (lf 16711868617) (lf 3293453) (lf 114359142055956)) (node (lf 1071961176731410598) (lf 15504007331) (lf 3162479) (lf 130855037943876)))) (node (node (node (node (lf 1335443) (lf 127558247841886) (lf 1335443) (lf 1335443)) (lf 101716973625493) (lf 1892455) (lf 6346436649659320827928)) (node (node (lf 2080579607) (lf 990879889286758426) (lf 2080579607) (lf 2080579607)) (lf 35738221944865) (lf 62129856946281) (lf 1144052852273938544)) (node (node (lf 105014166282395) (lf 1044957174105440350) (lf 105014166282395) (lf 105014166282395)) (lf 1062970472298741900) (lf 70926889492541) (lf 1071971072536854608)) (node (lf 1044936280432255142) (lf 69825498701915) (lf 3244331) (lf 107762877497376))) (node (node (node (lf 4764917767) (lf 7305631306099873546252) (lf 4764917767) (lf 4764917767)) (lf 1564839) (lf 66528037642343) (lf 837761897184313384)) (node (node (lf 10805780629) (lf 990906277968871456) (lf 10805780629) (lf 10805780629)) (lf 1153027619828400288) (lf 62129454063665) (lf 11812134960)) (node (lf 123705863954589) (lf 12396716473473078771784) (lf 141304358887615) (lf 107761535320076)) (node (lf 7315365933) (lf 1843297) (lf 3162439) (lf 129753378816036))) (node (node (node (lf 11678113926) (lf 8707800028486463782924) (lf 11678113926) (lf 11678113926)) (lf 16711622825) (lf 108807751488355205487820872) (lf 8265042159511796252716)) (node (node (lf 102265185853586) (lf 8707800048277673082928) (lf 102265185853586) (lf 102265185853586)) (lf 126458200129735) (lf 8121131093) (lf 14899634270)) (node (lf 1351717) (lf 52232641372183) (lf 9482770506747171569856) (lf 108861181181966)) (node (lf 129754184654988) (lf 15101305041) (lf 3211615) (lf 1802300))) (node (node (node (lf 10403094675) (lf 8560172033800502018062) (lf 10403094675) (lf 10403094675)) (lf 95509714830349899919622172) (lf 13429788193594314407980) (lf 9150611991234194735176)) (node (node (lf 121506572230797) (lf 8707863110767084290118) (lf 121506572230797) (lf 121506572230797)) (lf 15638077641) (lf 13872528070710259515496) (lf 1112519960179884058)) (node (lf 15503581351) (lf 16711950537) (lf 3227925) (lf 130851816718356)) (node (lf 7583703087) (lf 59930430971973) (lf 3285391) (lf 122059079008326))))) (node (node (node (node (node (lf 286725) (lf 14765654096) (lf 286725) (lf 286725)) (lf 105564995961004) (lf 128108474425509) (lf 3252619)) (node (node (lf 46731190542357) (lf 9445669792535699652622) (lf 46731190542357) (lf 46731190542357)) (lf 8523341871) (lf 138554371768492) (lf 1144024264971518024)) (node (node (lf 990878240020267148) (lf 999920077514719312) (lf 990878240020267148) (lf 990878240020267148)) (lf 1486246157188972610) (lf 17249018041) (lf 135805256138812)) (node (lf 10920940892388331929636) (lf 1117015867253227672) (lf 3277083) (lf 107762474844186))) (node (node (node (lf 4630618117) (lf 130857453863016) (lf 4630618117) (lf 4630618117)) (lf 1098979476296319124) (lf 131407277777095) (lf 9298059818845317169180)) (node (node (lf 10671546515) (lf 990906277566218266) (lf 10671546515) (lf 10671546515)) (lf 106115691323553) (lf 62129856913489) (lf 12013649934)) (node (lf 122606352326799) (lf 6375989319) (lf 1153060609606975724) (lf 1153049059969204328)) (node (lf 1342130966965370924) (lf 105784551419033653416149022) (lf 3391803) (lf 127554087092256))) (node (node (node (lf 13355901063) (lf 738667308729532428) (lf 13355901063) (lf 13355901063)) (lf 1515577) (lf 57731273269289) (lf 1026913081534218280)) (node (node (lf 50031738724379) (lf 1071977668331552800) (lf 50031738724379) (lf 50031738724379)) (lf 11953940565910847266882) (lf 2007267) (lf 16577495108)) (node (lf 1008911880453079196) (lf 117661972979858) (lf 9445881521099734106302) (lf 127552744914956)) (node (lf 33538393350157) (lf 1585337444088922144) (lf 3195211) (lf 108863462883376))) (node (node (node (lf 5435940877) (lf 7674512145478718750734) (lf 5435940877) (lf 5435940877)) (lf 4094124059) (lf 1049465172316979368) (lf 1135001672419770412)) (node (node (lf 15944730714125) (lf 1044957166320730172) (lf 15944730714125) (lf 15944730714125)) (lf 1646665) (lf 16443547829) (lf 16577822828)) (node (lf 6641602578041397330052) (lf 14967038103) (lf 3318163) (lf 129751902421006)) (node (lf 97318524477583) (lf 17248821457) (lf 3309929) (lf 17180917820)))) (node (node (node (node (lf 548899) (lf 130855843250256) (lf 548899) (lf 548899)) (lf 417827) (lf 134705812644005) (lf 3187075)) (node (node (lf 117110136316053) (lf 1044916484390223892) (lf 117110136316053) (lf 117110136316053)) (lf 12819325103) (lf 110620845065368920025317422) (lf 1035951067114553440)) (node (node (lf 52229017165847) (lf 8560289163674697580624) (lf 52229017165847) (lf 52229017165847)) (lf 1712269) (lf 8389615675) (lf 120959568076870)) (node (lf 128104984289447) (lf 8255168603) (lf 3227941) (lf 127553684439066))) (node (node (node (lf 10000375941) (lf 7305550241306580729868) (lf 10000375941) (lf 10000375941)) (lf 1564857) (lf 9076870068535266394310) (lf 1008893185466564638)) (node (node (lf 14429642887) (lf 9445669799132769419290) (lf 14429642887) (lf 14429642887)) (lf 141300197695665) (lf 62129722695761) (lf 16577151002)) (node (lf 122606218076303) (lf 6375989263) (lf 2089087) (lf 78074720927756)) (node (lf 4094042157) (lf 140202833862815) (lf 3326269) (lf 96768029491236))) (node (node (node (lf 1206988891270258692) (lf 7674737324360576057356) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 12416622761) (lf 66527500738633) (lf 1116985074618597416)) (node (node (lf 10404369013426366930962) (lf 1071946878650122276) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1026937276696404100) (lf 2023603) (lf 13960110160)) (node (lf 303139) (lf 1531287650685304852) (lf 2105473) (lf 81373390077966)) (node (lf 59927477723173) (lf 123710025212065) (lf 3178833) (lf 127555160834096))) (node (node (node (lf 5436088333) (lf 990876589946519566) (lf 5436088333) (lf 5436088333)) (lf 104466155454618) (lf 893035) (lf 1026919678603984948)) (node (node (lf 33537319477261) (lf 8707800060372300988486) (lf 33537319477261) (lf 33537319477261)) (lf 57729796874309) (lf 974951) (lf 936847138313863182)) (node (lf 8412526040113556504708) (lf 14430150857) (lf 3195149) (lf 87970862596116)) (node (lf 131403519221903) (lf 9445746397716005126304) (lf 3260781) (lf 122058944790596)))) (node (node (node (node (lf 1335429) (lf 15839494252) (lf 1335429) (lf 1335429)) (lf 1466515) (lf 8707908163813707907236) (lf 3383707)) (node (node (lf 7822230218758660702340) (lf 8781587009179482718228) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 17114325167) (lf 16040902830) (lf 1144039658134306916)) (node (node (lf 86441664369572614550765582) (lf 8781695128555888640080) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1941725) (lf 17114816699) (lf 1112511167710609488)) (node (lf 128105521225897) (lf 139103053717661) (lf 3408169) (lf 90170691190816))) (node (node (node (lf 882795696851353733) (lf 7305604284502109274124) (lf 882795696851353733) (lf 882795696851353733)) (lf 1564851) (lf 9076870067985174806694) (lf 774711502401011752)) (node (node (lf 88520954929301) (lf 120957016965152) (lf 88520954929301) (lf 88520954929301)) (lf 1153027620231119024) (lf 62129722499121) (lf 16577232932)) (node (lf 8191210140077751713934) (lf 6510223433) (lf 141304358985951) (lf 90169349013516)) (node (lf 3020201997) (lf 139653010940062) (lf 3227973) (lf 14765293604))) (node (node (node (lf 9961593105864873598982) (lf 9445624755439914237964) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12953526425) (lf 66528037642281) (lf 837764096207568940)) (node (node (lf 86871888846994) (lf 8781695104366632828964) (lf 86871888846994) (lf 86871888846994)) (lf 98531217785703672605851654) (lf 1859763) (lf 1802419)) (node (lf 11208532131) (lf 14832803989) (lf 141304359002305) (lf 96766553096206)) (node (lf 130304007577765) (lf 141302345490641) (lf 3375445) (lf 13153894460))) (node (node (node (lf 1543675923) (lf 7674584203072756809742) (lf 1543675923) (lf 1543675923)) (lf 68723570860085) (lf 68727060930661) (lf 9298185939426093072448)) (node (node (lf 121506840682651) (lf 1062970471626932294) (lf 121506840682651) (lf 121506840682651)) (lf 15638012103) (lf 2023655) (lf 936847139119169562)) (node (lf 15503532199) (lf 14430052505) (lf 3326221) (lf 14765162516)) (node (lf 1071961176664227982) (lf 126459139874978) (lf 3211631) (lf 140750642741316)))) (node (node (node (node (lf 89070240841860) (lf 129757271130206) (lf 89070240841860) (lf 89070240841860)) (lf 134702591025317) (lf 61029942616135) (lf 1143997876692451352)) (node (node (lf 5838675991) (lf 7674584209669826576410) (lf 5838675991) (lf 5838675991)) (lf 70922862567473) (lf 70926084202605) (lf 9395658764)) (node (node (lf 122606352326811) (lf 1071978771869712478) (lf 122606352326811) (lf 122606352326811)) (lf 5436465223) (lf 68727329366077) (lf 1112519963803762768)) (node (lf 1044936280432255140) (lf 69825498701911) (lf 3309867) (lf 108862389141536))) (node (node (node (lf 4765048839) (lf 7674566187574735667212) (lf 4765048839) (lf 4765048839)) (lf 1564823) (lf 62129454243913) (lf 8412616109902717845544)) (node (node (lf 12416393365) (lf 8191291205416773091360) (lf 12416393365) (lf 12416393365)) (lf 565315) (lf 70926083956785) (lf 16577331248)) (node (lf 123708011454621) (lf 15034097864) (lf 141304358756543) (lf 108861046964236)) (node (lf 7315234829) (lf 70925010329681) (lf 3211591) (lf 130852890460196))) (node (node (node (lf 11678236815) (lf 8781587004781436207116) (lf 11678236815) (lf 11678236815)) (lf 16711622809) (lf 108807456308923179341512744) (lf 8486403088396713525292)) (node (node (lf 1286173) (lf 8781587024572645507120) (lf 1286173) (lf 1286173)) (lf 117661167575174) (lf 16980582645) (lf 16577708126)) (node (lf 88253503491431971867082756) (lf 12618104422856248672278) (lf 1157564759124213952) (lf 114358739402766)) (node (lf 129753983254668) (lf 17248821469) (lf 3277151) (lf 14898937916))) (node (node (node (lf 14161191059) (lf 990900779202691086) (lf 14161191059) (lf 14161191059)) (lf 95509714816837451367415836) (lf 13429788191944845590572) (lf 1035937872975020104)) (node (node (lf 88521223348365) (lf 8781650087062056714310) (lf 88521223348365) (lf 88521223348365)) (lf 1044949476249747652) (lf 13872496543863466164280) (lf 98417297031204)) (node (lf 15503515783) (lf 15101141145) (lf 3227927) (lf 87971265249306)) (node (lf 7583834161) (lf 57731139018789) (lf 3309935) (lf 127556637229126))))) (node (node (node (node (node (lf 286727) (lf 122059750096976) (lf 286727) (lf 286727)) (lf 105564995961000) (lf 125909316706469) (lf 3375481)) (node (node (lf 83417800140907063963435012) (lf 1153042460416409614) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8523341855) (lf 1957999) (lf 1144030862041284692)) (node (node (lf 990879889489035404) (lf 1062970472298020944) (lf 990879889489035404) (lf 990879889489035404)) (lf 1712325) (lf 16712016057) (lf 130853897093180)) (node (lf 10920940896786848227364) (lf 1117015867253129368) (lf 3293467) (lf 108861986488346))) (node (node (node (lf 2483200005) (lf 140753058660456) (lf 2483200005) (lf 2483200005)) (lf 466983) (lf 131407277777063) (lf 1144000075715706908)) (node (node (lf 14429642899) (lf 8191291202118238208026) (lf 14429642899) (lf 14429642899)) (lf 141300197744817) (lf 70926084202577) (lf 16577052686)) (node (lf 122608365609119) (lf 7449731143) (lf 1153060609606910172) (lf 1153057309863182440)) (node (lf 1342130966965354530) (lf 105785658228184424664121374) (lf 3178813) (lf 129753110380576))) (node (node (node (lf 13356032135) (lf 8707601870102859120652) (lf 13356032135) (lf 13356032135)) (lf 8120639529) (lf 66528037642341) (lf 9150611973642008690728)) (node (node (lf 10404224882845128286226) (lf 1153042461624369184) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11953868501719538221060) (lf 2007219) (lf 13289021510)) (node (lf 1008911880453079192) (lf 1744981) (lf 9445881521099733975230) (lf 129751768203276)) (node (lf 59927477755949) (lf 12987084341976450596896) (lf 3260747) (lf 114361021104176))) (node (node (node (lf 5436088335) (lf 990873291411587086) (lf 5436088335) (lf 5436088335)) (lf 4228341787) (lf 1117020816129196200) (lf 1144008871808729132)) (node (node (lf 33537051025429) (lf 1071984262045827132) (lf 33537051025429) (lf 33537051025429)) (lf 44535120453701) (lf 16443416757) (lf 15973376110)) (node (lf 8412526040113757855906) (lf 14430036119) (lf 3514795) (lf 130851414065166)) (node (lf 131403519221927) (lf 15101206689) (lf 3178861) (lf 108864805060676)))) (node (node (node (node (lf 9518817198302440767492) (lf 140751448047696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1482931) (lf 128108474179749) (lf 3219847)) (node (node (lf 6641530511650192507012) (lf 990906277163565076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819325087) (lf 110621361578709332567638062) (lf 1135030259722092640)) (node (node (lf 52229017165839) (lf 8781650092559614853200) (lf 52229017165839) (lf 52229017165839)) (lf 1810629) (lf 8523833435) (lf 135804451602502)) (node (lf 101716705222821) (lf 6376087579) (lf 3309861) (lf 129752707727386))) (node (node (node (lf 11074117765) (lf 7674485122781442850828) (lf 11074117765) (lf 11074117765)) (lf 1515687) (lf 9076870068535266394278) (lf 6862963506918730334248)) (node (node (lf 18143619768341) (lf 999920073890840602) (lf 18143619768341) (lf 18143619768341)) (lf 141300197695649) (lf 62129722695729) (lf 12013797408)) (node (lf 122606218043535) (lf 7449731087) (lf 70927023726687) (lf 81373255860236)) (node (lf 3288702989) (lf 140202699579551) (lf 3350935) (lf 11006345252))) (node (node (node (lf 11611119757) (lf 8191246158425383026700) (lf 11611119757) (lf 11611119757)) (lf 12416622745) (lf 66527500738601) (lf 8412526040109193527340)) (node (node (lf 10404369013426501148690) (lf 990906278237306916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1630279) (lf 2056419) (lf 13959618640)) (node (lf 6644080675) (lf 14832804051) (lf 70927023841401) (lf 84671925010446)) (node (lf 59926403915789) (lf 15101321425) (lf 3211601) (lf 129754184122416))) (node (node (node (lf 5436219405) (lf 7674566188674247294990) (lf 5436219405) (lf 5436219405)) (lf 137451705688242) (lf 8255299691) (lf 1008908578629353530)) (node (node (lf 33537050976269) (lf 8781587036667273412678) (lf 33537050976269) (lf 33537050976269)) (lf 13490512069) (lf 974935) (lf 1112503466699915278)) (node (lf 8412526040113757855876) (lf 16711868629) (lf 3244301) (lf 9932603412)) (node (lf 131403384938639) (lf 106993846205060452603936802) (lf 3309933) (lf 127556503011396)))) (node (node (node (node (lf 1204359) (lf 15973711982) (lf 1204359) (lf 1204359)) (lf 1482805) (lf 9003074083391570215076) (lf 3441023)) (node (node (lf 7822230220957683957892) (lf 9445804903823055896596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 17114325151) (lf 17047609518) (lf 1117019159479058534)) (node (node (lf 88521357615255) (lf 9445777915210640457808) (lf 88521357615255) (lf 88521357615255)) (lf 1810573) (lf 2072701) (lf 1044949474772582480)) (node (lf 1044931881915957412) (lf 1135030266232471708) (lf 3162411) (lf 96767761055776))) (node (node (node (lf 1105927) (lf 7674539165976971395084) (lf 1105927) (lf 1105927)) (lf 1466535) (lf 1908841) (lf 9297933724652820332584)) (node (node (lf 10805780631) (lf 7674737335355692335136) (lf 10805780631) (lf 10805780631)) (lf 1153027620231119008) (lf 70926084153425) (lf 11811577904)) (node (lf 1318945) (lf 7583965257) (lf 141304358985919) (lf 96766418878476)) (node (lf 7315234853) (lf 1144037465621446814) (lf 3293509) (lf 122056797306916))) (node (node (node (lf 95668115988614) (lf 990906276626694156) (lf 95668115988614) (lf 95668115988614)) (lf 16711688377) (lf 62129453998121) (lf 864785693971841068)) (node (node (lf 102265185861787) (lf 8191246178216592326704) (lf 102265185861787) (lf 102265185861787)) (lf 98531217821735768159698950) (lf 9224480056518695862450) (lf 1802359)) (node (lf 15235063971) (lf 14295802005) (lf 141304224751841) (lf 9529950222)) (node (lf 96768634421388) (lf 123710025113761) (lf 3408215) (lf 13288128572))) (node (node (node (lf 1812111379) (lf 8560081961807954444302) (lf 1812111379) (lf 1812111379)) (lf 68723570810909) (lf 13429788193594314408036) (lf 1144019866925006912)) (node (node (lf 86322065875085) (lf 1071977670881689670) (lf 86322065875085) (lf 86322065875085)) (lf 14027399365) (lf 2023639) (lf 1112503467505221658)) (node (lf 11745419427) (lf 15101239497) (lf 3162383) (lf 122055723565076)) (node (lf 1450033) (lf 1876069) (lf 3244399) (lf 114362497499206)))) (node (node (node (node (lf 1089541) (lf 130856782774366) (lf 1089541) (lf 1089541)) (lf 134702591025301) (lf 61029808365639) (lf 774704905331245084)) (node (node (lf 84023517438318590189256710) (lf 120956614311962) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 70922862567457) (lf 62129856946257) (lf 12013633548)) (node (node (lf 88521357582479) (lf 1153043565162528862) (lf 88521357582479) (lf 88521357582479)) (lf 6376005711) (lf 141304224768221) (lf 1153057308252569680)) (node (lf 7181033507) (lf 53332690001951) (lf 3326251) (lf 114359947362336))) (node (node (node (lf 10134610055) (lf 990879888347234316) (lf 10134610055) (lf 10134610055)) (lf 1368215) (lf 62129454243881) (lf 8486403086197690269736)) (node (node (lf 12416458905) (lf 8707800039481580060704) (lf 12416458905) (lf 12416458905)) (lf 581699) (lf 111830139851395718072385586) (lf 1466428)) (node (lf 864779649745649816) (lf 5839167571) (lf 140204578824415) (lf 114358605185036)) (node (lf 33538393350181) (lf 53332689952801) (lf 3227975) (lf 140748495257636))) (node (node (node (lf 95668115988614) (lf 9445669791436188024844) (lf 95668115988614) (lf 95668115988614)) (lf 9150449853405299277976) (lf 136904835670185) (lf 900814490990870572)) (node (node (lf 18143888236565) (lf 8781695110963702595632) (lf 18143888236565) (lf 18143888236565)) (lf 126457260597382) (lf 16712114357) (lf 15570722920)) (node (lf 88255274378863047984037892) (lf 14967038163) (lf 1157564758855778496) (lf 14765113358)) (node (lf 1433647) (lf 15101304993) (lf 3318163) (lf 15570108476))) (node (node (node (lf 10403111059) (lf 990906276760911886) (lf 10403111059) (lf 10403111059)) (lf 95509714830349899516968988) (lf 13429788193594314358828) (lf 9150620998433449492552)) (node (node (lf 121506840682645) (lf 8707908146763358076998) (lf 121506840682645) (lf 121506840682645)) (lf 745551) (lf 141303956283625) (lf 936847139790258212)) (node (lf 8486285992611741450374) (lf 16711753881) (lf 3490073) (lf 90170288537626)) (node (lf 97318524526761) (lf 64328745918533) (lf 3342703) (lf 129755660517446))))))
set_option maxRecDepth 524288 in
private def p18158 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc5c484401f8b020c8c192831d003e0494403401f8646160442e8325063a007c2d4885701ba03a4077886e8b5303742d4885901d203bc4538995112116a606e81f7079a266c15ac9bb028a050412a82b4803f1604191831d10ba06b419288b90e7e201c40588050602266c407851b08f617b42f785fb0bbe16a42b9827f009a085c00f802100b21dcc00b80ff12cd22e62c08323063a2174192829d100e213c407488f828a02ec082485d864e0c7440645818646160418e87d88c07180c25f45a785fe169a2c0c58110ba0c8a43ec0e3114921be4528995111d217618e880490ab00640b4485381b6214600b80588b030c8c192831d100e0f242c0482d81c620da2c0c3230b020c5c41645a784f6032c49585a690770c744054835863a146c407482d863a1e7c416806b10b520b60e3829b03ee195e15c86568b030c8c18e8581117e01ac18b885a8b030c5c2c045e9864a201a2c0c32306520c742f48581107517a6192831d1069160619181c7060220b423d85e90bce18342c0831d13360424096885105fe01ac41b80e3136d214641e889901d2000a2f4c327063a17a2416c317105a0c8a2f4c5e910b920b6194831d105a20ee417806b10dd20b628b8325063a20b441ac85900d622f2416c327063a07dc416825710b920b6193831d03ee095c2f4c06b1181095e29c8256824314e44de89b9092604840bd898686470c8c3eb42b38bd2183c2e742578aba156412b82b302620ed2191c7f906120c8a387c301004a25042c6c58d009915ee302857a8e1b18342d843238fee20d41918321063e20b443e88f30e1a01c445c470d9076145c092805d00b2010401f81250e1a1c3c47b88f9130e07c41ec85390ab6051c12e8242905b0c5c416484f824a26f241dc51b11e920b6416883b0fed21364c382430a06158241dc31f109d20b641d87f7105a01bc428482d86462134037882c909b20d428d8321024a01bc42a89bd10a520ee426806f00e220ea4dfc16b132f086c12148eb91fa23bc19588ea91fb0c8418f88fc8caf076c32b49639336258c1da4835932e0c3441a4997932e1fda41ac8350eb6018c39e49bd87b2262a4ddc541076926e629c849689bb137429449af8a2609ba4d0c60f134126a607980d4934f26744d5847a934317a423d499f84ca267413d85970c1a169a41ac997106a0c343fb48358fae269c4d4883502321cf40748786906b26a406e89a10602016400b89af10a211ec2f3860d0b2e267c06a8834933f267c02e49af81ba03a406a87869353269c4d0830105fe26a40848119135e214441a847b0bce18342c089b784ca032a4d7c7870602000c23d87fe80070bfc2f385ef0c1a177c2c085730192000c02649a993420c0402c805d002e077c4d489af10a220d423d85e70c1a165c0d2826101b526d628a826e935326a402e499d860226724d9c29503e526c610d8094935f01740ef83010ffe11ec2f385ef0c1a177c2cb8573009a00140d149ad930e051a4d4c9a1135126ae4a185e69353077c18087ff08f6179c30682650b2e06924d3c79d00d61cf2426c8b700d621324d2c8b701c6228a4d1c5fb0b5126860e381c510a115d62d78574909f01bc427499f8602077c4cec2650349266e29c899987960ed24cbc06f0e7a0c5c3fc499580f603524c9c4f709e60ec24c8c23709aa10ba2a2c4f30a0a15124c7c4250929117622e82c88b0b17ec2c2421d843a05aa4c6c125023a21b24c5c539076926262808560930f0aa41578242930b0854109801c930704941d94981823e048c121497f804201342c6847892fb177c2f745d789e60a442eb454789e6151a4bdc07b003909b6108826c92f302ec0a445cb8b960c124bbc5b30b9d09b6147826c92eb183c2f4426b841609aa309c6150c2525ce1c78111019116ce30785b292e303244b7c92b0ad525b62ba85af0b7125ae39d80650eb125a61b183b292cf02ec0474965852a12524b0c6df0485159e27985110a8502ce2b380b284e30844138460b89c625822b3c5670c15258e288852492c3083c125822492ab01b44aa460186aa025a2b4c5690c0212fa2a2c22f045a1514267842e92bf0fc421845d78a2a151a045c5d7011525763fb82e91011256e3d4806d0e912566269824292af109c121495580ca1d424a9c1110ef923260f382428aff0b9c36345678ace15fa111c20f0445212e0da81b71095210e46481bd108525460328736929f1cfc03187c6929b14442a2494b80ca1d6a295c73f0e760b9c39e452787be02ec07f814882ff05540bf44c38a56130c2934419842209b220ac4f502f20fcc21742bb882a131420c42b9857608b415c4949855a0a9c12145e586c60b7222ec5b708ba15962b285e48b6b17ac12cc6050b6906761298259028d05d60ba8432832f065c117819c928f05ec1f8842e928b12bc4a049438c1a165a4a0c3fb08f124fe15e8401059124f615e840100560b2249dc5650b3924e601582bd0592058449bc5b70b1f177c2c745998c1e166249ac02b03060ff40af45d7897e175c499c6110c0516ee30685ba926311b423c492f8b2e18342b5492d883a19722bbc60d0aed24ae30685808af3160c30785788b1b17bc2ef857286bb15bc19fc6050b19022e19f835c81130224045801c925313d40ba824284e31454138492782f610d2492c195031a090a27dc4e909f5) (ReplayFast.packedGroup 6 0x7b402d4609924a081a210c38f0a8902d605a80b904850fd6202842107e918160f6805c8c07010c02f45fb80f602422f9c1a90411178e21282de8bbf010c02c459d8322082222ec2bd08b91516010859c89fb141c2a241ab8356212a163c2bd058d0b2e15e82ca858b0af416242c9857a0b22274c4e909f914c627585308a6713ac29942d7857e0b5a168c2bf05a10b5615f82d485a70afc16945d981e2195a2d7c211135d07ee0fd831d11f908a630482288b5b16bc2d6459f8b5e167a2c8c5af0b2116262d785888b47183c2d145c98c22180a2d2c6110b49162e30a858a8b57177c2d545c78bf6186204fc605013d16fe30285be8afb18342be45c58c1a17ca2e1c60d0bb10fbe2f183ee860b171c18245a38b8a0c122d0c5c9060915f62e183048453168c11445638b4208a204fc57d013d003e2b1800e8c4313cc4a6461f89ea257a2fec4f5128d05d627a81748a8713cc2a1454b89e6152a2a4c4f30a9108961078224886313d421845ef89ea249a21ac4f5086910b627a842c885f13d4217443389ea10ca0acc21302b10da627b8368899b13344c845e9891e0e9c2fc85dd8bf617722cec0e500ee25c4026458d848602e410d808e8b0f0f7c29380bb055605044c0856d8082079402d453583ca05fa25fc11901aa051400b807f054a0aac02b840b83ca090a201c5df0bf90f56201840b09ad0f2e23681bd12fd0dd6297848e86670f344c1432383da125217fc03102d107ae15281eb040d0ae6235848e856b0b2414dc5b508f1013e03287d88007013c00187d884af08a425f89330b41000e001831d096a23820b7c1930485059e0b7801502cd07f602081ef00b503ee0948242809f013c00180fb0bd2000c02780fb0fed07ee4758325064e243a07dc31d063e12d447d404f8006013c191831d101e12cc405404f809e049402c803f00820174001833301f626f41ec8003056a0c9c38d89190e3a12bc48a83b507b2261c0a3853d0a6a090c426819d04ba14a426284e1124e118a07dc1251336095a027c00303f60c8c18e856d009e03b42c683170de1013e00181fb06460c740d6856d053607dc15c81fd01f6130c32c8621009e076a07dc56d06ea0a7407d82fe86eb06b41e541fd800607ec0fe832285ff01ac2c641fd906a20ea0fdc1fd066607ec06e829d0c3d07ee0018333035a07f41ba8109025a0bfc45282650196161c2ef859d03f626721e5c29b03f617ba1bac37507a2262a1bac3330006095e38782b483fb0ccc1ba899b025a07f418b825701da20b212bc83d01d222620fec3cb06ea07dc0018257133604b40848333035a0c5c28b81fd07aa07ec035899f106d0dd61ba83330e1f0c9c406437586660f2c00181f7056a266c0d68257021204b428b89a506e90cce199800289bb157426e855e8de3241c259890a87ab0f5444c45838c1e160a30fc87d117517be4cf87888b5311a423383f1086913fe27f85608b1b216c259885e8adb22fc25988c286eb22dc451829b07a90c8e19188ed097a240a191c4b3096a23c215ac2b511da0c8448042b5894212d4477429d825a20ca090c8b501c2227a00fc60f0ad9000e00185a90fb5000e191837500060c9419487608007007c186800306ea0a7400f832306520c2406e883101d203bc4c6886d132a219a001c01f061a0dd419183290eca04841918329064e007c14e83750ece0ad4084811d00060c244184003838e0c04184830710ae11ec2f780030bbe21a42b9802500990ad61eb81f7056a0ca439681c70602163442b847b0bde177c2b9804d004a0c1c3ac458d838e03fc18087690e9a146c01083738b1a11ea090c32306520c9c00f829d06ea1d9c1eb833d0612264c1b986f102410dd614e801f06460c9430f80dd06ea037418683090e1e20e608c883390a20352387c86101d222ba32bc11913290dd61eb812502820f5c1d983750679187e00f829d0646187c32b83251039195e186832506121c3c26181f703b6195a387c1c7060e1c343a1881b0e1e1fb2386c3eb0ccb0bec19e461f803e0c3430f45978e1a165a30fc01f053a0c240fb861f03b6213c26188150caf071c43786648c3f007c1848323064e205a2f6c3f702d5160604a8104853b007c1868323064a0a742d487a300d6218214ec01f06460c9c194829d079e0c242c085ed061a21c407688308bdb03742f6830d0b4f169c07680e3107117b609680d501ae0ed44dd82151369169e41f80e91135160618688c501da218a1b9c5390abe0dcc1d8429d803e0c3414e43d584ca169a14ec32306520a741ea883300d621ca1eac5a9053a16043d3829b035a007c0fb861f03ee17b432b429d8b02007c1918329053a16a41ea8859038e07dc30f48578a36221a1eac29b038e07dc42e83d50572130c14d81c703ee215c437c51b103121764c5865690b301ac396426f842209ba14ec1c70b02007c191832903ee16a43a8829d0c3f04b430f429d853a17b61ea898a853b071c0fb82b9098617b414e87aa8c3f040c0ed861e853b0a7442bc1db0cb117b628d88c68b03007c18685808b530c2400f458186460c9c3a4806b0f51007e191831d0fb20c8c194831d0eba160400f8323064a0c742d48125062e24122d4c581003e0c8c1938325063a0c0418b805900ba005c0ef89a90b5206b448285ed1016269c3c445ed920e146c427890a8b53)) (q (ReplayFast.packedGroup 6 0x185c2c64857824a0172129c98110ad02a60f683230c1a125c101820500ba02a414b82531251267627a899c924f174c19d437586560dd2437c52f0ccd196e0158926887b039432d443b887a10ea1f7c02b10dd0b0616083ee93ab0ca44ea429b85360b22098c131052a017a4ffc471034d026604c8166841b11c410649fd85ca0cf24fdc2e90c2127e62b984710bd10836105820d0372069a1edc3db0679170e250848c87c30f8419e43a78ad6170c1d3496592ca124a4fbc11b054a05124fac0f9132927ce19084a510de25dc19d49f1852607ca4f7c33f0b351856195861493db0d8c17a883293d7010c47b49978c2e265a479c04311e9037e06f88f2924f249c16449a381ae036c03d810691f30af447c4617808e185a462c0ef0fb5139e1b283b2811b139c04688c48a1b092c111c4e3044509ae286826a8ae30a542a4428d851a125a0d0c943125606940d08303001203321aec35d02c109f613e89a30ae127a60ef820693cf0acc23d49a9837a01324b9c14d1271214608c8851135115e6178833c822304444b985790c792796214817e93c7010c00e442b86ce10ac12149c188e227024f0c51f09ad277e01c861093bb07b44de4993839601324c5c98b06752156008885492df006420a82de8bff12342cf85fe92a30fc421645e99276069a06ac07f022e03522f1c0430bc514ce02c805b0212077c2f4413b8276177a143c2870a65253e23681bb04ca0c142d085851276033400484fa926724ac4a180cb034204244c948cb804a0b1a45ac1e903ca02dc4c08146908b02dc0a3475587ca0cf2349c409090919fe08c85de8cb304942ef464385de1792170c04705c1137e2808658868b01141a24251812601ec26f8251116a024200ac01b002a025215bc04305b9095612a82b68c7f00c404a8451803605aa21dc4510c8610ec31f4601841e0854300465b80ee0084066896f00991486021870e866b0cd433083370cb50cd619a83390cbd13fe29084fe8a8b1dcc2a287888cf71b7c17686c288af115c3f4464b87f60bb4164464792da0132322c4f709e20e12053c0a7003911563aa81c588aa253a0e0c1c50382232a052c0a5003918f601c832900a9115e17682eb0fcd11560348950889300a416344478892111a229c1c3038e2112228c455087e19fa21ec43d08a6115c325444f89ea13cc249444d8062023a225c0310126024410789328893112c22684570892191a226c44b0c9a1144349444b88a611642268644888f111c2258679089e1a02225c44b08aa19ea223c6410c86111c31e42d986d20b641c449db88d60c842be49d98392128423d49d7808617924eac03905a90a3e06c828f01a9274e49d81a493a311c424e81bd091e01342ba85fe939f03d406a49cd87ce0cf24e5c1bd084127262b5804c938f02e41558148938b046402c44fb88da069a26cc4d909f505de00e898502ee090a3aac72d0eaa01bc3ae41f183e2270e091805c938307840d249bd8086016a4dcc5110a8d26de29c8498936b14bc34849b1852e152a4d7c57d0bce11ea477c8ef13290a3e14785ae934f04940a3458781fe161a25fc0f5097d26961ef82b10a02148c2b0499f807e252205bc0bf016e090a4cec4f108c5266e09280589327077c02e4991856205224c6c2b10411262e2be85cc8b2316442f8498380da1e620afc14d02bd25c61e983b292bf0494302494d824a0ed249fc0650e7124de0158597127d24d601583fd126a24dc16442b5857a0fec25782b4928f04b44ca493380f2090a30ac6150b4123ee23685cb0b12167c47d4927926e057a463c1b1118d226e193889a9233102c097c12f00b123ee47d80c8920f11b40d8847912fa1682482c02b08020b2a481c46d0b45240623681b1034523f623681a291f700240d148f987f60ad247bc2f50bc523d617a85e491e701dc45d48f18532081a477c28f01b123ae195848c91c315d402648c788da2512205c0590816016a462c24f0449021e451804c80e7006c039816b042e021a461c12f0262090a460c35905a1102e149840a917f03e403d80d8917b0f7428089490ac122ee085838f019122e605e89b0916f11c40d14611864e184207dc12b01f5145606c812b0b5d0a46148851504dd22d6018822289130d1c04b4345808e090a134c35f0689099e235848908f1003e49d800e84af099c1348256915f109423242e188520b82453c35501252296193841d05a1228e4b682c8913f06d430cc471029a186244dc4710b4522661fb82c88bb7168c2ed42ff803605a204cc2ff0449024e04c80130125224602185df00b607944c082ab017e052243ec60503da07f4091811f130221ce49282ab040d21c620d82d490df0ba4434486d800e0b52434c3fd0591219e280886387d21582430c3e910bf15842af85110a95217614885150a95216e1f8842e90b3260402c805d007e07a4121485780b200fc121483f8b0a0c12028c02f03a6014241ec3d3076920ee05280a9003920de0168050906b05340d14833884a0b6a418c36305b51d863b081a2905b26ac23c47618b3e172a387c2f505bd1bc60ee820887eb055c1fa465987d20e1a32bc0f1132918660f181a28c2f055400e45fb8562081a208c0f10bf5101e203841109ad1636018858c8c2b100c24642298452185a308c41d05a9170620185c08c1f106c296848a8c1b) (ReplayFast.packedGroup 6 0xfa44d641c78436024a0e1c58d04361142001c071019229940e380030386214418b8225096a20443fc891d008626f44f8830502f61c3a112c3170cb21fe2001c1c3096a000c008802f00b6077c18b84ae8007070c12b831f000627ac32c89bd03be089212bc31710a2070c25a839f04ae0c14408425783860c5c1cf8256838f070c15482bd10a20c5c2738811096a0c7440b878b08d607840d8838f141a16843b08a690b9a100c00385bd0676071c15c44e7824a0f4c4cd8857008207cc271c29507690aa618b81c3096a0c74154839f002200bc271805a873f0af4428839f03fa07c425a86d50db21e2c129846d0462283c2f385cd14b60cec28b83bb077a20644c38988873f12d41cf8811096a215c271c1df095f28bc3da439f83fa07c41cf43b789ee13cc1db444983fa07c4107824b04a50e7e36a86d91022094c05b812507a6266c42b81b10326051c00c81df049617b448042a9862e070c25a831d10a20aa4182c2bd10261e2c1fd838f120d0aa640882579026215c0ef84ae844b12bc40d41c7873a0b4a0e1c3171029032606482ed03860b940e38a310e89071e161852a83870b94161852b0bc61d12064c0c90e6d04c607f8090819f141c12140c98e8e12d4064873508da070a064c7410e8e12d434f86a300e20af41ef80c90bb203fc05d803106aa1cc41cb87390122024c28b81c7002e01e411080cf0e860c7c1c789af0e9204c42e7833b077a1d2c29381fd130d04c615e8902819f04944b183b5028604c42aa862081931d1c25a869f0d4601c415e872f005208943a1831f019e005c01b804100861cf41cd8731071e01dc12b80b703e21d2423589db14d20c142e685bd0b0a0cec169839f0192039c39c4257819e010401f80710e8e1cbc01482250e860f7c25a869f0d46095c4c08243028e07c4154828b0e921d2c1de89b484af01c43978029044a095c067439b8232273a12bc743063e1d1c15e88390e62095c2d8846d1419095e01487470c960b243a283f70326076c42a40cf80e21d1c3978029044a1d0c18f83df096a0af4067874908d6016c0ef8257068e0b1c2db85b104b2100c4ed85d1091e0d6e1cd833a84af01640ef810902321cc41c781b111f626bc06e8a6c819f00a42718745063e12d434f869d0d421a8c15e81f103fa27ac02d883900b2094c39e81df0e620424122846d03620e3c03b8a0d060a24043b089030b6216141ff83f9000e05442de8449019e0b4c1a4835b04ad138e32585b712fa231a112c3df0d3e1a8c092833309ce0ed41ac83630e7a0c744cd88570022006401b8041052a0b4c12180b70b7a06740a385b304962262046c08d044a138c1cb42238446024a038c0711452299a2dac2c90b6a11f2537c347058d29b628b839694d711ac193857c94d311ac19385a2946b201c3c48a3501bd299e038873e86a30a2c2a4407d86a201f2523c031132d01c60388a46802b00540b2407180e2299618b87c894c7140c2ac4a578836295a530c50107ba0e12134c07b026501f603e826894bf14042314a5d87ee0a6a52dc46d036211ea31fc3470c7d01c60388a53862e1e822a9ca5307690a8e151852f0aa52966130827a94af0d8c1714a5588d611ea529c52d03be123a523c73700e21cca44cc89902d528ee1c7894e926f24dc52644af895e291a2edc15502d50e961c785db074924062368a3b0536179c00289431201235e200865a8a73100452441c3805610040e1829a8a1f083c109816a87a30c7418f88d6813f14e404f43a1805621a204fc3d10abd01d603a803b015e0d6c04f408b85aa0b44245803b13b6143c1d0808a8c2316ec3084a51883a19f2527c9510cf9293623681b71069291e1fd846d0362291c002829a949703ec4fa4a4988d60a6a523c8c713562402522c31f077e0cea521c01b02c9265e07c89f500f6025c094812b132d290617386c8947f1ecc01581f98802070c4be846d03f228ea429c12d10a528f64638808947706c449841f99276163c0af81f910691646236815f0b2211f251cc1e1091d26be23584a1135d16b623d85ad0be128de14883b4946b0e3c41f4a2f838611b4517416f831605ba517ca35145d05fe213817e933320144cc880e946b26ac41a43a582160e3c1d24a3381c6253a2d2c5a50ac528c602182df085227c2517c401038611e24f8c5df13e226f2516c95d14570bb417387fc94530c5c4024a278b8a179a512c1e900ba0a24102460b82ce182c10442ff80260bfa2d3c20f042605b2090c0490b4e0482097c03f025d288e27984f7024a0ee2510c1b90fc5216642c823f0082102a50fc1e900b9287602185df023e102a50dc4f509ee010c1714a158232035a32ac1d5081206444ce8167041e2852329c6550672194a50cc0e901de1daa4b6c04d12da0b1a4fcc02501d209944fc804c919b06d40dc88cc923b0c8418f891c942b28540f281e904a6285e15581950411285602d805d040600fc09189248ff70c7418f87fa815307b442b81f1092e02a410284d30562151a509c2e70f3922de0a688b6942320444eb87f8932b06e43ef451580f614544ca40df8ee61e2406f8806941f0c7c506c38f0af9282e172880905d2275c3fb4a09871e042c0654a07842a084406c491f877e0f0c48f4a0580b204a42054a038b5e036213ec27d009928060968058907303d441c46178236))) (q (q (ReplayFast.packedGroup 6 0xac40128835080224f42db85b10b7225f42bb85bb0aea013406e88b90292051445181090142275431e81df04ce081c37386e908be249414b855e91730fac1f1880491471f2c17983090ff11f2e49e85b71276227c406418d837a0ac423982c30f960b9438686d10d9a0fa428085110abe063429d8925016e0e1c05581468f970094451870d0f961eca451c0250f9620d617d87b28f97100449e85b70b1e24ec236883502be077c0c085fa8be70d3c3ae83090ebd0d3e032834e8b2311ac24f847a8a3f11ac24f84788a230fa428084e10ac10d3e1a782e500e20ac4239802505861d4c20081cf07d214042b0851709c206042c8434f80ca0d3c0c080710ea6073c202c14d11ad0d3e03882b100ca1d4c49e85b7040e24ec3b0407180e20b942f983e3067a0ac427f8191004a1f2c03286d10d9a147c406846b113214042af856108d2144428b83f7080a135c3ec847d069e17c41c48575017601340778772913307443ec451f85ca0f8c15884ff03220fd428089890abe119c28f853b084e135c05b834f07111f361fb847c8f971d7435386a509fe0b94173875b0a02157c2b084690a22101426b834f06c20e022f9c5f300e11c361f5833c8be70b9423987ca80e3064415885f30e1a0f8c33287cd0e1a01c41f181910562009410381df00ca1f6439b878901ea05144fb811d0b5f140442f41e78b5e0a442ae40718612064402783e30562009410381eb03be079c03286d10d9a11b439b80710f111c363e6870d109f019440247cd8e1a064415885f30ebe0f8c15880250a0215843ae85170eae1f343b3846b093e0dcc293884d81de1d323e6c2b10a02158428b8191004a1f32038c0f501aa090c42685030a2e01c41fb85b48f9f109c0f384948f9b11b42da83f700e217ea270c3f109c211a23e5c2b107d214042b0855f0a220644234840d0a511f160c0815e8f5b096453743f188d2119c1f8841680e301c42af476183be293239bc26501d206844e444ed830227a2275c4eb09da122a35dc50108d114f629e855e8d6f127c524463f804a0b2446583f70c7d188602683f71145168e07283331391154e13088be87a309940d0416f81f2251a064c46b09362502001c16f0f8e05bc00182bd0192139c32c85df137a202c403811903be07243c4838f07a211ac250832b0666168c2f385f50aa50f460e4802507a217c42ba86210099196e07a80d68aa725142a9462181d21f622a9c04310121c3c479841b11d6201a237c35507ba0b62134c07904d10f4640689eb14790aa620d870e819305bc0018025057a11bc0e480c909ce1fdc406846b09420aa42f3856b13b2013428b80dd07a21dcc402854587be0d541cb43d181ca0f42154c32708d61714154880706660f4640288390f110aa609283d30aa6215a064c46f02de188406481f103fa1b4436680b704a61ecc51f85b7127a2414172895d068e141c1c483df10090326310846f02de000c15e80c903e207f436686d104a6086c3fb803103920aa400b813110090aa605d899b00b2016c40381090232077c1928789071e23ec06e809306aa2012098c0bb06aa04c2064c621000611bc0e4816f03e207f436886cd0ee6094c05b854508da08c43fb86cd0da20f44172895d0a0e201400883df01920aa21e8c0170392009415e82b5100a20241cd865b07a21e222a2c99b00b2201c08481190a8a0e3c3c4465b8d9a1b440088017073603243c4850b100d1886001816f09cd185601888b88a170c9450644e780d61e7a237c16f10150f4607289c885530e241548386878b053449a407381d601ca0abc15700390e9e1078094867310041fd88d0855f11bc1c6857c82df000c15e816f05ca0bb417384e70f8a1f3c3e6804305be17944f5841b0f961f4424f846b0a161632154c34306d1089619082a8813f140404f416f8006139c30a87cf02de06f435c84ad0f9a1af424f87d109621f4c42787cb13d60f4428083e9004a0ce40f881fd016e094c11882af044a05242af8109023203742968781009a0e3c1d3416f8006139c30a87cf02de06f41e287d108d6010c01282bd0a721f34479870f0f96106c285c5df137a04640ef821d0f010f164f587370f9905be27380030c2a1f3c3e287610f9a05bc3e881bd08d6009415e829b07fe0fe41e2865b11950f16235831d0d761adc09b83470c4201341b9856b003e145c53585cf0682142c19d87c90ad20eec2f083970f8203d428d878106660f120b7c1bd004a196c465893d05920d1c3d683f702dd196e2dc85750cb505be0f886bd0d7207f4129823102de141c05b831d004a1884026856b003e16ec2e7833b07760e141ac82d305a200dc20d899b14be1f2c1de87d28ec3139c00186150f9e1cde012864b0b7215d40de865b809a18863e488390f0203a43e0461589ce163400145e3883612322c6c06d0f2d161612582428aab0ff432d4539895a23e2273c06f000512d61ac8380895f141c1c3421d871e1852001c003145208721cfc9d30b6d0cce1958a0c860b0f344dd425781fe163210ec0030e7d0326020803f00320f4c09283f506660d7c1da89bb0a7e090c0b784d7081a0872038c49108c5000e03880c90006095c17382e5062e1fe402185df137a0b7c091817b03e50aa6235848c84af0bb41738317102627ac3fc413f893e14e2047c059002e023c125813e844b) (ReplayFast.packedGroup 6 0xef419d404f80aa013c06ac2e5139901e620083fb11a901c637c86fb048501560388223101e088c02a81bd009e0b94012807912ba11b436886cd1012035425587d90aba1dcc293880481ab0a9415582dc80ff08b411782310e2e1c6406e827d0062070a03cc04f05ca06341118055037a01c401282bd03221d7423686d10d9a0ca43ec851b065e1fdc03c85730ad625f42d585770b7615f43e6803906521b34368846508d2106c213850705ae0cb431e81df04f6081c0f58299048601fc08b80d501b6037452c432d86b204241d18971100d01e6239804d01de1dcc03c880486530ca419687f713da201a197c42511ee119c283853a8447013c1a7804f05ca063417380550322252c21288f71066119c27b850700ca1a940f58344831b0634038880f031a0cbc19c81bd004a202425587d90a3611fc2f88575009a03bc1118773100a0aac293432f831a01c440781bd031a2214197857312fa1f6428d846d08f90fc628380bf08d20fc4272825e8a7725941a2432f831a06f4012804d065e0654111c2230fb10cbe23980490de21f64155822381de1dcc1118804831b0cbc032818d009d0cbe032804f05ce01540de80710ea61d6c3b48401096211b423c85e7128629340ef898e80ab0154406804f00aa06f41728071004a094202ac887009e0b9c02a81bd00e20094197434f80ca0632197c065093e11ac3ad86a70d4a0cbc1b980dd0eae03a41a7875f0a761d3a197c7690a361d5a02ac87f101a21fc0de8071004a0af4444805508d6203c3ae849d105a227a02ac46b10ea234c197849d03c611e42f385f10aee250c2be857511fa0694026800704c2031406e8055113a042406b488990fe221620087b290ff221c24f846b009e06f41728071004a2214200851f0bd617c412c857505960134032834701ba21fa128c46b0fb2203c402849d0a36157421583df06e61dcc3c480dd01760d54128488780ca1d9a43fc0250ed21d5c3af851b08560d3c1ef887f0e9d221603287529107126c24e891690ff02ec128c2510711213e09383b28f97019440445f38dc22582027c04f00e206f43e580650be6203c18488188be700942f9884d87f60b242db897d109917ce03285f28f9706f403880250f960fec16485b712fa213423688870a720c24442484d895624c23e5c04f0ec518061f389788bb703fc2a2447788d6126c23b44998a361f6a13ec7d901de224a110c4f3093104d620083fb0f71013e0de86ef04fa01c4110827d026a013a111c0bb01fe0d541118544809f019402787b2826b1bbc13e884f04fa01c41108135032209f401280650fb2146c2ed80bb00620d54208827a8bb700940328525901a11b43b9849d0ab904d609a884f04f909ee3e78788826b09f4038813504430194407413588e601c40c8827b00f30f7c0f580bb006203fc293854506aa04c404981410c020aac2088079044204d429284c90a7e1f2c24b427b8322009413e80650fb2146c1ef81eb00e209ec07a877301de01342b7825905920b1c1fb8347133a176c1cb8013140509ee012884d01de09ec3c4484d8f9e22222edc3df03d603d44268a07017e02342ed80b690d71274235855c8f9f03a413d427d8dde09f23b0c3d7067913b6200893d0b6e163c49d8a4d09da057a377c2fb139909f60de827d004a01243778875080224f42db858f12761d82377c07104fa1da425880250ea61004376c46d053509f60de827c8abb146c077837284fb09f40c88071004a157437686ef110a11b443287d901de146c43f804d0b6a0dcc1ef856f07ee127412c8883058e07ac1a3827b10d621343e780b684f701342b985ab0e6e09940ef88f104f521360f580f5072e05040a4860b023a08044dc84968abb00943b484b10eae146c236834f909a0dca13ec031017606440388025069e22143ec851b04fa16e42ba804d01d221ac43f807b026109f60188025058e18fc1a38217082221ac074826504f911ee17a88ae869f0d3c3ab803108da12c405d80250a3610ac23d855d0e9d20d6258833a8f8b127452a404f8802009423685b50a36013a3b0c8750f8a1d823d6c49d14911d8643a84730ec2195e0ee82028c2f03bc026455d88221eb42f5453b81aa03fc018865700f6185a215c51b01d20dca1a7c0710ed1099e27884f30abd058e2dc80dd11c101c60b180710be6099c172870d100a0b94386889905ca1c341f482e90fee0fec158802508562034235849b128217ac2f882590aea0b2c026834701ba149c1cb834f0ee510ae1f482e50e1a1b4436682b1004a11b4215834f0a4e1dca215c5610aba141429d82dd868a0b7421582de869f145c23e87d90be203bc470426780e2058c2f9834f037a0fac1fd8025059216e42ba82b1009a03740a4870d07d60ac423685b50a2e099a1a7c07102c622642f983fb004a0b242dc85750562013440280dd07c605241a7851708da16d21a7c34f072d1f2e0f588c88be720241bcc30910250d3e1bc856084cf0dfc2b0416380ca058a0c6c2ed0ec5058e03881bd02c616dc4be8763095a11b44a04163804a192c3b140a18a5a1572038c071069e17cc0de83e9031a0284172870d101a11ac3d98401056211cc01282c304ce24141a387d90a0214441c48561030202ec28b877308fa08642f5833f02c502860c680a10e1a1f2c3d942678b6e24ec44f40a1831a)) (q (ReplayFast.packedGroup 6 0x11cc02481e503d204d4194830912460ac41f5826703ce090442f850504ad0ca609a804f03be06f4239804905860cb419443f188d60fec24d829a86530094194832f8fb21cdc3c4432988d6009429c87df0e6e1e3212bc25309a6152c26e4241824a269c429888e826b1bbc09a8191009e07a40de82410562051412b87d9054a0ca419783d987d2099a197c04f03d2079441c871104a50ca60ef802506521cdc37b4329804a077c194820c84af077c2808256828b0ac40c88025133604941ec8011028a088c06e86210a1d090602781df00fe11cc02482c304820cb641c831a86531cdc37a42bb8d561cdc35f42a58a06218212bc025093e0c8435b83f708c6106c11285f5080625d42e985910676145c1dd856084831f9401287370f2504d6024847303ba077c0de8117009e01fc09a8231047209043df820d85620fa445a4135809e07a40f286b50d66285c1214117927a165c45b40d58562081203fc07f01aa013c08b854d026a07b40fe81f1137a215c24a84970862133c2a34135804a06f409a884d022e083403f4135837a04d4027807f022e0094235849d0f5a0fec152805b10ae017400b8041007e0464091825708560c244584257804a1eb41fd846b057a1c1415d870304ae0ca2152c0250f5a0fec1fb849d009e01fc08b854d08e607a4152854906120ca4261851b0d3614bc48d42a583d207944cd812507ae00441db82a5031e07fc2d38252865300943d683fb11c50aee47288a10b46223213dc2f105bd04d603f8117026a1274255820d8612248209ac1bd022e009409a80790dd904d601281350f5901fe13d82e5041a045c2a6804f004a282c403895d0bbe26f402182df024607b42fe854906520aec1fd833900fe2452194c54d110612ac48a42bb8d2a14bc406427b841a045c027832903da07f40f889bd057609ec25587190e2e094c1558301831e081a13dc117041a0c04194804f004a09ec1fd86ec84f7181408c88a908da09ea15dc2c305fa0aec2558808865308344068117041a0c04027802508d612743d683fb0fb2157421588930bb222a203fc7170e3219644de8a1d121a077c0c7852f065601fc4e843019132083608b804f0962083416ec2e705da0b9416182bd0cf61ff411185df137a010c16f846d103604640ef81ed08361e3410e8824841b06f416e83290962045c02780250dce209411185390c96207c180820c8653045c0278025057a11ac29c86df0dc2204c11183df0b0e206c25f87790b461e3215dc47305860aec09a867885bb013c0f68857137a1fec3028119022e009415e846d0a720b5e40d878d0fbe09f61c7825181d2253a106c97700a9063628d87c4822f1bbc027818d022e203436686d110f9045e0c68117009e0094258820d13d6177c08c81bd08da1e4421587e2841b0b9c4008a410d8e21f20c6c11705ca1534012818d113209420c6c49d08d6013c1738321037a063429783bd041a179c3e2851b0fae177c021853302320e3c3c1418d809e0b9c0de82e5031a2842116c6cd0447215c0f483d3024a0edc4cd804105ad083617382bd0b8a0ccc1ba81df137a29043fc86c7069e1e1a0c6c49d08d6013c01283df045a0b9c4cd88f310ae04bc0208a410d8e07a412180b70319045e10681bd022e06440278025044609f43ec851b08da16d41fb87cf133a0b74306887d0022143a16ec71b12120d3c455427d8322013c01284b1077a0c7c19d85cf0b660b241fb827d03da18340088019040e2674224816a8447013c08b8191037a0b7410683290446243a194c4b1009e045c0c881bd004a11b414d83f706590b76012812507a6215c16e832904020fdc0a281630591083601281bd0f5a0fe41ff849d08d60af4197832b07e21f6428d855d0f8a179c2f589430b8a0abc2be825909d60e2c163834d0baa08342b443f186561274235804f057a01542e785cd12ea0ccc3e2851b0d7e1f6c3c186c1069f0f7c25f432f809e045c0c88025037a1eb41fb849d08d60cb61948811045b1b7436d858704590ca64cd812507a6215c16e801100820edc0f482010a1e211216ec99b024a0f4c42b8011003201041db81e902ca083c16bc0b704a6063615589a6822f153402781eb031a06f416b8117009e00940fd87bd127a16e412c85750ba2013440f82dd0962015216ec9090e361c741ef8587097e225407288aa85af013c09288570c0a077c49b87bc831b045c0278025057a121c235849d031a07ec0de87ad08021edc16b80550d6a1ed435985cd07be12fc199877e85af233c37f870107be161c25f888b0b4622720c6c04f004a266c09283d310ae01041db81e9037a1eb4200818d05561acc129418d828e1acc05b4117809e11cc16189eb1436177c17a81bd022e048c08f846d031a12c438d8925143a0aac1f841c3880216d208bc1c3022d0a964cd812507ae215c09780110032010442a81e90a1e05ac1218201049e051a13ec31f00aa1f8c2e7851b08da268213dc42b0fb108b63ee855d0eed07ae0f6885703e2113c0f58496844707b442b87150e2621f20f5c87d09a6151a0e1c0250f5a100424e846b0a9a013c15e86590bbe26f43db81190246077c100832b0a5e15241ba86770bea100c4ba89030ba61f141c78551067622720c6c025053610043de4117804a1eb4200849d0a9a013c32c85df0246152443787b680ab) (ReplayFast.packedGroup 6 0x5141638789068e201403d80f9012e145410b839701aa0f744074073822e013c3cf815f01c21ecc236819102fa201c36586cf00fe009415e81df03ca07b40f4880d065606044028773146a03ac02685730ad615bc49d82af0afa15ec12c81a511fa0e2c164826102a605441fb83ff0b9205fc06d801300e61f6405780b104c6158a0bfc6cd0da204a407d85070fb214940bf880e830306040f5c04d01da1f620c0c80d100e15cc2b5893b0666069440285530f110386012893d0b6e16e449d8575009a03840758789100a1dcc45f8261029a13ea0bec07f02fa017408b807f009e1e7c0af8025021204b43c480e1009a15cc2b5893b125604d43ec417d822e01fc027879f02be05f43d981910d9a1b4401281df03ca07b40f4880d030204bc02c82430332086c3b987d910d61cdc4cc87890522214a0ccc019002200940b583f70fb20b2407686468303077c012812d065d05f6012893d0b7215d402680dd01c20a743c4415f9132045e036807f037a013c08b815f03020644202879482bf07b402786af0d6200940af814908da183402e8207003200fc144894904861eac12584b1053600442f6415f83da11cc0248656822f045c027879d063a06f401287a908d6127c35b83f708021e540c8815f0f421db43cc80ef0aba01341b987ab0ae6145c28083dd0806118c307855882bf013c3d4815f00fe009408b81bd0d6e0fdc200879503221e7418e82bd00ba1e643d083550d5e1ac40cc87ab0a020f741038463055a05f43d1827d0efa03e428a839682fb230c0be805a8333127c235851b085616443be897d025a174c02a87a282bf013c03f8025022e06f435b83f708021e540c8849f08d61e7418e81df02be1db43cc80ef0aba01343d585730a02100c2f1846282bf07940ef86af0d621e6439b87a10efa292c03d80f9043602f4226411780da01fc021860d009e1abc50d8025057a1ea4235849f0bbe26f414981df03ca06f408b87a10eda057c11887990e6e15743be87ab025a141c0bfc94907ba217a0afc6af01f6230c3be85a30f45045e2358025037a013c08b87950d5e286c01887990e6e1e843be8997117e0d1c130839f058d0526020817e828b03a409ac26509f6002406340d58a360a7c13f407f81aa01fa08fc06d0f550356027895480ff013c03cc75d00e301843cf404f809e01e44de807105ca01fc06a8a2b12ba1c3408f40d58dde013c03c89bd00e201fc239804901aa0ac410381910562077410240d5901e0b9c401407980f2013c0f481ed03ca01c4172807f139a035208fc82705d2200a06ac2e508e60354505895d1436177c02182b705be047c1b084cd085e090c05b84c5099e0aac2a5880f07d2141444882d90ab60e5429440d585da0b7424f882480f3013c0f481ed03ca01c4172847300920b0c03c819101aa0ac4386859d035204d40a283e90a0208b442f4145804a0b9c0a286c7148208320a2c1df1436177c50e8119057504d611985030b5219640fd40d58dde013c0f6807100fe11b406a880f093e20aa06ac1ed03be203c17282bd05ce200c41586590bbe010c16f88210232106c10e879280f3013c0ef807105ca009406a818100f21c340de814502921c0437f81348293100452689ef02bd05160ff819503da079417284730586051419481350bbe29020a2c4730586131c26a86e70d66105c24f84010cc504d60ca820c80f306f403c40d580e20b9423982c3037a01e4158851080f3077c038807f0dde1efc2368401149a250c2f38479066e203a038c04f08e6012403881ed03fa07c44de885700f2125424b844f0862135426782530a8e03542fd818f03b901e60278071037a07b40fe8605004a01e415885fb0322065412b84ed0d6501e602781eb00e301fc0278025037a04d40a2807110ae016c02e80410232048c0cc814905920fec03c87210e460d3c1808252829316e42ba804d01ba090415883eb0e1a217c1bf814884830374394872b1166094c07282ab0c02225a0ccc05d0246016c01f804110ae0cb4394872b10e6094a038c04f028a04d40de819907d60c2438682b103d207940ef80250092079c120885f06fe14140388146833304d403f882a828b04d44068025037a04d40a2846d0a7220920a2c13500fe05140cc81910bf620aa12bc3d91301051609a81bd00fe013c0f4819910560ac40a282a50dd21b9c027813500fe083441540718232047c03887370e121c1c4c041fb8a06217c1f1831a833304d40de807f004a20ac15884ed0f7904d60de807f009e11cc01283f1026a215c12b81fb00b601740208123069e066422f818f05ae0fac133830904a6134c4d884dc88bf013c03f805d00b601041a782068333013c03f8025037a0fc412b813503f6017402d8041069e048c42b8309040e066412d845f07d6217a22fc02507e2248a1a7c2b105560b5e3928727130107ee12b804f026a215c4de81bd03f6013c42b834f004a0fc415e82d684af1bbc12b432d85621c341f5820708be217a12bc04f026a215c4de81fb04ae06442fd804f10ae01fc3f2832d069f046402e432d857a208413e879284af013c09a8857037a095c1588205009211cc0ee43298246047c4c089290982132c278841708c1095e235807f009e009415e87bf0dd6100449e86b70b621c7c488833312160d3c4564135804a06f41f8807f009e)))) (q (q (q (ReplayFast.packedGroup 6 0x123422d89fb148a153c14285090a6205c4123803b0451022e04c82f305ce0a7419381910d461ccc397869f005203843a3849f01160fdc35b82c9035209642e8833b148a0f0c3a1874b025e037e2ce820303ca2522045c0290d421a740c882e7064e0afc06f85cf0ba617344ba85b31206100c16382c906820d2c1fc808b0836297c3a5827f0e71037e24f869f0d460c9c19d8a4507861d0c3a5812f14be106c39c81bb04fa077c06f805a811716ec24f846b064e0afc045409985e60b0c14e82cf06060bf403682e700360b3c24387a70f4a107404c87a5094a107417382cf090e293a04cc1d501ca19740ba8433085a105411784c501310c0e17982e7053a01b400d80e10f4d0bce179873b06030c3c3a042f380da0b5e3cd82cb861e1e8214ec2cb053a0b0c05182d7053a0b9c16c874705bb06dc09f42d9862a1d0216bc06d053a0b9c00d82d18f4e0c543d042cb8f661e540368734855f148c242429d853a0abc18782c18e8201b43d042af853a0a961878804853b1fa43cd824580da1cea0a7c1b3029d028e40280a302430c5440540a3814604843d940a3853a028c18681b706121d04200802b0fb609142b989a902ee1e82122c14d08d625f42c7893b08fa058413a8244829f099412240a3853a028c3cf8a290e7e020c36786cb0fb2073c200802b08d60afc076804d0ae615ac2b7857512fa29ac12c847d120a146428e8341069a17542b4841f029e0b0206fc20700822522051c29d0146037c3cf40a38146048418682a506121dd2152c309055e006c0db840100560fc415282fb0e890abe184840105ca06dc152c46b0e8203ac4bf849d0eaa2062051c7b314521dcc40282cf080211ac39f81cf01d6006c057897f05ca25742b9856f093a25f412c880f08fa241428083dd0a2e0d1c2b0838107120ab405180c0853b1fa418487ea851301740ef88b684ff06ec0c6427d88d60c9c24685f50bee16642df886d11f902be01080ae84df03a4133c0231325098e452839d0915097619085730ad6007c201857d0b9e0d6c245425788e217fc45b4245829a27fa120c0ef04320d740264135837604d2119c23312260ba4476423385ce0bb447f413f805604fa116c2590595083625b805483ff14bc25383bd03f70f7c34840db84de036a0c4c4c912b1057e0dc87d8814b02940af876c81cb06e43cc40cb88761a0433e84430c81031e50c878301ca1dba004c0c7019600240bfc303034d035600d80d502d70c2440a4145831e0624121406182d60514030817e83d316fc2cd419991ce129c3f2416b80c21d8a070c1d50331018607081e900c205ac37787a083d305ac3af40e181c207a40f5c315100907a603283150ebd05460dc815082bf02940af419983221024305869282ff0c2c3e5416588f607fc4c7407180ca01c2066c0cd0012069a0b1c14d13f1051600d882301c3058c0a280d58036038406a416380c203520a8c1b50f5d051600d86ef0f4d0386032880a81ab006c3b240b1842a0e9a057c0eb009900f6107821302c9006e012803d01c2006c1fd82c90b7215d40de8150803700f41bc81bd007a03840a2804f08e60094024819100360294026856f04b20b241fb8163020e0bec19e84690c4611d431285570985029607580ed0edd01ce01f828900e5006e01e814502fe06f40708025061205dc026856f04b20b241fb80a503da006a052c191133a035200dc03d028a05fc01281bd01c2013c1848177009a15bc12c819105920fdc4ce8573127602bc01881df03ca07a447e80b102960164052801a81ab017406a805a830303ac3ba417f81c2058c0bec0610ebd05de07687da82d70bec1ed4163861200f20afc0ef0f310516070803d004a06f40a2893d0b7215d40a8c04d01da0c243ed4145807a048618487b4822f249410140e1807a013c06fc3090f4103560208207051202c2039c99d00e5006e0c880310a1e2674012801b048601ec10d81570bde118c12e863f02c6113200dc04f004a012401889850242040c121804d043615bc0b582590036122416340b18062143c00c803f137d02be17982b70bbe02ac19e83ab06d626f40f481330086286c018807b0c2a05da03fc2fb0ea901d61e7833c80e705ac02fc20f0b0900f60278025007a017c3cf880907f60b242dc8575113207aa02fc03d037a013c012805f08da14e202fc06d0f4900f60278025057a01fc08b879f0d9e1b2c0af817d100e03843d9819108da01cc03a86030fee0c94057877301d601342b9856b0ade16ac2dd857d04b20e341c582c907fe0fe42b485930c0e1f6401e80d500be085c0cc403d87ee0c943d98191086e07dc40784d90a02118c20d82d505a200f41d181850c5502be08b807f00e601d430187f7009e1e7c0af846d02fa201c01282bd0fb203b4026856b0a161e244fa880480eb01cc08b804f0f3e057c07087b308da06440be88070d961b3c36686d100fe009415e8109015e20143b980eb009a15cc2b5856f127624ac2dd825901be0b2416383f707fe0fe41a383490fb202c40a489eb01f61fdc122850700ea0c94231857d08360e3416a85c9000e00f42b18263034d02c609581290322201c406817f0a4a0cac11780410a6a279440780c108361fdc4608a60815f042408b804f0f3e057c07087b300fe009401887d901da01342b9856b0ade24ec2d5892b04b2) (ReplayFast.packedGroup 6 0x7540c8840902cd037e17a842508cd0306109821513c502f607a8a068147086413286f2812f09d427d40938126025a04cc3190dc5025e357806d0d3d00f626a84c70426083c0e9802f062600f4209816c81270c5c36a400f801e13ea01ec1d3005e064401e409188e61354263820f02b608640e68401082e193a01dc57f0d8500d6048824f012d002e01a800b000e026201ac035008600ec049864308e60c6c34f80431436121c1b183c906aa0b8c1d88919017a13f41c2409380da002a01dc093001600d4243806d0076286c24f846b0e761a7c3a18745057a0fec1768a450b9e17342d98333127a0b143988735068e291c3a040938016048402188f5006a002c03687410e860efc190846b0e760af43a1869f0086286c239870f05ea0d542118429056e0d641b38361074a1cc407c88bf1496291c05e85070e6a024c2378401043e092c3a580eb0e71002e00387f7006a002c39f403b8066010c1ab82ef059a030416f400b80861f64005803b0c861fa201dc04311ea037a005c2a5100e0744076846b0fd2006c01282e5009a15cc2b5897d0016028c0648789100a203c1ee803a801724ac199800b117503ae20b84d7053e146c289867481bf282c00d40c192de216c2fe801d047609a430140a383a2063201dc355143611cc07c88bf072e084428b8a47007623a43dc8339039e11f201dca1b06aa22fc1088a4713ea04ac15b836700860b7c214892509c2141c52540358076048401a403b854a00d6003803500760914051872f0ef20bb400d40a3813200a424f832108d6010c036874505da192c2db8259080617444de8a4503be1d0c52b848c807700d4003803b013301b439e403b893e0c84235804300da00ec4de81df0132174c20182a90919026652288f30e8500ee34f80431436127c190846b090e0b9415b82df06b2106c4798743077e177c4de810903be12342fa85f90b3217743a08a4d07521cd4297803b0e9500d601a87730e7e1fa440480eb07f6030201ac0070fee026401a846b1436010c4c287730e7e1fa43d980eb0146006c40281cf080225fc2b982e5093a25f415b82df101e11f4214851706ce22f204cc73f100a001c3fb80990fd1028e07580211351026600d82e50ee603ac36686d1090e026401d83f702e100ee02182df084610a415b88f306ce0d840c889490d7614041ee840d0abe217c29b84d6800f001c529800705a2001c399879f059e0b5c509801a800f001c189800700760c6418b80a301be205411787eb10261f6c0dd800081bf0c6418b8815062e0c9c15f815701bd04be07b805081bf127c18b87eb0db21b543ed81bb027e1ed402881d301ee1e2c519838f102204bc06f81e910320cec159818c814728a4003c007014604860368300814720141878007800e201403680070e8102260368740800f00ec0448007045e028c122822f059e0bf403687350e8a0fbc015841d094a0ff44f985b70b620eec2b285bb08b622941aa84f90969028e01d8007011201b401882cf05fa121c39d8745083a129405181a9024219f2051c745083a0b3c24380010e8e0754090865c80030fc406480010c22179a003c03b01120c54003806d0e8d001e1678007014605bc0ba801b039e1ec20bac1b70e6905be036873b027e1cd2003c0070faa1ce40aac2e70035001e0dd82cf000e028e036852a800f01b40c8846b064e0afc351869f000e1cc4071826501161d0c097819100620d5405189190402086c5218614814704bc00b80410c2a230c50f8242800f127c19388bf02de09843a18a450b9e17344ba85990b76147c0c684fb07ee1d2c003887114bd022601d82cf090e1cfc05187e9006202244ae82fd1012006c20e880b03aa08b4090c17512a210540b440898242009400d82e50fb20d5423581910da20b3c24380ed03a201342b9897d031a203c1ee85010d7616a41c483f70082055423e851701120e5a081c07b020508a6019835705f20b32100c1910816016c10d80bd0a0e080412f408b871e20fc504403b807608a4045810186322052045c03b020208a4045824706261faa123c2e705ba1ed2114c3170075040601d8a5300760c5c3ba803b062e0c4c18c808b020208a4117c2e705d61fba114c8150fd6204c3ed802903760fc2080c03b062e0c4c045810102af0b9c3f5410180760c6418b88150076022c18b8051064e121c235849f02ae04020f4c3c31031055e18b87db062e0c4c0e9802f059e06ec0ab8a01025a214c114803700ba09841ac81df034a07a4169415783761fac0ab802914b9055e0c8885505fe05a40ab805b0296077c2f781a314be24ec48f892681bf064406f4229825a08a4429408b945200ee01d808b0e7d0236127808c84530a441dc408b80760a7416784870116202420e82a50fd20bf44ae801b10160754402822912a208b60af865c8453075415781d51012203c25187d90372197a060c49b0795022e01d829d059e121c0c8808b0da21e7c3b980eb100a0c54405809907ee03040b8c80f093a0f2a060c01b05ca009428083dd0b5208fc11787d9018207441c480af068e0386116856e8133006c17280250322121c35d880f0fb20744292408b80760a943f4403b864e0bcc173809901161ccc397869d0d421d14014841d094a0b643a3846b07f6192c22e85b70b6209644be84030aca16ec2e884770916)) (q (ReplayFast.packedGroup 6 0x120c12d8862804f009c18c8454804f0c641888089004e1f6416782fd04be1ecc3ae88090e7e1fa40da814d07fa021c49c80f904ee197c33c84810d05009e013831901e203be0e3875e804f0c6404482cf0622097c077814b004e1cfa077c089059e0c4412f81f7036601940a887530e9a08dc3ab875901de021a0d9c7350e721cbc3a281b30e75009e0af87d90ee603bc3d98809029a009a0aec02504fd052e41787d910f2220443a886502be03bc0a540278432009c02682270ae615ac2c785bb02b906ce1fe8219036625ca0a5c2e9010f0ff404340898632052c167831503d602240aa414b86320c440a541838e5a1d3c3a98757018e1d340a68023009a24bc0bf414b85b20bcc0fb809305a6060c21b814b0e5a01843ac42f385b207dc04982d303061d72170c319045f08bc53342d986320c540f587c9048b01bc3a0417f84ca05fc21e41c780ca1d020c1c31903d6019416c410f821e254a093c1271375033e21380ce8207060c40440958062025408181c683071f1c0c187b2835f07b402b41ab835e06aa0cdc3d30a7e2532098c0310261004e009845082db05b40cd824485bf11c451c42dd87d2264216dc2f907110a9e153853c85af0ac41f485ae85a707b4110887c85a303cc02841c7838e112a0a5c2e70eb100760a5801c8597001c001429b85da21a20aac79d05960b4414d879b02aa01bc3cb42c784c2099445f877c8577077c13f42b78366186214dca530e6503e61d085550b6210fc07c423585360ffc2e48595030a18ea066c0cd046905760ae843913a90ad6039820707ee05d42da851b023d088627a8220853f074c0f680a2812f11f404b81608197111c30f80ca8517010c4de81df05760b8a11fc7ff05ce202a043c025010d08c60378738833708c411f819a84830ac44334227804e09020f7c1d1044d062e176818a8293009416440b983de0522047c0b9011d09d601085a28483072c120422780421572005c1370015058e0dc8162830f0afc53440bd817a12fa0c2c187044e061209ac5830b3204d2004c2650011047e08f874a84d303bc1334055863e0152106c31f0419093e40b875f0c1a1f22126c4b70fa50926032875e846f21dc030887a846b0af42e540b3849202cc26d84e8835706e43e0417b892605ec24b418b805611b40db853882cf062c0b381ab108d062e0b3818a842308443c483090f150846108806d0ef908463c586ad0d56020c3b5806500de1d3c2c38780841f17d41ba40838106031a101c4f709ea0b6a0fac04f0fc106c61ef824e82f30ba423681b10569015e1cd8119002e015a0b2c2ed0a7104864d5851e81a7051410340ad81a604ca053c2e9003501ce0f681490322183402e82070022006403940a380b600fc1018a250289026605680a681270adc01dc6c300760264366830b0dc500ee01d809186121b5201dc03b0d9900f60dd817880771ae4049804f01461a7c35c803d0d661afc35c8093007a08dc15b84d5098e11cc20b812102f219ec01d86a90dce05940484179829a1004236893d02f224e42db82750499028e0498473056e1ae426a84c70422083c24f81f5046a00f44288121082e1acc20086bf0cda028c3384237836e06ec37e42358d720a7c04941f5893e121c35c8473056e13542638237046a07d4134803d082e1a9435981e305150b161a380e0857711b420d8321093e123215bc30f0da90ace08489ca85530f9c17b833c854b0f344a6429f809e1a7a0f9c1f310ad09a635280650d3d01e603c8268853b000c22a425f84be28b422b418b88a6062a11cc29d0f9108be11782390f8d05f60be87a0853b1e84035874082cf059c0c5428b880219aa142c78b0e8203a43ed427f83721cda03cc95500f109a6396873f00ce1cca065c269019610ec22084590c91017e279828b00bd09a6065843b0d2e1114326425f945a1fba12cc04100b1079602081e500ad093e1b185e512d2049c1708345016e12ba04fc2b1013d093623685e884970c5c3ed415783c6055a0e1c46d029a11f44d581a682f300ac0e1415982f20fcc0ac424786c602ec1e982f511ea0e1c283884f06890916107824d0485062e425884280030ba400041498316052211cc06f09cd08be037858c845b286c50e422b857e226a112c07b11dd00f618c803c843f049c1824215806602ec1ab8410842707f40f882528403127c11241e988d60cac2e141c185e2275a07ec0fd00a1045e306803f03da289408b419981fa20da0bac60d03fa267a0b3c1c90381055e4ef85c10936107423583270919038601280e1009903c629380ff02de14342a240eb8fca12dc0cc40d380b60a4c02c40cd8b12167c06640c18bce00144a184fa8133026403286a5013201bc35c80f10d860264012809301821acc0da814d02ae1aa406986bf05761aac074826504de077c2b588570db60e3c49940c181321b8c0788093066208dc11a822b0472083c07581d50cf617cc05486e7094a05d417e80430cb203042ef89c50db600c408486ab0d52059c210417581521334373822b047208d411b85f302e22944363417180860b7a0b7c0ff0176229a04cc0990d3d048601680fd0241034e108821501a503c618886e281a7046407880d282cf06e435f41578042024c36a80bd0d561afc15d826503be10f442b838f0db50486107821512cd03e62dd89d481d7) (ReplayFast.packedGroup 6 0x1e6c03287590f6202a43f686c5093e11ac0e780f10f0a046402b80bd0512077c1f18599041e1fd2078c7b1039e11ac036879b057e09d4078877081531b141e680bd02221f52042c0210fd6024c39d896b010a08b4155852701521dc2088c14f0f0900860d9830f00410286235849f0662089c0508065018e06f43a7874d0276060c13281ef0ad606440d0876903be17ea050c46b093e1cb4398872f03c60994073807703760f4408881a50bce1d0c2cc818d0b220f342fa874b0a2e123c15880a0821b01943b2402180420c4c1988027102a1fe418e874100ca01b43af87a10c0a257c08c810d1021008618980210405056e3ed814f0f1604642ec820d03f5053e0a7826e80431fe43a0806d0f4201943af8817063a0afc24f846b0042204c175841d037a09f40ef8857102209743a081bd0fb6043409d82150ee9008640b846b093e1fe43a0806d0f4201943af831d0126088c4088741037a1f6c08682150eea083401081ef06e6056c40c410d850a04320d9c3130365019e3d080670ebd06ce049830f0365071e39681eb0e9106ce0d981c713ba1d7a0d9c1b304070c4440a41b3902e1d0419881b30eea01943af800b0f42196433f88110bbe0acc3c541b3902e0cc40e3875f00161e840d9822c829f24bc0a741ad835a06c20ffc11d0cb507ee0dc8267125e0a220f5c74700161cca0f0c9830e71070e3a1806d0f4506ce4de82ef036605c20dac747095a1d120d9c2ef00660d5c18882cd0bfa103c0ee8a16835b13d4418417f90a60a440f540f9866203e43f2417385ea080a079c0f3023a035c148883c808b10944b28044808f0bd447a8363008e0f4c28084df054e02da0adc517048102a601080a88133141c04c41438f920c3c3e1413b8042185a09cc2e5083605c2098c07b026102661c4838706860262087c55f10be0a5c0a1410d8ff21e2c3ed82bf1475042e24a81b312ad03e6188804a801306e4004404b863200ae025880700961d0c036802b0f46012e18a804a81670d540e1404b8096201204ec1f7045d012e18a804b0056153401383ed01f202741de854d0166042c12940b3877a15340aa80b30a5e06d4348410b8a5e1a441268549052e04e4316409d877a153404e852f0d2209342a4885d0ace0a5c337868f0c5a09cc09c8798813b02743d440f98096009c253825281670c64420409d80ce1d9a025c31500950216036879a80970ef4015854d004e0fb4025852f094e1a44126854910ba150c2b38571047a08ec14082970cde1344267868f0cd218b41058273010a180c0aa8369086a0a84086810b0d121a3413584ef02e61692042c3bd094e14bc34882970c5a01244d1810f00da1d42025c02b004e01b43d4402b862a204418a880502fe153401383bd094e00ac042804b0ae20f7c04e404b8096021204ec1e10cd10216015806f0359012e0ff817e80570c5411b854d004e081411b804b03f600ac07c815b02fe129c29781ad077a1a440a8813b0462015434285cf06fa0dec1bb8371003e187434c86870d160134042809d016508c617387f8827719fc09d82190c4d07ee3f5817f094e0ef429782370a9a009c10281fa815319fc05489bc836b15c44de404b809606d2102c5490ae2270a025c31504621ed43e4817f094e14bc11b854d004e075432a804b040a199a025c02502fe129c1de852f046e1534013899500960bb402a85cf0b660b241fb84850ace1a44313868502760bf2118c3150fd508161a88571040905fe118817f004e01bc129417f804e2034013825b051a1f4401383190e9208dc0ad8027119a1f8c0bf80f10ef505fe0a686e904d215cc49d83df02fe02f43c8428d84b60a3401387d0851b0ef401383190e9208dc01387bd1442075432a8825096e0f7c330425b804e205a129c3190e91093634883510ce508c6013880c81f30bb407c829a810f021c118824d11b108de18c8236849b12a448a4237862a03bc4024231894612e446e4087897a021c25388de844f1f6449f8756840f0d7c103421980920a12106c8c50ee9032e21b80ca83630bd40d841c39436291a0dbc1b70385081e092897083d70f4c4a6409981320da20c4c029004a1cba0bdc17b0311075e148828d083106fe012896c81bf010c06f817083670a5c149849682bf1f7c17687d481bf0db417140278632009a056c42512ca113c0224027862a201418a80270e82121c0378065049e010c3af40a98f0a077c13f87d4808b23dc0228345124a141c06f4027804e1fe2051c0ad00b102260ac82e2810f12ec1264027804e02a40438319045e07dc0ea81ed0126113c05140878366009c04482cf06320c4412f879f0fb21cfc076815f0f66202404387e88367009c1708027059e0554036831d01520224191860d06321cd420d80370e8a0bac16a85bd0b660c441d0873a8153009c18c8078804f0c544028315036a009c0d980a900de1f220dac315035902a60ea80a883670c5404482cf004e0c6422a831105fa097c0ea81f7035a019411b875700ca06e432f8335096e0fa43b441ad86321d0207cc9770419009e18880270632022416782fd04be065c0eb80f90fb2040c318815f035a212207cc0f9029601bc39a87450e7606fc1e2414b862a1f2207cc2310f81009e01381fd03e2022416781f703da0c8c054895f0126113c24b843104a6133c1558547040e))) (q (q (ReplayFast.packedGroup 6 0xa601582c3057a0c5c0aa806d066201e4398873d0a56038c18e800712b6009c0f6860d0e8e00dc02e810904ca11b409a808b0b7a173c0e182d5083626dc08f83c310690076054800f0056004c010809300520072015c79900da092c39c4029862e0cc403c805313ba00a40368315038d00a61988079137a077c4ee895b0e66039401280290f2a02cc052804d0ae6100c18a87a7003604e41004029804a039445b859b12760cfc2b98267014a0b1c18a80390f4d007601080a9001e004c18b81e1066201e44ee895b137a077c00e806d062a07aa00ec73302ba1df2009c00f01520084049801300561f6c36c8067003a205c08089dd0ff20b9c01e829f0f6900761988321000e11c43fc8043005a26f42ef877503be00a418c8815093e06ec0b288130a42106c24682570bea1ed42cc802f00a223f4068801c805b010c500812f0059004e00780a900420b0c1988093002600ac3ed86d90f1609940338319102a06ec01a881713ba18143fc826d05ce00f43da81d3022e0bf43284035902a11b40dd82650f421b6415e833106420b2c04587f91022177c4de80430212077c48c813507a217d42f3828b019216440c683af0756204c28b8a63103100ae00782c080271f6c3d080e30f15003e054802101260114007802b062e0b0c41c8331062a050c023801305da04ec39687470a561d140dd80ad08da1d2424f81e3006a1d2c0c68a2706e900d61ef80f50562140416b855f0236217406b4013862a011c0a1883901aa1d1c0dd846d002602043a54013862a20e406a81430e8e00f439a846d03761a8c07a82b107c6004c02a818902ca02ac1fa84ff048200d41474055917e08940f3401387c60ac4236883901ea1d24098818902ca1adc05583f703221404120810f051e023400940478e86013c40e40398802053403281b68057011418b800f008a02a40108331012600ac0a18739044e0b0c01c815f134a03e201cc331004e1f8c3ee8783057a11c419985cd0b6215ac01286c102920fdc01c804d018e02141f180f880730cc401381a902a20abc32a87e501d60152015c00f008a02a4010802b0e621d0c1c7831f04ca0af418a8747037611b44a780ef008d00ae027809f0056043404f802b066208da015c2ed009e0094198802b0f1e044411f402b80ee013c1988027005600e432a882501121e3204fc331013e08dc06a409f80ee013c01283150f1e207418f838f04fe09940dc80de81130c84078881a807301dc19887bb0f6e1dfc013831f071e03343de402b804e00ac01c407781d2084201cc82502c61e32015c02705862694015882b02c61e4a007c045079a00e4007811d146e07fa01cc045062e02a419880930446089a007c045062e00840548089009e011415e80930d421a7439880bd04ca06ec236803d0e6a039c39e831d04461cb40608039086e06440778189008e1cbc050894f00ee1d241c88393001e087c04f815308321d2c258823481df03fc2ed816f0176149c28b821705ba0a643a58279096216b2073c04f03761cc413280bd0d4619640d880c188da11cc0da80ab02ca03044a040bd85860cc417282ed0a5606b43a24089808a0c5c02280a900420cc418a878f0e8e009413f81df10ae1d9406a81e305da03ba023c0c70e62039c397404581ee092c07b80bd01520084049804701120b4442886d9102a1ed43af81cd0802062c01e881305ce1fe4022881702420ada044c2bd10221e2c40a831f071e09940dd846d129e172c06e859f00a2069c0a687b4808f03dc07980a9017a008404986d90f16205407e82ed05ce088c3fc88130ebe022402389ed0eea206440b80e70376078c0c683d10bcd03f605e8021015203dc40a878b027e205c13281bb007a11b43da81d301fa01443ba802902ca204c0c881d7041204f4329413f817a008405480f7102a1e2c36b86d3057a0c8409f87750052039c0dd894f007a0fc435b839107261ed440983ff07f2074c0c88569131a164c2618819030a146c31b413f833203f40d4813f0f6903de05e80a901ee00820a1c1f50e7104ee027810c81ef1d04027881481df20a411f89ed104502f618c8741004202a405e82e701de092433f87f881df008407780f70e81044615d89bc81df1d0404980a90446092205ec0ef017a1d0408c81e50cfe0cc401382c30fb6205c3fc815b03721ed432a81d510260bf4219892c817b1d0405e80f78662009c10c87db102e20443c5891d01e30e3c066c265037211c406640df809a03342b5819f126502f63a080250fb61e2c12482bb10ad02ae030874481532994010833102960a72051c99b054a215c02089b2811305cc123408581fe271c42c40818962015428d89e6806b02044f0402d8086286c0168085140a010c01680f700f600d44bd815901bd021602185df014602ac044883a804300840a1406584ee058202bc50705b5008601087eb062e00843f586c50662024c39d808500da01943cd875900ae009c302895f035e084c3f881090fda1e1415581bd0842149c3b8405786621f9c02b825f0fde01943ac806d0f360c7415f86c50fe61074252847104461fb41ef80bd0f0a0e3c115898b0b7a17d4131405780ca1d64036879b063a0afc362887d0fe6015c32a87f108d606f411187ed01521dc413a88390f0902a62ec8785071e09443ea405780ae0c543f8405780da) (ReplayFast.packedGroup 6 0x14005800706120024002800b000e02cc00d81ed0612017400f8740803700140058007016600e418380a900360b9403a401f800a002c0038307092e02a41d689fd00350066053800f860e02a2002c005001d004601280a8800b0c24002801c801f0114002c00f0022215c1eb812509c60014092825903e5004601a800f000a028a007c1f70126088a002c02b0626007c1e98125076e009c007899b007e010400b83b50a7e150412180db0009003e511802b06220c1c4cd8041003200444af8487024a0e641e982070336007c05d8033024e003c0ed8407004100ae013899b0022005c0928a23005600b41eb830d02fe024410980bf0282051c2248580805b009c01a402b87a604941d9836f06da288c4cd8041024e00fc3b0807912be000c0238243129a010c0928857033a1244065846700a1009e4af83150612008e001830f015100860b68168801f07640b3800e803f024403b400f826e003c0cb86290c66186c04d801f00d21784309858b050e012402986390506030c317828104e1007e2a6801f0c690036035800b8f420c2401640098002205a003c06d026e032402a8035003a0034010802300560c5c009802501da002400380650016074400d808113ba15cc516897d08da1f34039400780aa00d400e8317002600940378077004e075400389bd0bbe15b451281df04fe00f4094812d01f605140258209055a00ba004c03500120c5403240098192015401a801d001a0084011802b062e004c01280ed00de01dc23980810a36002c02d85730ad600bc02e893b1256016408480090079008e00e8137019201540fb800306320272006c035062a00d4047801301da019401180810ae624ec2c7897d03960c3c02a84010019016e00181ed0016000a02cc1ed0c1a01740ba803f0256034a01bc037049d014e01b8112809300dc08a4045806e1d7a01cc0370e59007601b801c803f021c013801f00ce12cc01c401f897212ac02c400d88da053404b4005817e04140a04001806a00043e4800d0616205400287f90cca0c1c40987eb014e02f2006c03507ca20640298815093a0f9c3d0846b060e1fac1868741004a02343ed4005806a00141858814800b00dc3af803508e226f40ef80430092204419580450bea100c00f8599061a1d040de81a3034a001400682611352168406e80c50f16271406c87a100f60602024c0370ebe070401a4045806e1d7c00087c9006a11c44de81df0656012440c83070fd601fc409849b091a106c0b882e5003602f2000c045006a00041f383e510320f3c40887a100a620542fc85c709320222022c03500020f3c1f28819102214bc1958053102a128416f4001806e014c40a804509421d7c01a86d50db207dc18387eb0002204c17d807f10320c343a08239004a01843fc832700c6204403885f50092077c02d805d002200640208123130202dc04c4071806e1d7c36c86d5006a014c40a84a1008a0c1c3f5830d0e8207dc11c802500c21fe419380631022007c2cc8187009a0e3c06e878b1382098450a4063824a215c4a6825903be14b414a82b9016e17d40a0801f01ba0132030c03703ee00d43af83070fd60c3411c8053102a0af4250846b008626f413d81c1138a077c20d8811043a1e2a000c03700a62054022846b006a1d7c00089450ff2179c02189bd04f607042e281df083607a44084053861600d2022c035039202f201bc037061a023c01bc045006e0282024c46b009101160098037806e02940224049893a0dd2022c071006f01141858036808b011401bc03701920152022c03700a6012402287f280a7014c01b87f1008b0bdc022405380a600dc377804505e20bdc3f381570fdd014e172804587c200dc15487ea806f014c022804f00ae00dc032405786160c5401a404580c61f240318309005500de1f3857900c20302005c06500160112003c045000e00da024c049060e0332019c35707a602ec17c805707060d941ab8033017602c41e9864500fa08a41ea81270a7e05ea066c04901930c3c01a40c785d2208a060c04f01aa0b944e68232817b0c343a040b3861a023a024c079009102b617d8469019e1192054c7eb06120152052c30900a605f2024c0a5013e012403180a88157231c40940a986121f22024c09f00920714052c0a5013e014c18488150fd6013c0be40a5813e0214038409f813e0c34050c3090e81027e01a83170025023e18b8034811b03b40e8851b06e5018621b89fd00c1022e110810a801303a40044089878212a4151408580ca013c02a408183a2013203cc30b004d003e007810280ef003c366406f801e1b42036c00f0fb101a600783c680cf003c4894065801e202a02cc00f11b5015600787e880a3003c4744047801e1c2a022c00f101900f600787888073003c46c4037801e1fda01ac00f100900be007880e805b003c3cf402b801e1f1a010c00f0f650076007875c80271cfc007c00f0042004c037873b062e1faa009c00f004201bc1898300801f007401580130662003c0fb8003062e1d7a015c0130662003c0fb829c80270c5418c801280530164008808e803b01a40074013848a003e05480210126003c009801d062e00a40aa806d00560b0c19880790e7a14ac351800712b6009c0f681fd0e8e017407d803d08da06ec39a818f005a06240b282b50e8900b645f8291092d)) (q (ReplayFast.packedGroup 4 0x1400080b3135208e406e800d04250016002800f0032015c40a80070032005a003c01b003a027c00c80070042002c057857312fa204c00c80010045008604f80250032001c0008021009a15cc4be88130047231c3e44021803a027c01280190002020c3e48813023205e42ef87f8803b00643ba401b8dde001200cc3090009005e00080b30471004e1838005806a000402b80230039000e0018309000a0022006c219023200a2002c0050007000402b801d006a000c01040058036000418487c9013e00140064007800206aa002c091013e0d1c00081f1060e0f9c0fe86ef0152004400280b7002620e44e281190086050406e81ab000d004e37783070152027c1f3834700020c240d582190025001650d8004802715e4003c057037e038400380c70ffd001e1fd8812800b000402b86e50dc21b240bc86bc8003015c000816b00c9000600f80070002277400440018002001c01a80b30e82204c00c87f88003001c01a807f000e02cc3a081f7000e00d400f8307007602a42b6800500ae02cc027800b000206f436c8009006e07b408b8497002e00fc02e85d701160a5c0ca81330c1202b40bb81dd01b2017c12a83f7020e0b1404a40018002001e18480b30026015c003800b061e0212010c3530151007e02283090039006e1848044800b) (q (ReplayFast.packedGroup 1 0x4c40a87c90152001c2b9897d0156027c00881f90f6a08e405c803103e2084c0ed80b50326086c00a400780ae027c00980110032002436c86d5102a) (ReplayFast.packedGroup 0 0x1f0032000405980570006001436a86d90012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18158 : (runProg 6 (evenMask 217) (s18158,get4 s18158 0) p18158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h46 h68 h85 h94 h102 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u38 := (R u102 Z1905 102)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18158 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6854 u4 4) u68 68),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1229,Z2560,Z3833⟩,⟨⟨(R u65 Z450 65),Z7148,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1553,Z2797,(R Z5783 u120 120)⟩,⟨⟨(R Z720 u94 94),Z7794,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u37 Z1880 37),(R u108 Z3095 108),Z6372⟩,⟨Z989,(R u108 Z2270 108),Z3441,(R (R Z6767 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6877 u4 4) u68 68),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1353,Z2621,Z5146⟩,⟨⟨(R u91 Z544 91),(R Z7349 u94 94),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1625,Z2863,(R (R Z5955 u4 4) u68 68)⟩,⟨⟨Z757,(R Z7838 u46 46),Z757,Z757⟩,(R u37 Z1961 37),Z3196,Z6694⟩,⟨(R u21 (R Z1063 u5 5) 21),Z2394,Z3574,(R (R (R Z6787 u4 4) u46 46) u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6944,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1392 91),Z2655,(R Z5378 u120 120)⟩,⟨⟨(R Z612 u68 68),Z7466,(R Z612 u68 68),(R Z612 u68 68)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2930 121),(R (R (R Z5988 u4 4) u68 68) u94 94)⟩,⟨(R Z825 u72 72),(R u57 Z2070 57),Z3257,(R (R (R Z6725 u4 4) u46 46) u68 68)⟩,⟨Z1107,Z2445,Z3649,(R (R (R Z6818 u4 4) u68 68) u94 94)⟩⟩,⟨⟨⟨(R u8 Z355 8),(R Z7022 u46 46),(R u8 Z355 8),(R u8 Z355 8)⟩,Z1447,(R Z2694 u120 120),(R Z5490 u120 120)⟩,⟨⟨Z673,(R Z7702 u94 94),Z673,Z673⟩,(R Z1815 u97 97),(R u121 Z2977 121),(R (R Z6016 u4 4) u68 68)⟩,⟨Z908,(R u108 Z2198 108),(R Z3316 u120 120),(R (R Z6743 u4 4) u68 68)⟩,⟨(R u21 Z1152 21),Z2476,Z3758,(R (R (R Z6836 u4 4) u68 68) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6859 u4 4) u68 68),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1253 u72 72) u120 120),Z2580,Z3861⟩,⟨⟨Z486,Z7180,Z486,Z486⟩,(R u91 Z1585 91),Z2813,(R Z5819 u120 120)⟩,⟨⟨Z724,(R Z7806 u46 46),Z724,Z724⟩,(R u102 (R u101 Z1933 101) 102),(R u57 Z3106 57),(R Z6528 u94 94)⟩,⟨Z1016,(R u108 Z2275 108),Z3449,(R (R Z6771 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6881 u4 4) u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1377 27),Z2630,Z5193⟩,⟨⟨(R u91 Z555 91),Z7373,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1642,Z2868,(R (R Z5962 u4 4) u68 68)⟩,⟨Z761,(R u37 Z1971 37),(R Z3209 u94 94),Z6710⟩,⟨Z1095,Z2407,Z3602,(R (R Z6791 u4 4) u68 68)⟩⟩,⟨⟨⟨Z247,Z6974,Z247,Z247⟩,(R u27 Z1404 27),Z2659,(R Z5408 u120 120)⟩,⟨⟨(R Z640 u5 5),Z7509,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1735 u38 38),(R u121 Z2935 121),(R (R Z5996 u4 4) u68 68)⟩,⟨(R Z829 u72 72),Z2126,Z3262,(R (R Z6729 u4 4) u68 68)⟩,⟨Z1111,(R u108 Z2462 108),Z3668,(R (R (R Z6823 u4 4) u46 46) u68 68)⟩⟩,⟨⟨⟨(R u8 Z363 8),Z7058,(R u8 Z363 8),(R u8 Z363 8)⟩,(R u21 Z1467 21),(R Z2699 u120 120),(R Z5568 u120 120)⟩,⟨⟨Z679,Z7744,Z679,Z679⟩,Z1821,(R u57 (R u27 Z3003 27) 57),(R (R Z6024 u4 4) u68 68)⟩,⟨Z932,Z2222,Z3341,(R (R Z6747 u4 4) u68 68)⟩,⟨Z1182,(R u108 Z2480 108),Z3811,(R (R Z6840 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6869 u4 4) u46 46) u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 (R u91 Z1293 91) 121),Z2587,Z3875⟩,⟨⟨Z507,Z7267,Z507,Z507⟩,(R u91 Z1592 91),Z2850,(R Z5849 u120 120)⟩,⟨⟨Z739,Z7811,Z739,Z739⟩,(R u102 (R u101 Z1937 101) 102),(R u121 Z3132 121),(R Z6606 u46 46)⟩,⟨Z1028,(R u37 Z2294 37),Z3496,(R (R Z6777 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6895 u46 46),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z1381 91),Z2644,Z5317⟩,⟨⟨Z577,(R Z7384 u46 46),Z577,Z577⟩,Z1652,Z2873,(R (R Z5972 u4 4) u68 68)⟩,⟨Z770,Z2011,Z3234,(R (R Z6715 u4 4) u68 68)⟩,⟨(R u21 Z1099 21),(R (R Z2429 u103 103) u109 109),Z3632,(R (R Z6796 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z7006,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u91 Z1424 91),Z2663,Z5444⟩,⟨⟨Z645,Z7542,Z645,Z645⟩,Z1786,(R u121 Z2940 121),(R (R Z6000 u4 4) u68 68)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 Z2147 108),Z3280,(R (R Z6733 u4 4) u68 68)⟩,⟨Z1115,(R u108 Z2467 108),Z3691,(R (R Z6827 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z373 8),(R Z7076 u46 46),(R u8 Z373 8),(R u8 Z373 8)⟩,(R Z1496 u94 94),(R u37 (R u21 Z2716 21) 37),(R Z5694 u120 120)⟩,⟨⟨Z698,Z7775,Z698,Z698⟩,(R u108 Z1849 108),(R u121 (R u91 Z3029 91) 121),(R Z6146 u46 46)⟩,⟨(R u27 Z941 27),(R u108 Z2254 108),Z3376,(R (R Z6754 u4 4) u68 68)⟩,⟨Z1194,(R u121 Z2516 121),Z3817,(R (R Z6845 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z6873 u4 4) u46 46) u68 68),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1324,Z2593,Z3890⟩,⟨⟨Z511,Z7299,Z511,Z511⟩,Z1606,(R (R Z2857 u103 103) u120 120),(R Z5870 u120 120)⟩,⟨⟨Z752,Z7815,Z752,Z752⟩,(R u102 (R u101 Z1941 101) 102),Z3167,Z6616⟩,⟨(R Z1039 u68 68),Z2382,Z3519,(R (R (R Z6782 u4 4) u68 68) u94 94)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6926 u46 46),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1385 91),Z2651,Z5326⟩,⟨⟨Z603,(R Z7455 u46 46),Z603,Z603⟩,(R Z1656 u94 94),Z2877,(R (R Z5982 u4 4) u68 68)⟩,⟨(R u8 Z785 8),(R u8 Z2031 8),Z3245,(R (R (R Z6720 u4 4) u68 68) u94 94)⟩,⟨(R u21 Z1103 21),(R (R Z2434 u103 103) u109 109),Z3641,(R (R Z6802 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z7011,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,(R u91 Z1428 91),Z2667,Z5462⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z7663,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1799,(R u57 Z2948 57),(R (R (R Z6008 u4 4) u46 46) u68 68)⟩,⟨(R Z878 u85 85),Z2170,(R Z3311 u120 120),(R (R Z6738 u4 4) u68 68)⟩,⟨(R Z1144 u85 85),Z2471,Z3750,(R (R (R Z6831 u4 4) u68 68) u94 94)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z7129,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1522,(R Z2776 u38 38),(R Z5775 u120 120)⟩,⟨⟨Z704,(R Z7786 u46 46),Z704,Z704⟩,(R u108 Z1858 108),Z3052,Z6286⟩,⟨(R u91 Z977 91),(R u108 Z2265 108),Z3384,(R (R Z6760 u4 4) u68 68)⟩,⟨Z1208,Z2547,Z3822,(R (R (R Z6850 u4 4) u46 46) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6855 u4 4) u68 68),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1250 u72 72) u120 120),Z2570,Z3835⟩,⟨⟨Z459,Z7150,Z459,Z459⟩,(R u27 Z1565 27),(R u102 Z2799 102),(R Z5784 u120 120)⟩,⟨⟨(R Z721 u94 94),Z7795,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u37 Z1885 37),Z3096,(R Z6518 u94 94)⟩,⟨Z1002,(R u108 Z2271 108),Z3443,(R (R (R Z6768 u4 4) u68 68) u94 94)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6878 u4 4) u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1355 u94 94),Z2623,(R Z5153 u120 120)⟩,⟨⟨(R u91 Z548 91),Z7362,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1626,Z2864,(R (R Z5956 u4 4) u68 68)⟩,⟨⟨Z758,(R Z7839 u46 46),Z758,Z758⟩,(R u37 Z1962 37),Z3198,Z6696⟩,⟨(R u21 (R Z1065 u5 5) 21),Z2395,Z3575,(R (R Z6788 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6947,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1393 91),Z2656,Z5379⟩,⟨⟨Z618,Z7467,Z618,Z618⟩,Z1712,(R u121 Z2931 121),(R (R Z5990 u4 4) u68 68)⟩,⟨Z826,(R u121 Z2093 121),Z3258,(R (R Z6726 u4 4) u68 68)⟩,⟨Z1108,Z2455,Z3661,(R (R Z6819 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z7025 u46 46),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u21 Z1449 21),(R Z2695 u120 120),(R Z5495 u120 120)⟩,⟨⟨Z674,(R (R Z7719 u46 46) u94 94),Z674,Z674⟩,(R (R Z1817 u97 97) u103 103),(R u121 Z2979 121),(R (R Z6018 u4 4) u68 68)⟩,⟨Z909,(R u108 Z2201 108),Z3325,(R (R Z6744 u4 4) u68 68)⟩,⟨(R u21 Z1164 21),Z2477,Z3774,(R (R (R Z6837 u4 4) u68 68) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6860 u4 4) u68 68),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u57 (R u27 Z1267 27) 57),Z2581,Z3863⟩,⟨⟨Z496,Z7207,Z496,Z496⟩,(R u91 Z1586 91),Z2827,(R Z5834 u120 120)⟩,⟨⟨Z728,(R Z7807 u46 46),Z728,Z728⟩,(R u102 (R u101 Z1934 101) 102),(R u57 Z3111 57),Z6538⟩,⟨Z1019,(R u37 Z2287 37),Z3460,(R (R (R Z6773 u4 4) u46 46) u68 68)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6883 u4 4) u68 68),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1378 91),Z2639,Z5205⟩,⟨⟨(R u91 Z557 91),Z7375,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1649,Z2870,(R (R Z5966 u4 4) u68 68)⟩,⟨Z764,(R u37 Z1972 37),(R Z3210 u94 94),Z6712⟩,⟨(R u21 Z1096 21),Z2415,Z3603,(R (R Z6792 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z6979,(R u8 Z261 8),(R u8 Z261 8)⟩,(R u91 Z1421 91),Z2660,Z5409⟩,⟨⟨(R Z642 u5 5),(R Z7519 u94 94),(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1737 u38 38),(R u121 Z2936 121),(R (R Z5997 u4 4) u68 68)⟩,⟨Z830,Z2137,Z3263,(R (R Z6730 u4 4) u68 68)⟩,⟨Z1112,Z2464,Z3670,(R (R Z6824 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z367 8),Z7060,(R u8 Z367 8),(R u8 Z367 8)⟩,Z1470,(R u37 Z2703 37),(R Z5573 u120 120)⟩,⟨⟨Z682,Z7771,Z682,Z682⟩,Z1824,(R u57 (R u27 Z3012 27) 57),(R (R Z6026 u4 4) u68 68)⟩,⟨Z933,(R u108 Z2250 108),Z3372,(R (R Z6748 u4 4) u68 68)⟩,⟨Z1183,Z2481,Z3813,(R (R (R Z6842 u4 4) u46 46) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6870 u4 4) u46 46) u68 68),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 (R u91 Z1295 91) 121),Z2588,Z3880⟩,⟨⟨Z508,Z7268,Z508,Z508⟩,(R u91 Z1596 91),(R (R (R Z2853 u103 103) u117 117) u120 120),(R Z5857 u120 120)⟩,⟨⟨Z746,Z7812,Z746,Z746⟩,(R u102 (R u101 Z1938 101) 102),(R u121 Z3138 121),Z6610⟩,⟨Z1030,(R u37 Z2296 37),Z3508,(R (R Z6778 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6898,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z1382 91),Z2645,Z5320⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z7397,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,(R Z1653 u94 94),Z2874,(R (R Z5974 u4 4) u68 68)⟩,⟨Z773,(R u8 Z2021 8),Z3236,(R (R Z6716 u4 4) u68 68)⟩,⟨(R u21 Z1100 21),(R (R Z2430 u103 103) u109 109),Z3633,(R (R Z6798 u4 4) u68 68)⟩⟩,⟨⟨⟨Z300,Z7007,Z300,Z300⟩,(R u91 Z1425 91),Z2664,Z5447⟩,⟨⟨(R Z665 u69 69),Z7545,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1787,(R u121 Z2941 121),(R (R (R Z6005 u4 4) u46 46) u68 68)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u108 Z2154 108),Z3288,(R (R Z6734 u4 4) u68 68)⟩,⟨Z1133,(R u108 Z2468 108),Z3694,(R (R Z6828 u4 4) u68 68)⟩⟩,⟨⟨⟨Z406,Z7079,Z406,Z406⟩,Z1504,Z2753,(R Z5734 u120 120)⟩,⟨⟨Z699,(R Z7782 u46 46),Z699,Z699⟩,Z1850,(R u121 (R u91 Z3038 91) 121),Z6170⟩,⟨(R u27 Z954 27),(R u108 Z2257 108),Z3378,(R (R Z6756 u4 4) u68 68)⟩,⟨(R Z1196 u85 85),(R u121 Z2529 121),Z3818,(R (R Z6846 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6874 u4 4) u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1347,Z2594,Z4937⟩,⟨⟨(R u27 Z518 27),(R Z7301 u46 46),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1620,Z2860,(R Z5871 u120 120)⟩,⟨⟨Z753,(R Z7833 u46 46),Z753,Z753⟩,(R u102 Z1957 102),Z3173,Z6622⟩,⟨(R Z1040 u68 68),Z2385,Z3521,(R (R Z6783 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6937,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z1387 91),Z2652,(R Z5359 u120 120)⟩,⟨⟨(R u108 Z604 108),(R Z7462 u46 46),(R u108 Z604 108),(R u108 Z604 108)⟩,(R Z1658 u94 94),Z2878,(R (R Z5983 u4 4) u68 68)⟩,⟨Z807,(R Z2032 u38 38),Z3246,(R (R Z6721 u4 4) u68 68)⟩,⟨(R u21 Z1104 21),Z2435,Z3642,(R (R Z6803 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z7013,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,(R u91 Z1429 91),Z2668,Z5466⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z7664,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R (R Z1812 u97 97) u103 103),(R u57 Z2949 57),(R (R Z6010 u4 4) u68 68)⟩,⟨Z883,Z2188,Z3313,(R (R Z6739 u4 4) u68 68)⟩,⟨(R (R Z1145 u85 85) u94 94),(R u108 Z2472 108),Z3752,(R (R (R (R Z6833 u4 4) u46 46) u68 68) u94 94)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z7133,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1524,(R Z2777 u38 38),Z5776⟩,⟨⟨Z706,Z7788,Z706,Z706⟩,(R u108 Z1861 108),(R Z3073 u44 44),Z6288⟩,⟨(R u91 Z980 91),(R u108 Z2266 108),Z3415,(R (R Z6762 u4 4) u68 68)⟩,⟨(R u8 Z1211 8),Z2553,Z3823,(R (R Z6851 u4 4) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z6857 u4 4) u46 46) u68 68),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1251 u72 72) u120 120),Z2571,Z3854⟩,⟨⟨Z472,Z7151,Z472,Z472⟩,(R u27 Z1571 27),(R (R Z2801 u117 117) u120 120),(R Z5785 u120 120)⟩,⟨⟨(R Z722 u94 94),(R Z7803 u46 46),(R Z722 u94 94),(R Z722 u94 94)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u108 Z3097 108),(R Z6520 u94 94)⟩,⟨(R Z1012 u4 4),(R u108 Z2272 108),Z3446,(R (R Z6769 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6879 u4 4) u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1356 u94 94),Z2626,Z5155⟩,⟨⟨(R u91 Z550 91),(R Z7371 u46 46),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1640,Z2865,(R (R Z5958 u4 4) u68 68)⟩,⟨Z759,(R u37 Z1969 37),(R Z3206 u94 94),Z6698⟩,⟨(R u21 (R Z1066 u5 5) 21),Z2404,Z3591,(R (R Z6789 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6948 u94 94),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1394,Z2657,(R Z5404 u120 120)⟩,⟨⟨Z628,(R Z7477 u46 46),Z628,Z628⟩,(R Z1733 u38 38),(R u121 Z2932 121),(R (R Z5992 u4 4) u68 68)⟩,⟨(R Z827 u72 72),(R (R Z2112 u97 97) u109 109),Z3259,(R (R Z6727 u4 4) u68 68)⟩,⟨Z1109,(R (R Z2458 u44 44) u46 46),Z3663,(R (R Z6820 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z357 8),Z7045,(R u8 Z357 8),(R u8 Z357 8)⟩,(R u21 Z1455 21),(R Z2696 u120 120),(R Z5504 u120 120)⟩,⟨⟨Z676,(R Z7723 u94 94),Z676,Z676⟩,Z1818,(R u121 Z2981 121),(R (R Z6020 u4 4) u68 68)⟩,⟨Z930,(R u108 Z2203 108),Z3326,(R (R Z6745 u4 4) u68 68)⟩,⟨Z1180,(R u108 Z2478 108),Z3799,(R (R (R Z6838 u4 4) u68 68) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6861 u4 4) u68 68),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u57 (R u27 Z1269 27) 57),Z2582,Z3866⟩,⟨⟨Z501,(R Z7244 u94 94),Z501,Z501⟩,(R u91 Z1590 91),Z2829,(R Z5843 u120 120)⟩,⟨⟨Z731,Z7808,Z731,Z731⟩,(R u102 (R u101 Z1935 101) 102),(R u57 Z3112 57),(R Z6578 u46 46)⟩,⟨Z1022,(R u37 Z2290 37),Z3491,(R (R Z6775 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6892,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1379 91),Z2641,(R Z5294 u120 120)⟩,⟨⟨(R u91 Z558 91),Z7376,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1650,Z2871,(R (R Z5968 u4 4) u68 68)⟩,⟨Z765,(R u37 Z1973 37),Z3211,(R (R Z6713 u4 4) u68 68)⟩,⟨(R u21 Z1097 21),Z2418,Z3604,(R (R Z6794 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z7001,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R u91 Z1422 91),Z2661,(R Z5412 u120 120)⟩,⟨⟨(R Z643 u5 5),(R Z7520 u94 94),(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1762 u97 97),(R u121 Z2938 121),(R (R Z5998 u4 4) u68 68)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2140 u44 44) u46 46),Z3264,(R (R Z6731 u4 4) u68 68)⟩,⟨Z1113,Z2465,Z3689,(R (R Z6825 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z368 8),(R Z7062 u46 46),(R u8 Z368 8),(R u8 Z368 8)⟩,(R (R Z1494 u85 85) u94 94),(R u37 (R u21 Z2710 21) 37),(R Z5639 u120 120)⟩,⟨⟨Z685,Z7773,Z685,Z685⟩,Z1830,(R u57 (R u27 Z3014 27) 57),Z6138⟩,⟨Z934,(R u108 Z2251 108),Z3373,(R (R Z6749 u4 4) u68 68)⟩,⟨Z1184,Z2485,Z3814,(R (R Z6843 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6871 u4 4) u46 46) u68 68),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 (R u91 Z1296 91) 121),Z2590,Z3881⟩,⟨⟨Z509,Z7270,Z509,Z509⟩,(R u91 Z1597 91),(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z5859 u120 120)⟩,⟨⟨Z749,Z7813,Z749,Z749⟩,(R u102 (R u101 Z1939 101) 102),(R u121 Z3144 121),Z6612⟩,⟨Z1033,Z2374,Z3509,(R (R Z6779 u4 4) u68 68)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z6923,(R Z87 u68 68),(R Z87 u68 68)⟩,(R u91 Z1383 91),Z2646,(R Z5323 u120 120)⟩,⟨⟨Z592,(R (R Z7438 u46 46) u94 94),Z592,Z592⟩,(R Z1654 u94 94),Z2875,(R (R Z5976 u4 4) u68 68)⟩,⟨Z776,(R u8 Z2029 8),Z3240,(R (R Z6717 u4 4) u68 68)⟩,⟨(R u21 Z1101 21),(R (R Z2432 u103 103) u109 109),Z3635,(R (R (R Z6800 u4 4) u46 46) u68 68)⟩⟩,⟨⟨⟨(R Z326 u5 5),Z7008,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u91 Z1426 91),Z2665,(R Z5450 u120 120)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z7562,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1788,(R u121 Z2943 121),(R (R (R Z6006 u4 4) u46 46) u68 68)⟩,⟨(R u65 Z859 65),(R u108 Z2156 108),Z3294,(R (R Z6736 u4 4) u68 68)⟩,⟨Z1134,Z2469,Z3707,(R (R (R Z6829 u4 4) u68 68) u94 94)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z7087,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1507,Z2764,Z5741⟩,⟨⟨Z701,(R Z7784 u46 46),Z701,Z701⟩,(R u108 Z1852 108),(R u121 (R u91 Z3040 91) 121),Z6262⟩,⟨(R u91 Z971 91),(R u108 Z2258 108),Z3380,(R (R (R Z6758 u4 4) u46 46) u68 68)⟩,⟨(R Z1200 u85 85),(R (R Z2537 u97 97) u117 117),Z3820,(R (R Z6847 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6875 u4 4) u68 68),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1348,Z2600,(R Z5053 u120 120)⟩,⟨⟨(R u27 Z522 27),Z7312,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1621,Z2861,(R (R Z5953 u4 4) u68 68)⟩,⟨⟨Z754,(R Z7835 u46 46),Z754,Z754⟩,(R u37 Z1959 37),Z3176,Z6624⟩,⟨(R Z1041 u68 68),Z2388,Z3524,(R (R Z6784 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6938,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z1388 91),Z2653,Z5376⟩,⟨⟨(R u108 Z607 108),Z7463,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u37 (R u1 Z1666 1) 37),Z2879,(R (R Z5984 u4 4) u68 68)⟩,⟨Z819,(R (R (R Z2062 u72 72) u103 103) u120 120),Z3247,(R (R Z6722 u4 4) u68 68)⟩,⟨(R u21 Z1105 21),Z2443,Z3644,(R (R Z6804 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z7014,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,(R u91 Z1430 91),Z2670,Z5468⟩,⟨⟨Z671,Z7665,Z671,Z671⟩,(R (R Z1813 u97 97) u103 103),(R u121 Z2973 121),(R (R Z6012 u4 4) u68 68)⟩,⟨Z904,(R Z2193 u44 44),(R Z3314 u120 120),(R (R Z6740 u4 4) u68 68)⟩,⟨(R (R Z1146 u85 85) u94 94),(R u108 Z2473 108),Z3754,(R (R (R Z6834 u4 4) u68 68) u94 94)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z7139 u46 46),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1525,(R Z2778 u38 38),(R Z5779 u120 120)⟩,⟨⟨Z708,Z7789,Z708,Z708⟩,(R Z1867 u68 68),(R Z3076 u44 44),(R Z6358 u94 94)⟩,⟨(R u91 Z982 91),(R u108 Z2267 108),Z3425,(R (R Z6764 u4 4) u68 68)⟩,⟨(R u8 Z1221 8),Z2557,Z3824,(R (R Z6852 u4 4) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6858 u4 4) u68 68),(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1252 u72 72) u120 120),Z2577,Z3858⟩,⟨⟨Z480,(R Z7162 u46 46),Z480,Z480⟩,(R u27 Z1572 27),Z2806,(R Z5813 u120 120)⟩,⟨⟨(R Z723 u94 94),(R Z7805 u46 46),(R Z723 u94 94),(R Z723 u94 94)⟩,(R u102 (R u101 Z1932 101) 102),(R u108 Z3098 108),(R Z6526 u94 94)⟩,⟨(R Z1015 u4 4),(R u108 Z2274 108),Z3447,(R (R Z6770 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6880 u4 4) u68 68),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z1364 27),Z2627,(R Z5189 u120 120)⟩,⟨⟨(R u91 Z554 91),Z7372,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1641,Z2867,(R (R Z5960 u4 4) u68 68)⟩,⟨Z760,(R u37 Z1970 37),(R Z3208 u94 94),Z6700⟩,⟨(R u21 (R Z1067 u5 5) 21),Z2406,Z3598,(R (R Z6790 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6956,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1403 27),Z2658,Z5405⟩,⟨⟨(R Z639 u5 5),(R Z7478 u46 46),(R Z639 u5 5),(R Z639 u5 5)⟩,(R Z1734 u38 38),(R u121 Z2934 121),(R (R Z5994 u4 4) u68 68)⟩,⟨(R Z828 u72 72),Z2117,Z3260,(R (R Z6728 u4 4) u68 68)⟩,⟨Z1110,(R Z2460 u44 44),Z3666,(R (R Z6821 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z362 8),(R Z7047 u46 46),(R u8 Z362 8),(R u8 Z362 8)⟩,(R u21 Z1461 21),(R Z2698 u120 120),(R Z5505 u120 120)⟩,⟨⟨Z677,(R Z7728 u94 94),Z677,Z677⟩,Z1819,(R u121 Z2982 121),(R (R Z6022 u4 4) u68 68)⟩,⟨Z931,(R u108 Z2205 108),Z3337,(R (R Z6746 u4 4) u68 68)⟩,⟨Z1181,(R u108 Z2479 108),Z3810,(R (R Z6839 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z6862 u4 4) u68 68),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u121 (R u91 Z1284 91) 121),Z2583,Z3868⟩,⟨⟨Z506,(R Z7266 u46 46),Z506,Z506⟩,(R u91 Z1591 91),Z2830,(R Z5848 u120 120)⟩,⟨⟨Z733,Z7810,Z733,Z733⟩,(R u102 (R u101 Z1936 101) 102),(R u57 Z3117 57),(R Z6580 u46 46)⟩,⟨Z1026,(R u37 Z2291 37),Z3495,(R (R Z6776 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6893,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1380 91),Z2642,Z5315⟩,⟨⟨Z566,(R Z7383 u46 46),Z566,Z566⟩,Z1651,Z2872,(R (R Z5970 u4 4) u68 68)⟩,⟨Z768,(R u37 Z1974 37),Z3219,(R (R Z6714 u4 4) u68 68)⟩,⟨(R u21 Z1098 21),Z2427,Z3613,(R (R (R Z6795 u4 4) u68 68) u94 94)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z7004,(R u102 Z293 102),(R u102 Z293 102)⟩,(R u91 Z1423 91),Z2662,Z5437⟩,⟨⟨(R Z644 u5 5),(R Z7540 u46 46),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1765,(R u121 Z2939 121),(R (R Z5999 u4 4) u68 68)⟩,⟨(R u1 Z840 1),(R u108 Z2144 108),Z3265,(R (R Z6732 u4 4) u68 68)⟩,⟨Z1114,(R u108 Z2466 108),Z3690,(R (R Z6826 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u8 Z369 8),Z7074,(R u8 Z369 8),(R u8 Z369 8)⟩,(R (R Z1495 u85 85) u94 94),(R u37 Z2714 37),(R Z5689 u120 120)⟩,⟨⟨Z688,Z7774,Z688,Z688⟩,(R u108 Z1846 108),(R u57 (R u27 Z3015 27) 57),Z6140⟩,⟨Z935,(R u108 Z2252 108),Z3375,(R (R (R Z6753 u4 4) u68 68) u94 94)⟩,⟨Z1193,Z2511,Z3816,(R (R Z6844 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z6872 u4 4) u46 46) u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1307,Z2592,Z3883⟩,⟨⟨Z510,Z7292,Z510,Z510⟩,(R u91 Z1598 91),(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z5863 u120 120)⟩,⟨⟨Z751,Z7814,Z751,Z751⟩,(R u102 (R u101 Z1940 101) 102),Z3158,Z6614⟩,⟨(R Z1038 u68 68),(R Z2378 u109 109),Z3517,(R (R Z6781 u4 4) u68 68)⟩⟩,⟨⟨⟨Z88,Z6924,Z88,Z88⟩,(R u91 Z1384 91),Z2647,Z5325⟩,⟨⟨(R u108 Z598 108),Z7453,(R u108 Z598 108),(R u108 Z598 108)⟩,(R Z1655 u94 94),Z2876,(R (R Z5981 u4 4) u68 68)⟩,⟨Z777,(R u8 Z2030 8),Z3241,(R (R Z6719 u4 4) u68 68)⟩,⟨(R u21 Z1102 21),(R Z2433 u103 103),Z3639,(R (R Z6801 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R Z7010 u46 46),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R u91 Z1427 91),Z2666,(R Z5460 u120 120)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z7655,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1791,(R u121 Z2945 121),(R (R (R Z6007 u4 4) u46 46) u68 68)⟩,⟨(R u65 Z866 65),(R u108 Z2158 108),Z3302,(R (R (R Z6737 u4 4) u68 68) u94 94)⟩,⟨(R (R Z1142 u85 85) u94 94),Z2470,Z3718,(R (R (R Z6830 u4 4) u68 68) u94 94)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z7114,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1519,(R Z2774 u38 38),(R Z5749 u120 120)⟩,⟨⟨Z702,(R Z7785 u46 46),Z702,Z702⟩,(R u108 Z1855 108),(R u121 (R u91 Z3041 91) 121),Z6264⟩,⟨(R u91 Z973 91),(R u108 Z2260 108),Z3382,(R (R Z6759 u4 4) u68 68)⟩,⟨Z1201,Z2541,Z3821,(R (R Z6848 u4 4) u68 68)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6876 u4 4) u68 68),Z35,Z35⟩,Z1349,Z2606,(R Z5098 u120 120)⟩,⟨⟨Z534,(R (R Z7347 u46 46) u94 94),Z534,Z534⟩,Z1622,Z2862,(R (R Z5954 u4 4) u68 68)⟩,⟨⟨Z755,(R Z7836 u46 46),Z755,Z755⟩,(R u37 Z1960 37),Z3187,Z6628⟩,⟨(R u21 Z1055 21),Z2389,Z3525,(R (R Z6785 u4 4) u68 68)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6940 u46 46),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1390 91),Z2654,Z5377⟩,⟨⟨(R u108 Z610 108),Z7465,(R u108 Z610 108),(R u108 Z610 108)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2929 57),(R (R (R Z5986 u4 4) u68 68) u94 94)⟩,⟨(R Z824 u72 72),(R u57 Z2067 57),Z3251,(R (R Z6723 u4 4) u68 68)⟩,⟨Z1106,Z2444,Z3645,(R (R Z6805 u4 4) u68 68)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z7015,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1446,Z2693,(R Z5469 u120 120)⟩,⟨⟨Z672,Z7683,Z672,Z672⟩,(R (R Z1814 u97 97) u103 103),(R u121 Z2976 121),(R (R Z6014 u4 4) u68 68)⟩,⟨Z906,(R u108 Z2197 108),(R Z3315 u120 120),(R (R (R Z6742 u4 4) u46 46) u68 68)⟩,⟨Z1148,(R u108 Z2474 108),Z3756,(R (R (R Z6835 u4 4) u68 68) u94 94)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z7146 u46 46),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1526,(R Z2779 u38 38),Z5780⟩,⟨⟨Z710,Z7791,Z710,Z710⟩,(R u37 Z1879 37),Z3089,Z6370⟩,⟨Z985,(R u108 Z2269 108),Z3437,(R (R Z6765 u4 4) u68 68)⟩,⟨Z1228,Z2558,Z3825,(R (R Z6853 u4 4) u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18158 ok18158)
