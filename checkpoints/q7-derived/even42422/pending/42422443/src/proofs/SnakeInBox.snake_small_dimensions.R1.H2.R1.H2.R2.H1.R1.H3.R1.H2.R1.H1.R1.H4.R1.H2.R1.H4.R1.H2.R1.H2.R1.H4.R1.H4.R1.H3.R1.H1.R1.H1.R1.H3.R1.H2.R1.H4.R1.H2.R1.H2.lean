import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s36746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14167680482238421270592) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 878307492130979886) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 9372080988917983051816) (lf 680003) (lf 680003)) (node (lf 134706081079493) (lf 8191345237617185357836) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 9961593097067773902854) (lf 3178801) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403384938639) (lf 1117018065000661092) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738501) (lf 16577036300) (lf 14832738501) (lf 14832738501)) (node (lf 2056427) (lf 84672327663636) (lf 2056427) (lf 2056427))) (node (node (lf 10268893319) (lf 3342687) (lf 10268893319) (lf 10268893319)) (node (lf 2023591) (lf 1135006071808557108) (lf 2023591) (lf 2023591)) (node (lf 990909030104334484) (lf 11811577904) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056439) (lf 140747824168986) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 125357412974692) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399665325) (lf 8412471988117571960860) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298167940976408625308) (lf 17180917879) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980598971) (lf 9445723865418042146884) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 565253) (lf 17248821441) (lf 565253) (lf 565253)) (node (lf 15772016813) (lf 878307492936286266) (lf 15772016813) (lf 15772016813)) (node (lf 8412670172896167502018) (lf 9371846811632964010042) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266394278) (lf 81373390077966) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1204243) (lf 3522871) (lf 1204243) (lf 1204243)) (node (lf 11879702697) (lf 900803498022076440) (lf 11879702697) (lf 11879702697)) (node (lf 1695887) (lf 1112492471583473678) (lf 1695887) (lf 1695887)) (node (lf 16980484269) (lf 107762072190996) (lf 16980484269) (lf 16980484269))) (node (node (lf 12349284502) (lf 3309933) (lf 12349284502) (lf 12349284502)) (node (lf 12416622745) (lf 1008922874427998292) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 990895284127760444) (lf 1794139) (lf 1794139)) (node (lf 8389566565) (lf 8707755012281399296048) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421577519247) (lf 1116999920173121560) (lf 87421577519247) (lf 87421577519247)) (node (lf 7084401006900703232156) (lf 8265006121918684200988) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202833862815) (lf 1153052358504087662) (lf 140202833862815) (lf 140202833862815)) (node (lf 68726792364093) (lf 8707908146763358076998) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2617368583) (lf 3260685) (lf 2617368583) (lf 2617368583)) (node (lf 1548461) (lf 1135014321366990912) (lf 1548461) (lf 1548461)) (node (lf 8486466154191170060422) (lf 9371909869724328706120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196222757367775272) (lf 8560081961807954444302) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 46732801155093) (lf 3293509) (lf 46732801155093) (lf 46732801155093)) (node (lf 417811) (lf 1008892088102420508) (lf 417811) (lf 417811)) (node (lf 15101141137) (lf 846758097833058324) (lf 15101141137) (lf 15101141137)) (node (lf 16040911023) (lf 8560280123490093989908) (lf 16040911023) (lf 16040911023))) (node (node (lf 981886983818403986) (lf 3408249) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325083) (lf 7084252369413516525592) (lf 12819325083) (lf 12819325083)) (node (lf 14967070875) (lf 990899678147739716) (lf 14967070875) (lf 14967070875)) (node (lf 9298276040562678857908) (lf 8560172059089269456956) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6509813785) (lf 878294296917508126) (lf 6509813785) (lf 6509813785)) (node (lf 12953575611) (lf 9371954881531346681884) (lf 12953575611) (lf 12953575611)) (node (lf 17248821471) (lf 8191048000041778364428) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513900345131228) (lf 130857722298476) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1188989886728962052) (lf 3162395) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 61026184060967) (lf 1144030866671910996) (lf 61026184060967) (lf 61026184060967)) (node (lf 876635) (lf 9372081019704308629600) (lf 876635) (lf 876635)) (node (lf 15638012073) (lf 120955809267726) (lf 15638012073) (lf 15638012073))) (node (node (lf 117108257235077) (lf 3473749) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859460757) (lf 1026913083681701928) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995624981) (lf 846761396367941658) (lf 51132995624981) (lf 51132995624981)) (node (lf 1941681) (lf 8707709964190497603610) (lf 1941681) (lf 1941681))) (node (node (lf 4093878285) (lf 3178881) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311925) (lf 9298023787849274884120) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890978005) (lf 16577691740) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303956283577) (lf 8560289152679581302844) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15369314437) (lf 1008913530189774888) (lf 15369314437) (lf 15369314437)) (node (lf 4362543153) (lf 9298023796645367906344) (lf 4362543153) (lf 4362543153)) (node (lf 64328477483077) (lf 8707745985290935238668) (lf 64328477483077) (lf 64328477483077)) (lf 9445881521099734106302)))) (node (node (node (node (lf 548883) (lf 17249067261) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 1116999921649516590) (lf 3288670247) (lf 3288670247)) (node (lf 1728707) (lf 8265006130714777223212) (lf 1728707) (lf 1728707)) (node (lf 9003074085041039229124) (lf 9445723834631716569100) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 96216999387271) (lf 3326257) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189365801) (lf 1135033563021803622) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832738445) (lf 1044933529236733964) (lf 14832738445) (lf 14832738445)) (node (lf 1639378441399517284) (lf 8707556838504631844884) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10671546503) (lf 3457381) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 954868683783176256) (lf 4362543157) (lf 4362543157)) (node (lf 1098999269653250196) (lf 990888681219186736) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056419) (lf 9445777885523826507802) (lf 2056419) (lf 2056419))) (node (node (lf 990895282651873420) (lf 139651064135806) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139100906021037) (lf 6641602571436743295004) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690001951) (lf 1071977669606621276) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846250171) (lf 9445795923012080205892) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 15704899756) (lf 1026927929907249210) (lf 15704899756) (lf 15704899756)) (node (lf 8412670172895966150788) (lf 9298059838636526469184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 8781316789903305113614) (lf 1908841) (lf 1908841))) (node (node (lf 5570224147) (lf 3277117) (lf 5570224147) (lf 5570224147)) (node (lf 11879686313) (lf 1035911486843437080) (lf 11879686313) (lf 11879686313)) (node (lf 16040845519) (lf 9529876494) (lf 16040845519) (lf 16040845519)) (node (lf 61030076833839) (lf 9445615752638705991700) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85231410240267290920763402) (lf 3260783) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 1035945571703898198) (lf 16711688377) (lf 16711688377)) (node (lf 6241869851) (lf 1044938479656304700) (lf 6241869851) (lf 6241869851)) (node (lf 7852564533) (lf 129754184122416) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606218043535) (lf 878294296783290396) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808193998979228) (lf 9298023790048298139676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918371161194702) (lf 6936642381429482881036) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792886373586534460) (lf 122060555403356) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13355835527) (lf 3211535) (lf 13355835527) (lf 13355835527)) (node (lf 15906349229) (lf 1008916280780783688) (lf 15906349229) (lf 15906349229)) (node (lf 4899528773) (lf 8486529204579442917448) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659625) (lf 103363622961166) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83418980840616371656237074) (lf 3227975) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1482805) (lf 1134992877669023772) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1112496870032703508) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 9445777882225291624468) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1946378253) (lf 3539321) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026805) (lf 8412417942723020161048) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810525) (lf 1112519962998456388) (lf 1810525) (lf 1810525)) (node (lf 974951) (lf 108864268189756) (lf 974951) (lf 974951))) (node (node (lf 6510092317) (lf 954870333990141982) (lf 6510092317) (lf 6510092317)) (node (lf 12819325103) (lf 9298275991627431346204) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 7231916387398939181068) (lf 6913040483) (lf 6913040483)) (node (lf 9335178535360133824700) (lf 8781695135152958406748) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1155085) (lf 3440927) (lf 1155085) (lf 1155085)) (node (lf 61027123585039) (lf 1117010368419266646) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925325) (lf 135802302988339) (lf 1925325) (lf 1925325)) (node (lf 7449976939) (lf 130851414065166) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822122132367603810436) (lf 3490135) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515699) (lf 1144006673993547816) (lf 1515699) (lf 1515699)) (node (lf 12544308438262509879364) (lf 12013748250) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153052362330144944) (lf 8191237158922709663770) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 51129237020685) (lf 107212853870620) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 9298113859841822457880) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510733455517) (lf 15570108467) (lf 121510733455517) (lf 121510733455517)) (node (lf 1121531563521933496) (lf 108864805060676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 125356406571176) (lf 1135014319756378152) (lf 125356406571176) (lf 125356406571176)) (node (lf 106115557171377) (lf 9150485872852442087464) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132963) (lf 8117459182130410602508) (lf 130307766132963) (lf 130307766132963)) (lf 2105473)))) (node (node (node (node (lf 1597573) (lf 17249067201) (lf 1597573) (lf 1597573)) (node (lf 10920940896786848227366) (lf 900827139937992756) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 55530236715013) (lf 9371846805035894243374) (lf 55530236715013) (lf 55530236715013)) (node (lf 108203214782563847118798886) (lf 9445777877827245113356) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927837190414786694) (lf 3473717) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11215908654132681343016) (lf 1144052856904466556) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449731143) (lf 1153019920293822476) (lf 7449731143) (lf 7449731143)) (node (lf 1639378441399468076) (lf 8117360107336654782484) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1253401) (lf 3424615) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 1135012668878323776) (lf 4362543145) (lf 4362543145)) (node (lf 12618104422856248573974) (lf 1071955129416925232) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1859763) (lf 107763951239216) (lf 1859763) (lf 1859763))) (node (node (lf 2080595983) (lf 878297595049787416) (lf 2080595983) (lf 2080595983)) (node (lf 139101174472885) (lf 6862999529118679597084) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364418591) (lf 1071978769118249054) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889607277) (lf 127556637229126) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 900827140743299136) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 9150593972437638709312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 7231817309306648477710) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 3408193) (lf 10403094675) (lf 10403094675)) (node (lf 12953460905) (lf 711654512695427100) (lf 12953460905) (lf 12953460905)) (node (lf 1695945) (lf 1044933529370951694) (lf 1695945) (lf 1695945)) (node (lf 13503584176538450182222) (lf 8707754996888236507156) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 102815008792731) (lf 3359091) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 1135030261064368224) (lf 1531963) (lf 1531963)) (node (lf 6107586587) (lf 1071960077420576828) (lf 6107586587) (lf 6107586587)) (node (lf 16712114389) (lf 8560280138883256778800) (lf 16712114389) (lf 16712114389))) (node (node (lf 999903581552459926) (lf 878307490923020316) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 9371846795140289593372) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918370892693662) (lf 8117234002149041668108) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067049149) (lf 140752253354076) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2751668231) (lf 3326223) (lf 2751668231) (lf 2751668231)) (node (lf 103915728511117) (lf 1135017070347386952) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 9371981927318366765128) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915945) (lf 107761669537806) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516071190675) (lf 3162443) (lf 99516071190675) (lf 99516071190675)) (node (lf 11363716797751741530132) (lf 864777999537930270) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14698586323) (lf 16577101844) (lf 14698586323) (lf 14698586323)) (node (lf 1958125) (lf 8117360110635189665818) (lf 1958125) (lf 1958125))) (node (node (lf 33537051025429) (lf 3391869) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 8264852997332330070040) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555767837) (lf 13288529990) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023655) (lf 122058407919676) (lf 2023655) (lf 2023655))) (node (node (lf 1297089473536049180) (lf 1116999920575774750) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17114325167) (lf 8265006123018195828766) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 103363488743436) (lf 15772459235) (lf 15772459235)) (node (lf 69826438225983) (lf 9445777922907221852254) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 9887652997285959254020) (lf 3359011) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879702671) (lf 1035951066443415563) (lf 11879702671) (lf 11879702671)) (node (lf 1794243) (lf 806241099718197260) (lf 1794243) (lf 1794243)) (node (lf 16040960235) (lf 9445723835731228196878) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309060) (lf 3244381) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2023609) (lf 900814493138354220) (lf 2023609) (lf 2023609)) (node (lf 121510330785989) (lf 1044919782925033498) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007699) (lf 108861986488346) (lf 1007699) (lf 1007699))) (node (node (lf 103914386186389) (lf 107214061830190) (lf 103914386186389) (lf 103914386186389)) (node (lf 95509714830349899919687708) (lf 9298275989428408090648) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 139103322218701) (lf 15839158380) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615723) (lf 122058944790596) (lf 8389615723) (lf 8389615723))) (node (node (lf 2751782947) (lf 878307491996762156) (lf 2751782947) (lf 2751782947)) (node (lf 9445602264933595545776) (lf 9150593959243499175976) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676963) (lf 8781541968785162420236) (lf 15906676963) (lf 15906676963)) (lf 70927023808609)))) (node (node (node (node (lf 106662426886276) (lf 17249050849) (lf 106662426886276) (lf 106662426886276)) (node (lf 15637815465) (lf 1035935128759353396) (lf 15637815465) (lf 15637815465)) (node (lf 11953940565910645915652) (lf 8412580087702768582708) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777095) (lf 6493920524759159963662) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9731956877) (lf 3408183) (lf 9731956877) (lf 9731956877)) (node (lf 1369129474381414440) (lf 774702708455473176) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 7449731087) (lf 806241099852414990) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639725) (lf 103364025614356) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 466969) (lf 3178861) (lf 466969) (lf 466969)) (node (lf 8120639529) (lf 1035937875122503752) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951382) (lf 12616958003) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 8781532981377116962864) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228112399) (lf 954870333587488792) (lf 4228112399) (lf 4228112399)) (node (lf 103915996946589) (lf 7084387479601361141788) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025195735) (lf 1153057309863182440) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889492573) (lf 8707854103567829532742) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 188423) (lf 3326217) (lf 188423) (lf 188423)) (node (lf 59927477723149) (lf 1026927930309902400) (lf 59927477723149) (lf 59927477723149)) (node (lf 127008023044231) (lf 9372062987713613070400) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500738601) (lf 8559982882616152113166) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7748434236364146507923) (lf 3178821) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 810733704497758236) (lf 1466419) (lf 1466419)) (node (lf 1843405) (lf 693635709898276884) (lf 1843405) (lf 1843405)) (node (lf 16040943847) (lf 127553281785876) (lf 16040943847) (lf 16040943847))) (node (node (lf 120409073901723) (lf 3506547) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819341499) (lf 1144050654458658936) (lf 12819341499) (lf 12819341499)) (node (lf 16846135515) (lf 13154803780) (lf 16846135515) (lf 16846135515)) (node (lf 16980549813) (lf 8781713125362212110384) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080612377) (lf 1026927927893983260) (lf 2080612377) (lf 2080612377)) (node (lf 8523341883) (lf 8412724189696705167388) (lf 8523341883) (lf 8523341883)) (node (lf 6510338141) (lf 7231817308207136849932) (lf 6510338141) (lf 6510338141)) (node (lf 139104664527069) (lf 140752387571806) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1188972293469028356) (lf 3227925) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 15906218125) (lf 1026937276360065108) (lf 15906218125) (lf 15906218125)) (node (lf 127556839325892) (lf 9371972933313251541088) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835899593) (lf 108861181181966) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136283283) (lf 3293515) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622741) (lf 1144001176435408926) (lf 12416622741) (lf 12416622741)) (node (lf 14698569875) (lf 1112518860265586708) (lf 14698569875) (lf 14698569875)) (node (lf 2105583) (lf 7305757414586021543962) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569883) (lf 3359103) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860077) (lf 7822203197156533583896) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839366271999406669852) (lf 1112518863621029958) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 113643749955258445950943288) (lf 140750105870396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12148121769) (lf 878300894658461736) (lf 12148121769) (lf 12148121769)) (node (lf 4362575929) (lf 7379562412976084877352) (lf 4362575929) (lf 4362575929)) (node (lf 59930430972003) (lf 107761535320076) (lf 59930430972003) (lf 59930430972003)) (lf 141304358985951))) (node (node (node (lf 918828892453732493) (lf 3375401) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11745419407) (lf 1144037459110920203) (lf 11745419407) (lf 11745419407)) (node (lf 1679557) (lf 1112497969007476748) (lf 1679557) (lf 1679557)) (node (lf 16040943843) (lf 9445795893325266255886) (lf 16040943843) (lf 16040943843))) (node (node (lf 2080563219) (lf 3162463) (lf 2080563219) (lf 2080563219)) (node (lf 1564839) (lf 1135001673762045996) (lf 1564839) (lf 1564839)) (node (lf 121510330671253) (lf 882803945067020336) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056437) (lf 122056126218266) (lf 2056437) (lf 2056437))) (node (node (lf 121508719730843) (lf 109964250185800) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187765) (lf 8264852999531353325596) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265136760400524181660) (lf 15972884590) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8255266875) (lf 140750642741316) (lf 8255266875) (lf 8255266875))) (node (node (lf 11745435815) (lf 1035935128222482476) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620096901296) (lf 9150611973642008690728) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709733) (lf 127552744914956) (lf 15906709733) (lf 15906709733)) (lf 70926889590849))))) (node (node (node (node (node (lf 155653) (lf 14167680482238152835136) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 900827139535339566) (lf 15503515783) (lf 15503515783)) (node (lf 811075) (lf 6862999537914772619308) (lf 811075) (lf 811075)) (node (lf 16443613413) (lf 8560280119092047478796) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593105863866925062) (lf 3211569) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131404458745999) (lf 1135032463510175844) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480325) (lf 990890333708189708) (lf 15906480325) (lf 15906480325)) (node (lf 1941613) (lf 8117261028144852451348) (lf 1941613) (lf 1941613))) (node (node (lf 14429659287) (lf 3514795) (lf 14429659287) (lf 14429659287)) (node (lf 2023575) (lf 864793392700719162) (lf 2023575) (lf 2023575)) (node (lf 1098999269653364884) (lf 12013928496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023651) (lf 8560280126788628873242) (lf 2023651) (lf 2023651))) (node (node (lf 846763051944411276) (lf 126456924602470) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 103916399665309) (lf 8486258964412544385052) (lf 103916399665309) (lf 103916399665309)) (node (lf 1826911) (lf 17181892736) (lf 1826911) (lf 1826911)) (node (lf 17114816747) (lf 8560289157077627813956) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1409392645) (lf 9482770506747171569856) (lf 1409392645) (lf 1409392645)) (node (lf 15772115117) (lf 900827140340645946) (lf 15772115117) (lf 15772115117)) (node (lf 7822338331541218279556) (lf 9298167921729048674362) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076843046387410583718) (lf 8117234003248553295886) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1543675923) (lf 3359035) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783057) (lf 954846693550620696) (lf 106114751783057) (lf 106114751783057)) (node (lf 14966972615) (lf 882803942785318926) (lf 14966972615) (lf 14966972615)) (node (lf 139104127590605) (lf 8117450179329202356244) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12349284500) (lf 3342701) (lf 12349284500) (lf 12349284500)) (node (lf 16711622837) (lf 1135023663994601556) (lf 16711622837) (lf 16711622837)) (node (lf 6376104027) (lf 1112510066856788028) (lf 6376104027) (lf 6376104027)) (node (lf 8389566549) (lf 120958090969136) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014032031887) (lf 1135014318682636312) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697964) (lf 8412580074508629049372) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 122610245099679) (lf 1153052355081461870) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792889672658419772) (lf 9445777909713082318918) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4764852231) (lf 3293453) (lf 4764852231) (lf 4764852231)) (node (lf 1417357) (lf 1144021520621748288) (lf 1417357) (lf 1417357)) (node (lf 8486466157489704943750) (lf 9150593976835685220424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257893) (lf 8707655914397899292686) (lf 15638257893) (lf 15638257893))) (node (node (lf 46732801187861) (lf 3342661) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482931) (lf 1026906486611935260) (lf 1482931) (lf 1482931)) (node (lf 1646737) (lf 846775146168942612) (lf 1646737) (lf 1646737)) (node (lf 17114718415) (lf 8707854076080038838292) (lf 17114718415) (lf 17114718415))) (node (node (lf 981886983952621714) (lf 3424633) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16845856923) (lf 7379400274593406222360) (lf 16845856923) (lf 16845856923)) (node (lf 14698569883) (lf 1044942877702815812) (lf 14698569883) (lf 14698569883)) (node (lf 2023543) (lf 8707746011679214305340) (lf 2023543) (lf 2023543))) (node (node (lf 6510092319) (lf 878300893987373086) (lf 6510092319) (lf 6510092319)) (node (lf 12953575599) (lf 8486529180390187106332) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 8559982881516640485388) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131196) (lf 140753327095916) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 106507) (lf 3195163) (lf 106507) (lf 106507)) (node (lf 61027123601455) (lf 1008923977362178134) (lf 61027123601455) (lf 61027123601455)) (node (lf 12175328519692063621130) (lf 9150621013826612281444) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 136904835670185) (lf 122055320911886) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136316053) (lf 3490133) (lf 117110136316053) (lf 117110136316053)) (node (lf 16443154581) (lf 1035920282936459304) (lf 16443154581) (lf 16443154581)) (node (lf 64327672045637) (lf 846775146571595802) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105577) (lf 8781496940485470027802) (lf 2105577) (lf 2105577))) (node (node (lf 6241361933) (lf 3211649) (lf 6241361933) (lf 6241361933)) (node (lf 35738221912093) (lf 9371810764144247308312) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218715) (lf 14898937907) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315284712) (lf 8707863105269526151228) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15369412781) (lf 1026927928699289640) (lf 15369412781) (lf 15369412781)) (node (lf 8657575985) (lf 9371810772940340330536) (lf 8657575985) (lf 8657575985)) (node (lf 64328745918533) (lf 8781532961585907662860) (lf 64328745918533) (lf 64328745918533)) (lf 9445881521099733975230)))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002337) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1135014320159031342) (lf 7046766631) (lf 7046766631)) (node (lf 1859779) (lf 9150449846254446313516) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 8560289126291302236172) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 3375413) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622125) (lf 1144040762276560998) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906480269) (lf 1112516660705427468) (lf 15906480269) (lf 15906480269)) (node (lf 1639370194860933164) (lf 9445426601454356086804) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14429708439) (lf 3539301) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 1008911879311720512) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 1044931877552939056) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 7231970450385677025328) (lf 2056403) (lf 2056403))) (node (node (lf 990895282651824268) (lf 878287699444989976) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139100906021021) (lf 6862963500321660567580) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825498701855) (lf 1153042459476590643) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846119099) (lf 9445804930211334963268) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 128655344124076) (lf 1116999922454822970) (lf 128655344124076) (lf 128655344124076)) (node (lf 1630279) (lf 9371846814931498893376) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 9445399576558056931342) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5570256915) (lf 3309885) (lf 5570256915) (lf 5570256915)) (node (lf 106114751766673) (lf 1116976280136253464) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972559) (lf 12013649934) (lf 14966972559) (lf 14966972559)) (node (lf 69826438324271) (lf 108861583835156) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 85232590831888008332066826) (lf 3285391) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416524441) (lf 1144031962760986710) (lf 12416524441) (lf 12416524441)) (node (lf 6376087635) (lf 1112516663926652988) (lf 6376087635) (lf 6376087635)) (node (lf 7852433461) (lf 130853695766576) (lf 7852433461) (lf 7852433461))) (node (node (lf 122608365592719) (lf 878296495806578716) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564735) (lf 9371810766343270563868) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 7231790286609372577804) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768221) (lf 127558113624156) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 13355901063) (lf 3244303) (lf 13355901063) (lf 13355901063)) (node (lf 15906218125) (lf 1026930679290298440) (lf 15906218125) (lf 15906218125)) (node (lf 7047028807) (lf 9150611991234194735176) (lf 7047028807) (lf 7047028807)) (node (lf 16712016103) (lf 8117414147233648443406) (lf 16712016103) (lf 16712016103))) (node (node (lf 83418980840616371454885892) (lf 3293511) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325255864341) (lf 1144000076923781148) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704933395) (lf 9932529684) (lf 5704933395) (lf 5704933395)) (node (lf 9372022478413690945710) (lf 9445795896623801139220) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026797) (lf 9371648634557661675544) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555817045) (lf 1153029268759904324) (lf 53332555817045) (lf 53332555817045)) (node (lf 974935) (lf 8117459208518689669180) (lf 974935) (lf 974935))) (node (node (lf 6510092313) (lf 963877533244899358) (lf 6510092313) (lf 6510092313)) (node (lf 12819325087) (lf 9372062967922403770396) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 96766418878476) (lf 7181475939) (lf 7181475939)) (node (lf 9445872510601273245884) (lf 9445777921807710224476) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1206980094170578948) (lf 3178785) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11142328850567594819598) (lf 1135024766928781398) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695939) (lf 1466487) (lf 1695939) (lf 1695939)) (node (lf 8255283307) (lf 140747018862606) (lf 8255283307) (lf 8255283307))) (node (node (lf 7822230220957885309074) (lf 3539287) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 810742500590780460) (lf 1564857) (lf 1564857)) (node (lf 12544200348022960848916) (lf 10335739930) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007733) (lf 8560172040397571784730) (lf 1007733) (lf 1007733))) (node (node (lf 51131384569877) (lf 107212988088350) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 9150593950447406153752) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890928845) (lf 15570722920) (lf 123709890928845) (lf 123709890928845)) (node (lf 1153058410315186360) (lf 8117459212916736180292) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 125355869667460) (lf 1144021519011135528) (lf 125355869667460) (lf 125355869667460)) (node (lf 141300197728441) (lf 9371846801737359360040) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108474425541) (lf 8191246158425383026700) (lf 128108474425541) (lf 128108474425541)) (lf 70927023841401)))) (node (node (node (node (lf 1204359) (lf 17249050873) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 954870335466537012) (lf 11879653543) (lf 11879653543)) (node (lf 11953940565910847266882) (lf 7084387492795500675124) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 108203214755541699262988326) (lf 9445795892225754628108) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 927837191354318991) (lf 3506485) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1369121227842879528) (lf 702645114417414168) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5302181903) (lf 806225706689396750) (lf 5302181903) (lf 5302181903)) (node (lf 15906726117) (lf 8560081965106489327636) (lf 15906726117) (lf 15906726117))) (node (node (lf 204823) (lf 3457383) (lf 204823) (lf 204823)) (node (lf 4362543129) (lf 1144019868133081152) (lf 4362543129) (lf 4362543129)) (node (lf 122609976631495) (lf 1153018270220443696) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 8117450194722365145136) (lf 1728691) (lf 1728691))) (node (node (lf 4228112411) (lf 878300893584719896) (lf 4228112411) (lf 4228112411)) (node (lf 106115557073053) (lf 7084360458003596869660) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424664186958) (lf 1062977067421630568) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889607261) (lf 129755660517446) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 954870336271843392) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217785703672605851654) (lf 9298167925027583557696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 7305604285601620901902) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161191059) (lf 3440961) (lf 14161191059) (lf 14161191059)) (node (lf 11879653521) (lf 756690508969213980) (lf 11879653521) (lf 11879653521)) (node (lf 1695889) (lf 1062947927880466446) (lf 1695889) (lf 1695889)) (node (lf 13503584176538450182190) (lf 9445624759837960749076) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 120409073885339) (lf 3391859) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638710399003) (lf 1144037460319125600) (lf 34638710399003) (lf 34638710399003)) (node (lf 8255135771) (lf 1112519962461585468) (lf 8255135771) (lf 8255135771)) (node (lf 16712114357) (lf 8707854091473201627184) (lf 16712114357) (lf 16712114357))) (node (node (lf 999903581552459918) (lf 900827138327379996) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 8265096193911231774748) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 8559955859918876213260) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719069) (lf 127558247841886) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4899151879) (lf 3490067) (lf 4899151879) (lf 4899151879)) (node (lf 130304007577741) (lf 1144024269602144328) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147973) (lf 9298276015816687157320) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016101) (lf 8560172033800502018062) (lf 16712016101) (lf 16712016101))) (node (node (lf 117108257235091) (lf 3195211) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685090997) (lf 900806796556959774) (lf 12685090997) (lf 12685090997)) (node (lf 14295916691) (lf 990873288056397844) (lf 14295916691) (lf 14295916691)) (node (lf 17248936169) (lf 8560081968405024210970) (lf 17248936169) (lf 17248936169))) (node (node (lf 51129237069845) (lf 3416479) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504349) (lf 7084324427007554584600) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057693) (lf 16577511494) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023639) (lf 127555966140476) (lf 2023639) (lf 2023639))) (node (node (lf 1297089473536049176) (lf 1135014319085289502) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 17114325151) (lf 7896107270340352737310) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 8117414146134136815628) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711704186634747998) (lf 9445795942803289505896) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 95118293082253) (lf 3391779) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 1035951072684589152) (lf 16040468655) (lf 16040468655)) (node (lf 1925315) (lf 1112492471449255948) (lf 1925315) (lf 1925315)) (node (lf 15906726115) (lf 8560289127390813863950) (lf 15906726115) (lf 15906726115))) (node (node (lf 1237015) (lf 3277149) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 1008900884195442732) (lf 1564851) (lf 1564851)) (node (lf 121510330785941) (lf 1044933530176258074) (lf 121510330785941) (lf 121510330785941)) (node (lf 811091) (lf 8117459189826991996954) (lf 811091) (lf 811091))) (node (node (lf 121506572230805) (lf 107214464483380) (lf 121506572230805) (lf 121506572230805)) (node (lf 95509714830349899919622172) (lf 9372062965723380514840) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103322218653) (lf 16577822828) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615707) (lf 127556503011396) (lf 8389615707) (lf 8389615707))) (node (node (lf 3154452519) (lf 900827139401121836) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231151800) (lf 9298167911833444024360) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369789637) (lf 9445624755439914237964) (lf 15369789637) (lf 15369789637)) (lf 70927023808577)))) (node (node (node (node (lf 1089541) (lf 17249050817) (lf 1089541) (lf 1089541)) (node (lf 15637881001) (lf 1116999922052169780) (lf 15637881001) (lf 15637881001)) (node (lf 125908377215173) (lf 9371846808334429126708) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608413863) (lf 6936642382528994508814) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456911) (lf 3424567) (lf 11879456911) (lf 11879456911)) (node (lf 11879702701) (lf 810731505474502680) (lf 11879702701) (lf 11879702701)) (node (lf 1695943) (lf 846754799298174990) (lf 1695943) (lf 1695943)) (node (lf 16980484325) (lf 8117414150532183326740) (lf 16980484325) (lf 16980484325))) (node (node (lf 101165338640532) (lf 3195245) (lf 101165338640532) (lf 101165338640532)) (node (lf 8120639513) (lf 1117002668415320136) (lf 8120639513) (lf 8120639513)) (node (lf 1108003719927611542) (lf 12617932860) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 108863462883376) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375596047) (lf 1008913529116033048) (lf 6375596047) (lf 6375596047)) (node (lf 139100905971885) (lf 9297996768450533867548) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025195679) (lf 1071986465699643500) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889492541) (lf 8781641079862801956934) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 1450157) (lf 1035935129564659776) (lf 1450157) (lf 1450157)) (node (lf 8486466157489772093634) (lf 9372081002112122585152) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731139051561) (lf 7231916388498450808846) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (node (lf 434227) (lf 864776900026302492) (lf 434227) (lf 434227)) (node (lf 15101173905) (lf 693635714461679636) (lf 15101173905) (lf 15101173905)) (node (lf 17114718443) (lf 129752305074196) (lf 17114718443) (lf 17114718443))) (node (node (lf 837756402579759250) (lf 3539315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685107355) (lf 1144052853481914492) (lf 12685107355) (lf 12685107355)) (node (lf 14832853147) (lf 13154312260) (lf 14832853147) (lf 14832853147)) (node (lf 16443547861) (lf 7305793462074738245692) (lf 16443547861) (lf 16443547861))) (node (node (lf 4362330141) (lf 1116999920441557020) (lf 4362330141) (lf 4362330141)) (node (lf 4228243487) (lf 8486511165991677591580) (lf 4228243487) (lf 4228243487)) (node (lf 8657838175) (lf 7305604284502109274124) (lf 8657838175) (lf 8657838175)) (node (lf 139104664527037) (lf 129757942218856) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1188989885655072772) (lf 3277077) (lf 1188989885655072772) (lf 1188989885655072772)) (node (lf 130304812884109) (lf 1035944475614822484) (lf 130304812884109) (lf 130304812884109)) (node (lf 745551) (lf 9371981940512506298464) (lf 745551) (lf 745551)) (node (lf 136904835899561) (lf 8191246159524894654478) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 86321931657349) (lf 3342667) (lf 86321931657349) (lf 86321931657349)) (node (lf 16443187381) (lf 774711504548495400) (lf 16443187381) (lf 16443187381)) (node (lf 8043744303020015894674) (lf 1153002877057654804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1958065) (lf 103364428267546) (lf 1958065) (lf 1958065))) (node (node (lf 1946329101) (lf 3383707) (lf 1946329101) (lf 1946329101)) (node (lf 68723570860061) (lf 7379562404179991855128) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441861148) (lf 1071965574978715718) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 13872528070710259515448) (lf 8560280145480326545468) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11611218053) (lf 878307491728326696) (lf 11611218053) (lf 11611218053)) (node (lf 4362575921) (lf 8265006128515753967656) (lf 4362575921) (lf 4362575921)) (node (lf 57731139264581) (lf 8117450174931155845132) (lf 57731139264581) (lf 57731139264581)) (lf 141304358985919))) (node (node (node (lf 918828892453707908) (lf 3408169) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040452263) (lf 1144037459110920259) (lf 16040452263) (lf 16040452263)) (node (lf 1810637) (lf 9395658764) (lf 1810637) (lf 1810637)) (node (lf 16846282987) (lf 6493947549655459119124) (lf 16846282987) (lf 16846282987))) (node (node (lf 5838725143) (lf 3211615) (lf 5838725143) (lf 5838725143)) (node (lf 1564823) (lf 1144008873016803372) (lf 1564823) (lf 1564823)) (node (lf 134705007206549) (lf 891809487940640816) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007267) (lf 127553684439066) (lf 2007267) (lf 2007267))) (node (node (lf 103914386137229) (lf 116561319952468) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187757) (lf 9297870667660967264284) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298167940976811344028) (lf 16577839214) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114833147) (lf 8560280149878373056580) (lf 17114833147) (lf 17114833147))) (node (node (lf 11342766215) (lf 1116999921515298860) (lf 11342766215) (lf 11342766215)) (node (lf 1597507) (lf 9150620980841263448104) (lf 1597507) (lf 1597507)) (node (lf 134705812644037) (lf 129751768203276) (lf 134705812644037) (lf 134705812644037)) (lf 70926889394241))))) (node (node (node (node (node (lf 155655) (lf 14167680481138641207360) (lf 155655) (lf 155655)) (node (lf 1035923583082487942) (lf 954870335063883822) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1614019) (lf 7084360466799689891884) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 8707854071681992327180) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593105864873598986) (lf 3244337) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8781505959783715618958) (lf 1144039662764933220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758931085) (lf 1112510063635562508) (lf 13758931085) (lf 13758931085)) (node (lf 68726792478821) (lf 8191048004439824875540) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10671546515) (lf 3375461) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 1135009370343440442) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1098995421161226388) (lf 11812134960) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023635) (lf 8707854079378573721626) (lf 2023635) (lf 2023635))) (node (node (lf 990878240020267148) (lf 136352529252472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139100906021045) (lf 9150341751067296202780) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034719) (lf 1044956066809086003) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114816731) (lf 9445777908613570691140) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 4630618117) (lf 4630618117)) (node (lf 15772115119) (lf 954870335869190202) (lf 15772115119) (lf 15772115119)) (node (lf 8412634141899923931268) (lf 8265042170506912530496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 8559955861018387841038) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812111379) (lf 3391803) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 1008889889079164952) (lf 12953460911) (lf 12953460911)) (node (lf 16040714439) (lf 1112496869630050318) (lf 16040714439) (lf 16040714439)) (node (lf 9298226494919463764140) (lf 8560172037099036901396) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269787) (lf 3162479) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 1144030863249358932) (lf 12953526441) (lf 12953526441)) (node (lf 6241869907) (lf 999902477677985843) (lf 6241869907) (lf 6241869907)) (node (lf 8389566517) (lf 122057602613296) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606218076303) (lf 1144021517937393688) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697948) (lf 8486367050803601473564) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202699612319) (lf 1153057310265835630) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792889672658288700) (lf 9445795924111591833670) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10134610055) (lf 3326221) (lf 10134610055) (lf 10134610055)) (node (lf 1941677) (lf 954873085252239432) (lf 1941677) (lf 1941677)) (node (lf 1646665) (lf 9298167929425630068808) (lf 1646665) (lf 1646665)) (node (lf 136904835916005) (lf 7231970431693979353102) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83417800140907063963435012) (lf 3162439) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532083) (lf 1035913685866692636) (lf 1532083) (lf 1532083)) (node (lf 1843345) (lf 882786895388893204) (lf 1843345) (lf 1843345)) (node (lf 17114718383) (lf 9445723839029763080212) (lf 17114718383) (lf 17114718383))) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 7822122132363240767512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846119067) (lf 1112516664463523908) (lf 16846119067) (lf 16846119067)) (node (lf 991351) (lf 8781532987974186729532) (lf 991351) (lf 991351))) (node (node (lf 4362313753) (lf 878307491057238046) (lf 4362313753) (lf 4362313753)) (node (lf 12953575583) (lf 9150611967044938924060) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 8781343810401557757964) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345000124) (lf 140753461313646) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 122891) (lf 3277083) (lf 122891) (lf 122891)) (node (lf 61026184060943) (lf 1026938375871692886) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679555) (lf 9372081032898448162936) (lf 1679555) (lf 1679555)) (node (lf 9150634525732254580904) (lf 127552879132686) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117110136348821) (lf 3359063) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 1116985076229275688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995510293) (lf 882803943590625306) (lf 51132995510293) (lf 51132995510293)) (node (lf 1908913) (lf 107762474844186) (lf 1908913) (lf 1908913))) (node (node (lf 6241624093) (lf 3309953) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311917) (lf 8265042148516679974936) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890977949) (lf 14899634270) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445854497302812360888) (lf 8781650081564498575420) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15369412741) (lf 1035935127954047016) (lf 15369412741) (lf 15369412741)) (node (lf 96718788228421268288241712) (lf 8412616109902717845544) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13134604257418583777378) (lf 9445615748240659480588) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 9445881518900173848766)))) (node (node (node (node (lf 1106053) (lf 141304359002305) (lf 1106053) (lf 1106053)) (node (lf 3825606697) (lf 878304193998700596) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 9298059827641410191404) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 8781650055176219508748) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 96217938911367) (lf 3391797) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622121) (lf 1135043458626453624) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 1062947927746248716) (lf 1695823) (lf 1695823)) (node (lf 1639378441399517228) (lf 7231916391796985692180) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14429642887) (lf 3359079) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 1035933477075992640) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470535) (lf 1044933531652653104) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056371) (lf 103365904662576) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 878294296514854936) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 7084324429206577840156) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825364451415) (lf 1153042459476811868) (lf 69825364451415) (lf 69825364451415)) (node (lf 9372081034554964132026) (lf 120959567364166) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 13221601413) (lf 13221601413)) (node (lf 15704998060) (lf 1135014320964337722) (lf 15704998060) (lf 15704998060)) (node (lf 56630687899719) (lf 8412724209487914467392) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 6493947546356924235790) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 82814444134824463330082835) (lf 3326269) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953460909) (lf 1134990678645768216) (lf 12953460909) (lf 12953460909)) (node (lf 16040714383) (lf 16577052686) (lf 16040714383) (lf 16040714383)) (node (lf 69826438291503) (lf 8117459186528457113620) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85232590957989897477251082) (lf 3309935) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622825) (lf 1035951069262037088) (lf 16711622825) (lf 16711622825)) (node (lf 8255168603) (lf 1112518862949941308) (lf 8255168603) (lf 8255168603)) (node (lf 16980582645) (lf 140749300564016) (lf 16980582645) (lf 16980582645))) (node (node (lf 855771350710796430) (lf 878300893853155356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592315) (lf 8265042150715703230492) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194654) (lf 7305577262904345001996) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139105067180253) (lf 129757136912476) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13356032135) (lf 3260687) (lf 13356032135) (lf 13356032135)) (node (lf 12685025453) (lf 1035937878545055816) (lf 12685025453) (lf 12685025453)) (node (lf 7047028805) (lf 9371972920119112007752) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 8560136005003482988558) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840616371656237060) (lf 3342663) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11363716799950966136882) (lf 756691608480841758) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 102157552558725185994768402) (lf 12013699092) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040960233) (lf 9445804903823055896596) (lf 16040960233) (lf 16040960233))) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (node (lf 35738222026781) (lf 7084261376612771282968) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057755) (lf 13288128563) (lf 68725987057755) (lf 68725987057755)) (node (lf 2040055) (lf 8560181066288524214332) (lf 2040055) (lf 2040055))) (node (node (lf 1297071879068287000) (lf 1008913529518686238) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 17114325179) (lf 9372080982320913285148) (lf 17114325179) (lf 17114325179)) (node (lf 6778806307) (lf 8117360102938608271372) (lf 6778806307) (lf 6778806307)) (node (lf 2089087) (lf 9445795936206219739228) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1206988890263601156) (lf 3211553) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879702695) (lf 1144031966183538774) (lf 11879702695) (lf 11879702695)) (node (lf 1794255) (lf 806222408020246540) (lf 1794255) (lf 1794255)) (node (lf 7449960547) (lf 8560280120191559106574) (lf 7449960547) (lf 7449960547))) (node (node (lf 7822230218758660702340) (lf 3178845) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 837764098355052588) (lf 1515687) (lf 1515687)) (node (lf 12544308438262509879316) (lf 16577151002) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958547) (lf 8707745992987516633114) (lf 958547) (lf 958547))) (node (node (lf 51131384569869) (lf 107213659177000) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 9298167903037351002136) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218709) (lf 15570231400) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056315) (lf 8560181070686570725444) (lf 2056315) (lf 2056315))) (node (node (lf 125356406538372) (lf 878300894926897196) (lf 125356406538372) (lf 125356406538372)) (node (lf 141300197695665) (lf 8265096200508301541416) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241507) (lf 8560181039900245147660) (lf 15638241507) (lf 15638241507)) (lf 70927023841377)))) (node (node (node (node (lf 1597575) (lf 141304224751841) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 1008913530995081268) (lf 15637749927) (lf 15637749927)) (node (lf 11953868501719538221060) (lf 8264979113515059462196) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118569510) (lf 9445804899425009385484) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 927837191354310790) (lf 3522869) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1369129474381430828) (lf 711652313672171544) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449862223) (lf 1112470481350590478) (lf 7449862223) (lf 7449862223)) (node (lf 16980484331) (lf 8707655917696434176020) (lf 16980484331) (lf 16980484331))) (node (node (lf 204821) (lf 3539303) (lf 204821) (lf 204821)) (node (lf 8120705081) (lf 963880281084444744) (lf 8120705081) (lf 8120705081)) (node (lf 122609976533143) (lf 882808893070671932) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 8560172052492199690288) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375596059) (lf 878307490654584856) (lf 6375596059) (lf 6375596059)) (node (lf 139101174472877) (lf 8264952078723155656732) (lf 139101174472877) (lf 139101174472877)) (node (lf 105785658228184424664121374) (lf 1071984266676387944) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68727732019293) (lf 130855172161606) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 963877535526600768) (lf 59927477755949) (lf 59927477755949)) (node (lf 98531217821732469624815622) (lf 9371954901322555981888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273269289) (lf 84671925010446) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10403111059) (lf 3522881) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 774704907478728732) (lf 12953460881) (lf 12953460881)) (node (lf 1679561) (lf 1071955127135223822) (lf 1679561) (lf 1679561)) (node (lf 13503516619794991923246) (lf 120956211920916) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 102815008776339) (lf 3424627) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104751533025091634) (lf 1144040758854008934) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967087323) (lf 1112497972765573188) (lf 14967087323) (lf 14967087323)) (node (lf 16980549861) (lf 8781641067768174051376) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581552427150) (lf 954870333855924252) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341807) (lf 9371900838335818137628) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 8707529812508821061644) (lf 1843297) (lf 1843297)) (node (lf 141304224719037) (lf 129757271130206) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4899282951) (lf 3178773) (lf 4899282951) (lf 4899282951)) (node (lf 12684992653) (lf 963886881576763476) (lf 12684992653) (lf 12684992653)) (node (lf 15638012103) (lf 9372062992111659581512) (lf 15638012103) (lf 15638012103)) (node (lf 15638241481) (lf 8707745986390446866446) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626131) (lf 3244363) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 963857191340261406) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 1044933529773604884) (lf 14698602707) (lf 14698602707)) (node (lf 1958121) (lf 8707655920994969059354) (lf 1958121) (lf 1958121))) (node (node (lf 33537051025421) (lf 3441021) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 7822194189957278826520) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718556701) (lf 1044943972181000243) (lf 68725718556701) (lf 68725718556701)) (node (lf 2039929) (lf 129754989428796) (lf 2039929) (lf 2039929))) (node (node (lf 1297089473536032792) (lf 1144021518340046878) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1581121) (lf 8265042151815214858270) (lf 1581121) (lf 1581121)) (node (lf 1053968771944571074) (lf 8560136003903971360780) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 115457138711704186634747966) (lf 9445804952201567518828) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 918820095555379332) (lf 3457315) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318524477583) (lf 1117015865977405536) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925339) (lf 882803942651101196) (lf 1925339) (lf 1925339)) (node (lf 16846266603) (lf 8781695092272004923406) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080579607) (lf 3293533) (lf 2080579607) (lf 2080579607)) (node (lf 1466535) (lf 1026915282704957484) (lf 1466535) (lf 1466535)) (node (lf 117112149942421) (lf 846773490995847216) (lf 117112149942421) (lf 117112149942421)) (node (lf 111830139851395718072385586) (lf 9445624763136495632410) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186381) (lf 107214867136570) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714816837451367415836) (lf 9372080980121890029592) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139103053717661) (lf 15972810803) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615675) (lf 129755526299716) (lf 8389615675) (lf 8389615675))) (node (node (lf 6912548903) (lf 1008913530458210348) (lf 6912548903) (lf 6912548903)) (node (lf 1153027620231151792) (lf 9371954888128416448552) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 134706081112293) (lf 120955675049996) (lf 134706081112293) (lf 134706081112293)) (lf 70927023611969)))) (node (node (node (node (lf 106501) (lf 17249018081) (lf 106501) (lf 106501)) (node (lf 1044936280432255142) (lf 1135014320561684532) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 117111478853765) (lf 9298167918430513791028) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526599) (lf 7231790287708884205582) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 3473719) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783081) (lf 837753103238774808) (lf 106114751783081) (lf 106114751783081)) (node (lf 1827023) (lf 846775145766289422) (lf 1827023) (lf 1827023)) (node (lf 15906676909) (lf 8560136008302017871892) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268885140) (lf 3244397) (lf 10268885140) (lf 10268885140)) (node (lf 12953526453) (lf 1135017066924834888) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553853078) (lf 16577429564) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131093) (lf 8117459201921619902512) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882915343) (lf 1026927927625547800) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971869) (lf 7379562406379015110684) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862871) (lf 1112519965682810988) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889361469) (lf 9445723866517553774662) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 12685025453) (lf 1116999922857476160) (lf 12685025453) (lf 12685025453)) (node (lf 7896134315035445444742) (lf 9371900862525073948744) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500509225) (lf 7305703364793423233038) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 29139004497941) (lf 3227973) (lf 29139004497941) (lf 29139004497941)) (node (lf 483379) (lf 900805697045331996) (lf 483379) (lf 483379)) (node (lf 1679505) (lf 806241100255068180) (lf 1679505) (lf 1679505)) (node (lf 16040943791) (lf 130851816718356) (lf 16040943791) (lf 16040943791))) (node (node (lf 981871590655615122) (lf 3252619) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845873339) (lf 5829873772398985314328) (lf 16845873339) (lf 16845873339)) (node (lf 14967070931) (lf 16577495108) (lf 14967070931) (lf 14967070931)) (node (lf 16443547829) (lf 107764756545596) (lf 16443547829) (lf 16443547829))) (node (node (lf 6509813789) (lf 1135014318951071772) (lf 6509813789) (lf 6509813789)) (node (lf 8523341871) (lf 9150593952646429409308) (lf 8523341871) (lf 8523341871)) (node (lf 8657838173) (lf 84671790792716) (lf 8657838173) (lf 8657838173)) (node (lf 139104664395965) (lf 130857453863016) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1188989886728814596) (lf 3293461) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 1433647) (lf 1117009268907638868) (lf 1433647) (lf 1433647)) (node (lf 876623) (lf 9298276029010826690656) (lf 876623) (lf 876623)) (node (lf 16712016073) (lf 8560181040999756775438) (lf 16712016073) (lf 16712016073))) (node (node (lf 99516339658901) (lf 3342675) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058197) (lf 864783497096069160) (lf 12685058197) (lf 12685058197)) (node (lf 1744981) (lf 1153002877058211860) (lf 1744981) (lf 1744981)) (node (lf 1941737) (lf 8117414153830718210074) (lf 1941737) (lf 1941737))) (node (node (lf 4093878293) (lf 3408255) (lf 4093878293) (lf 4093878293)) (node (lf 35738221977645) (lf 7822284261949826400280) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492372788973043740) (lf 14764703795) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 13872496543863466164280) (lf 8707854098070271393852) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15369347241) (lf 900827139132686376) (lf 15369347241) (lf 15369347241)) (node (lf 70922862567473) (lf 8412580081105698816040) (lf 70922862567473) (lf 70922862567473)) (node (lf 59930162520133) (lf 8191237151226128269324) (lf 59930162520133) (lf 59930162520133)) (lf 140203773386943))) (node (node (node (lf 1171471) (lf 3457321) (lf 1171471) (lf 1171471)) (node (lf 12819226767) (lf 1144037463741677664) (lf 12819226767) (lf 12819226767)) (node (lf 1941709) (lf 12013633548) (lf 1941709) (lf 1941709)) (node (lf 1958123) (lf 7231817312605183361044) (lf 1958123) (lf 1958123))) (node (node (lf 10268893331) (lf 3277151) (lf 10268893331) (lf 10268893331)) (node (lf 2023615) (lf 837768496401563700) (lf 2023615) (lf 2023615)) (node (lf 134704470204565) (lf 891811144321777712) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007251) (lf 129752707727386) (lf 2007251) (lf 2007251))) (node (node (lf 121506572181645) (lf 117660831580246) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187741) (lf 7822176177757792567324) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976811278492) (lf 17180917811) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980599019) (lf 8707854102468317904964) (lf 16980599019) (lf 16980599019))) (node (node (lf 15503532199) (lf 1135014320024813612) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 9298275998224501112872) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 130851279847436) (lf 16443580645) (lf 16443580645)) (lf 70926620958785))))) (node (node (node (node (node (lf 548871) (lf 141304359002361) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 1026927929101942830) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 7084387488397454164012) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 8781641047976964751372) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 3309873) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450033) (lf 1117019164512288870) (lf 1450033) (lf 1450033)) (node (lf 15906611405) (lf 999897532962947084) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429613) (lf 8559982885914686996500) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429642899) (lf 3391845) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 900825488254632000) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 16577331248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023603) (lf 9445723842328297963546) (lf 2023603) (lf 2023603))) (node (node (lf 990895282651873428) (lf 138551552508028) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 103916399599773) (lf 9297915703657241051164) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701911) (lf 1044956071842349148) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 8781713136357328388164) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 4630683653) (lf 4630683653)) (node (lf 12483674284) (lf 1008913531397734458) (lf 12483674284) (lf 12483674284)) (node (lf 8412670170696942895236) (lf 9150485886046581620800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 8707529813608332689422) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570207763) (lf 3440955) (lf 5570207763) (lf 5570207763)) (node (lf 11879702673) (lf 1026904287588679704) (lf 11879702673) (lf 11879702673)) (node (lf 13893165199) (lf 1112497969141694478) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 8707745989688981749780) (lf 1957999) (lf 1957999))) (node (node (lf 32437673631771) (lf 3211631) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 1008923973939626070) (lf 12953526425) (lf 12953526425)) (node (lf 8255152219) (lf 1044938474622779443) (lf 8255152219) (lf 8255152219)) (node (lf 7852564565) (lf 127555160834096) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365592731) (lf 878288799225069596) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401632412) (lf 9150449837458353291292) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202699579551) (lf 78074720927756) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672121417788) (lf 9445804931310846591046) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208351879) (lf 3162383) (lf 11208351879) (lf 11208351879)) (node (lf 12684992653) (lf 963880284506996808) (lf 12684992653) (lf 12684992653)) (node (lf 57729259987013) (lf 9371954905720602493000) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608659657) (lf 7305757407988951777294) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 83418980732527781374738436) (lf 3211591) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 1116978479159509020) (lf 1466515) (lf 1466515)) (node (lf 1008919579920498832) (lf 882803943187972116) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 131407411994799) (lf 8781695095570539806740) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1946378261) (lf 3473785) (lf 1946378261) (lf 1946378261)) (node (lf 1548349) (lf 8264843990133075312664) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 1071964475467087940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040503) (lf 9445615774628938547260) (lf 1040503) (lf 1040503))) (node (node (lf 6509797401) (lf 900827138461597726) (lf 6509797401) (lf 6509797401)) (node (lf 17114341567) (lf 9150620974244193681436) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 9445426597056309575692) (lf 1859683) (lf 1859683)) (node (lf 9445872513899808129212) (lf 8560289170271767347292) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 221195) (lf 3326235) (lf 221195) (lf 221195)) (node (lf 61026049777679) (lf 1035945575126450262) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794253) (lf 135800021213210) (lf 1794253) (lf 1794253)) (node (lf 1925227) (lf 129751902421006) (lf 1925227) (lf 1925227))) (node (node (lf 6641530511650192507012) (lf 3408215) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 1134999474738790440) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 64327672045589) (lf 10335182874) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105521) (lf 8117450182627737239578) (lf 2105521) (lf 2105521))) (node (node (lf 33537050976269) (lf 107212585435160) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 9371846792941266337816) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766869) (lf 16577708126) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153058410315284664) (lf 8781695117560772362300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 98967590600836) (lf 1116999921246863400) (lf 98967590600836) (lf 98967590600836)) (node (lf 141300197744817) (lf 8486403086197690269736) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604255219359170628) (lf 108861046964236) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1204357) (lf 17249067257) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 878307492533633076) (lf 7046832169) (lf 7046832169)) (node (lf 55531042054213) (lf 9371846803936382615596) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 8781695091172493295628) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 927828394321764486) (lf 3424565) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416605737) (lf 1144050657881211000) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989319) (lf 1071955127001006092) (lf 6375989319) (lf 6375989319)) (node (lf 13429788191944845590572) (lf 96766955749396) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7895918115861830975622) (lf 3408231) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 1116998270368809024) (lf 8120639541) (lf 8120639541)) (node (lf 12618104422856248672278) (lf 1062947930162167856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859795) (lf 7305793455477668479024) (lf 1859795) (lf 1859795))) (node (node (lf 2080595991) (lf 878296495538143256) (lf 2080595991) (lf 2080595991)) (node (lf 106115557138589) (lf 8264925057125391384604) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825364451359) (lf 1044957171353976926) (lf 69825364451359) (lf 69825364451359)) (node (lf 2072701) (lf 122059079008326) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 15704998062) (lf 1144021520219095098) (lf 15704998062) (lf 15704998062)) (node (lf 98531217821735768226848834) (lf 8486511185782886891584) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 57731273498665) (lf 6936669404126758780942) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 1143997877900525592) (lf 11879686289) (lf 11879686289)) (node (lf 15101190345) (lf 1112511163281424398) (lf 15101190345) (lf 15101190345)) (node (lf 61029808201775) (lf 8560181044298291658772) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 85232590957988797898440714) (lf 3482023) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622809) (lf 1117015862554853472) (lf 16711622809) (lf 16711622809)) (node (lf 6376087579) (lf 1071960072789655603) (lf 6376087579) (lf 6376087579)) (node (lf 16712114405) (lf 8191345257408394657840) (lf 16712114405) (lf 16712114405))) (node (node (lf 999886538786652302) (lf 878304192388087836) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 9298059818845317169180) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161129118) (lf 81373255860236) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067180221) (lf 130856648556636) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 891803995751956615) (lf 3293455) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11879686285) (lf 1117002671837872200) (lf 11879686285) (lf 11879686285)) (node (lf 1477237857281687620) (lf 9150620998433449492552) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15638257833) (lf 8781496933888400261134) (lf 15638257833) (lf 15638257833))) (node (node (lf 86321931657363) (lf 3375433) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337364) (lf 774706006990356510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 9933086740) (lf 14430150867) (lf 14430150867)) (node (lf 17248936173) (lf 96767358402586) (lf 17248936173) (lf 17248936173))) (node (node (lf 15944730714125) (lf 3375485) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311931) (lf 7379409281792660979736) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057749) (lf 13289021510) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089207) (lf 120958896275516) (lf 2089207) (lf 2089207))) (node (node (lf 1297089471254331416) (lf 1026927928028200990) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12819226783) (lf 7379562407478526738462) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 7231970430594467725324) (lf 15504023779) (lf 15504023779)) (node (lf 70927023726687) (lf 9445804943405474496604) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1206988891270258698) (lf 3277089) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12819243183) (lf 1026943873429831776) (lf 12819243183) (lf 12819243183)) (node (lf 1925327) (lf 1112473779751305228) (lf 1925327) (lf 1925327)) (node (lf 8255299691) (lf 8707854072781503954958) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822230220957683957892) (lf 3195229) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 864785696119324716) (lf 1515671) (lf 1515671)) (node (lf 12544308438262509764628) (lf 990876586591281178) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007715) (lf 9445615755937240875034) (lf 1007715) (lf 1007715))) (node (node (lf 86322065875085) (lf 107213927612460) (lf 86322065875085) (lf 86322065875085)) (node (lf 95507501207548606221221916) (lf 9371954879332323426328) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123709890928797) (lf 16577790056) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523849851) (lf 120959433146436) (lf 8523849851) (lf 8523849851))) (node (node (lf 125356406571140) (lf 878304193461829676) (lf 125356406571140) (lf 125356406571140)) (node (lf 869299194305118384) (lf 9298113868637915480104) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307497681093) (lf 8707754992490189996044) (lf 130307497681093) (lf 130307497681093)) (lf 70927023841345)))) (node (node (node (node (lf 1597587) (lf 141304224751809) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 1026927929504596020) (lf 12416589993) (lf 12416589993)) (node (lf 11953940559313576148996) (lf 8265006135112823734324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608643271) (lf 5682263785514463297550) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 97316511015053) (lf 3359031) (lf 97316511015053) (lf 97316511015053)) (node (lf 1369129474381430824) (lf 756688309945958424) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6375989263) (lf 693632411363393550) (lf 6375989263) (lf 6375989263)) (node (lf 139104127639781) (lf 7231970434992514236436) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 3825410069) (lf 3309929) (lf 3825410069) (lf 3825410069)) (node (lf 3825541145) (lf 1008916277358231624) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568553951430) (lf 891816085010481203) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 8707746005082144538672) (lf 2007157) (lf 2007157))) (node (node (lf 2080563215) (lf 900827138058944536) (lf 2080563215) (lf 2080563215)) (node (lf 139101174472861) (lf 9297969746852769595420) (lf 139101174472861) (lf 139101174472861)) (node (lf 105785658228184424395685918) (lf 1153049059969204328) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889558109) (lf 140750776959046) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 122887) (lf 3227913) (lf 122887) (lf 122887)) (node (lf 59926672416781) (lf 1008913531800387648) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821735768159698950) (lf 9298276011418640646208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 8191048001141289992206) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 7084346957107568115856) (lf 783712106733486108) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 13758963857) (lf 1153019920428040206) (lf 13758963857) (lf 13758963857)) (node (lf 13503584176538449985582) (lf 122055723565076) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 120407194820755) (lf 3473779) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124558541550665754) (lf 1135043455203901560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853203) (lf 13153894451) (lf 14832853203) (lf 14832853203)) (node (lf 16980549845) (lf 8781650074967428808752) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140077751713934) (lf 1008913529384468508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 8265105201110486532124) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329693) (lf 6936669403027247153164) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224522429) (lf 130856782774366) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4899282969) (lf 3195157) (lf 4899282969) (lf 4899282969)) (node (lf 15906349229) (lf 1008922877850550356) (lf 15906349229) (lf 15906349229)) (node (lf 15638012101) (lf 9372081006510169096264) (lf 15638012101) (lf 15638012101)) (node (lf 15638241449) (lf 9445615749340171108366) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108525670547) (lf 3260747) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702859493557) (lf 1008893187614048286) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 1112516661242298388) (lf 14430134419) (lf 14430134419)) (node (lf 16040927409) (lf 7231970438291049119770) (lf 16040927409) (lf 16040927409))) (node (node (lf 51129237069837) (lf 3539325) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064438813) (lf 8264916047727113371672) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441861204) (lf 1112516664597741638) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 13872528070710259515496) (lf 130854501072956) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1306097771362959395) (lf 878297596123529256) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 4362592305) (lf 9371846796239801221150) (lf 4362592305) (lf 4362592305)) (node (lf 1876069) (lf 7305793435686459179020) (lf 1876069) (lf 1876069)) (lf 115457138711704186634616894))) (node (node (node (lf 918828891648401540) (lf 3522851) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155279) (lf 1135030264486920288) (lf 105015240155279) (lf 105015240155279)) (node (lf 1053962173398220994) (lf 891811141905858572) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1941739) (lf 9445777878926756741134) (lf 1941739) (lf 1941739))) (node (node (lf 5838675991) (lf 3342685) (lf 5838675991) (lf 5838675991)) (node (lf 1466519) (lf 1116987275252531244) (lf 1466519) (lf 1466519)) (node (lf 134705007206597) (lf 846775148047990832) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023669) (lf 120956614574106) (lf 2023669) (lf 2023669))) (node (node (lf 121506572230797) (lf 107215269789760) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714830349899516968988) (lf 7084261378811794538524) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976811344076) (lf 15973376110) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523833403) (lf 130855037943876) (lf 8523833403) (lf 8523833403))) (node (node (lf 6912598055) (lf 1026927928967725100) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231119024) (lf 8486529186987256873000) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307766132933) (lf 122055186694156) (lf 130307766132933) (lf 130307766132933)) (lf 70926889590881)))) (node (node (node (node (lf 172037) (lf 17249018049) (lf 172037) (lf 172037)) (node (lf 12550791341) (lf 1144021519816441908) (lf 12550791341) (lf 12550791341)) (node (lf 125908377247941) (lf 8265006138411358617658) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 7305577264003856629774) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 96766755192972) (lf 3506487) (lf 96766755192972) (lf 96766755192972)) (node (lf 97318524493969) (lf 864774701003046936) (lf 97318524493969) (lf 97318524493969)) (node (lf 1958095) (lf 846754803257671694) (lf 1958095) (lf 1958095)) (node (lf 16980484301) (lf 8707709960891962720276) (lf 16980484301) (lf 16980484301))) (node (node (lf 101165338640532) (lf 3260781) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416622761) (lf 1144024266179592264) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 990895278289027123) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 8560181059691454447664) (lf 8121131061) (lf 8121131061))) (node (node (lf 86441664369572064459407374) (lf 1035935126880305176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100905906333) (lf 7822284264148849655836) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025162911) (lf 1153051258992459884) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366109) (lf 8781650087062056714310) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1543626759) (lf 3244301) (lf 1543626759) (lf 1543626759)) (node (lf 11879686285) (lf 1135012667535679552) (lf 11879686285) (lf 11879686285)) (node (lf 8486430125394151096454) (lf 8265105225299742343240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 96766553096206) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46731190542357) (lf 3260741) (lf 46731190542357) (lf 46731190542357)) (node (lf 417827) (lf 954848892573876252) (lf 417827) (lf 417827)) (node (lf 1843401) (lf 1112485874916261908) (lf 1843401) (lf 1843401)) (node (lf 17114718439) (lf 140747421515796) (lf 17114718439) (lf 17114718439))) (node (node (lf 981886983952629915) (lf 3375481) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001394393243) (lf 6346382606463792283672) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846151899) (lf 990899676335603763) (lf 16846151899) (lf 16846151899)) (node (lf 16443416757) (lf 8117450201319434911804) (lf 16443416757) (lf 16443416757))) (node (node (lf 4362330137) (lf 1144021518205829148) (lf 4362330137) (lf 4362330137)) (node (lf 8523341855) (lf 9298167905236374257692) (lf 8523341855) (lf 8523341855)) (node (lf 15101321437) (lf 8117261023746805940236) (lf 15101321437) (lf 15101321437)) (node (lf 139104127525053) (lf 140753058660456) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1188989886728962054) (lf 3326229) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 26941189316623) (lf 1135023667417153620) (lf 26941189316623) (lf 26941189316623)) (node (lf 647179) (lf 9372063005305799114848) (lf 647179) (lf 647179)) (node (lf 16712016041) (lf 9445624756539425865742) (lf 16712016041) (lf 16712016041))) (node (node (lf 117108525703317) (lf 3391829) (lf 117108525703317) (lf 117108525703317)) (node (lf 16443220149) (lf 900812294115098664) (lf 16443220149) (lf 16443220149)) (node (lf 51132995625029) (lf 792718200235491354) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105581) (lf 8560136011600552755226) (lf 2105581) (lf 2105581))) (node (node (lf 6241361941) (lf 3441023) (lf 6241361941) (lf 6241361941)) (node (lf 35738221977629) (lf 8265006119719660945432) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441811996) (lf 14765416540) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 13872528070710259417144) (lf 8781641074365243818044) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 15369412777) (lf 954870334661230632) (lf 15369412777) (lf 15369412777)) (node (lf 8657575997) (lf 9150449844055423057960) (lf 8657575997) (lf 8657575997)) (node (lf 59930430971973) (lf 8560172032700990390284) (lf 59930430971973) (lf 59930430971973)) (lf 9445881521099734106334))) (node (node (node (lf 9961448981879698046982) (lf 3440943) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16040452239) (lf 1035953271707844708) (lf 16040452239) (lf 16040452239)) (node (lf 1679501) (lf 9396215820) (lf 1679501) (lf 1679501)) (node (lf 1925347) (lf 7305604288900155785236) (lf 1925347) (lf 1925347))) (node (node (lf 10671562903) (lf 3318163) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 864790094165835828) (lf 1368215) (lf 1368215)) (node (lf 1098999269653364932) (lf 1112497971423395888) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007219) (lf 130852219371546) (lf 2007219) (lf 2007219))) (node (node (lf 121508719730837) (lf 123158389719136) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472891) (lf 8264898035527627112476) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298154428528259072156) (lf 17181335680) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980599003) (lf 8781641078763290329156) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745419399) (lf 878300895061114926) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 9372062974519473537064) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 140746884644876) (lf 15638241477) (lf 15638241477)) (lf 14167680482238421467232))))))
set_option maxRecDepth 524288 in
private def p36746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x456e240915a90af031c41a8061929a215a02fc0610002017a8b1cfe3064e458617d83eea2b710148ad8576a2bf13dc2789146a2bb210443781d4a2b713dc2789148a2b316a43a9810b0a35032e0658859927a21628abc861129622e28aac40b0cfe11da8a8c68122a1454e2058018a2a319fc38a514f822a117c8a6c1cd229721844a5886aa293451c23b50b78ea642da8a3c67b0cf21c528a2c3db03a1450e0f682d90609450614a81d104ba44fe0c68094a27b045400f80a5018944ee29f867b08ed44e60158074a26f0444074413f8a8204fa89ac2ef05e2146a35ec6bd08ed44860159120a267102c38a51318cfa44be1218228a17f16dc2ad445f88be116c85f512d87aa0a52895c00f028144a604c912784860fb288dc02b2235449604c83ec915324ac4544845915e2112891c27f221d4486121807a90df24ac437511f929a23ba488c911128a257a88ec67d08ed446e12181e6a23309fc88bc67d0451445639b87c2a22705942ad511181621f2a887c67d045d4436058910b8a8204f2884c01d00d9441e3a9874f0b5144160d583d10129440e17a87110c41245e48b8416a20301ac41d883d1296253443088350256001402e50ff859207b287ec01d00b943ee19d813ea1f3052487180a5217121964958864a1ef09040f550f584e608a2879d0eb00d943c63d0823902da1a347fa806ea1df1a3449088f4a1db0b1c00c50eb9fea1a3281ac01d041e40d2874c27f0121221e47f8886a087009482150e78062120427c8422a1cb121c81250e380c6008c0ad806aa1c307d47eb492191fe248286fc48500f5109e01984268b630cac09045ad8b6211b42d650dd88de11d42d546c38d861aec23b50db820e146283cc74f079a41e23f1c74f0fc5436616180dd06420b92423c847129620ca46dc8db08c5198e3a68662a12b20fc02e8837927a20da3b5c74d0ed5256684a89589237253448d50178e9a405a86bc0df030943561979016a1a7197c86250d1878e20441fb50cf81be047a768c1631da10cde15e8127066d43360a690cb857a0cda864c2ef05d606b2863c95b12b143163a6832d0ec9430e297819d0255430617d83f6a17f029409550bda16601b285dc8491177253445d50b9825642d67fc883aa08742d403546638cc6410a85bc4cf0a3542d620a90b3908a22bc46150b1919224f4425488f928a223a857c0c1059d228e4ad88a2a15b055c73e50ab8c9e42a60fe8622a14f06cc16750758e9a0cb483a50a58e9a196c3b250a38e6a1a6c3e050a1878a0fda843c745061e421a84fc74d065a1cb432f8764a13b195c0f7509b864a0f1c15883f0a00b038c2bc48e5a12a239244ac21105ce401443c482f905e2252167c2bb059d42663a7877b0fbd425e0a48e8491bf254c46f509592b624fa43ec92f10f9424e35087c6916722cc4a1c9451285424639a87c4a11f1dec3e1508d90fa24bc4a3508b85860c74172508986321d1415d871f210f1d7416681b3911a25020d7c1af05f606ca842c83d2107253443650818e6a1a6c304907f8e121f0283ec7390f8922d641788b49e073c0c0a48e02922724bc489507b8e9a1cbc83d82ed0ec924c63a6873306461d92418c83112621bd283dc5cf0c4522364a9888ca0f31e1c3f1420b86160aec105900705a1225e418889705cd24364ad890ca017402c7f5507784021b0431250758e5a1d92839c2c50e9e1e1c38a4f179e2e1e6478950718eea0cd615e8334a0df24344ad8878a0db256c472506b8ef61f82834c6770451419e0639065917e216e495885aa0c7133c28247cb8a7604f23e3c7cb0df21f1a830c7530206133c28c503f8e9a1cbc81f505f8e9a417a1fcc7370f91048e37c870b0a05047609182ef02390fd61fc82eb07e9417e19687310ed14176058813ca0b700b403a50598e76182282bc32b04390fb60158ff287cf0fb41f38304a0ab40bc2ef8917918218fc415c82b122d414e12c848b005601da828c91d117b24f445e504f85f20fc2288c74b0a214136244802902fa01d2825c3290ed53f960168fe4887f101c21f50498e9a410a823c02d090a01da821c32d0ed5142682182fb0fc9140628086fd0a11411637c870b09fd093e1278076a0871d3c28c870b0fbd41060fe8624a07f0cb43b4503d81c6141281dc32f0ed540e610085cf0c4140de3978762a06b01b4819c293206320f44a68882a033112c80c502f87fa177c0108416905301b441f8829117a105a816c5df0d1540ae4209029925623ca813c4d10e29409633b8476a04719c423b50218086407e1328082a03b150423b501b8f421a3a036c06300d9404e04e9012a03300f402e50178e5a1d9a041c065010540562509010a02708fc7f9501184e20242807c32707ed4036287900b8dea239c804c953126523164a588c4a00f0b9c445900592b6225a801c4491f2d400608a81ce9fff010c04140db87a61dec06d4ffd90763fee4a588469ff3252c4304ff790c625344244ff5924223fc4214ff388fe01da7f8c4a101213fbe2a787230f493fb61d682bd06960cd27f5c4c90a1d036e3a785a110161f8a067c0cf01b600627f4c3cd0f0e0d127f3c4ad01293f9624284249fc70c9c0904fe18402189a60cc30f062a30627efc1fd0c413f7608185189fb7012c2214fd986120d241f24fd78b9218420edc47303b600623abc7450ead) (ReplayFast.packedGroup 6 0x43d2914c6190875489e45c852911314076254901ca44b462c8e5522384ba020a8b5d16b084948863cc868ca43f112420a521d8bfa0b9282dc48520b5486e01b901ea433241c48748b1914a22c290bc6cb0b5a182c2858436a42b09c404952138a46236a908c4a70092097404a520f8a5204b2906c4f50e29482e0b4802300e148260188428a40f18742ea52058d1a11842ad52038be6181c38a520189ca10628ffc92d0d6947f67fc85290256002444c51fb8c1a10ca8fcc43323c31ad48c9c92d1195463e00e806aa2df120401884f9085125162978944a2d300dc040514f846e442287cc03701054386253804921d1430e2538049012942e605880e8a10f09947ff5055833a24d4821c005010140f633482650d6d3fae30c843e9fb3129c024808e9faf00dc41d8ffb01053b760eb88d092cb00748f0495b858a45ba48bc3fd122d254e380919292a3018c821494d80ce43e24a5c147229d20a60128828928b008c85c46bd895a1af249ec3fd22d124ee38f90869273113482a493782ca463a49ac067218524ce3a490e0925f1cfc81e45098e9e1422492c7491fad184e3a486128c2b1d2430a46118e92184220ac3fd082910661fe841888270ff4209441787fa105a287c74b0a1d240e3a58fea8eb71d143ad475f8e8a1d7a3acc7450eb11d763a2875c8faf1d1c3eb47d38e8e1f4a3eac7470fa910de1ff84368253019c094412f80ce04ba096c067025910be1ff842e886b0ffc21a443387fe10ca095c067025502160328084859b0aec16642d185760b4203fc06500fd0206032808088630ffc21848d3875a3f62035c06300d501be031806e80e3018c03848b789563b72429c8b710a522be4a288d290eb251443a400b915e002a456c8af1159219e457886690bf22bc42f4851915e214244ec94d113902b648180ac91d3240c47448e39206238a0ebc92f03ad24264978908920f254c499482d92a620b247fc95312a123e64a98906914b254c452487192b621c246ec8ff12c922ae47f88aa904f24f441348c9927a232244cc94b113120964a5882491b3252c49248d7929623e237ac93b0de9235649c86f491a724d437a48d1926e1bd2266c8dd0999118e46b8462913f2354231489d91a6118a44dc8d908c52266468846285cf227c1734877913a0b9a43ac89b05cd21ce44c82e683af21d40eb487190e2075a429c87703ad20b643981d6815b214c056400b905a002a413c82700152096412800aa3db0ff422685df0042477a7ffc49300ca3ffa86ac74d21a942a63a890a8a1571d4485550db89ae436a835c74f20d5429619690a4884f101421350778ea241da83dc64520f5426e408909aa0771d3481d50378e9a40da825c74d209540e63a89038a0831d44820502f889a40ba221c407088510ee203843a9fb7101c7ed47df8e9e1f7a3f3c74f0fcd1f863a787e089b7102426d47698e9a1da23b2c74d0ec91d8e3a687628847101421147e58e9e1f9205cc2c701711d9e3a6876685cb0b0c17246238ea2188a7f0c7511fc1189e3a886268c3f1d4430f4fdf8ea23f7a310c7510c4118963a886248883101c220443d880e10f22eac40b0ba910862028420885310142144425880a10927eec7531fb9145e3a985168a3f1d4c28f45198ea6146228ec7530a39440e20291ec850312b414047078e0e440a873c40521cd427e409909ea07f0914834465b8cb640fa7f2c4051fc947de2378228a3eb13742bc492b8092129c8084929925223f649588fca173018c0a780a5217201c28f9c23b045147c645d8834a3df08ec0f551ed8066120427b8607085147ae2528476a39f14e48e7427584ea0c12496c8ff125947a611d81e88bd717ac2fd8714a3cf1f3c35b51e5805e07aa8f1c6690d6d478687e805b062e2252837d06f0421477e20b91dda0a21a2a41cc8af1071476e39a87c2a1eb19f487a51d98f42156a8ebc03d21f9402617386f5201222628eac21b06090a0602382810121474e2688546a3a3068418251cf8a6e1c52450c2e7116e2282431c94d10c5473619283eea39719fc11751c98ab6420e0ea88efa10623ba8d6c40508f2108a76ec541034a46b26dbcedd1b6e05346e94edd8292058c76e51c7841e017a8e2c835107b253441e51c39a42348c18251c187c6459a8dfc3e30f322c428dec40908ed46ee2028033084946e600e9178a36f0f8c7ac4f479e7e1e647a34fe9858a3fa28daca3714861fc451e48f391e624ac45f51b38a6a15e28d8c6c5221d46be12e910ea35b04f48d5c013011d46a63c287e2a34f1e8434651a5803a083c03691a3a0620a62880c01d220146865fe8bf30fe230028cfc27d060946763a980450a3945be2be85790f021cdc8b74345858a0f2c1a24dbf82c2052c0b28dbea33709fc7f351998f3a3eb28cbc7a1162146561e783cb221d464e384867b0c461b2a8c8cb1316161fc4587518f88b61e748c6c5bd0ab51af60478093002a1af28c5c2c50689146e3a9851aa3131c548a3840b08ed461e43781cc90c32184063894b10a946161ed8294a3071a0438a518187ba0dca8bfc243045922264578888a2fb00340f3517b899e1c528bcc20f203124ce49986f4a2ef02c40775175812a45ce0098142a2e308c488c516f89e645b68aa8714a2d7175c3455169804a177c4145167898a12fc5835165802a11da886c1a52219)) (q (ReplayFast.packedGroup 6 0x4aa9e6c16927564f2e81585588b03010c219457b8af6119c2c053c988fe026403a5311828e4c429e3c149046e01ba9e2c475027208ba9e1c34106861f829e0c78117d14efe012936aa77b128426353bb8f9e1652875d0eb00e14ee60218430a76f1e842ae52378a5248da9dac67704594ece20a88f30ab14ec600e803721f2020487e805b077603d414481f312c94ebe23493ad867608b29d5c02302d201aa9d4c03d08614e9e0ab93a5804a01aa989c115028e029406388551ff63fe498953a381624e8619d8140a73f079c0f5865312614e763f287df05d61be43b3539b8e361d5a9ccc6c10eff0804310477d8efa1dfc23b5397811606d23eac3bd0fa94e5600681eea72710142408476a72319f48f9480b8ef6202c3e0538f8e3e1d729c6c77721954e2e1e0918aa71301242538090a70f1dbc3ea538590120f44362906aa7071e048c583c9207d313e35f87e498971b0c3f047058dee1c142824c49873a43625f4c13106892f966248be917ce18ac5f24c49989618e43198c489897313c3178c4aa703027403c50bf8a4642fa9a4c065033a14bc9a48080a6ff14d42548476913f0ffc44f537d8c1a18fc41588caa6f708ec23a853b0a7208a4116826f23154de61e987e6a6ef1e3c2bb424f8056093a9bac46f21ba16a41e987e0a6e721f44485323a646417243dc2110bca23e443d537188ea15e29b7c02902fa01ea959c01f2565483627e920ca6db00749b5c16300d54da63c7857ca6cf48bc419536588c640a42ab5363904e20fa9b0c6750ce64d7e27b84f10e294d760c88080913f4744334889ea6b700f4970c01d25c14d6625585aaa6af246c34553558a5222729a9c02300d94b4e969850ea6a33fec4404441880e173c00c8441087e128c86d51df87fa177c8ef534f9ff64ce29a6c54103694d2e2eb90fea693214446d50bb8042124c22491692176105a8ffd1ff11354d1e3c0918aa68b006406a81eea68720e402e534184ea06a60d4808ea67f11a4114533d800a016298bc53f262d4cee29f853d0bdd4ce602184930101227e464889ea26f008420a805b09ba44da99bc2650109407e24c901ea66b1e642de855ea6670c3c3ac5331917e230c42d8839265b4cb40635325804e00f42249324a65f15f42bc87370efa1c52996c00500b5002e00588c3082d4cae05292e2a6531e1c1e687e0a64f00dc0139325a56647c4933532387960502933c02724cd4c8647f87a284a7094c03b52d1833616e4968485f90be236a2f7c5ef0c021c5298fc03d003e112c8e8923925654c768148462a637212448d9306a633493c962885111ed4c5e3408476a62b24b44275313806e117a988c01f006e4acc41a883310c63fec22f530f832245a2986c5ff03d94c2e4228070a613042c28e53078cd21a2a982c52721954c0e41e90e2a60314d487252ff892a226213ac08f04ea024297ec32105c94a7e94f8070a5f7217c47b52f9881e28e297bc4f32531467e13c919ea5eb06a40d5830484eb0f3c13a52f389ae146a927c5b9249d4bc60b980b102814bbe29a8576a5db20d441e918ea27f097489f81cca5d702cc28984daa5d3222c16652e7832a14bc4a652e585d606c2971c1950a5e04aa970c15b24e24aca96fc04525bb011c18251fb8066119c2a28543240610a28e8c49123f514ce0d191d08a6314c429984ed25b7238c46a52d9a53211da470c90911c14b5e264850f09da237c47352d58a520644432812aa5a7228447552d1a58a4b3e0e792cd90de213285cc17321714b2e0268304a58b125c96252c9823a2a4a22fc19108be0202963c0a5018d4b160cd8080a587111c95b52c18086124c0c88149257f02047fe806aa57b19c480e52bb8c0a45ba95cc03700b54ade01285df256b4a7c03552b3822a016a958c43321620202957c67d20394ab6114822d03f20f241424feb894a3faa954c48b25514aae2458259005601ea954c24b00f54a9e8599200a54b216c42052858e664a1294ed29d1ffd4a8e24b819d01094a860588018a1d312b4874529fa166105a94ec849253720f403652998cea19cc38a414f814a053c49a529783ce07ac30182e4a52b473c38a867508ed4a4e2eb8416a523227447d528f880a120c23b528d8e1e1462945c49721f14a26103805ca4ff120c93f526b892e49aa943c6170ba94a161918766a50702cc26d528189324914041527f8c0a46ea93ed1e505c903c69228ffe81d703c400780eaa4f709140f552798a7214ec8c552778a861c5293ac27f207d49ce48788f90bc946f63dc87ad239e46f438a526fa4de46e2938d1c500d549be8e29108a4db05a42728950a4d70674040526989ca031a91fc245247d499e2728414a4cb0c7c1725263863e1cfc172526180661814214525f9ffa01c292ec3cd0f0e1f9a92dc5cf0c4149662f2890911a1495e4898876a4ab133c28c521b8932486a929c20f089a01748f88414a48309c481f523f8066120c30284290cee49040f781eb063e48fa928c529025d493e2918558a49b230c925c84500d5492641d806aa48f231445c524584ba40fa921c3c92315490624186010d4a1cdc214523f81ca0b9291ec8c7107a01aa91dc7370f8948e64628832a45748ac91bc0a502a604aa91ac78b068948ce082923182120062917cffb01012196432884d010148b63cc8690a457455c90050f5847e) (q (ReplayFast.packedGroup 6 0x47d6a3491f5274925461fe8950a1bf00b486f555b85820aecaacc115018944460b99110aaaf0af415d816d0f420dd2aaac2bd05760584aaa4815902a4352aaac3db06dd554e29d81790afd554611e833904de089aaa7c677067208aa9e6c5b90a464f32aa6c8f7108a4eaa4adc47b093a16fc4ad50218086124c8589020aa970cbc3b35549894611daaa3c49523fd158e2b18476aa8b00dc9625543880e0062aa0c5230ab554fe04d892aaa7b20c44a787a4aa7708dc49e553988ee44ce2049132aa6f11341079343205d54d6244953384864dba995c147265554c612c86a4aa5f0454963c147258d54b63988762a29310142788561229154ae22b85ff237554a600e91b9238a518aa93c3ff0a46123c44c55258b421f8aa91c44b113d17de24184570bee1092a90c49b21c949862419260aa3f0b240a280c4a46b04e491a538188fe08fe11f9380a77311249dc551d892e0202a8dc02900f54d0e9a188c2aa33133c28b52ff8a464bfaa8bc44b23a1254e4a9918aaa2b53ec0d99332aa2702c409d5511880e013400c539184e64e42a83c7750f4936fe39095069b6f36fc6db550f8b12512aa86c73f01c64bf2a85c71b0c720c643ac550986d60b32a83c6870eea0d643d155058636501aa70c3b929c11a3e3478ff500dd540e4519070aa03228c44554ff8e4a0b3aa7ec65f209153ee38f82cca9f3205c1949016a8931c7ca2454f78e5a1d8aa7ac3d10fc953ce3f794f18ede1f5a9e9d3d3231d53be44682cca9db23fc4a046b789321adaa75c2dd1ba153a63bb87d6a9cf066c77c52ed803a00dc976805ca9cb1cfc83154e3889a3c9aa70c7770b161f5a7f5c4551fd5537639994dca9bf0c8c17254dd86461da2a6dc8a91081422e39f80e5211553660a481631ded535e0a4815b1d0153560c881951cc5534e0a98dbca9a325fc00c54cf800604aaa66c299206201ba858d0b123a1532e1958304a9930e4c1fa54c7810a4d4414a54c587ba1e7440054c382c601baa60c29306220a527a1cf4304663782a5fc181294952f60bb807aa97714ec9d047bd8f7a1c52a55c535093a52aa87dc53b02f243eaa5cc057039952de12081e8a96b0c148cf8339044d4e8e0b893a2a87300e4a1c54b385ba00bc0f354b180720162a57c049003152b6169821b03cd52ae2df85ae9297486c13294a882a305440c883db022a252aa07c497281d52a69a88292a94f091c03c54a5805652824a5c94b039a4b348b454a38056095403b46cb88e61b2aa50c25500f5527e08a83db03a9527619283f6a937057c800548187ba5202a4cc67d0d951ade35b8082a7874f0c0a154978682089aa4ac04323a1524e234822ca9230cc48bf548f88e6006204bc23f012d523601f81970101436639990d8a6cf4d9c02d548b84620adaa44c7f5184d521e00681ea8d6f213c49686b6a3c312448f08432a90b173c30f54838a5206440965239807a112c80c923923a152063ce8372a8ff01247f5547da05601baa3dc2570cee4eb2a3cc6030be21c52a3bc49b08b151d63d0866921d551ce0fa85c90c2551c61ca87c69807066c60153cf833245a230ec4ad0092187421f533f867608aa8fbc493279d46ee23c91ba812f025c138933f00ee00348fb8090a67f09c499f424f88fe0274127546f8a520534095546d82ca16e429191d8a8d705840385469804a105290cc47908a21082335c5c90bbe19ac90c8924a79f23147fd80432772020428593cea8cf121c23a86950afd10ce01e8432a8cb16fc2635463846e01b28fac14523e951863c18c4a8aaf10544798556a8bf23044908688a8bb133ca2dc10b0a3151663219038a8af11e42288422a8ab058c925c55b249623daa29c0b709b551469e58070a89f1cdc281544da16a01aa376c16309df4f2c03744eb89de1bb4275544b81f6240a3e9c76f0fa55126187875aa597012c9655447890a108a08dc32b0235511682a883aa88706940a15441806e4b82a1fc15520a950f60168428a87700f4224805aa87300ec44b5437840e5052a1ac49108614236108908d0eb950ce01781eea863111495a542f89863092a16c6370eb950ae26484eca3d7101c8f554298b924022a13c1492749509602484a7087948a6252922885a30b444468941271d2e7e5ce8b9f081e2e8aa11c1030a35508615a83f4a83f23e44a0541d801a07b2a0dc1b305a150662408428a82f0aac1fa5415805e07b2a09c493277150465498ab901822afaa07c19d22d150362408420a8171efc3de8608a81305fc07554078e3a1d6aa02c56d0e6e1f02a01c5a118270f4c3f24b8d8912060403d40d381c2034c00c4b8ba4060da6019842886af0d8c1b4835718252e265c58c0717120d245c64c0797160d341a98c04980700dc9b3805c97172e2c601835f180d50067ba93ff88923e4a9fec24707514fee1208228a7f3040407e8018a7ef009403653f58d8210fa32cc65903d94fce3db857aa0ab3fe47fd849720a94fc6122822ca7df47c480c52b5804a4ad29f6c10700314fae28c8442a7d300dc03f53e784820ea2999c71f26654f964178956a7c7228c4a753e1804a42f420a53df806e01729eec47504594f6e0aa806ea7b3012c21f53d7805e039a9eac8bb1105494e010925290530ff441452a3a54624d67fb8934a7a700dc917d22f10754f4611b868ca79f06342d55043a086) (ReplayFast.packedGroup 6 0x48b2acec1d511de157a456c8ad1245566e9d78690ab3305342ac5597816a0c12a5ec489297947561f185bb03a10816299808b0409085610a91d4ab2b14ec2bf5593867609041134861822a4cac0a380a510c1564624493dd82ee44829d7d591053143bea3687a121dd44ae123833b02ea4ebc9ee912b00f5564648d8882ab1f04545aa524f82be493aac6c0b102e24f5a927c4e5249d334e0338cd2aac31504ab055878bfa1c52ac0d32f08ed55f61e283eeaaab46540d84135879604d40d8554f87c60a62a6dc1650b7251b44779144a3d712248f5546991b22462a33c16103a14bc629d92f0a75316f494ac3df03a14a2602484589d07056c0a481631d0549de0f28018a2af003c0f54d63858607ba697c0352512521a693cfe108aa1882692c18b2ac206220d4c0450351346629481570ab5345e02382749a2709dc0494d0b8ea21d4c02484429a13121ca3386a499eb133c27f4cf180e242cc20a4cefa4ce455c91b4ce7890e4a52670c163249d337e24893a899a714bc44c4cc183d24e5415982a10121031608a92b3000a0312654c83f106e20ec462848f23ae18bc2194c69807a55da633c2172ac90dc629781950259032e16382c50281002e122800b019632a21b7c53b27450ae603894db06dd032e23e84a1004a032c1b8958718ce175c660806b256a210c45586030be2555415c8c691a4e19dc8e7844708ee101c68b4cc18292051423e84a1057205840ad8c690cee338466086030a7602c423b8141068644ca633d58706e2032c23e84a1004a319c035884311565554012806b10763fe416082b9057a31a433b86a50f5a1ee489984770a4214ec0978ce098cf032c0a481452afa0dc436f83f50da2561c23e84a102c2056c6708cc10cee3d64697853b221a1a941f184771a4a42643e78a4286e3032c1b8954f004a01ac42188ab2aaa34621b8d57d0196342467a816d277e210c455867706e2175c6698d0a86e311f415e82bb0d4a1b7c3c783711a25032e23e84a1004a032c2eb8cef0f7e319c035883b107e3fe445e841909ba337c3df8ce699bf137416082bd25c604bc29085770b7e358a633d47b029217c430182b918ce473c94090e5067a102466f4cef8196175ca3d8cef19e2334e22692b48197032c3df9276819751ec669946901965602669c02519de01ac41f88592a2a55fc669558b84ba0a5aac4c0b102e200bc16e80eea4ef11f493e4d858a8a49da678ccf128d23612ac3d57d1a01349e2fc8d2699e317e46784d0b8bf2342aac2c22d248608a29c1c1ef27061a92ac1c471003149f633b86a49a3f119c23a86a49a13009468f927d1a11560665c957f805e0b740f7557d80164904654557b8c1a4782abac01103cd559616981e8aac302c40a1555b8ea6042c1825557874604c41d4437187be0dc2aa7c16102c6347a677c163029233ba8f3c49523cd36162fc8d84a8eb0b740f45349847251d2220c70308814b5624b934888bf051c22f52a1829a4b52915c027245547f601792a0980f019c8fe4c03892e300a1abc357180d43c603190f0aa2b007caad55098472555a9dcc493277153ee1879514a9e71c84a845483829a520aa16c71b285951ae00e946aa627007c98953db84724f6a9cbc3cf272d49b61fe926c815b0b040564853857e214a0ebc2bf03ad21c615f8870905b0afc41644cd88021332900c027240124ee15d893aa9d30924aa754bf861e53eaa39c3b329e516062498580a88f0ee4a74543d8c5e51ca9d6c24127594e0e1c29382a71f0c3c9c7538d87724e32499c62f126547768ee8416a20b12ac882536f89124dba9f8c489297d422e1c7908aa50319dc9f850db805a511a852c4852879357633f85d498931ce46244d55820642da67dc75321b503c639790a4801703c4ab0802507fa19dc1248cfb0dc2355424387bf0d4a175c00586d12aca35d2005c3fd00ca0b0415f800b1a1535561fe806505820afc684957f1b09002e01b844d001533ee07882490cee357424387bf0bf21a9266fc2b918ce51e2366c71505be07ba094cb3916261fe459d40f18d9a03c4abe92811a3204a401283fd00ca0b0415f903f04ba33ec203957b19be14ec01b90e5091a55d267dc3fd00ca0b0415f8cfb1aaa55fe01b844d041e2094419805ca4fb08cc036884311565552366c2450cee55f4243928100fa17e481f93f10d9a1a941e487b9050a0bb410a927d03d155f69408d192ac200941fe806505820afc684957b846601b441d8037104955e62038476a50300941fe806505820afc01b882710964a028f5c53b23d555de22391d0aaeb019416082bf104e212c04140f1804a0ff403282c1057e010c413884b01e155ce29d9521880e548285ac0ff036904a616082bd029206449d290b5025155c625184072601339e67384872aa53576ab08d5caadf0f8c14a556d87860a12ab5c7bf2aa54a0694093911ae94a0601b9280aad319a435a5025880e126c23e90248d571aac2ca5567a7460cec11e93dcaacb019416082bf006e486c413884aa77716dc9dd536382ae4d8aab1c2e10e2955861fe806502c600dc324555584665552aafc73d0c11557648285e4a8d3055c9d390b526c54cfe139933ea6c70b0415e92508c930b0415f802526c64e922e7c5cf0c923f7a065c02505820aec9d584e501954a9e01292a72755032e0b480cb107d)))) (q (q (ReplayFast.packedGroup 6 0x595274ec33b044d01fe01b92b9037201fa742d0170ece1cc42bf4cd7805e57040229142818b335c04d8025018a01b441f88371052175c742809b006a4052742d0fd040e574a66bc6e519ae399401b92e11d71335e06286e519ad34ae10391ee99af0094036883f106e20a42eb9657108622ac49086db0dce34ac01b95e305923d4c66b8fbe9a5739d472696791ced335e0b09680997703dc96b4cb98586582a062c23904621a0c01286e5018a026c1388ff1006a4b8465c806b256a20fc2eb88371a5d32e613881450292058c65c8e9d2b263a1a65cc2710942026c0498227058a47cc33f84751fe2011c96e8d2b1eb63b7c4ad95ab042e49da062c6e5272208e41188287004a32e403592b5107e175c41b8859018a32ec976962b040e3b1cad98f6699773934abf8e2499731b949c88239046205140a4816302b632ec7428e871d8233547638e9d19ae564c19d853b197255441368141042e565a742c03702c605240a280251a66081c02e8c03106a22ec20b85d72afe34ac7ad8edf1ec24dec4ad92f09977393471c8e6d06de389265cc499046208e4699815b0292051414380251dc632ec65c80811d093b8e0129593067614ec12e814121f2455c94988489d0b11ec24c86690462009403183fd197632e49d888bb113a105c20a85210bae13748fa81e92ca216fc2e1825d1d0a3a2c3e796429a6700dc0b18149028a4e44012802f296647bc2eb84171172230c7fd8839258a4ae40dc916927d2126412e8d331dc63d7c7b282272c6714ec4ad562b8cd200dc012806307fa19240358843125a020424c9632818b04540625623840e07a2062c05f2c46031296ec40d005e56a416e95b30bae41643048213042e4ad437b94b5028a58aa93bc02f047647cc11391ef2b66079c23986810796462c082927705b2068496e568b9a5e0252633c5d718cd5a26842806aad0f431c3eb55d3847609c48f994872ba547a616491e8aca30514b2895931d055a163f594faa52722ec9495683805e56cc0f382d907e55a063cd83df06ed59fe3e691910fe61fd45974fa3889a3e8ab3ec2c5045d477e33491deabe31254af8567b8f1e33c2b3cc79b2bad319e1268c66a11b0c64846567788923e32b3ac66704e247ca7d1c4491f4559ce2268fbea167482c8599200ace33eacb37c4471f1959b622684491f2159ae3cc95d6acd324c40f656678dca3d4a231c4632ccb40a42ae566384ba564ab30c70b0f81597e3e786b6acbb0e14116565b843256cab2cc7991e9d489e9139266acaf0934abf56558cd21a229b3c03726cd594e16a8304a76320d442493b0aca308a41138469070a15fab27c2c3058a0e82b26c53523ed592e33496498f36059c87552cb85b24b2ab23c24d28e9259638186088103126401b883b107e3fec41b80810106259402d56458cd247b29a4c16d2691590e01b86690d6d59062fe873903d1259607a83bb04ce2592b1fc83d117647d2b1ec5fd0bda1c52b1dc049087958e60b1918cac6f05240ca91d4a31b1e648c64cf1804a15dc2be84dd028a33c2b1acaa1098a2d92b19c7470e921ac2b18c53b02f215f2ac6c2dd2b1956560b99594a30708bc8e59182a5df11ec2df92eeac5f175ca0a562da87a51cc35955418b725502b15c0af01dd58a620b96278bae56a2b12c1732219588e10382c903d14fce0bf93f2ac4319a481645318a5214c29dbc4e50a464edaaeec0af2bb93b7615f8edcac3f05a43cc90eaac3b11248eb555d891e334a438c5cd10e25572b08c20f247151360a4944d2c21586e2ef8447105158661f181d483a716ec1f181d2ac2f0c6c3ae56158cde14b444c56138a76050ab08c14925c540ce8199462ac1f06940c1560d8d0208a2b05c31d060948ae294922aaa8f019c2979546ac13125466955d9846a5762b03c0b309fd5816334926720a25692b01c021205e4fbe10793eeac0314a427281530ab157fe28d85b2abfb08d43d08690abf7003487441598f4205642ad55f992121792afbcfe9221d2036406906aabeb0ea410f83a4abe70f0c1f855f18a5e227aaf7c66925fd57b63c7857aabd7063488850838b7251b40b29082a29b06548a6932aa923199ca4855e98cd2124444c500d89c6137c80653318042045493384e502be4cc2832d26720ca49a2af3c2072b6557961e387e4abc750dc02e48ad915a0dda402c5bd100957862cf932eabbf06542978594abbb02c40d8480587c61e64402558b831a06fcac555db88d244baaecc5d723b9562eac590c2a8570fac1d1480187c61f3c40052db89924b6ca1555d78cd21a32939c02b048607aa902c2350f42059490246118b9249cc30855d59226251aae9c46f0121574616c9414ab9f044c43955cd920e243c49955cb84820b4c0f755c9895a1d3c3a8949984fe5262ae3c39903d957163878608ab870d84a7d55c1858607b2adfc00328dd56f627d8714ab7705c40a055b981fe0c12adbc2d927ad461611a9184ab6b23148e84135803202bc8cf4105820a04d2ad9c241296545160ca9144ab6305fc2bc55af84824462ad6c67f2abd56ae2999110a4230a540c69210ab530904abf540985ba50228a2c14b2289569e1e883c31045342e2538d0aa4d305340108115014a49a2ad2c235234d46ae25581a52356050aad1ccfb0031568691a822eab3314a4acc559f84ba4e22916c3e3275e) (ReplayFast.packedGroup 6 0xa7419295f2a49b00949268418a95352a404152d182be4b42981d30310914a36a128049094210fc7ec8ff102164a349cc56e18a7605cc2bc46c78d8e0804b40531999c2058c98c88f700025b7e422936a867f151419f4f5f9ebe554a9dbc16b276d04fe692813eaa9315042039548971b096c5c652a980524aa2b6ecffb203d5b6e01283fd00c614a4b6d55b18b7e56c2b6dc89910765afa026c00d009a496c212408190763fec90d8080a94f0604a5356d9843e024aad2c6692b49519624e9464adaf06942d7515fa2be5b0ab6ac2372986210c4208921205248842309638ada73fd4a6156d19fb24ef42cf9424a4b3172c342877124b15b3e0ba94a4ad9b064499c4f5f82fe02c47af92f0ad97207c3298764ab871fe4ae155cd8c961d8c3b586fb05da18825ccc653206d2e263a485c92b990d5e5c4835717322e441a58b9297330d741a88b98820303fc080808ead931fac58856c7acfe2cca339c6730ba95b169c88f56ad871014240937ead8302441e7808e9b6736cc701815b1d8136ce0af81631b651dde3bb8334ad7f055c035415582aa08cc0385367806e0644950800326cd5af62de9618ad77135c08380b8aa3b00dca8e56b98e621d9ab5bc2c52d295ad602484a7087d459625691651fcd5ace1619414a95f0b1c20394aead6319c4243937ead570bd417996aaad5f5a946b856ad8cee59f2b55c677050a59f2b54c115152d5a9e01981ee9a430b148914ce384ae0e8a661c2c502c6056c0a48d2119864bc467156a5858a4a02b51c249276b0b149da56a187b627c2b4fc2432d3b0bd417982c5044e08b433e8284ad375a6c0e081b917415a6e5af81bd16815a6616282c316072bfc581835516215a5e9a89184ac7700b412c963aad2b08ec113569384a2061a9a7d34f107558ee161860503dd4c36161930ca35715048d54c2397520d545cc40cb82f2032a60fc1250309307609080e6982f029495040cb8a76032a60ac2c50586305c60a8c230692307260ac2c505860d3c1b08c14982f0b141618c17183e0d5461955bb81d20c8407745f58bea339a779c1491de5568e02484a7080e568a971c14925c5568ead1963aa5c73fe4b04800925c50cfe058833f2b755a4611c90f2854f0a9c7ec568f847259e2153c2a721855a3692a857ead03174c31056578e7a1c52adac15f1bb50b6e16d85fd03d1477e8ef9621000256d448c5651a08252140f5564d82923b9a96ed2dd1195590e26e90daac57069404a541980661204212534189564d029acc541034a4d629bbc481220600cca0c85d70be61a248e79376aa2f00f4a8b4e9d847a3a7247dc195265614bc47d560b8cee4a3a980c4ab2601578e1988142abc306544a255ab88924d6a129c48b04a5565e2858cdeaaf315040d2813caa870694ab055238a5205348c6530b807a1244a915293a616248a923c79b252531a6817924718d152ee3cc9654a92f0cec0c55477a532391aa19cc0711d94fae38587c2835312ac0d448fb90c623ec2ca4f0588c216526eac14b1ba936760b18f049b37366c6ce83048e271c4c38393eaa7631f3c5994e898292056c7444d09804a20f445d806b082e10540a28d08a69b061455a52dd925a1ac295cc0ff036148c62cf85188f7b1edcb1847b18f621ef2727c15b029239fa717c23d045134ae16e8e4e818b38bc0629231005e0094036883f117a105c2eb88371a564f7a770c14902c23b8294dc03725654a4e1ef8372a4ef4d340a04f63873203b27aec4e51f593a7e0ad81611d3d392e23d91b30b7e20ec45c91f4818b03149188e2e9a5b085c1098304818b00bc71780c51a5909be13794969a5b4ad42eb9276818b08c47178e4b00fe03144adc16102c63d72062c07f029205147178231004a058401b8d2d1dc24bc429d895b1ec6300c9628207018a2122725c2dd005e009472588351176105c2eb81eea4ef34ac976525186624942684c5d709ba34220ffc01903fe0c12918c03725c201fc75d505d8dc241728f2d4772af211628d9c49d0b7e59328a1c79d217d417603f85cd8dca3eea0f8c1f10b9a21ea80ac5d7005e08648f74f67892e4d9a7b2c5bf23653c160a48f04818b22ec0624f61832251ba7afc38501dd3b8e2a093a29c9f105c2eb94329c970094a59820727bd391e3df84870d4938be03f8e668b271f3c2c94e298f7e3422711d2850ece1cbc0f64e1f804a4a6a699c3cb0369031606284169a5f05c482e4ca18586079a64ac4ab034a023a649c1792975259626e92ee82134a140f440c58bae479203fc683004a10340628629205e230c41c807f0136128449e823104e2024c7f8800d006a011c0228d2f21fa081c15b81e7078a32e439e896480ff40bc4618839108a22e47fd8025256e24f40a28231047201fc9b690e30292042401b92b921fa06e41039169093234cc136d3911d7904260848e1b194238bc725802f016247cc29d92f1068244444ad8473246206d2084cee32b26385a03fd02f1172230c4228839256e24f41188239028a23147fd802504ba4db4871814900fe09b470d8ca11c5e392c017939104de02c429d92f12222393c4ad8c69036a391c084954284db18a47718e231926385c64a847b272209b4137833b275a43ec29d8e2908de19fc0a08c690c42004c05a80b71c3e110caf081b49dc752cc103805f0222563471a4ec78f1e)) (q (ReplayFast.packedGroup 6 0x14d42be817f08be3352ae0c5d70586177c0f495c12d665ddc00d8cc718ea352cb2482411a2932668d79034960b0ba417a86db0daa08743688d211932343c6868c71006e4424421883b107e24847fd88bd205e33e4582868b0bae5dde01995c0960b0b1422e8b0495c32b94571862b15c15dd663e95291a9d5dce690969caee318c4540576f850e5a7abb6c02b2b815dae8d794a8960b46bc0414b0196020d245825769996e3274b4cc3dd2d3157b642190bd12421374af68690ac9b169c1e9810b0fc61c2c28f40f5877603d444b52d98c024b62597cb2f16621fac5994ea79d4e056c6f050bd804a42f420c55b588121014232857d0a0d2ba63f58ae885470f0c15183f6a9db0f0c15283f6a7c70c6431e875c876b0ed419a4ef39de637a29d5d64d1bb53a0e1e387e29b572fdc04f4b7d96fa56d46d54e7d9d064eaa0a9cdb91bb6054c6d54bef829a057c73e4b87a9da541a5bec16302b63a8a1dbc023076d1bce224807e89d3251c4a0890911be179c37984e8964f2e1c59385530a9e2df25c3cbef17e615445c34b27964e2dfa752c15b1d49345e1808d169e073c0c0a68efa96472c8c9f154d38fee2b1a9d5cdaf29a637d2952c46508e61a921dbc16927564a940664337876e0cdabb3c9430eb52f162c583bf29e12e164dc8018970726cc00c4b8197022e145e24b8197862e043158b82978718cc31c8bc28d9711ac365576389064822b09cac915961fac5634bf788fe01ea5f6c7f70fda2f2a57acaf115ee18dc57a4bc78c52188c5e3495992b2511a591c1452ec62c8a593cbed0aaa2fca56cc7f71f612b565938bf715b2161c56a4bf78b12162c59540d1864203445fb4bcd8fe22f32a25cbbd177e1fac5e052778b22512a593cb33164e164456b4dd5a4ee37546e152778292058476f4c6398c63d1c7aa4c638f3a1e6c7be413b878a04ec0d64bfb88f20da25fcc18b2c26060a5f2c7eb17e92f1e5e38be497ef0b9437e80b8978f2f1c316863b0c6e2fea5e3cbc70c6218d45fc4bc797ee18f46314b85978e18bc5c2413ba4ee04eabb2c5550aa6295abb1c5550aa62c82691c2a5045131ce6918c8502ca31ca691c16302c2348a9f1cb231582153c55f4b2395922c8c2a88b309e873d0c11a82371b9d1dde9f18776add707e404596ea91630ebc4585643888a590ab6fd1f710651b2623a85b321ba1b241e885c10fc123deb6f88f6aec31704374575f8f3242fa9fac04909364fd49c4575d90a255127b3c19b1ecd5d6e7fe92c4aeb31b7c7aa4ca999524ad2babd38525dd392e29a8e4aaeab14ecb9d515da6da058c8ae575383364cdaba8c71b0eb522c61458fed11620f92ba7c7830fbd38a60bf8e28ae9b07e41425621806647cc11d960d08d219fc9018b8b0e2a1cfc0f75293804a4a4cb1054e7889a01fa811c4ad20454dc62349370a33b3f648ce808ea9ab5354a738e34a6434c844a0574b8f165612ba4c02920255d1e203840508b15d16294806726155d0e38787090a8d5d062de85bb1f515cfe07f973d8b4206c2b9dc407093611daa9bd66d1ee510e667d80190872043428e551b82f6546a99dc0212a6d1ee63dc9052a5b3101499d92d8aa7305bc89047b9898649fa3d6c7ad0d2a1ee4a9c523d803a48f42c0528f8ce212a49475739890214d48b784f9080a1274ad892ef27261cd43be86970f8517be01885ef08495cde88892f102e65c0c69950558292415441d94269fef228c3bb414f829e3fdca0757358f065bc2b99c73720c55cc627293cc9fcf19dcac2428385063f9ab74c5450a8617aab5fc4d309a20502a8dc48b04b6546aa22d6bf02ae5112b2cc1f305120842820c64f20811ea60fc96e88f4f1e9c37587a88c8b191492d431f85860c7c18246478c8e496a999c3b720e146668cc96591ea946663cd919886870d0c8c150a78e3e429c99956e785da0bfc09056cb82c6056c74d555d8fe65b9a8efc44723bd51961ff955c90c3007c4304d278402349a81ec499207917d624f85f4a72f0ca4b65532381624c8a661c16119854c36019930c8eef0ee43bb52f388f6519216dc21b05b54bae29e92ea847b19f411e4cf58e6233d290bc0ff272d041e08392f2a29312a490b456b8ad64522335c5e30cd544060339100a65b007c996489f8922227a9a2c02f26894cbe23a932eae5f160c2dd87cf146e30d43ef85392e5b1e0c23b572ba80653d4049572989c61842b93c73903d95c9627a85eaae473ff49b65721892e01947fd8899000e4b12b8fc669092a1ad2af4c3ff2bd15c760ab84990322301c41d936b0002000c95045f5880a11e488e41a7834e0d04ab045e98bd217d2b88c4ad2e215c6e3718f58a7a319a49e85719805a404ab8bc70f0df6140ab8ad0372a5a4822b89c33125015c46874867d04fe005423b8093246a443ab87c4f92e1b00c4a2b570b88ae439a99bc499266d5c2637080c4a30f461c42651c7889a471aa2cc6c128b15c1e04d8ff0ae0b042c0a15703809602d421e810b0f954cfe21d93d924a908f611e933eae031e64b7fc7a11eb15bf6120822cadf74a140735193a92a464cb7cc60d0cd2124435a56f7a0b21cec38784feadeb0e4cb79c37d0459571eae381eaade31b14b77c3d10fc15bb60608ea0add70f3c14256e9879e556ab73c7eb0fe230cab72cfb11ef2139475f56e39e223c8c2728e8eabe7) (q (ReplayFast.packedGroup 6 0x1224302926126c215d4a984c8381d203b416e818898ef15b427f4c75889210ca638c6690932236a5f3c2c5058e1504a214b0d9ffa5472388c14903222ac237fd3112c864c4a0edc7991e59006e3888b0d003634340ed823105861bfc67c8c7103d207bc330864f17cd31c6388801b0dfe33e45868d0d03b608c416186570caa190c0f38be7805600bc6388cbd2d3a5ad4ad58cfc8dff1c44586801b1a1a076c11882c30bfe5a9a00dc1db04624ed40ed801b046e5aba00dc6ff03b608c4161801b0cae07bc0158c7c80371bfc38881db04620b1416181e703d24c3400d802b0bae194c32a864318ea3234bb9969d044e08b464796b504ba199c3718c771922124422484171182248449694bb0d12478c8f38c830fd61fb464385bf18851bfe38881db04620bd417486fe961b18a438881db04620bd417496a50dff087437f47118dc21b9458646ff8e221bfc16181e703d200cc3044b0d83b608c438886ff058a0b0c5f38609161a07a25f3c1db04620b145f341db83b65aba389c01d21e5076e0ed86e503b608ec34181db0e221bfc16287130c122f9e0198be68e27076c38984a10586330257acfd722111c4e389803303b60b1457a8be799422c36150822695eb08ec0ed471383b61b84372871315ea364c7ba8c8d160b11340624af583b61b946b5871319ee19a40ed86e7058a47b463a8ca31a9600748848499006e20ec8798ffb0f36020c68a825d15c709341134713849e076a2a6c54d2bd1076eb5281da8e0f0074b0841db9ae232c45868b050dc61c1c68181db0e26323c644866915ea2b8c63b8c9d23da31d2571cc8905ea0ba4306821d041e2b8a57acc8905ea0ba4261821d2d6a083c63b860d08962f9a389cb050dc61c1c68181db15ea1c4c66196b51969330e6ca84451a1d1c4e6818b050dc61c1c0ed84a10dfe0ba417b86691a625ad4a5780490886130c00d8ff1011e1c4c3b485a728c643cc12e88430f1e221c6614d319ad65dd46814d0faa76351c2288cb4998744b44114af59a061b8c0ed8b050b6a1704410881d0b8612fc262928d1986210c41d8841124240a46af9205196a19a498385d71a1e363c7a8824115e9343e03195271a9d2c3668181db160a34c46ad84c51afe0ba417983f70e1a1f8438882f507c62c4c5778cc31086221cab7825d2cfa4e243338627161a343a6adc2e905e60fdc6988b051962340c0ed8d7f09420bd417982e905ee0b1416183e32daa330c4218921110e55bc14c825d040e59f4113866708d211d4687868d0d165a3c3c785d7048207b401791c3001a15f4b978f512c1e0252661c06f028a330c120964e9a6332c463e4b0d8d5a2c3265acd5b2a523652658d12903b5327622896b498db00749ab806c83b7340c17a82f3160a0a140ed8c6d2d5a32ca636c1db1962327417a82f3160a0a1417482f7041e00dca5496ad1b35076e6588c9d0c52076c17a82f3160a0a14b4f8cb518d933ce334868b1232248c7fd8845203e00040364cb5858a083c01b933b2952351c64784792a5244246ad884309361144490843f045e0034333916a98db32d46798c6d1a23442465bcff5260d32c665582f3160a1c1c37186dd03b60bd414282e905ee0b1465b8d9b1b4232c4647969d045e199c6874cb18e0e190cbb64c9d960a32743718d951962486c424883d22125a7c6444c9d83b60bcc58282e91a22130cb558c9d07e232ac37f870d0f8632dc6d096991a6132de1328cb71b0e0a52688c1db160a1bfc1748d11196a32c436e8cb30cd25a7c636801d00da210c490868b0bae1d9c3324d1185e62c1417a828505d20bdc1628d1104ca5a74b56822f1b3636843338d0f1fc934460ed82f505e62c141428d110dba32dc14a8d771b0f486c424884f107a246c49691091b1219a481e8d911b0e32426c8c7ef2bad36266cf8c8d07ba00ac7aa82551941344658296ad0dd1343e00e90f30f3609046984cf7960a35da65bc03705e61c343f082f505d20bdc441888112363fec90d93e90106366c6d0818d08ba125c9108d91295636220edc2e905ea0874582870d0dfe0bd417982e905ee197c37186dd0fc2076c6cd8d111b4232741f887c31a625a641ee879b098a30ecaae8c36993b0904b4e4c1588fe528a0edcb052b82195c33086e30dba54ac16181db093610fc9ca8c1519f200841208d0f0cd23cb467b879b21e65a7c6384c15960a570432b865f0cc21b8c36e82c303b6126c21f9395006a0bcc38687e1040e0ba4a5496b3098a09041f88cb719661c3437f87c3193a0f743cd8c1518761fc461b56b3a9520bcc38686ff05d209041f887c32ed152a613284992951076e58282f505e60a1417b804f058a0b1cb4e81db045d57063278706a6af4714b0e51af8c1a29327f2d69f191d365e02196dc9b0f1a2c2eb976c8eef1ddc3d24d298aa61e9264cc4511fc92c1658286db1a052c1664c8b0499ab1fcc4c24c999a425dba582c6d90db6348436a8b052d5e0ba417a821d19aa0b146948cb1193231b2694c2c51a5232248a78843107624847fd8d870d1534a601b82c5041e46bca54829308ba4d5c4414cd599e60b1401b8d291912453c421883b12423fec66a8d8788ba46bc87c4d29806e0b1410795c108ba5daa679c5d71962177cbbb8ca299ab3fe47fd868d0f1e57046cb92210f36361c694847b019633cca078d8f0b7e) (ReplayFast.packedGroup 6 0x31463978608989b282c3fc8a08987b5b2c6d48dd29843150425596d69837134427f4c11878a0f0c0494c0f8e321fdc3ad429d87860a741fb4beb8e4a0b349b996589763042c9184b67a5221652458d503127d1bae68d8f0c86c731546158315272e306c375894710fa22c41b18c0f16ce078c6268bb118ae0d3c61081d917d618e48e18cb09763078c6268315189207645d88beb069a18e465d4b67a72e306c4588c2b188e2d9c1b18c0f18aa4e5c60d86eb128223fc6158c470ffa315c41187191eb20e041cc8c211762154ca834363916231549cb8c1b0dd624fc4518c2b188e1ff41b18b6718ae208c7ac81c917620e0c61083ad20e12d9e62481c917610d8e1b2836318ae31245d848b1988e22c461546eb9856311c37588b183962d9a375cc2b062a311c3fe9407187a54349e08beb2362303ca858c4d068e0c543ad875f0dd61c643198c5718a20e14a2c8c21116230429e0cc2b062a1ff40ef975118994e5e62a8c4718561ff4a248c551856311c9cb871f062a53bc4a05397868e0d7c1b083491762315c61093c103862f5a96fc57507f146c6a8581e31899459609883cb11c50b4608a82d09977470c6108cb1843e3042474c72f272d144629a857c85cf1d2c17388e90a21312eb968c4a989f4b7c04a4bc386f608ba56cc30d29fd1aee06180bf132504eea0b8247056a204409d84bd0d7632c474195e50f061b148b2809e8d770ad41e3881107ee12f4177813b282e0dec56c87850d752b6656c847328c12b6626284b30b56366c204973b0a3504ee09d941706f646c212dd4d71bb104ee1e382b510220fdc194832505da0bbc8079417072a0e4c1bd96a52bca1f84a0196ab0b0616942d386f90e121e0c00b801108ca313c09d814101ce15f4ada825b143626844dd8a8d14d2297405e87252eca32ea12dc34715b24f2434e825b1cfa26b45e1893aa793004437493c90c5239f449d89acad571e0c3c288111b365792593c749164d5a9e19490d0964f07dc07a4ad993d227845938ad8989f1afc6278627080e366a35dd6f10d761f82a0bc811282d1aee35d822ead4b0c741c683f0ad334324abe4da982be05946d4516da62e45b22f7c4830bdd5a4e1b78f54a31313cc27d9188ad07364cb2145ff8bfe56a2423c84727bd59f60ee8228a99b0f6c0b094ccaccf11b423384c692a719f48878e2f1fd2254ab27c02528c551de12b9476ac8745bc6c89202ac1f14e43be857eab8318149a3558185ba560213ac2d504e956e66c99478ab0309241d455318c4a41dc1018ff0aa2319a4a6fc7cf092a4b7630692dd2a2d445e1209116a9471124062545b89e2510e8e79580a81b1d4c3a8843aa7db1efc3db86e88bd3092433b90e50bd2391a8f8d1f1238d4fa6a318ffd203d4a1e24085370a7217ac21084f708ea4a1c8e74c5f98be31843fc8c34a76b473c278914727254e0e17782eb03694e0606182ce8d471a5c35184769ec73d8c0744f5f8062120427c8f5e8bd314dc23685e8a6f705eca524d89848636249395361ade601ea9abc38304594d1e12b957ea14f0c3c853530d8e6e13fa3d7c7af0f7644ca954c4610d1141a613c9068a51b09fc834527d8e720b9286fc17504a2437a93bc677275a353a88ac77d2229499617c82eb04393f7e2d1945a8c9f193c7ef522188a613c4a06520583ee1ab449251c383e60a34108516b870e49f2803c7210ee2172c37a4d9582ee4e0268dc6e11eaa346c79e824f200e374268dcd1d1a36365472484a101364e447ab86e51ea6470c465892d1fca3d2401e844b049e37443708f552df209747f88093008a08ecb4a83cb25c21b9c6968e992d060ada7f2c47922d53656b628d952e3237426cac479003a1b843738f551eb23f942eb8d95123220eca5d965500d63d3c3c7814526f615fc27c90e31d31470e23c8f532a2e3d248b5c4511979401ea7396669b2b54ac7a980330932347468d8ffb118a43e4a8b825d1e923654b104fe59fca54ac7a94fe5803a00cc8dd91ef08a2081c91c8f4899e708dc6794fd782e614ec8889323036936860b792a89b3f19dc24584769b37127425e8476926b24d4a074d1583f2345410e4d95aa563652366c03324061b326cac49b08a2515c26784d109a610ec2fa973b2a225a026c9c681067a5bf2596c60d16593646059802f02fe0b7427980ee9797127429e8476977b0c94a764bab977a2e9c5d587f117412ef66c88bcb0fea2ef26c8c7f30ffa2f026c7c44d24d9362693281ee9b0f1c8492c4d7f8cee4a0481f848b255617e41e488e30d49356e940833d207e56a4a5982dd0bae51e40fc92b50166415c0a293d69a9f19dc24192810c0a00cc9c14d4b88a249fa4a5c20f1295351eb6081b09a6300dc99d4d1585d60a12687c24b20d134362568cf699fb06246db8abc99f300dc9ef8847203d33de2b785690aea456a661d0472d26416a2b5c4f70ad5330623c8457084932f6b68928c826b00bc09a4893a00e328a2b8c55306da030c44945638ae2158a472c71d24ee23943ad476586521d9265ac78b02664e2a658c3c723510f3e1e795b899471c941b082cc993b1cc4aa546f18dd61bc42764c918656046c17f94fb0c520872647c07303151cce39994de991b04c404581ae99131c6c3ae410d821a4fb2471c38b268d224e39182cf112620bc471895709da1bc43d24c87a556))))) (q (q (q (ReplayFast.packedGroup 6 0x11943198a3b11d21a9409d89828c6724c450c8253080a004400b903b2a5a267c0768a5b01820f8c746459d8b3a145a19ec62904a6004400d833d0c66384c95281ef20ea1ce44fb8d0f1cbe18ac3f98a851e1f1d3c738c77b2265397e19e86330c52384c952907528b23522687ca3d0c5628e24fbc33d1c2618cc31492a520ea27dc00881ef0c161b841c886cb1a1e39c2709c33d04a61a8472f87551c2612fc6a44ca38612328a365d5f321361b2a72fc2570d4218cc19e86e104a61b447598e7107ba397ca7e8d489cbf397ca7e8a8c9cbf12fc12994fd14ea28f43f6909b151d384e3158a6f0fee2a0a4fbc9fb0c5627da6a4cd492ee2292a6a4c62d1c2518ce19e86290022352431786332cd22a026a4c62913c618b4ba389dc867b1a7419e8e5f071e1a7419e8e5f0d36094c26184c51a6a27a44f387f713c134d63198635149d0cf6368833c93f327e44f949f5949e29443f58a52867b03c434d869d0036182c370825308e610244fa8d0f1ce208b419e9479080a101c69a860d1a913b266268a009a1f3acc3148011046639e47f98d0f01323452759c405080e3c643068f0e93eb27e44fe89fb13e61fdc25f89f49b4b36944f4438f871e25b273cc405080e375c3068de29ce310142038f3b0c1a3d1272fc011273d384e3158a4e9ab7356c54449f993f618c44fc4da593b61fe44f34d5b950e1fe451d43599462293c3fc8a508537063495f425384a610141ac829b0dc23e22129c40504a60a6c6f283591f12540c79686dd0da23e143838f8a85370d647e186dd06b2094c14d8e131ab61b847964d5b84a60a6c0108e1106b2384ca8196110da2385214dc4071f460d64a81847108ca3acc7968d5b053636948dc8e5f106a58fc41e93bf1f990a6e14d91f91cf1369600d9503053639c495287af0e0e1b446d24e71804a175c9f784169ab7006c75984071f460d64a81829b1b323f4c738935b1ab63b22759ceb3080e3e8c1ac950308161b6c370861f1faa46bc7e94eb3880e3e8c82e84071f460d64a8186db0dc2130cb84953129523f521acc4051ef20d647598407200601fa77ac19b257d3bbe11a8f589d670d642028f79080e400c7968237053639e64f984c312dd39c68fc8f2d05363d641fa96a09cbf131425f897899b7145c4be429b84a60a6c6ff478d88ca102c20487b12aa50a6e14d950304624b649fb883f106e00940088017089256aca1d93e1022213747b18ebe8c77580496381c1246d0e3e319898485370e3c796829b2a0608c42058405080e1b9436d82af0c3e260c31d8f850c1a3e2a31dc6db0dc21b94129863b2e12384470991df1c2918ee2038fa2871f540c7ac8253080a0a1c1fa838f1bca0f6c2248846871f0a1c1fa95031eb208c4202878d07b605844238cdb1cae0e3c4418881107a3feca6180712d9a4ce47c080231dde06348888ea8871f211c202840705320a541328f8b0daa3e1431d838e99b705841ed801508d651ac4218841110e21bc14c829500ae44fa3c6c28707ea3d643c683db108f25dc2618a308f1b101c801438f8c6a18f451c8a3b20f628f214dc01508d60a6c157809086b337fc129c359108e1e34129809d071d094e232801100ee01d412994c8908f0d641258846971b0e2c116484780222fdc66d817506b22e34a8d846500ee0274796809925b2101c36e8fa3098627cc145828f004239c471588471d65336e232801100ee027479683db1eb1211e4238ffe8f1b0d6436e92d908ca00442038fa314621e3412c83588f1b130c03b43fba6ae079a1acc359071e3cb47e183fb0f1a3d6411a824313e11e361ac838f07f611949bd93f12b690e3e239847108ca00441fa94a504aa0e3c1be83972aea07bc19283f705fa0bcc1e392650f1a17f489943fba5b21194203824f1e5a0fec1ed8f5904aa4dec9f891251cf10fee1278f2d25b211947d28f59294a0954b67937b27e2051489283fb080e336c7598e5f1f3a3bd4745c4e52625336e224803d2c0639c47158cdb19ba3a2c762806509265b340c8852926ce4a8442490bb039602ac88f889d0bc649642ad4e71a6623c1c9888e709f4b093c1ed8f2c9cf33e947e68e79264e3b2a7d2c4491f49581e5078355144156d620285012dca28ca97cd2f91465404e2b780df0a010d66008901286970d641a5834f13f90d664f88359148127be239822c86a30d444f7836b14590d461a8835513f95536232801100ee0e4c03a550b88ca0044a505503880e3e5aa77c73f0a0933e61078cf8a95318344c15461a43608dc7fe9108a8b3130c4c246598cc64a1432c54178e6a182296cc4051ef148be0128233245e01b21adc9b114420d6c520513b895644ea860c48325b1308e17790c09737308c1a4836117354fae29a840509ee13c48b649538dfa4faa139c27312a54f262bb80e50af94f06075960701cd4e5e2fc8df8a70713949b9c03724a5155e29185b70aad42b60ad90ad1d4530f661e816102ca05746d84c418b12162c62052918c1a48f240bd54d0ab91d9640b8764a46314fca3c4eaf88923aba8fccf5904663cb2601c20f18052c5e0e58b16a06712b413f8c4e800308dca548265000240ca8d8d75b21c541c635088130f8d374e24891f89b531dec39688070f851bbe37785e49a531c643b78d2899770bac176808b27060a142c186a70fa532c619282b121a1) (ReplayFast.packedGroup 6 0x304155833d04a611c4232840b080a0d1c348839f073207745208a0f13b61c9418582cd111a25045c6860920b21cbc2bb84bf147a4f8c5184b8d9faa34649f18a3c8d2303041558473171a1a44520825308e600440f380f1147a1fac52193852cf92e3623989ae87f703041fd8473055631445c68a4098a3094c1558c51147a37263fb8a37098a25da628c40504a60cf4631840b1a323144129833d080a318c00894fd2b8d346600886530cbe571a348c39926ad0fee060840504a60cf43488c6304820fea2cec409080e16721fdc40504a60cf4631847300220fec2028253067a318c23980111a3203c49ab81ee9a33094c3fc878f08e64e7c7b1469188e61a440608b8d867a1f1c4d7c39f17191a464d780c105560cf412984051f4a2a347ba93ef28424b64118840500220f7c7858399070e0954ae38a1d145a175ca5f83ad0d22222c48f88a320520f8c7898dc90ab634649825421951a0c54205840703b207748558a1d1506356c38f862b0b92179c485882f07be0b329f7c253151a1fcc5488473273d0ed64fe8253151a1fcc548874f062a1d14155801b1f4a29dc19e840b080a004420489e903d6079c147873d0c1244cc83986290c861db45168d5b057a0eb41a581f5042221e4451889721960ed4764818f0d8a500c4e9539f84524e1623996f10f0e08b29b3c01508d6023c04886c528054b661578986935f26bc96c4f81865a101420484070ed6508c331865114d629447c08a88a6c31cc427f52d9867a102c20292d926a31cbc3298608a5b310140088017250a28740f6832d2d72297c96c89a301da5bb296cc65f207536a600880f1273d26be060833d08e61f1c39687c10f02269e1cf822c81830aac19e82531362269c6d489bb01821fec3fa89bd137e202e396877b0f81030606089ad1b524a144dd40c1936e36a44dd89a7055626c419e84050022102400b82c906124b644c580e7018226f43e3872d068e141c3e0880b136a1e044df872b215e26bc7fb888a81830b246d489bb134e0aac4d8833d04a6102c20284090f1e1fbc63189bf074a3dd483987990e623a8c06089b4a5b336a44dd80112076552c397865f03d936a615589b104a61ff44db84c512d1269e15589b104a611c42058405081200542358017254a36a44dd87fd0fe626dc4df874f270a036c3bd801b012a04f44d387b122663fa439c89af135a0d2476b81911c8936a615589b1254a0cf4129840b08121d3496c89b70fea26fc00d87b11b514b6615589b1254a20544c5856d136a005c00880e9080a4a14b7689aca54b094c2388465080a00442048017137a15fc3fc89bb193a4a14398925981ce14128fcc7370a0946f666387b0a177004439a9726855711cc2328011055646bc15a83f526c20aac8d782b5048e0fd2155c633080a094c2388011002e348c1fa91bd29da0c9c18e82ab29920dec1ca814101ce096c4de89bb0fd626fc09d90ba855746f4a7682ab1a460fd400894aca37b0aac69183f5213a11cc5e1463388e60ca4a768633055a08a2319c32929da11cc31983f6a35f1194008954d00ee44fe15683f4a13b11cc00896fd06f242740f3509b8d8a08ba825c9bd13761fdc4db42aba13611ccb7a909b08e60aac1528e2e8557412c155909b2a9a094c23996fd275a0de41bf90bb880a004400b8985130e25a43f5825b1312039c19390d0a15b168483c509b87ea348e15684731a453a3620584071d190aaea1084732dea0ad4155833d0dd21314752c25308e608a411682a30d8a0dfc194904e8557094c1ca82ab098a3a92155c4c5002e11c41bd8141072a0aac1c682530022426c07380ef193a403c1e3904ea1371014123825a9d4b26dc4de813b0fda26fa0a9d0ad02a5350e262857c8f1b10146a18d451d4a05240b18eeb1ef60cfc3c684fb2265413e827909b14fa1fac53b509b8fe21fdc548504f951a2a3c3f68a749fc31cdc28346c18816101c3608fe09fe7049c76b4fd58caa194c1ac4fd39fa62a443fa8a769fa71fec3f78a7c9f4b1fec3fe8a8c93ef27dc54687fd14ed3e8e1cd965c9f13030474b433d8dba0cf27c0c42d1ed1322618d8c8898ef1cdc63b4f63951e1fbc5464f4584a6290451e87eb0fee290ca018a369e170f7c1f18f0a9e771fe44c24f1986fe0e541164e138fee28da4fbc7f90ff629d2474c9a10ff226523d7d351052d0cf619e84051ee518ce1e0822e867b1b8420584070c520cf431988e90d421a6c4fb8e130f5e18e431b8a4d215227724fbc40b0022101c54390a903d51ebe474869b0d42006c19e86290dc211cc232840b002211ac709863913ee1d3c3bd91bd0f5e41f40f74e8d8d7e187a4fbc01b04a63a343f987f11cbe27dc20584070ea2188c3d782ed209d3a362058407151642a44f54e5f8816101c51d90a913b5384e34d801b04a6102c2038a7f0ea2187c31186bf0f5e0bb417c8a8507e21fcc51c48e98c660cf4314840b080e23a470986d10c3d384e1298a87151218f43fb8a4d13ef12fc53948e98c660cf431486e104a623a45438d5b151227943f5832521a22a2a474c40b080e23a430f499f8816101c53f90a913c523a6205840721521afc4f389e90fd627aa319c6290816101c319862305da1daa319c629002218cc350869b20ea07aa319c629067a094c544863315161fbc8258a3a8c670cf431486e108e6)) (q (ReplayFast.packedGroup 6 0x426c7a24d19944205142388465080a10240938ed71dce0e942bf81b9125e2652170c25309d203040a28465002227dc170887d898a01d2170c0c1028a094c27489f71b7239c415582e110fa4f9c7f4487d85c213a4060814505560e9468c42e18182051412984e913ee36e4738887d05c20b7468cc0c1028a094c27489f71b7239c468c86d5280534662028f630ff228ac68c89d09ec710145168d1913a50b8620584091fd20b848394e7188e2005c0a090ad027936e67b187f90fe62a4243ec14508e21194202840902a615cea77857e89d318a42b98cc702970cf447080c1002e0514238814108e613a40a284652242101443e8161029636e243ec40510fa3b5a663c0c1028a0aac1298011002e331c07787371e7615b4738864d1f131d3c3bd801b226539c62028a370fe234e469e8e7114853cee06081450022005c0778f0b8e6e101420484fe998f0304155833d080a10246288a0f061e1c7c1a987c7068e4e3c4a0888d27023f84519435384a60aac060801b06a6290c3f88a370ada28cc06184051d410d4e3bd874f028a11c4232840b080a102400b87b122661cdc51985790186036c74b813d06a63fa45104c5184a6101420487f323f2314419e87c70182051423284050022331c19e87c70182051423880172741373e202814508ca0044663d4a102a53146060814504a611c423284050af2314466383df1d2d331e0a28471080a005c62680db027a3fa46638d19141a030c5124d19869a3fca663c9c301862722628c40b08122fbc626874f00361ec2626ca610186287a5f7c40b080a102466491bc8ae703040a282ab04a6102c20280110812005c51e82a90ae615b452e823f143603bc1af80c31992331c5f7423f84a603041558a3d067a238411f4bef8f623a5a470c7390f020e143e1423f828a11c42328405002e0504515834d0e663b5c785823f10fb05246e7473388e613a22b9c40508124c3419e87c7018211cc1fd8781073a13a61cd822c873b29740a28011002e286c07780c307390fee52e833d0f8e03040a28011002e1f048518739143603bc061839d071207ba1cec4051d460514238801702822fba154c14508e211942028011002e193453a874f0ef6006c89987370e7215e40778a5d14361544108c0c31d45030615582530816101420480c107f613a4399821105520e742b9864d0e9e1dec00d87b1226642ec10c8f0a873b18a400889f70ade0e746d281ed0c86356c0fa86650ff2297c50e871d211a0f7449d4665898a26121cec6290816101c32b90ab1ab60e7448588f9105e25043328a1b19462a32332c7f9271e28721cec39d0ff2297c54185c90e3a179a1ceca81151a1c8462842a984221ccc27482ab067a094c239840b080a0aa430486f90e6a27dc1ce8a1b151a3d8c1848ca31d1a5bc44488d5b189a21f4332967d1b4919968e184bf1a690e7619e840504a61ccc154840b0c121cd427489f70ff20b7e26289868553084439984e907f60304155825308161014008840703da07bc85482df0ff20e746ad8a83055218ac1f18f14873b1ff42058407215210142b9839f09d629cc154862b0cca3d0216fc211002207bc0f684e90182094c20282df073e0aa478542df8816101c008821103da42a43998a871502172450d872909d2094c4fb8a8d1946224425f89091a92179a108c73309d20fec06082ab067a094c2028011073a3dd468c8da504220b7c3fc879b1ec63a346ad83b52b8e2a043178f40876b102c202955e85bf094c399833d01820fec274839d1a3210141da839911c2261a108cd1904a613a4399833d01820fec1ce84050022084439e82df03d623844c3840504a613a43998d1904220b7c008873d03d6238479d4d19867a1014129873301820fec274839d1eea077c0ec93ef0ff22a0434389fa842318a419e840504a61ccc15580c107f613a41ce8f75081610246d283111a32078c32183b51ab61fe43c881f51ec627ec839828f1456084443c88a31fd9346620280112b8e1b9478548e1855e3c2a399c33d002253f43998691881610149a8439d84a615cc1ce8739211e1932332c3dd1e2919363268a7d0fe629d2326c7fd0fea2a3a275ca6f0ffa2a02274c0c10d22004427495c7068e0aac51c833d080a3dd42758a0f0e523c4c51e8d19209113ae1ce839914821a1c4f844e985561a4451c83fb0a92030419e8253080a13ac52087211eea1e6c34389f111c228f43fb8a370ade28cc78981d913b618e47a086651476193451884e927c5199630584bf0cc93c4e51c840b0022101c50781ed297e42ac4488a3b121218ac628c5c90bcd2386275869107f611c4232801111c215dc3989285171b434c0f648e1880a094c15584eb14820cf47ba879b0d220fec0608011002e15bc51988e1126240ec507899501da3e22470c0110cbe1cce94281ec89d71a441fd854901820aac2b98575146e28cc1558a39002213ac3998a3d20ea59a2399c72705560cf412987f114861dec74687c314761ce43158a0f09d24e3a275c2ab14721c9c19e82530c5213ac51e87f1148613a43bd938f0f861ce450744eb8c5228e43938011213e192c0f68a3b0e66172405d85e711c213aa348c3fb01820aac19e8253081610143488b8d0ae61cd43e18a370c121dec52187f10ca628f25c6c2ab067a094c52084051eea1e6c79e469187f6) (q (ReplayFast.packedGroup 6 0x59b41b28a5313ba280c5088e8d06222fac3178a4c86a7273c0df899c8557030406d807b080a00442048015002e12fc15592a5135626cc1548b85081e4d844da42ab81b612fc15584c512f10aae11f807b098a25bc4bd840f13020aa634e8690847f1014204856f26c1054e503840f1409052e4e7840f1391049e2058407149a42ac4ee40db84a61fe406d82528183094c3fc80c10296049c0e289a0824f0514129814b13ee36e473887f9024e06ec4e8414b828a004400b814b193a4a14077414b828a004400b96fa824f0f4cb9f40f387a65492060c127047e0aa412987f9018203cc0a98a1a81e7051412989f71b7239c41ea83670ff2102c2028409080e0aec18494ff111607144748d5514d214143a586f92de23b241d7814b1b4a42ac1958d5b01e607dc44b42a9828a094c4fb8db91ce20d9c3fc847108ca15fc52e85551d36542c73e423f824e0aa41558629250a051411f80c106ce094c1ea864b0ca60d4c3cc87970aaa284c52d8a59061253fc2e495f911210d4e74d93fd1b610cf603d8a570ca60b862078a6e8557049c03d84072e8e0b842268eae8553049c0a2823f018201ec20382a905563ab476084472e8e0b8681d81c5132d0aae0a2807b080e5d942aa815714c212fc7388a451cfe111c74342a9824e4a140a2823f01820d9c20382a92eca15540ab8a610c961974738859d14b6291473f842d14a90aa60a2823f07aa4f9c74d4127824e4a140a282530ff20f5403d89f71b7239c40a9821114ba02fc47482a90e7a2a0420783588553051423292fd294a39f2108c40508121cfc2834153828a11c42328405081215ca093c14504a61fe41ea847108ca102c2028409080e049c2be857f047e36e450d8e7105760c2405e88e91aaa29a4282874b0df25bc476483af02963694855832b1ab607dc44980f381e6047a0a5c3af0e960c2415d81f31946222c44b80f301f627441e9973c824f094c008814b0182049c19794fd1c45052e3fc84051436030c2808a5c824f1aec50980bd13310306202850080f7094c202833d0182051403d814b024e054c108823f1eea0aa454887991d46140462642a980f6094c10882a9080a03040a28153047e049c15587ef143a0d7c17089a3017a3a5c1d2833b1b9d0b8603d821100220cbc7c08e22855303040a2807b0422054c11f812705560cf412984051482283c7ba87991d4602f40618995193a28ca128cfd3148629043f68a368423049c03d833d0022427c34881ec82a7049c03d80c1028a004400b81528297049c03d80c1028a004400b814b02a703bc64e80e682970aac0a9814b141e290403d80c1028a0cf4129840b080a102411f8c63074a41cc3988a330aaa08420a9c07b0182051419e847108ca1cb43bd8f0f0f820ba4742414b80f603040a2833d08e211942028011002e049c0a58c9d0afe03bc0a980c1028a0044093801700f6052c64e80ef08ca11c42bf8405143a297c1af80c31d2e3a8c2a88a771ce2373a0a5c14b0182051403d81270022005c073823f067a10140a9c1531ee908fe2388465080a10242bf87310a09054e12980c106ce049c0a282ab067a10147a383a916fa09441f18f16829703040e289a2824f4a1403dc25306a6052c03d80db8cca27da03dc353018201ec0a58a2b069a054c00b814508e20504129840505520fec06d89d1024e3394787823f0e720e720a5c35302a60b840a58c5105861ce478742e186a6094c3fc815305c20aac4fb8e8d1ab614343188359897e0d62286c353018201ec516834d05c2094c4fb8733080a377c3c68f4086a7054c00b80c1028a11c403d814105c20aac19e8253081610142038a3d14421d1415e835314820d6c7ba8e8d0e321e443cc87f71ab628dc68c89c51e8a0f4cb2685a10d4e1b1451a87e31d921be40fb86091472343c2e489251eda3e0c487850d120d0d4e1558a3d02a60b8400d8f0f0e6a1ce451c8cc70c7218ac72f414b82a603040a284050022005c0a580ef0e6e34e47874153802e03040a2847100f605041558253080a13a43268a3d14861fac520873310fa0d4c79d815286a70aac326887d141e28f41298a430fd6290427480c1028a004400b856d01de0d4a43ec2530556193451e8a430fd6052c520473381820514232801110f9193612980c100f60b842028db90c9a1fcc517834d00361ccc79e840b080a10243d8940b0ea23514542862b15151cce0a58f3b18a119361298db9055613a4060807b14560d3400d83fb047e1ccc1cec40508124c341ce423f8182051420584050022102400b823f0ada1ec450d80ef14ba030c66443fb8182051419e84050022005c3e3823f0ada286c0778a5d01863a5a03dc0c1028a0aac19e8253080a004400b807b09d219346dc878111c250140778c5114ba286c061835f07f62fbc74b464d84a60aac03d84e90182051419e8011002e28f452187eb14821e044709405141e03bc38f83530f8e428c1a38f1289d319348da407b8556094c205840920e613a403d89f7147a384c520407b8182051419e847108ca1014008801711c21cdc07785790f8e0e2403d8b7c89d303040a28e711fd211cc3c396f127f50b86155825309d20b8451e8a410fd6290c76b83cd0f0e1b543f04ed78182051415582e104a613a45208a3d0fee28dc3f58a431ce20cf42028f750f321e6c2398d19138a) (ReplayFast.packedGroup 6 0x26243f4876f0816101c855801b0022005400b8983130a26044ba94d107724e6c49f890d218e48143eb864912e2161c4b587a912f90cd63ba83ad069e0cd2406c98512ea0c543ac83ad069e22c22f2c65f0c5217940ec8977130e25ccae189848f2f2a0c51c8a812b86285a2f2c6570cbe18a42058407215603043f48987130626144c0897712de1c6418a86870b921d64a0f85e48183030405e8a40837302f40dc8a908f23261c37380bc8b131624536478d86c20d3c50643e5875a0d3c1f2476588ea4dd21fdc23907f51d76010943a8e671cac9c0472388122f2a35dc2431afd1a7618891c2861b0c34857466bac76321a1b3c53506cd0cde01183368ccb18dc644464d804a105a324c7ed178918ce12b92768b431224a5340fd848a353a068c0fd01a1167638e93e28aff11ec7b24573853e5baa2b7c72d0ec90df61be8cb48aab13547ef4551878e203205ec78f0179020600e8080840b021c102450d8cd219aa1fdc0232c910fce011961e878b011c66b43b187fa19221bcc469265d0d9e23d95b086b3007caac43378472592a191c4952c290c1e0a3914c853b05949d440f5930e02f619b825306f202f407a82b5053903d607a825306f202f4827833708e60fd41838ea5265208b2183c25306f202f414ec011002a005c4c287f729a103d619b825306f202f482783c708e211940088017055a532409d96a521a20fd4825857d235e0c9c1bd80e701e7050473e40bd897e0cdc0dc8471081200542358017080e02f419282b119620a7461183f7078a0f044ea8095028657fca6a40bd86f20cdc19183b105560d9c4f389dd13ca0d6431887190e8a0f1c202840921a2308c1fa83f3060e0c9c18e834713ae26344ec81f705761d7449f894101ea22344e08ad9215e168407980bb017a277c0d886f9135205e4283436785560d9c5278a4d063234d44bc82b5027643441fa83f313e60c741a38a0317d628421b3c07b06ce0c9c86886e505bd0d9e15583fb150e268431a831706ce11cc86883f507e60c741a38a0914362fac5e189fa87f70c6431e83fb0a1a43441fa8057068e0c744c98beb131e04ec4b3450d856a015c4b343fb87f60a9402b899087f718f486883f5063a0d1c1f9908913fd0fce86882ed08e65bc436287872ada08b409d9366876306e4262898886470de40dc807b04a60ec45478353150a27d44f583f3143e0c8c02b89a487e718dc2028057134a404c4df836d12750ec61f9833706f213141fa83470762102c20382ed178e0c744c2893b12e50fce69183368763101486883b1056a0f1c36d95e50fc24bcc82243b1a1a20ad403d83af930225e4207897a85c30b8452b43798c660cda1acc2b512d90cde060807b06b20aa419b8a39132a0de42078a330e62434c02b89da86f303044234359818228f46e4825286ab11942038f4b294a3bca19bc2a9147201ec1978c9d1466103c518865d0ed5094620284090e62141a11fc3c1063a0de41f841f3ade208a20dcc0c104a61f3411f904f04a21fac51e835904a61fac1b381b9078200441fa83f706f60c940f341b984a61fac50d876f0e8e11cc238801714560ee41b383f513de0e4c4dd81410372279c19294ed045d06e661183550e4a0aec203830b076228240f983af07ee0f144e88337114e223c43a81b9270203ec4d08a5d1aaa29a21d7c2bb05d60c9c4d080bd29fe222c07a83af112d0ec6185835505760f0c36094ed150e0c9c0fa89a1017a53fc44588a3112e0cdc1d7c0f713a229a41cec59f03610d6611f80c104a609443f58a3d08e60c74a768359045d0d9e15a898486b30c741e0837907e50c8e2028409125d0b7e203966c84a3094c11f87cd05be413a11fc6330f9a030403d825304a208fc51982a9097e28e42078a30818301ec12983d501821f343f782511b7212fc11f82a914a2036e52f840f1505030612980db01820b7c4fb42ab8c863a3206dc2a901b508fe20280110812005c64e87312d7208fc191925881b70304541807b0556197c32e89e914a2103c06d8a5e8557030449882ab14a2198c19ec01103d90aae4988a8300f600442078a5f0e622e32145c65d2a59036e64e80571345030612987fb01b60a2c0608fd32de21be486982aa81830a2c06080db00f60d9c15484bf0d820d4c2ce83d10d8a5bc4a0187e50df21db43c385832a96434c19e814b07620e744ef8a5b133229541ac8a24873b103c4f18a7f133a29945148359862207d407b842d057a0b9a19ec9dd148a292c4cb8a471446293418881f50e4603dc3a584c9057a0eb4a14428b8182036c03d828b067a0d9c1ac839d097e0aa41a9439d80f61674856940301e61be43b6954b097e0aa4353839d13ba29145258a4714461afc39184c9057a2e24526439d873a103c4f1805713390e764ef805713310d6603d80f10cc60d4c07986f921a50d4e5298a85081e298219ec2530ff60cf2145c0db04a61fec145833da9fa0aae4f0833d055629bc154c2a91b510cf632e8a49067a327402b899a8557175c00896688517036ca7e80c101b60d9c15582311b520d9425f807b06a618a4325828b140e278c1888beb250a285a145c7210d0e0a2c207835886cf10142048731047e4a9427f428b93ba280c1458a4c86b328144ef8a5b05170a2c18881f30b9221ea1a9c2ab0462036c6d484bf00f6101c81d893106a6)))) (q (q (ReplayFast.packedGroup 6 0xc26008801b02763c3c39a873903dd0aa609380771492294c40d82530fe253e4527412794a202f44088a51017a1fa403b8a4900ea11c4008846b14a61dbc09389dd114e16a452385870612293440f8a4f1a6a1c6415a8757127e431c3d482a929e2511c50189c70756288c65d8c8d01160fbc1bd8daa8613229c52880bd103e294c5248a470b0e29443b780bd0fd2293c18c86c1181e280c49f83bd2d0d049e5288a53017a01dc5248207103e049c4538a4f0e3202f43f48a470b0e0c244af89430eae51246a481df14210c263b780bd0fd201d43d482a90fa6280c4e386a70ae50aa61df859129e103d605e87e90e325d9c4af4077898a01d603a807706120aa407a42cf8562297207ac309059e01dc07a807a86131dec03a42cf897e01d2158ca4f081e2a0207ac3af11d201dc1298cd501ea1cd44064251932e103c4ce407780ea206407a407584a225dc0088015002e534403a80f5103a1ff42ce407580ea03d4167857512f6102c20482530f661eac03b897306120ac41a48975058a4594839871512d626243a9874d12fa23944c242b181ea01d43d587b30f6e0ac2167c07501ea11c423289690af21cdc36582530f6e1eac03b897306be0ac600d856e80ef03d403a87ab0f661edc128840b08120b0c38a82f124fa179423884651892401203ac0f500221194167807700ea0e7c2388409002a11ac00b840729a21a8483887b5130a1fa4404838f12e60ac4a24878122ca24fc96f896b0b5e41b44bd950f19b50e3e16780f508ca004403a80770f6a20244c4825112ee0e7c83889850fd21a8400b801529a21ce4624838f0f92259c4bd876d07665412410c55128921d6c38e8a128563004400a801729a226144c48975056225cc4ac9448871f03941c743b3876624fc86382b10fad1ed61cf9092859f1ed416786cb903a25fa167c253059e03d44098984859f1ed436582cf04a51b2e3aa8820859f03d436582510bca1544624897f12ee1fa407a8473062a070c4bd8973280e25ac38e894122ca22344ba8349059e02ec4d3818a90fb21f450747b581ea1cb43da898512fe094c12887fd12ed1ed636587b501ea1ce44b947b581ea1ed40c5872d130a02ec3f4871710f923a612889769043094407a8f8909d12076128897701ea1fd4406cf8913111b2e1288011002a005c4bb8969039253422b7c01700220054a6880f508e2102c204846b1e1e1c544c4910705623d42128c0f5103603d400d82510e6e3c3c4c486cb01ea094c3f8856e8d971b2c4bf47918e5a3c3a3bdc0f5080a102463b46cb81ea10142048c7704a1154606f85508c2b206c89f425184a225ea2a8c737071d0ee639b8f0e871f101420485750a0d094612880f507720e3c2a8459d8e5a26121c7c6a701ea1dec3a782070816102400d86bf0e2a260c39a872d0e720e3c4c0898512e624ccaea938e87730ee44c4456fa9f226121dcc4dd077215bc4bf807b04a203d420584050552261436587350d36182431486550c8625e44c1859d03ea24fc486844900ae18544b386ad064e53b44b846cb89ba0ee42b7897f0d9601ea154c07b05521b2e25f83ae8adf01ec12980f50fe22614154856f0cba0eba1dcc81b01e90ac64c888e884a313744b683b901ea15444c482b11036427c128825300f626141d787f1097e25fa1dcc96d01ea11cc20584072156206c78c86ca84a3195c34d86e881eb03d44d489a50772004400a80170fd225b44c389bf12e21e4440e880f103e1a44a68898912ee260414783110e4225bc410880d12ba23fc446876f039209444b4480d8c9226cca3942518f4a3fbc2a4897b04a202ec07294ff12e51e461dc896d134a267c4c389bf12e21e444bb828f12de087c4c28719101920861a7898e8f231fa44c289870e320ee44b683190eb224fc86387910022005400b881110422624a68864912d62644a238975043e25bc4e0834706d655f418e897293831dbc38c83190eb2250447f90891fde34a44b9897b211625a24dfc7e90022005400b828d12ee2044410881f131253444c283bd06321c643ad893f218e1924a7889b3932225aa4cfc9a90816101c314899f13061b6430f49ab8b06161c28f8a6693531b7c07a49a58f22102c2028407130e02f437186df0db2187c4c1899f1e3e3c54224974712f1267e1dc896d0c5e0e3c34889809323160c2c3851f12f9263e10f8974931b009494f492f8e3e21f2474c58b12d523864f694fb13f506cea5f81b3280d224620584090586595a3c6c78d2c0d203605e87e9101a25da1dcc9870772102c20390ab017a224425f881d130a260c4bc8405080e18c4a9b48b185de0bfc10e48a788e2102423584070a2e224e28d810b0b5d2246232846b098e0ee4ba3487d861e506ca24451f8812101c085851e90f71c9438c8a1a908f0f2494047d59a92267c5268637150d1ea635687d48bcb004400a801712ee53440e58966877317944c383b9017a20444c443b98bca261c05e86d30fd20ee41e086570c52102c20390ab0f221dbc3d4974d130626044b892050d5a24443ea47a98bca0ee41e083250f2200542358091043e42741f743b98bca0c9432b865f0c52102c20390ab003603d43f48821102226241dc8a89151a2a0c5168a77273624fc48690c7240a511ca708a0b0b0e274c3d48a6a877318a432f86570bca0c9407a88211022) (q (ReplayFast.packedGroup 6 0x49486b899285631e1c1c38be90386270a08fc88d19462852071c8ff111a21ec00d838f04a620243d287a72a0e1db43cb8ca30d0e2834470838717d2270c0e18a1481bb039400b887b00ee006c00a838f04a62024205840901ba103c08f874105c20ac460c90730a9e046c5c380e2823f01dc00d8015071e039400b80dd0556047c129880908ca11c42bb8253061a1b8c23284710aee3eaa186c077080e59ba08fc54f09ca29d450a8a730c62429a06ec87b00ee006c1c78a5d14260c543ad80bf92822234651401781ca01dc00d8015071e037400b80bf05c20c3452e83150e321d6c49f88a3066a038c3c3811e861b01dc158871d062a1d6c49f8941114623fc19a8fef01c61db408fc38317d2070c0a540e3944a103c51440bf880a102439f851e802f0054098847108ca01dc00d8015071e094c404857d01ba03943a783150e32049c3ac894111fe038c05f873f002e084205fc01b0e9e102c20487150eda0c3200bc011002e03a4bb281c91d6a266c05f8a5681c71c6423884650afa01dc20584090642038c10881bb02965d9407f87a50eda3d3cab1811e842326d420789b881bb039403b801b002a0e3c12988090e9e11c42328409055622443b687d90f0e03742be8131062a1c641868fdd0692046c4a088ff1fde1e942a989b501c7038c10843498e320c5400b847102821db45398a27136e298c31883ad085a1d6449f88a3219a0d52186c30d133607144db430d8e320c5408d894111fe1e942a981cb131504c653a81c91375037600a873d01ca0ecc098830d01ba4bf40ef839913ce0a3c4fd430d94ea078e0e589a082631d3c448876d00ee006c1c78253062a1c643ad894111fe1e8c34186e30769039603b801b002a0e3c129880907661d3c5468a77062a046c49f89411146223407282ab151218c40f1830d145a070c4e983d3297e2874448876d0fb204c2186c25310120a1c3a7840b08121e1c83988910e2e1cec50e8a5f214e0c3405d89a3192227a4147828d13fa087c50541e390121d3c23981e3145a1e1c4488a1d06ba27f410f8a0b051a59f44f441e386920d2c0f18a1c81cb01dc00d838f04a620245468a77062a046c4a0888d127e228c3a7840b080a1024541840f14be039450e873f20e61c54516876d0fb21f6c098834d0a3e26f2098c3ad219604940e181cb13a64ae44d140e587b652fa00ac01b00ee005452083b905524be200aca3700ee28f41d9878f0e321fdc00a8a39024e103c9cd8a33127e25044a4888d11fe04c451083e506b60392098ca39081e28cc3fb840b08121e1c83983cd0e7e283c18794f313e2087ca5f8a01141e28e4208840f0e320d1c1b6918b136204c44e283bb141e0c3c15d874508160044203887d03da081c85582991476220c0fb8b2700c2228407c80c6802b28dc3fb87190f1e1d143a7847108ca102c204801508d60aac51d86310eae25044a4888d11fe15443c3907311221cec5078a330aee0aec187854f0ae226c4a5f834706d62fa44f8821f138a280404a83bb03ee17f445081971cd90ece00d874f00ee11c4232840b08120ecc51b8a3d09d60aac51d86310552030452087e90e321d5c4a0888d11fe15443c3907311221cec5078a330aee153ca5f807506d627c415785fd1e611546520871901821fa451083e501ca078c1a540e58eea3fbca838a330a92154c10880e5136113ae1d98077147a006c51c8127081e28cc1dc80c10fd21b649cd894111fe154400d840f14660ee406087e92736250444684ea8aa3006c1dc80c10fd2290451e871b146e01d420584090e7e41cc5108dbf13e20abc1ad95071e1a154c1cc89b086b71cfc202840906b6147e072850489d7006c1dc8a41146e11c42358407141e0f943c383cd24ba52fc1a3836d231626c409889c50b5607046aa899487cb283c3c694be824f18a431e8126876701dc00d838f04a60b7e37182de871f27dc78783b90e6a13ac2078a570ffa2972154c7351e1d049e74687d48237094c404942d181e1d7c541863105562a2203bc0771492049c518811b0552293c3fe825306be0e3c4048a511462293c18a87fd00ea11cc0088015002e07240e18b83138e0f4c07f8c0f129222d41f28a230f0e0ebe0988be9035a0e1c045822886bf28c452482a9149e1ff412983150022005400b88230392070c0e58b83138e265c62491651422208451188b311a50aa651883ab14a61fd41af8253068e204c5288361055228421d5c01b0755046e00d812700ee0d9408d83ab901e1e44060411b80ee049c1b28a311492293c3fe831504a62024528838f0756303c49f88a30022005400b81c903862e0c4e380df01fe046c4ee828f051a27cc501821f066a288a1d5ca4f14a228c418a8a490ffa29142a794071282237c47f83db1fde1bc405d811c871f28c41d58a4886cb28c45248a530fea094c1b28a4f10460f6c1c783ab8396265a1c7ca4914a6004400a8017071e29142a881c917050e3e18a87f50022005400b9407039224fc5c181c3138e45947fb8a2286cb1fd4129881314a20d7c1b28361069e27cc5088a2303b22774146821f14050d7e3fa8253102629441af895d11fe1dbc0088015002e3fbc52281c90386072c5c189c7132e0cbc07f90ce86bf51cc32485830b0e271c28f8a468553004400a80170392072c5c190d9132d049e09382a900ea) (ReplayFast.packedGroup 6 0x19ec0be918926e1153629a835a8a3f19f41a6450789e613ec8a8430787b60c1a275c3f5184a13a62038f2d07be3c3223bc2ed03fd11ce29a84ab062911c6230868c88d712a41ad8349204d11961f1953c88731e84889442f8e921d2c21744118b5e556c2d4440b822a3d9a204d08704ca5a5a203c3db236d1016033935487e312a41a443ef831a09748a44011802244ea1f2c0110bd10f3600886a2877b0044b0743bb802245b21dcc01128850ed60088c4a8767004488a43af8022158a1d6c0111b350eae008923283ff00440ff410d802204321c9c0111b3d0e3e00893f886db0044811436b802210e21b2c01125790d7e0089300826b004409a435d8022339a069c01101a50d6e008911c86ab00449574353802243b21a8c0110ef90d36008937e869700449a2434980224c5a19ec01120390cd600891fc86370044872431980221b0a18ac01108ed033e00880ce8033004400c430fa1e6153441d422b867209f4115430d84924a32184c0112d6104c6098862285c313dc2fd90a485bf13942ac422dae9608b2167c865241d0b060089103090212b421284230be634342b5945a857f091cb8842b18a6e13c4a2942ab87ba0a62154c16d23b1094e10c948684a319dc117423f857e0b044124211833a125c0ab92be84073c8cba48df484035a6c0e181bf03762d1a0f9c73b22f5078e294894c819b05f429d80cc83731fa42e240cd802202c4014813d264648cc0da40c98fde1fcc59b4003819a000c06441b38086124c95080032581054e0089329255e41e20a5c01126525ac483c413b881e01fa098c0110406006207ac2010c89038e00891a92e5a1f8a06fc48109564faa06ec01108f612742df847722aa441c1bc40db82923b4205fc5a52351013624d847908a210f4026843a80f711ec2bf849d27d501d6225935a802301d42618010802b007484a806e8023004403d807508e6102c202840701be18a436f86d90dce3dd430f801501ea081c3ea81dd13f202fc75982371cf2026468a912e817f1014008807b0dbe037c31480150816101c36c861f01ea081c3ea81dd13f241641da80e30fd22a245438a1914b60c3c1b581b2802b004403d881f0756037c314840b080e1b6430f8075098a04c436f8691002a101406e88a71eee3dc47b480bf0c1a036a07ac0f501be04ec31e8d35150d04ee4f3863113c903d606f8629002201ec3f4840713ba293c69a83190c72293452586c11d1a52145018a530d4e1b3c1de80e314a203d49c3413186ca0d7a06fc01100f610143718f728183058c77a40778f4a4f94a7f4015950a18b45454011802a037c00886e30181005620380152cda01da08fc393191d004608f8075056a130cb538010824f3d7475d411f81be06e400a881f0021046e177916081cb045475d40df80ea037c261801081c7102c202941681bf204c39687630ca61cb43b3832d250a0cf206dc9ab14e5005626180748023037c008801503721cd420584050d36182432b801b04a601d426286e509d2039406d82f105fa0fc41ca80e281cb1f1ca3880e3872255d205ec0252539004605e801500ea004400d84c501be094c0dc84e9056a036c17882fd07e20e541c881ee81b7005412984e90372102c20480da81bf0b7c03b40bd80ee02f400a84072cda1b8c78581b881b71ec41fa40bf817e29f42c489d4817f02fc4e68587139502fe2c5859114c502f603b801506a602fc05e82cf01c618dc20781b901be036c3f480750816004420384c50dc60b84411861f2736296c49f890d218e481432481530296569c2b98cbb21ee0fba071c077017a036c00a81b900ea11c4232840714b21314371857705c2153cb3840df80ea004415782b303d50376238846b114e16a205ec0dd04a6206c40c801500ee0b84238846b114e16a403b92f900ea11cc0e581c9038602f4108814b22ca485c11740dd802a0d4c167807700ea1fc426282e0817f005405f86d9037102fe03b801506a60b3c03a8473017e4be415a881b1e320fd205fc7f30db2094a05ec2511331005e38c831526421d6200ac07700ea006c00a8811056a02f400b82ab05522a245468631017e287418e90d0817f01d4408801b055204ec23980bf0f0e07ca05fc0750276204405e8351196242244f44017802a204405e8075056a0f1c8078077002e268c5468a830636199438d8941111a02fc50e82cd068e0fd205fc0750276204415a8473047e08b200bc0750612005603a84c5002a005c1ed83b2802f039403b801b002a0e3c00b80dd0262037c50a80bf2891037e00a801701ba037c0e489ac81bf01dc00d8015071e039406e8131062a02fc08d40dd81ca005c43d8077003600541c780dd01c629d450d80df14561e1c1e6807508e6072c0e189a113a203fc1d740df80ea0eb43ba811f1502037c09395071b7e15244fd8ca300e6222c4518c1f2195049e4aa888f1945037e06f81e2823f1014204873b194620bc4ab81cb2a0e26842a480df0a0d038e072801710f601dc00d8015071e0c543ad80dd01ca005c43d8077003600541c7874f081610142048941111a23fc071873b0e2a1db43d285491946141c50a80df0396264a071c94111fe251c484801501ba039400b887b00ee006c1c7812701c6047c05f8a1705621bbc3d142b18a9224fc45180750f2a1a1c4708073056228341d690cb0396))) (q (ReplayFast.packedGroup 6 0x3aea4fed0b717150efe5c5920309fa0efc90649fb8df641fa4fcccfb0a32150c09e4923806640fc30282451a2a07aa3c4c83d10c656fc9b541e38322078a1abc789124504a61ab8699025127de27a851893eb1c2491249f389ea4baa150c0330c0a40fc15091ee93e349046fd49ef822a3aaa154c239055127b60c6949a93d7148cb9049e98cee552216dc2db0e29279e9d684752745043e1c7810e92471e2c18a487b814a009c294814d10f6480491581c120cd2226ad28265124622248c2413f8a8204fa4f2c4a30691278e87884610551278600089c082af14a40ab93cb274d277e11982371ea92776267857693b708dc85e40d181a21db24ecc237000201b24ebcffd266d261682895fc8c131be43848609130900064218001107527564b983cc93a7517c90043f382d21e6490583f310821184b32494587fa4e9c2948845130510f64a2843c93a3177c4c643ef89260fba4e7c86b24f527369a7806e9397057478649c9a296526a4e3c1151d1d2716af693f69387045475040cb805e032a000c887125a3fec000435382f214ec1a949c1846e4d4a065c0b122a6032a17bc2f722211cf6a1f883b27b50416082918286a7444499190b52b190bde29d802f02e61cf217ac2f705ea013c1a949bfa76e23cc93347c987fa1f2490d49bd828e4a8a042c8490109135e26a84d7028126ee24b8891803a224203bc72500ed26e61768284936f4c248ce49ab99f626ac07742a982da51f415449b5822a24ba4d9c19b29b526c6363844292af255c0c549ad87b6420a4d5d06101cd26a600e9454877f451c90343b989f613cc1dc4123824607ca01fd1512725000611b866904ca12646798001203e40f4843933729821ad40fa943d007e0efc92b47c990a2260a1fcc7c907f2181c21449a789324c3a16fc14d05be4bec93449a5ac6e4214a1349a38a5e06545b349a1804a51523efd74f0fbe1e1418a499f816651e24cecb0d221125ee3ce897a90d740fc423c8472e991e4e2938792903708cc40d47d3846a1f4a3c3c52910d5032e065878681bb14d406e471f89224b7200bc7f9002d0b4638f82d086871c2c1a1498b80ce262a26cc2c509b124c681b8930933711d4ba541f38ea607ca116c47504592626690898893030bd44c043b180c60ec230ac3950c292666319923e8ce717c4339463b804e18ea4cbc74b25b526560178c828f5b006c3d649938e9640324c8c48127d50b4608c82d0931f08cca6646538ca6462a1a1c7010685262e1fe92268a1b1d242864989ab9240ca1f2d6a307c9261e2299286930b00ac6c4498380ca31c24c0c2ff1a2d25feb5b96208d9311bc364497d8dfa146a0dbc3ab036d25ee0b6924a92ab1bec38487c486030bc4180821c86c70d8c4aa8c43184a1fcc1b1471b8eda036438d44dbab06136a26cc78b09b21c524bcc31d03d123fe47f8b1c92ef311c62287eb188525d62bb93c929c925ce29e923092e30c944324931926241240f4496f86fe4a024b6d1a10fda1fdc5ff496ba32259fcb6387fd167125a65cc80c892cf24c486281e892b3534c5644957a75a06124aac7f12911251e0648f58928b5aec00c412997362e445cb834f1725032609480c92d922c3a4a1cae715d22b92484d1a117ca2fc21e9c3d301c52386a258bed179a2f221b0c36111c123fe58d87eb163d23a662f955d18ba1fbc61848e191c23d62472c02f24f52386b3f812891a736140c4436196062c041a7836115f922d612281ee9167144ca3c48a7822a00dc96843df97b62fcc3f78bf4853b1e7414e83df031a578c1b9416b82d6450a451c20700b1224601b80c0911f351c047486b829a064424b85b9228a21b443588631ff6410a446c4f7276921f61ed946690f7480447982de90cb095cab2482f8a52055ca28436d890e14ec1b648218a4e2e2240fc10d0a350b1e2dd929485870b1c16182f705d2307240ec8c511011e4e2de87930ab5206e0b69480903311149ad478187c616f40e846718046056c92f92c48907120c338860524c218cc94082450d4a1e04367923a90270f8c8a0481185920dda2a3c0b30162151a407c1271ee920366fa8dd909ca36ba0b7c16f0cad202617482f5043a32823f1c0212686105a3edcd5d24191e96058801b0066093416e87a522a617cc9ca47d5847208dc78641ff83fe313a3e9c79b23011ed69fd8fe88f6751ec79f47a982c6056c76147a7a50645423d2c33f241a56223cbc0b100311e46243956a8f1b13ec97b47879b22562419f95bc8efb13e41de96428e7b4c8c39e477bab2636f20acc52902b11476086851c8edb003c0f646498cea19223afc1ef11620c7a3acc4d50a2d0a0e1e982828eaf3bec74e8f528e8b1d2c21b47419d3a062a39ec3ab03691c7605880ec8e371cfc28146f1928a3a822c2c58511311bbea4b81428d9705b48a143ef80863fec462808307de4ce2361d60d2316089a360c0b702851a8e08a801f1ecd1a4629a84a9220e457a332c25d048649cc88d95ad0451195e1ad867d0459194e1c5916a8c9314fc18a4645abb6448230fc3f509d22c1a2fdc4ab2c5517a612b94748bcb19f49d6459d840e521a2c5c0450269162619d91aa8aeb43dca8681ec88731e8495484388ae712b41ad4571822a36ba2b7c53b0635158e33b82491c8d156608a8e208aa714ec1ad4551895214d48838489069a) (q (ReplayFast.packedGroup 6 0x2bf601889e7048256ccad48d93101222c418085f3240616c490680b31329289624e8a2495d315045164ae7a5e205ccb1982f695cb127452c4ad9ae46486a548c4510a262a0a547c17f1475109e0348163275503760bc8c93036a02dc06e42af88f2006c24d8451009a515ca068425021a133c39d91510a325cec2cc822d055e599a01fc451093600fc21347418e82442a546ccb700dd2a2e0b082390f3643aa544cd852e752a1e723878d1c512a1655584c516d5048e228847928ae048c2124991aa5600cc24d84510d6e515ca068990894708b42514a83a40646ea3d2c7a52b1a2a0618182f1024129fe967916894fb58d425f84c3154929de2608a9284df00bc11d81e70f2e09bc96547c9893a1f2253ac49d069129ce23c849d0e464302537c14d032250ccacc4a6d880a21249ae4503aa56140c35b49b98cee0914940903f255a0f244dc4a6b8cee0d2451289fe9417564c78645ed941617b4ad44a45893a29121fcc03307f10b7e29482de900316ec400443f88a210fa4ffc2451fcd1c363868342930312044ff47ad85da26021b2c47d06c90a760b2829c86c3208c1b042c180660b0231dc4e50c751a7e34f87ac8e37134c38d49e988fa27a2534c7d522111f6e3ed836894cf007467c4a018a6a2802532c3510f81298ea96903706d129860f5926303dd297ead489de94bb34b48f74a5b8cd208e48d34503aa5600cc228804d28ae46ec28986070a05128e4f984a313ca2e2c8aa920c81f303e44124a59aec2131a4fbc10d13ed1ebe26787ae8c03180427e976288a7114c0188423084a2794b924a51866e3c32466c7cf155d215e11c80708f5f043428c466ba7e21ebc127866b1c7e39447328e49041e008491c8e590936207450d8e66903b19a411a91ec8ed3083c05288568cd7093c3d793f10d4e1da471f8e65195a392472c866b07b6399c11a820f2a2e207414c47af8912093c3d78f27119a4f7477d48cda7e23d4c24481512a663ae23d7ca5109124f749f8824f2a6a1ebc4668a578042113467c48cd9d1e233476747af9e223cf490d820f04ca0f6c3d74a55a30e4cda528d3f10d4e2944127876914aa099490d884f110e295c6b78f530cd610247dd4a57a7e2355c7a6866b230a3e8252ac24f1e4d29469f886a714a20a1c3b482652436083c427884b110e232414b951707b63d22528c6a7049e1da45288f1b14a74c7c7474a51a09a130c8734a4b89862a5a51ec9c300b1283e225902092ff3aec77e8f75119b11349884413882637d23e4c541141d10fe24d843f267e0034a2b44138826369a237c8bf1186216c41c932c8827104c2378dcb04ca486c42788870f921f6636e8df88f93083c14b83e30dbe37fa237c6e10827369c2378413013e23343e486e3006e1f623e4c46f0826027c46686a70d6e1f22466d2f308aa11443e4c0371b9637ec6fc933b1bb1104e23786a71bf6104c6fb9545109222ec37286b71bf240bc6ec44138dca00dc24c8df90f9237645208413106a212495989a722d236bcaf58dbc8f93320463e849b00662644a2b46b7893611448dd8033009a515c2f984cf0a320bfc31093d88827177c48d88bb08265952237c03708de54ac52188cd1b9637ec6f38dd904ca421c33487c910961adc4648a4b28252336372846f88de23342228a3d1bf111be23788cd9bf237ec6f38c69263e37648738dae8a7b537432d81e688df006c6e584590066111424c847b190237e46fd8de70cd252548c9931f0e3e233412e8daf0f9a21444bf91f309f255148b48537250611bc6fb818d021a16fc29e4a4f871e0482526c6e31bfd292e3e685210a1616346fb849d0b7e16a23dec5c30f7929261329087262a5be24b2c1e72abe07aa209c4130f1e2592523c5bf0a21284e11d8a12948b16fc2bf83b30a21290e6ec84491bcd1f666e58dfb1bee37fc13286692cbd1eae1278f228ed311ec64c802d009a515c39d875309e2043428c85bf14721a4c2e8801b0dd24fc490183790fb21eac0bb94ab21925a643b48822948311346ec4a3da042379a51dc57f09e6037251cc4a30a6a0c5251bcc99009a00b4a2b8123ae2e048a51ac535093a0c6a519cd0b18f121ae43595b294630e0c42381e6945f064495f487b93ce36f23bec4e510f5173e0bf877c89ef129c27b95a2883f55fc2e794b283e7107c4f281f2945b107c39d83ba93fb06ac13e90c28a7b16bc2d6853d0a7e27f242bc01f10ae017a27bd6b5087a40e42fd403fa44213dc01f4a2b9dca3a844e192c69453015c5494a2799f6324a512c5410629288e08a8ebc937326e494b4a21a7e21294244867d06b6090c8f5822c943f1864252922927b214624ebd4270322275a2b1c2490ac60f94834925a943b00d400c4a1ba50240fc18d83c924f1286690881cc916b0914940903f24f622d483483c9063d285e0d28fd884e746541394a1586625a52509d60d2d2a4e2c15b42c7805e40fc45a82d9026905760ae82c69423081c8f44a0f8cee0c52506c145029a44346dd4a07a2061294240867d06b614e450342db9b26090416d94b49417364cad48d912b0d2826890951f22351df6240877c930f13c401fc453281a261c01f4a078a6e473c9019206836b324c87d9551016a06d21dfc3f113e60efa1d3c7b1074d2816ab88f70940733ecb8285189403441c4c849ff89f25b820b3cdfb02ce) (ReplayFast.packedGroup 6 0x5760ae8f6897ef4ce4424883d06b6148460e8ee52c9e2fda60ed3391092218c9608149299d2fde9c88ece97e3154c1548bf1046e2fdc4e6819b1f525b5462149cd939a4ce40b188491c3e3dba5f8c2a90aa62fc43758161047201bc41d88411ff640a460e819b28da4ce47c64c1d8db63c925f8c9e7029d2d5623f849f02dd0aa622e82a8924b3eb47aa87871df90aa615484618da237ea154c2a908bb11fc24f816f029d0aa69c88dd91836372a105d36d108240a441f883710763fec42188ab02c6007401b82390f4243c422e846127a64f3ca4682a90aba070c0e0837700b21cac10547738da23dd22a8d1971eb114360b0924684bf46342308550817b54ec0218493004a0ff4032823728c64f8441480bd10761c9c2ee825f118a08fc21794130b021324492850d121e43cc44c8773120d25fe316843691e71f54b0d467b8926010c95843ab828a137492642cf859e524453641ada32a0eac0d6463d87fa484a155c799098a30ca0a7c6d1029d09366c3954082bb3e3c82a8ef0829f053c7ba814f1d42053c0ae93911e22453c11b8843110e1b547b9820f206a097436c867d1ef20aac9fd8f3c82bb007c0ae814f006e09346ec8f1108fe270c36a8f73041e016441a883310c63fec22f83551dc9102eb6f929a849b053c87a8dd882bb053c750801f0daa053c01b8f71023a3dcc4e195450336102c425884d106e21bc36c80591ef2083c31e85bb02ba3c445428f3d049a24c20a7c14f1d761b540a7803711e619ec7dd48f38daa23cc0a78dfb1f7611fc1aa897e91e7053c75d86d5029e00847da8c311f7512a67948fb503a63f0a0a7c14f095236bc36a8eb91a62539c74744a98daa3ae4698824f1d1d05d64798414829f05d436a814f006e19ec034803700fa4b840ad90e3088a21045e490291f561b6427293351f7d05d636a811d09521524272850100e6113499340739bf204540af9313168a2a8c77d8073013a05d45aa8f27046a3d4a254c6d5029e12a4817854d889a230c41c929a895312a46fc8fab08fe153211ed3131d9d053e11e8eb7047a053c0108037092e1b545f880c11d82539c6988e9097e330747478d311d7108f60a7823d17e21b5462492a70bbe3eca624cfc729ce34c47974c438db23ee21f9c23707e52fc611e86d517e23c94607cd311f65287e2de8a1e97e308f460749bf889a4cc211ec0372362053c36a823d114e43d479186099a623eaa11ec6d5029e37d411e8dcb1a6237e211ecdf9089a26fc3048d1b047a36f23e9c4491bd118260ce8cee829f0084304814f17e2518c41d8ffb1d6e503c3e94bf18db63a3a3e9c5531d01053e3048c431a622fc4010946310763fec42188ab1a62053c945825d0daa154c0ad86d91e12443c88b83310fa63b7a621c6090db6310c0a78f2498871b6c36a855302b63b4c22692b68cf7113497046098cf636bc36a802b0c1119ee33d8d310daa3ecc69881d3183f1b647df4c1b9a621b546fc41d3822a066caa292cd03a519ee60d8c1f0db63c946e58f1b004201f4aa2840b109211344318f2726563b3c0bb867a986311342054935814a051c49a4c1b9836307e7478c1da1ea36ba60dc6db1e4a306601084490815303e1278df6981b1b647bc4bff87ea1f1c5d44bf79f1a5b545fac6d91f2d2fc636a8fb297df0d5477e4bed846a2fae1ed87a106e518269f8867d048644c48bf94bd0c12490a5f4c19b23a923ce47993348ce7182c33949f780625c344fb804c8e6f1cdc60d42bb85762e225f2c00f0246041a5e8c6fd2cc12f362628bf0979717cc4469456970f19f44cd434d88f60d324cdc47b1471136e23f912704860fe42618c0c89ab4834b86427ba1ea17d423c952b009f19f401682f5048644c48bf912104f61e2c099899b0706446c0f788b1060217cc3039203009e136426884d509b52e0e00e914f041e47149ef446b88a2127ca06847900664e448dd85f328ae027c3038b87003611aa0b7d37b02dd15463cc8688805305f401482c30aa1133e36c8319170616a44a984cf25dd2f269798bc78db6027a5e2c53b06292e5e24f847d06b52dde1008b3d172e2dda5e1d2f30dc2027a448c49711223e6a5cdc17314752e5e08881cb16a11ef623d87bc972711fc0be8a44960306246db8aba82df090c0b7912082f705ec0148b00972306444774ac1897e2b02477c14d2a4623bc3c04a31893e28c25c6c8bb2c512de636a845925e52bf62aa83ac95af130c25f8ad68bff17fc57e4b5196a22f440e28b78970f11e424f845114612e1623d857f2e66291a5c1c5bf0a6a4564a554b6b88fe0d5259bd6bf0a09287e1f187992b3927e6443956e8aa316fc2a8467b893e115450f92292e06135c69989f88a3f11ec28f43f986a20fe2234c4690cf619e49068428964f00c423c845719825c942114a919c963cda2a9c49f0aa528c626386d90b89244624e8a250a820cec1a48e9d0286041c364455388f6154a470d02b2985236695582590d1b4a0481f8a311371184e548804c88ef05240ad8e7a8813584c26288e0834f02c40d3828505fe11da020c66904ca12641ed823508124614a6388831102066c0cc891b1ff623643469679260e407cab4903d0bba0104a7889110c252c360a28a3a8bef00c42fb4b03806217dc23e849b08a2515c026940d084a13d4086801b21824952580c24717ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c8d88f24888f2fd46078f1b181e2fd402191b11e4a10340ed90e3107623145fa8a11181e010c8d884471ff64ce40c680232582127429a85bf295616ac7678f27020e1b8c9e14447808655dc2238a90981f2844871883b118a10340ed8c1b008646c46079577088e392c7db4c1d889a4a6a60dc07d183618a4370966d0189306e3728f90981f4174372966c942356ac5fa8f1b1f1a139495385d721c620fc41b8023006e045402c8a11076d30369608efe97eb56ac5fa47458e921d125fac40d03b63e545f8d0e310763fec90d4beba74a20ec7fd92231d392e2e24c930321f11aae2dc8523033627ac355928a970f056c0118a2e97071834225923c86871be41a14b6b87fa260a386c6f90e192b562248e4a959f00cc8d64acd8dc23c924acc0291eea25647bb4ab1889a3eea4a2c0291e523b3c7888f23128a3caa108c2111e4529865308f111e46363c7934a61a4363ebc7bb93831f7928c619d8f54944345a4a8e84991f6d281ea8b8ef0853b0a7479549e3a6924a447c949e19eea3dbc9a48d1a939b01ac41d88c52a2e3c44491c4511e350a861508922902f05a440b49599e2234ec69b89e091e7364c54148ef9f763c9c6b68d6913c122d63708fc090373f143718fbc902308cca3547a3852a51cc8f1478b9cfa2a4a388c38723560612366c5d707f11afe41b885926591796ad287a107b613bc48f82071152204488d44efab4a0f6c9d744d1a4c218140198633048a0fe4530446b87c60f6c3d143f9805e0b1c02288b484233c941088ece87df55147d441ad8d064664b7f8fb082df05bc034802908f24e4433e807d0d7e11ac0d68a250db2147c1f78d612daa360a1f7c16f27221afc01484790cfa06b451294d900fa01a4235851f046e01bc41d952b013e1b645318a750e4617d400d8521093e1a0c5418b8b088a1374268871109de0fe40c485b512b20fbc7cb451f9e463c6c0d98ece835b05bc35f807d005217d49c88069013e006ca9584791462111436682370e221e2c26e81ad0bca147c8fd41ad80d200a4019807d29b206b4a6a8ab1159e09040c4478b97064c647d9471197063eaa366cf2513763c8a35fc07d005200cc2fa939100d2027c00d952b08f219f42a996c3035a535435f86cd060235bc1078acc8d9b14e429b9203171645bc2b494d715611afe29c85370052006c6838ecf171615a4388451f9ace35844d98d1c89a3480c12086cd2b525c5a0b7c02900fa05bc027c5f52a5611e424f9391006619f4b4f917f009e1e2c228940d28ae1344541416f8d7e127c01484790bea05bc33e8df50a3e1b645128dff172236f228fc0292a5637e403e846b1bce112c6fa849f08f217d40b793911bee147c4d985ff1ba11afe01485f52a5611e49c8807d0d7e288402746bf8cfa00a4b61807d0aa600cc0d685f50a7214dc88184792722320463e809f1bee281c8e78b8b240614742ea85610d7e2b520b7d3910cfa00a46e5917f02de448474781330dfe3b3a351c4f52359147e6fb86a31b5d0fbe33e8ffb1ffe0fbc12e95f688bb08d414c434d822a0f8c8ae415d8662070c1b9414f82924f4a014c6d103b63dd40148dd9003a053c7728149032201ac9e9884108b640a40ae8f6f2c7230320aec15d170e0d320a7c1db1eea0d340148dd91a76053c05d85531ede1b547b9820b1dc63cf2014c34d03b63dd40a7974900523c447b78b6b1dca06444778c0c869b076c7b88497033611746ec89bb27a63dbc0a485531dc9076e368834d0a3e00940ed8fad26d620fc41b86d51f76113440d451f8a3e2e1c0ae481b804a01f47dd80c527be083c794451f869a076c28f86d10c133ed44dd8fac8a3f0d340ed85530da212967da90551df90d360a781db08c211fc0ae84a502dd076e28f81db10361b5433e834d0db223ccb6a860891e734c47df481b8a3e00940ed946310763fec36a9545181d076e28f80250cfa076c1a693911e46058c9b588431082248481486d51e4e177c12f86d91e59076e28f802527223c9482a8ecf0aa63c8c0b185b90a46492c36c81da8a3f0574252814f0a3e306c0ae84a5029e4e446e5851f88fe05ba286c065092e5d7431e42a98da21b6c794429d8da23ca20aec2a902ba0a742868c310a3e3dd477281b3146a3dba28fc025258230ca286c29d02ba0aa42868f691de2509c42090290a3e3e34a918bf48a1b147ca6c850d1ede06cc772450d804a4b0c96086d51df50a760ae82a9029e0d942a08553053a3dd47c98fad004a124c0218163277e4afc421818d1156558469783311eaa1b6c794881b0db23f0a14ec14f0aa605742a080b1055214347b48f8d277e210c42088ab10de3b8c7a48239053a2fd2286c2a9029e05742a0850d27463cf411c8f3d0552053c2a98f6f02ba150405894c310862104455886f053a3032286c14f0aa6150405893a30a1a0a1c11b964f11e62734421818d115655848858331028a278c5f586d51ea5278e36a8faa8a1b053c2a080252746010c24986eb02c208e442b92bf108606344559561066214345f887a106e6070c4f14bf18db23ec20aecbf1055230740ae807d29aa4ce4424883d0ee6509c619c6d11df930765f882a90aa63074618c6d11f2530763b980250da22fde02184931f6a03047d64bf180fa2fc4a6a82a9093e057499c8bf7109211ec41e94d9139a4e9411b93911e21) (ReplayFast.packedGroup 6 0x6762f68efa824f020c01b812703c63af47db8f77092e0bdc1858f57033a26749178239116a3caa0cec18d033a444477f430b824e078c7bb8fb70616415477f430b824e0bdc041836f1d790bde7db8497003a00dc4bf41e3824e007401b80831d7a3edc24b81e305ee3bfc4bf90e7095e260217bc1e31f6e020c75e801d288a3ebc25890e683c735dc6bd8fb701063af400e81e31f820bdc77f873d288a3d5c2e78fae85ef020c75e807d06160bdc7d7430b806e3edc24b829b803a03020f1cfb708f235dc6bd80831d7a18042fb8fbd13ee3e5422581e31dfe15bc7d792612b8213d47ab929902da0c5491e86731b09078e0418ebd003a511495d8fae824f00a40b7801d01061b447da8ebb0c121b5487393911f7611146018f2881bb120c014408382b6224414d81e3024e020c18580dd21c63ff4530430b8536078c8718959107e20dc60e88ef1f790376093803700d201f419e830a8107049c14d808306220374502812701ba0c4401b806900fa0cf69708445089a2f0c7d940dd86220a1c01b81e300fa438c41d883f1ff63fe441b845f25361b9c19e801b183a59cc7de8fbb1df60cdc06e86ea867b438c41d8ffb03c600dc7fc845f05363ddc7ba8ee51ef22e2c19b825d2b261baa188c0370536078c01186e121c620ec7fd8ff908be0c447bb8ee513c2598c5c54311a1c620ec7fd81e3006e3fe422f883f106e02ec14d8501022a04740ad8069183a3eac7de8efb09ca12645f5818b16890c2e14d81e31eee49145c541278dba020c22a81e3022a01a403e90e3107620fc7fd883725361b9404f812725e63edc90d8f24824f0a6c4ac807d00d2027c05d811d03c6140455184e5081e5b8c0938cf31f5d0b2e31486b68537020c0f1829b0036264214dc08303c602ec28141e38052020c23c8451059601a414d816f093602ec1858d711f5a078c0198efd02460cf435c843a8617020c6a58028859701a4041802908a20a6c0b7927f0c110a6e0b7807d0db22f249c886d1095109a6b6a86e31f89000e27292012696000a08bc47b0aed020e01b808306ca0b2c8d88f8f263e54ac7d9408381060d9424c86a70a3e056c011806900fa127429a85bf006e04545c39441088a2f0c37386e5014e19a487193d3108620fc0c6892d106e52ac2d580590f9a4ca408386b1028618d477d40a79f764c7c7c9408386ca126401b80a72606020a053c365014e1aac165851f022e4c7c7c6411784ba126401b8b8702b6008c05d80690536006c08b800f1dee35847d580b70e1a17ac66041178e823bda053c6ab0b060d9424c851f050e056c011806526d620ec41f88451ff6231441b8859291a24441ff80431ffe08fc3a2826704d2045c225811500b2029c18883b706162252188c5270a4a04543a284e70a96457418888a111d61bd4287860f086d029e13482670932010c3a283ff00ca236c337866d0d5210dc05384e109ce402a053c023076e031c40b830b014e1c94804411780464dac41d8ffb1ffe09a413388c50932010c3a2806507fe08fca468845286a1604354860f11b61494293850f11ce23ac48381171141244601b802303c61aac1b284990596147c0ad92bf031a127423c828702b602ec0348ef1023a04542a08911144a582c0c586eb027e088c7c98239167d1aae1b280231382282c9b5883b1f1e235c7fd84990d55282e7c689c186ca147c02189c123623ea24e0c0232582010c24c828726d6030441d8ef91ff63ffc12e8e9d0dd640fc9a48bf68ce3003c66044478cd208e480d43658a3e008c22383650ce2124c021939112ff3ebc0608fb68ce30d94223851f272219c21b2c4470596147c4bf8f9502de3e4c7c6836503c63bc24bfc6db26b6112ca958fbc888f0b2c28f8069088e127429a85bf12fe2704205844b13b31b947de49c18b7e14d424e807d17921114205497f8a6a3e540b7928f1f25111e28f815b2722111c7cf8891892e1f260cd93d2888f4e4402191b11f6d0b2e22380291eee0b2c98f851f088e1b947b942cb888e3da208bc11709ce0b2c1db467191223e7a28fca110ce2008c28f87c912fe27047c692c11ded2706011936b03c620ec6cb8ef092ff3ebc0f18efe8f9325fc23e8a1113823e5402191b10f923eda4e0cbf10a3f25fc23e8a110ce2008c7958f1b1e46147c24c804301821f24792497f942219c4011897f1e563ca478d8f230a3e1264021936b108620ec4908ffb0106097452d8a0a92ff111c4ac8a110ce2008c4e0804314a24fa46068023008629449f491b11f6e11e451285410cce25fa4e0cf951aa235344ec8f9292ff12740ad80230926010c52893e9046e270495f8faf108620ec0c696d5124223147e285c10dc616ac8fb8fbd0a1625fc3454a519f823eb48438ffd26d52846338802302de00a423c86d11f264b045f78bf68ce319c4368867102de008c7c992c10aa63bf2338c67117e22842338ca11088e056c3388f950b062fa441d8a908ce3294450880231f2a3edc7e28043258219c477f82330f7a3d5a528ca11088e3e540ad804314a22a4441d8fb717d301a403e91b3088a027c9794a918046270403882331f6e2a447e086331ead2a4651a8f8694a32fa496692c4942328445488f2d088e008c7958f1b1e224b0476785bf0a6a12748838d032c1601ec794817914a12a4678d8f2b0dc64c7c7934a119e36)) (q (ReplayFast.packedGroup 6 0x333c6658eb51d7600dc00e936d02c619a400092bf10765c74747818d1ff63a0487c854104ba3a7468d818b02ce082c09e85d70ce23ae2040c479081a010c353804b00d201f40d6809f2a562b94222821304de35b46b4808126da3eaa137ca670085084e7918f27003a058c4e641ad809606b4109849d08a250344f9801b11e5084e025849d08f206b4b86803108a21094a0682130036010c3538453055d084e02589f300362ba20d6d52b04de53640d68347003a00dc021849900d64afc41d8ffb118a43e412e8191140e1d5a0d6c01d0086346c1098669035909be00e84790096289433395671a36084c0d6c6e70359084e00e80431f5a3e4c7dd895b0896278a0d6c1ad2d21010e02186db008605bc14e8043005211e402586d902de020c1098fc3024e0d54b9c8efd29b23eb40c88269a6da42143c042138da2010e021847b08fa11e47d78fc11eee4db441f88bd205e3ef410982691e55084e02184791eee11f47e0847b1f5e4db441f88bd205e2762026c21904dd010e034807d009a027c02189d8817b114414d404380fa01a4026809f00863e540418ebd00fa1b843738fc1160a3f140da970f2e1a3ebc26e936d02c640ac99a404d80863e546bd80831d7a35dc025849d00fa02f479586e51f7a1b8458281b5006227ccb868451009a10942638599145902f60218f95009602f47de86dd08aa3f0437192f31f8a5b547d740bd850e010c7ca80831d7a012c24e8629017a06d42288b0314b102f610780370096113492992ed09ba05140b1857f1f5d010e021868300fa084c7bb80bd29463caa109c04b003a4b0477f85411af6020c75e8d77093a11e410984fd09ea0eea109c0831d7a00c400e804325823bfc8d684571f7a54a47958fbd1af235ec0418ebd00fa1e945738d1b04163eba021c213036a3f0493080831d7a084c0da8fc10c0211e46bd8d77003a13e427a929900850a6e01886a30bdd084e00e92c10892012c56a849307fe35d40328fc11f5e3bfc23e93bf02c6289442292b512a248f4976866711b6137c271882083674ca411740bd889202f20b3c2392da6111a021cfaf0086124c4bf81b302cd08460128a2e83c71b9475c41b781ce0eac07641b580523dda0b3ca251dfd05764358a6a824f3af40b78eba821f4eb473f40c18a464eea025c1270d4e05740b381b500960304087916f0bae06dc6888fb4836f00dcbad9108821f00dc7b8910910763fec510926b031a444477240c1824e057400e80370932043c7b880c11edd043e02581b5024e05740b38609006e442441d8ffb258a1a9c884883b1086248424c8af504ba006c7d4966b1f72043c7c786e313ed043e6b388c500ca57a4a8b85291f663be41a18b26809706d4093815d02ce12640258d671aca3dc47da82391ea2279cb4182f68097049c0ae81b502ce0844025970b21ce5c3c222810f1f763e4c30681e2821f007401b93e9003608e437595b32d06081c6b792391aa5012e0b3801d006e01f47ba8d3d1a724fa411c8f110dd60b74ad9817f06de17b401789ab040e084c10b8f732aa248e418281b71ed202bc025810e842306d4093815d02ce007401b82111eea3dbc9f48239288a3c4437595671dc90846093815d036a059c10886a72a561adc4f389df0dd608e47d68fbb1f2605b45c14211824e126417b41b58dba049c0ae81670d4e01f40da8f730dc23c444a5823310d63cf20f1c19b0cf506d609386a700fa0a820b3c08302ce3a820cec6e11d75059e0418eb70d4e01940b38ebb0cd254ac35b8eb91d56112c985860d0e3e163c33d41678106059c3708e8e82cf020c00e803727d23aec132849915ea08cc3198e9882bb007401b81270932020c0b3815d1d6e030475a415d82ce007401b812702ba0a6c10881b5003a00dc24c86a700fa4fa413281e315ea08cc33b830b033a3d3a185c01d00fa51144358eda8537057409384990d4e0a6c90d82651092212c57a883d117620dc9d28145046608c4058803700fa5a74185867728f6347423e802f139e180c2f885f9226e2a24b36430b93ce277a14dc12702ba06d40b38f23006e126414d41b5836a3c920aec6e102b90bde03e94d529b24f4a0f1c01d1f5a511477e415d824e059c0ae807d018a113424c87c9137605847d5965b1e9d057603e80c507fa12640328fa91f6a19a4b6d936d02c63be4421883b10824f4c0589567124222ac44c9029031a3d44290844704721e840a1840f02ba157a0b3c1270932020c03e81671d6e06d479281e3294603147c7844509365cdc77c94d5029d078e0b38127159a06d60418eb7003a00dc24c86a700fa0a1c9f482651f6a2bd433b82331ea206769fd88472b65059e00e8037024e1264041816724364fa4132884915ea20f411993a5033a3aec74c947b29ad067609381670932099457a8233003a00dc9f482870d4e01f44eb819d25e228c4a3d8d1d15cd067603e8ce91db633b477e802f1b2256e44e741678336049c24c808300d226749e9819d1d1e06d474c82390dc2059a0dac07d036a535a0cec12709324f4c0b086eb03c6267411886a7144221240ce87bf1a121b8436e94e283c701f41818fd720aa33b20cec6a71442212445d849927a6051400d807d03c6528c0628445089a06742528f931fae126cb81419d87fa00dc03e866925aa0d4c0ce41e380363ca481785ed1e4d) (q (ReplayFast.packedGroup 6 0x3040cc8ebd1e563d5c7de88a70f4208d42258fb7093a136a0ccc1991492294a0cccf2711123d4a060c0c11e35029e75d80a71f81053e08a8eb8818305bc7a488891f2901ce021847f2a71012e021847f2d9e54e420681db0086093c2a4850102ce04740258f2b1e525b8c37589c70f422da404087c70dc63c9a025c043023a090c20685490a02076c0258ebd1eae3f0427282352b1d012e021811d081a152428081db049e01f41328073101e3d5475d80e507b6012c9b98b5d1f760f0c0604073823a053c20685490a0200044448e9909ca34c40398115143e5c6a0b3c40d03b6010c015824f00fa23620a7c16502be3a6206ec24f1e550306121802b050a5d34176911b243a07aa040c16720a240ba032c899113a25844938198809b378c3068dde8087030406e800118fa37ec6fe8c810cd2010c6fb804d1bf2229c2868009029e36bc6ec8dbd1ba20cfc593404d800218a40218df70a46030406e8dfd1bf619a403288a70a1a4c2c6d78dd913ee379a021c001018203746fe80431bb254ac6fc8c8118fa127423c83490c26379c3068dfb0cd20194985871f2a2e078c004931f0a421f34463818d1b7a36bc8aa911f123634bc2d7920d1ba216d41b485d70871010e0008043034e37fa021c001042236bc017808109be13741fe8583018203746fe84991bf619a46408c7b18fe31f40328799047236f405895891ba222246e580190476094c48e891b117a010c8178de7009a37e2129c6690002059c3448df90bae094a11cc529263a548a040c001042236bc06080dd1bfa37ec33481a71bfe1e6411c8081266a23d449081670d1240546fc4239800208446d780c101ba37f46fd86690932069c6ff85bd14de36f405883fd0f3201949b28521028a05940a0833b1ba1069e00082111b5e069c0b2814d1ba23b8c6de41a78dce020600082111b5e030406e8dfd093237ec3348c8118fa01f46e58265111202046e88dbd02e200bc0d3809f156d08461fe8001018203746fe84991bf619a4032815f047237e4108889911da463452642118a4e149400082391bf2030406e8dfd1bf619a4272815f18f631fc3718dff0f32274c2f185dd120e2504108933511ea23744029617143d08e600080c11bf6177c2a6920084274c6c90d42118dca372a105d30b1bcd0376000816f1bf50306060854901b9030600087d9000203046fb849d19021b846e58c7d041611f42a4867706921c8c90d8a571296212c6ec8231119229cca8b86a51bce02f4a2792188183000436f8dff0336082c24c86e10002030448088512ea6372a105c0011bf9078e225867a835b19a48f341998d6218ac3ff419781d203ac057965282cf177cb2a400982ce001c24c800902cf14a4334849914da260c00288671ec1053ea3689eb11d90206040800700130024950413da2a208a2062c3fd029a064416740858892105a041d51b04b2414c955802b0cee44bc940868d07060a7c88d408183221014042404b822a13945ac40438892008401b8499106a2124463805b291a3ffc9e793b90232099c969400180021b84000847d0096127402186a7010601f433b8a250102057474040818102000423e804b093a010c353808300fa269c0c888490f12057475a4081800228d4025400180fa02040628f2900023dd458285cc8003031401b8001009616fc0418ebb0086439cb8789812e1611147c98efd1f7642c44d340c5818a010c33480810002012c09e916f09f2175c977857f06ce1e3c0a286eb04721a3a09ec043093204f40c8814e827b0314000804b027a34e45cd8ee4827b012c00080c500362c3406280810002010c24c93d3274a063441f9111117a3b3c81786e51df50316040804b000214d402186a7010612742df9107199a3a3c00e80c51d4201ec4c881451d5601ac41d88c52a2e078a062c08101063a3c03e8b0503c50206021849904ca020411b8af4816b01bc7fa93d08103020405a80432436212441e800100965c2c6b88f75161a4e9205ac0831d7502060418ebb0002010c0258081016a277c4a58fba816b0d9c27c8f748103010c90d8849117620f4000804b0a6a11ec2df8ab123e900060218081016a03140008fad28c23c8a000c04300022b647944001808604f469b8d3b1e2200049b6413d808619a40b18499009601941fe8025277e210c41d883f11563fec44c8837117a5234290803727a6486c87c93cf205e06640c68d05128a099cab08d2f06621bac3ea87a1027903161438081016a012c03e81671ede031458296771f56065c0b094d91dc61baa0cbc0431ac2357c01b84990422013477b4167806e020405a8043093201f49b6816310764f4c4628191032e06640b387431a761d146758c6b160a35440268d6c83330ec469b4197808612640b193d3032201f46b98d711dfa3dd40628b05280201347dd4167808612649b6883b1ff643e412e816327a606441438081016a01f40b386eb2ace3b94582965b0ead059e021849926da20ec7fd90f904ce09740b193d30332065c41f8837108622ac00e803701061e8411c820b142a04f61b983d9037e225c02c88790d3902d602184990096020c0348ea1199a333c6688ccb1d6a3aec01b801d07fa4efc0b1866900024afc5368e8f031a3a042a08beb1a36062c09f8167027a0d042eb800f016a2972040c0430932012c04180690102) (ReplayFast.packedGroup 6 0x4744465882b118e246c31f8289260d12a630691df0bbe0a2431f44a58dfa5712251d4f72a5a4bba1cbc47b0af20e5c08b43dd846a1e6c1ee88ad2cf112662ef8985205d0d4e11b87d507864e8c1a9449791ee3382240c88d090219e45e2435d818a2a1c6c8860306b909ce25682710f5a24ac36b82730125124e033852910be4b1a244c5b9265606544e444838f1e02d2000c0010ab1117e0008c9688a7000464f4447800232ca21dc001194910e60008e34886f0004737419f8002067a135c00104d5104e0008e54881700047214405800238aa1f7c0011c4d0f660008e168787000470c43ab8002386a1b2c0011c610d4e0008e2c869300047194343800238e21a0c0011c6d0cfe0008e40867b000472c43118002329a185c0011b4d0bde0008e6c859f000470e42af80023892150c0011c410a7e0008e68853b0004724429b80023932142c0011c8909ee0008e5084df000472b4267800238ea132c0011cb509660008e72847b000471e421380023972108c0011cc9080e0008e7483c7000473b41d38002394a0dac001195d066e0008cac8333000464d4191800232aa0bec6fd0eda0b8c05c41778f9e12542dd88fa82df004c00680e682a312ac0d296d92a85049e26f84e31061012e00f804a81bb000473140b5846e02d2066c0011ccd031e0008e6a80fb000471f404380023982020c3050b16313a01bc21b2ac900a604c90528007010c18a40018006078c00087ab03c6000c000847f005205bc7d780411e9e00dc90d884b106e4deca5296cf1d6a051477b801f022a4a6c0c886ff2626016452a8f6f081e0a3c1094041800200a40b780031f5e099424c918511023fec87c400183c601f40cc8001050e4fc4063804104ca00a42448037003e486c08a8849109e212c0308887106e461402c82072b223b6c0528a08818f54d40f1400183c61224a9981e300fa09640cc80011e4a00a4ac88ecf1d1e3c4411e9311134e1374207884925de246c763407d83c600a40b780dd005205bc0f18489050e4fc4890817d02ee0542000c0c703c654d406381e308fe00042c1802902de000c7d783ef04ca213c443937b230a3d3a000c1e3018e000400182030b0600a40b7807d2e92033479595451d9e0664428852f024e3c420ccd52b0331031e0f182112b22031a093cb6b0051031e093802902de031c49a8efe818f078c06382110dc60662063c1e3049e074c10881e303364fc4063419b833608440f18127092e3cb42dd89c714fe4fc44e540c78336125c01481b5018e3bba12cc24f03c506d620381b483a7049c014816f1f8a074c7954253abae414420a421183c6093c014816f00063ebc0f1847f024e00a40018f232ea609944278211110e3bdc8c296cf1e9d084605289bc83c700a40b78003000201f42098dfc83b71fec623412780063ad40008daf03b6093c9f88127008300a475081991d1e3a643148040824f00a4341952b0332049a0edc02902de3af20dac265298d059e6ef84491bd9031eba9826502cd00a606380290da2000c0da8faf0006093c79186dd1f56295c3dc8f6e836b0964015824f00fa4fc49b786d1137105467ab8ebd1dfe0544795419980fa19aa014c0c7049e11fc001807d03323ca46b88d731f5a3e4c9f8849b1eaa0f6c0148fc10cd6099490d884f0dc6221c7e18167052e3ed4103899b13ca14d42df87650a2649cc2fe83ba8053126c0158029179632620d3c1a712ca345493286c2834f1c2433f95848333066421580c7049e01f4794844b20423f0413d8028833306647dd849d018e000ca9586e31eea11247d693f10a6a16fc5c9840b1d7506667da8fbb00063eb4a9580c708fe3dd460c95331d75031e00080c71bf5059e42688fd109e24b424c87cf0b76066c78291e6818f000c000807d08261b446fe40c58e1e1bec2f89476809f1f3c2dd8c348097045406340438eca01cc2d440098d060a1c2a487c707ea13a48df85508007010c23f824f0096013c001937b02ce00247728ecf1db6295c4448efb0d763bf2004c1670932010c127804f00123c4401b80c48013059c0218009032205342948499009e4cdc4248863025600140cc80c51ee906660b38191266e212443197132905059e021847f00064dec02780290096093c03e8f2b1dfe3d5c3c38fb7093a057402780290086093c795804b1dfe06d47e08d311722206a001c04f0096010c015824f0332059c7728e811d9e00840af8115243600dc424884b00c222ec41b88a30005059e01b8199001212640278c171d76059c7504199809e00a402581b51d7a3a2c77f404f8096010c02787b903321a9c0b781270dfe3bf20ccc5490086012c02787b92a56093c28180a70332002477d8ef114923b3a0ccc0431d7a1bfc77f40c18e1614fc03988930b5101ce29f87830629013e02187b90086093c025804f02de01cc76780091e5501ce025804308fe4dec02780c102de54ac44480731f7903060b78f5700123b6a039c04f0086093c03e969f048605bc23f937b009615243d08235111226cc6bd8fb7094612747ca844b09b5013e021824f08fe4deca95804b0a9201f46b88f291ae63eec4928fb50486013c2518fc1141e3e4a025c04308fe5b3c015824f00fa012c0398243224203040148f3d036a3c4434688891ee90306021847f2242093c2a4807d2a5626640278503014e)))) (q (q (ReplayFast.packedGroup 6 0x21cc089803901f2073233dc28d07c221cc22fc11329610af633487a3052a0a4c248962c83330c2c15e93630332117c120833b013e2bb2189c01d1062241c48285e7041e40d48d2805904c6098418995ce8c670a7c0ae83c9061618cc291858300c654ac35b821126160cf2319c27b092a19a4031863d042721149b6415d87920c2c066821302ba19ec319821104f61134936867f90d60a82319c0cd0c66057233dc6e101990576109821102ba1b7c066415d819a0f24185815d1eb219dc12282290dc2097433d8f2c82bb0f24185815d053a16dc291801d12f519ee119903484271b74066415d819a1b741e4830b053e19ec0ae82112a2e231c41e936c82bb09940ae82128cf710ac108815d01b919e61ab918287930a7c0d3802b01990b16226801d26d6058c65441ff8162023c0499513001a011416283c92b7607fa158d55302f21ec415880b726121f2a33acf592c6e3d42339c27f21d213dc049804527465552338c033084519be23c827f0bea5c4488792352336003426184228ccb170c9f944638a461254334806307fa009431e95ef08c6211445c80710d0e106209cc3cb027206c2324c1a50d81191697786670f1e43ca238c79908e2463230ec4c30c3a5ad4a1293990d722bf4861463f8fd62db2208c2ef05f60bfc1da84108c6b11e422896d08c27026c25082710126147c71795a081bf1f3c24a84a1013601247ec93890dca063412e80df125206b2307c09b093a09c404981a50dce006c28785bf14025ce42bf92ef0306238c571423980ce08e2304c49104711026b36807e86fb1b7c940903f048a17ac1fa83f7177a0df4a3d837f065252cc73e84088c0319d428f45fd8b761f3c2fbc4c3098a311a2adc79d0466156a2f5cc35098a2c4a2f2c47d08e61a64523455b8b7a058c470855a8a3f128418a44858f9e147a15fc099090a043e13f867d057e08a205ec0bd041e043c81f40bd841e02f40ae8099146617940ae809924fe11446f345e5841e0264520805f106a22ec63e8dd900424cc420b86cd1b5d02f60ae80991bce31f4519847d091a04546d780bd1482376401084c32d6a182c3668916821f4db441f88371086221c0b1815d011609741438297206a0f8c11885e5039606fc56b86df24fe043c274841f0b1d179602f858b088a1b7c93f8f788b37152422c92890956325404796c11fe206a4685847d091a19dc81289ff048a09e494087230b361694b5186df12624bd4a3c82d30ca6347c432897107f22ae45638fe10b6225aca08892e821f179423e815d2d6a006c7b4844d26624ad475585d7021e23922f2c15d005217942f545ef944a1b1c2fd45eb82c6057c5068dac8bcb058c014814d13d236f2087c021089a18a4180820702ba12ac0b1936d137e4ad441d883f0bae3fe441b805d000a19dc535928107f24944087415d80560c2c2f2844d093a11f42f5828724da057415045eb8dc201f22f2c27b1a960cf22e6c6d5042116be8e291788b5308dcb3d90f28b3b254c4ee45998042112466f843523ae45e420a841703ea5ca22cbc7b5045d165639687c083d71d7c0f5458f822a3afa2c5d3a5238a471a12ac2550ff61fd46004581894211d436480730b650e760248fd9284a5b04085839c8abf24ac22c455989421a7c08b45518dba3f922a6c44509cd152e11b883d123601c49e8814526d1149e8d593291841147e3068c5a80cb1f3c33484950a92148c2db879914f229ec630806521023162287c1ab1a25037e2ca85970a42142c4d891e480f7037c03d92ef028a120a286c47f094206948d58a25044a024a281c099182913de13f90e9012601148ca93c5036110f63f081ab0879139e59984bf163d1386250972b09761f7a26dd1c5277d12cea94833c8963115c13d430f846e19a4031801d061e453a257c2c10245124e2288049006613dc8dd43d187a2038a246c4ab0c91122e9bc87e7087b0f440494029805200aa183c115060d00ae01586d1053d00ae127802a87db49948e6424b889a0842041cb5b184a07045e7402b84961a9c24580831b424484015868c872711240fd425597c61fb45f0408384960fb412a86a701050956125822d09660e4a11ecf2d07ea13a42de9167285d069e25784b1034e10ec23f912b294a4dec0a2823d04aa0b3c1b2826f022a14a43cc82df8b7a0f8c8e44255854204542728a1f018d08f613d843900420ff423f94a5028a4dec12a802b087619a4294823d022a1df416f84e52a5e4c9499885d70bbe124c42e885510b2111424688871ff223c491b855d0dc6070c34382130532167421e423d88fe4dec15041a78876136c11e843b0a92138423f825526f654ac01688092a560844a95843b0d4e069c2a48a370679069e22581a6847b1524270847f0d4e006ca95937b067e0f0c98f8a370479138604e974921be330a26dc4af09630a7421d8165046a1792257c24f00f912a68f8902e8877010c335843b08fe4fc403e829d046a0f6ca99811d0002090c5a986e307e910ee02186e50cd50a26185866b05ed07ee01e87e2834f19a434186a7050e18a4306803d23a2374c465825d105600ac25482890bae12bc21d8665048619144589265044e07bc18f8383263e07ec0d38797059d12be015842b0d4e0a1c24290a504865a7c32292732ca2089cb0681ef06021f6c1c1926285131834334803d1ba6) (ReplayFast.packedGroup 6 0x374000809d01f21b4406640f9854209ec27280270db2031c3cc85570daa092a04fc79904dd0276016804301ba000404e82a104f60a7c06684e5034e0c2c0b48462813b037400082a100560c2cb98827a8003000406e4055846e4c1a000c02d008600e40c880010542122421c849f08a2503423c91bb0be6181c33e8a888003000419e403f805a010a000c03f09ba0154000807c80ab1b6c02a4001805a010c150800110c24f3421c830b005603344d6912b053901560168054807f06440168055054200b4021811d0b72045401f824314f900fe0cd847908ae108424484392dd217d2016c03f0daa03e419e802d035e0844101803f048600f4150825925c24294185402d854203e419e847b007e084410180f9005a027c222935b061500b60d781d3007e127c01690a505ea0a8404e905b033633da04ec265013a06d403e426589ba127c1888265090221841a441b5803e137424f9179106a01840da819b10c2120421c41b5803e137424f81b5090254bc1a04203840606bc07c802d06160a8419e824326b5080e0d7820304d612fc8d6426b835e00fc12cc49f0322066c2b54203823a00fc12c86db040603e40d782a1067a033403e9529041e0c2c82381dd2d5109660d7803f0036127c261826b04b2066c8ad8539150509660d78203098609ac01f86db003603e439a825884d713c45674259893e066c06691472726159c86d813b0615080e368803e81f306bc22891bb0be600cca2b803f093e50340c8888c813f127c5e384c6807f06bc07c845109360a7c2a4803f061600ac335843b21b60b842238986807f06bc0e980f9059606bc07c8d4b035e54ac23d81d3053e03e40d78001023a00fc373809f055e1314101409f89361b9412c81e30fbe233201fc0690936114423d809f098e170c21f801b0dd2190c01f40f9853e03e419e931f0541098e383807c81f303e40d742438896084210cc49f08f6090c2a98656835f0a8413d81d3023a06bc14f8115004e11ec2a480dd04260c2c0ad95ab067a01ac24d883b107e3fe445e932b087214eca9080cd205e084437180c70fbe0cdc3e7829d02f22d2a109c02b087603320d7c115023a074c06e8553035e535421c852f028e2cf44a6830b03020a74127830700f9080e0ad847b04063eec12c81e30b7605dc3e7833706860a6c0bc963121322f020ebc87510fe09aa0e9c47b093a14d41ad8050839f16fc29a849d08f6133a0cfd2e32491066638786fb0a0904be13796d508250146028862900720a7c097830b005610ec3358436825f00e4021812f146a0332097c49d0b7e14d48838051053e04bc00d815d13220cf20aec6692a2e112c9ad88c70542246c27c9376827712cc03e412f80a209ec22694e72a7601f2028c05101f354ac108405180a21b94108405180720a7c07c82f7067e074c144847b0b7e14d4010824b00a203ee33485a881f301f414f86dd019a069c185801d013e19a411b90f30f1e015423d85bf0a6a4bcc2228cf10961015601c804280a328d47dd403980a20f24185815d00aa09ec14f805107920c2c00e936b10762314a8b88412052210c49081630072057419e84510dce031c8dd80a98bae097a01cc03900f9015681782131185014601c8051053e05741e4830b003a4d243cc803900aa08c49b581630b7a210c420924b124240a4290852929764cd4054833f06a654ac2728266815313742eb801d26d62104437813b01522fec0e940a9aa56086414283652c8e455c19d814313da0b3a02ac29f02ba1e6433483c90e260c2a028c0511e5a1b940f140518dce1b8c19f403982ba0a7c1e4830b046e19a48a7884312421a2c2eb883b1ff224b487882870c66066405480510b9217742ec830b229e210c11b888704c219a4490868b0bae20fc41b892d003a43cc3cc879521e20a1c2a48163013e015412e94c1052a1ad434386b307ae124446787d712be21d40898039089e016a02ac055053654ac14240a986160a1c2a487470e92114c359825d013e058c02ad593048256a49a64051853e0f2431982870616057411b866921e2453c421883b1ff20664443826112421a2c420886f107e0074879884500c603e429295e900aa469414c8295041a098c45e879f003a018c0b1805101f602ac26580a910e621d447c88690bce067ca5c841481f71494200882703ae214c43b890b0226179c0e684df01f61332028c525000a00e402882e722ba153c266405587920c2c0ae914f10760a7c33480f90802018c29288992bd218cc143823721e2210c7fc8199110e0984490868b108221bc41f88371056007487987990f3e21140b183d707c20154357828d0cf623e4416845f114221d44a48869057a001402988a5266604bc0cf4053800a058c292875b05ce133426f854f0bce073c0298640857b1494200801d00c6016441281cb09961bb202ac401046e453c421888704c219a4490868b125a0074879879f1076018c81a82930d0e24142f384df12a2015434782bd121e2454416868d11411a3e200895d12be20b443a868d81522092343c90d218e0af2130c26104120a4a07cc29f079218cc143830b02ba08dc33490f1229e210c41d8ff903322484345884110de20fc41b892d110e007487987950f3e20c445788d1120e24144af8913057a098c1308edd003a018c0b1867b234a0a642f3820d07fa)) (q (ReplayFast.packedGroup 6 0x1f3c2dd8b3509ce18c45318b3883a7000404d84a11f723efc7e18fc51bfe539c0318f791fca26dc7cb860d0e3e4c2c2c68b288343000402281a1011d068e00082712d290676000847d0a8a18020b4c0010136128413b81a30125055e9208000827736f42b887691b9503e600084ab0136025c80880f925e6183c94440f98002026c04b80cd023a02f40b48e7d022a2a4a05ec0bd01f2449c6d740f9817a03e475c81d325e61b743718eb51d763afcb6a86e51d1d03e607c8e8f033a000407c8e8f003a0334a6b8629017a539c0358ea110763f9446286db1d56545c75e40f9817a007410780f91d7604ec75592390da23af209dc00108fa02f46678ccb0aa23f6450b96d11d42063474094d7088a254495a85db0bc214c488040f9800208dca9490352b3e3aaa05ec001199a334404c809b1b5e3a3c05e847b08e608643338eb901f23aac09d8ebb046e47b475084510582124a09dc00106be02f207cc00101363a3c05e82191d72083c04c8daf003a48e4a948ebd06123aea05ec001027612dc22280991b5e3ad49b6883f106e20ec462809b017a54ac22a8ea11d561d741098157042203e2109c12f04260572108c001027602f404c8daf1d6a4db422a8eab1076018c74081570a523aecaf482428277000404c8daf1d6a04ec75080c70422092c36f8ebb0bbe1b8c75c424b80023ad404c8daf018e026c7478ebf2daa055c75d413b9d6a04ec74085292376000404c8daf26da2104814816301363a3c2eb86051d7646340288ebf04871b6475e4219800202646d7801d01363a3c6668cd1095614d423d85bf08e6199c37186dd0daa3afc75d8ebd00062a2c1f180510a9608dc74c85d7110643cc14c878f00f6081c4ba94b68427565c75e41d38cba115c22a81d31d6a000422b8ea107fa115475586e30daa1b7425f85271d7e3af475d8e810cd2124411c41d3800206a4255853508f616fc5bc86e30006030421e8ebf0dba42dc4b58397007d02f60008eb91d6a05d46d78163088a4db441d883f118a20dc0e98ea108b24adc2158ebb0dc23a3c0f180bd0b35078e93a800083a73ae42288eab2372545c1368e8e82af130c000811d013605d473e818524fe1b7c280815703a6045440696e31686066c7b7858b081e3eac2fc8b48833714040f18f790b7a066a0abc0010dbe49fc04d81751cfa061475a8daf1d42084400085d7004a4dac420886f107e20dc206850109563a047478ebf0a520f8c2de87810ab62e7c0ab818d1d3225c4207825705465a2a108c001004a4dac41f88bd081a05d473e924d256a4a9c2228085089a3aac75c947f1d7a084404d96e300a21b7475d4211823a05d473e818515261b7437186e501f1080e000847f01321154b684175800211fc04c8175227108065b78b6d0fde2d7a0bac1750001078e27281d3823a04545a241b5800205a40bac50d0a06061a0b4c169030904ee000813b00020264286413b82ea04bc0ae854117ce06945f2813a835f000404d92c8818f04bc0ba80c702bb00042a0851f034a12ac9ac85b30b0217049949174818f05d4063815d034f000402485ef2d6905760008541034a0572063c6e3000204bc0b481750a822f9c25580c7098a30849ac84112652192428d419b9d423dbc788834d1ef106466ec8df51b5e4cc44df8a431bf21b8c063417588f611fc25e8169800246aca4b88b682bb041c09dc6ef2af103e608a89c701ca163c07c8570825f000413f80010956069404984bd06a903e6b6a8eb4819b000425581a5019903762b98000819b026c90a40c78002012450b85410bf613141d69735184102a61208036813f000425585350b7e441c23d87b70f62144c001407d805e358c03e409da82e4164977407d869628ea021d129000100fe00081a925e616fc23d84ab0a6a115437180030b3a146a01cc0010b7e11ec2558535148e2e143db8002805750dc6364001807e1b7401f86e10da20004015830b053e098c108400180020a7c368803e8003000402186a70071000601f86e10d4e00fc00080bb067a126c33f8a1a80a308dc688403f813e0004021803f2a6a0c2a01fc001007e027c021970b042213e4066809d00fa1b6c028407d80025c2c10884f9013a037403e86db053d01f6000970b04225c3c19e819b0322544406385c302b900fe04f80cd04f600fc18580a900fa01fc372824a8153027c066827b007e0c2c1fe8043033600048a7883b01520a7c028866901ba58245738438815309ec066809f007e02a4185403f8086084c14f803f0431033e06780d30af1027e000809f061603340d38b55053d027e04f9391007102a68a7883f117a40bc2e6409f819a01f4b6a80c70db200e204ec0010062515c09d403f82f60002016c2e30f85007e5bb820116a2071c0e48b4c800300b402182a10002014436d807d0002014436880cd0002014436c811502be007c06396d5143e5af418584dd10da429488f891b0151007e00f800100a21b4436d86d9007e0abc1f7840507860b3c24c902f2daa0eac45f830b225640a4a9183d8803f007c00080510da21b6c36c803f02be0274133840b067e3cb4272844d02e9027600080510da21b6401f809d08fe0c2c09789bf09ca3eec1f981e2813b057c08a800100a21b4436c803f093a0d6c290809d04964cc204ec26f05be027c209403f80021b540284001807e) (q (ReplayFast.packedGroup 6 0x24c0c680810dca0074248819f029205a4035883b118a301ca8b8fb31f561b9cb9c80f8833f00041388081003a019477d931f24723a04066c2072b66284a03fc6e7035e067c03f8f6f1ef202049b68065108240a4a918ee480ff000404d892b010201fc37980651f2e3bc40669676833f000404d84a1035e0204032847b033e01fc22284c70dca0e74204419f80ca3b94040801d1ef20524035883b11ae082c7b8819f27223dda105c00108f6026c25085350a1e1b9497985bf09460ed422c826d12d505a6040801d02d106be000953f035d074e000809b0dca3f92001c001094216fc29a8002835f074c0d780811eea3e4c7da86e50dce1b6c7dd8fc12a2e029c4639739107a4db47d641d3800206bc7ba8f9308f21b942478fbb27223f04a8b860d119624b43738fc30f9e096435841af800202040328efd01361b940d78fbb089a052495a85d7042e574a0d7c0010942026c0d78fad0dce3f0c23d840d0db61b940e9845925e64ef4b95821883a7000437286db01361b9c7e18d73003610340249389268253d410c41af8002020400d806900ca1524250809b0f5a06bc0c48d730416074caa8830483a7020403480650a9206bc0c481630dca3eec2268c67256906be00081d30222026c25081af00ca02040b1828700364db441d88411dfa35cc7fc90290a52082c1088abb037e072c095920f13525664050834f09ba03a437580eb001a09d2108c00100ca3bf42948d7301021eb400e8c1107ce0c147e183e90b7a25ec7aa420b8002026c25080452021074e000809b094202040b18a93020204842d8832f15662b1c3728fbb089a18e495a41af80ca02040b1854900d203940c281ae833f12543e785bb2bbd05a60a4819e81bf3ee47ce95ef1f4d033629487990b7a26a204bc00109560acc2878d2c8103000404b8001010227c2059c0b32c79020612780650dce1b9436d808108f6033410580df02d2084410983fd047619a424a87cf03a622e48178dc30b76019c4d1423b80020ff4707902f117209640e94211800205a404d86e50db6037ca98820b010211ec37384a1019a1f7c12789b71bfa11ec10841698dce093c6ff40df8002082c066808108f61b6c37286e70036093c04d84a10f5a01940248fe5054e4e24b60888f04de0974aad8fdb0c165a0428f852101be371c70a8de500ce19a40b440df8002020404d84a10f5a1b9436d80cd00ca0124153801b04de5b04aad820b049e16ec000942501363f9423d80df0495082e12780cd1bed074e03281d3041636eca888dc484175194b048df083a7382c6e194651bd903360008081049e183c000808101364bcc372855e8103000404d892b0002128404d80810a1e06a436d86e50036093c1058e071bd2380c6428669019a097469681d304760ada105c24f04f61b6c37280650416383c6e18ded0cd2019c1ff860884170004127827b0f32128404d80810a1e06a436d801b00ca082c6378dbb1b8a112ca8b860d0cd2231c8f08d2d123609740e9948b2bad082e6fe852900ce082a13dc6db0dca1b9c0328dc71c2a384470497451be5020600086db0dca1b9c1278065050a59d4040828904f60a346e38e1500ce14bc985428d891e0ffc12780652a22371411c8e068513000436d801b013612843d6806500920a9c9c496c1111e09bcaad94251fb609de25a82768103000436d86e50dce026c0328dc11f72383470080670a521e6498580811bd63f946ee42859c16383c7088dc31c063c0c3348495032a50ccbaf427b9b7637a46f88195029a19a424a8c0711da5d7c6f942778002349c2e997430a3d09be17792e484db000415282b5271109ae00e849684cf2a4c55281c9153d084e6ef8ddd042637920e9c2ad03a509967ad81611c05098e55e8a291565084e1098dd684b3199c3094243828a4f5c6d94213aa22378a026c04d1bad074e00084a101361eb41528cb922fa5c1a0b4c49507fa47fa032c6e700c9055e7f28de680cb1b6c03240cd889655ea032c001013624ac00080cd03a6171437281570942026c3d6862500ca3ee47df8fc31f8a3ec47cb85b90a4600f4225860d14e2227a032c0010dca128404d87ad0c4a03340e985c500ca3edc7d98f8f2e822cb2032c001019a074c2e286e502d21f9404d80651f7a5d049d8406580021b94250809b0f5a189406681d30b8a05a43f2815700ca3f047c9974109090196000809b019a12844db86e50f5a18940e985c502d21f941098f951f1a019423c821084270004250809b03421eb400d816902ae03343728213060a074c2e287e52a223ebc2db879916621f1ca7b83e912d5084e6b78d731aa6359ca888d7a83a7000437284a101361eb423d8bc52d02199c6ca8169019a1f940ab81d30426086412582431bee3ecca738f7084973ef46fe94e71eed090e000824b1bf23dcc2dd82430811092e000951104b2539c1258de684b300047b4824b8b76090e06f96b484333eec7da8fc11eea1f3c2dd844d09cd084e0008157019a1b946ca847b09422f14333809b0f5a5a040e98fe504263eec7da8fc129be3e4a109c0010136033425086e51fca26dc0ab8d9508f62f1433387ad2d02074c0b487e5042608447c78fb30896183498f8b191d6e12fc4c042139f7a37f47ca801d00ea2a2c75e8f5f1a35084600087cf1fca08447c885bb16562cd421684e68423) (ReplayFast.packedGroup 6 0x4c401884bf084904c62e08bfb0b7e00cc8dd84510261004623c83690db2004400d86908023000423c80110132043a008c065000200441fa813d06f6448a09ec12f0daa46ec228841d026213f400884f500ca0004250801b098630441fb82f104fe04f2008c01101b745c4000401180221b548dd845109ba036c0a78065004637d46e585bd07c6055206dc0db029f04e401140db803a04bc06d814f02c64dac420902902ae5b546194157803a14a4417855d0ff64694011414f825e53640a74155841e2f6a0a7c06f107e20dc01191b91f19036e032801d025e036c037884120523c8c032812f0b7a4cd4376882f0a424a3c76a401180ca04bc36a91bb08a2107409884fd09ea00442ff81888023019400086d5116216c418092652376114423c8011058611a438a85d503fa0c7c0b78001098641dc7f8413980ca3e5c796926f1bfd04c6a9681752e2e39f40c28023026242a42618ac5158e18ac561413197021c6c09840fda232000207dce111fa209ac7e540cd8002022c08585a3027208ba04dc8e901361fdc3f887fd1875026e04d87f50ff6319204dcc370fda30e204bc097088a49fc520409787b6459c04b84c30dbe30942de8dfe812f18a41a3800100f6449c25080971436000423d83db0046083c04d8dfb2e2211746fe8881103a23146ec951702ad026e1ed820f0199025e03d83db0046083c89380970136033640882332345026e000820f1bea37ec24c82351bb213bc23c97111bf9025e0008065094211f404b8c8118fa37d426892810cee29ac0b28a4106ae147c36f8df70c3e27fc2dc81331581025e1ed820f102208cc4218887248a0a4203dc00100ca449c25080231b963c3400e816100f63c8c9b688431082248481480971e5211f453586df1e4a1b2c796409780ca3c340b087d508e24d2479686d91e5501ee0008065003a3c3468184a108f6286cb888f291e561f5442b929310763c4446289912a2e3c6a011c001004644a46fc40238002001c2508d6f1ad6008c03d8fbb048a0d7450d407b800201a4003807b013620ec04b8ff91f7a154c89195af1df60cc46ea8370813701948a78f26812f0004032866900f63c9c11b8023005e001c23d84a11ade210c41d892125c64c1c77d85d725e214ec5e281730f2e4c8c111804703d501ee7d9800100ca3c9c01180072c4a3bec9e38843124205242df8535046e00bc23d8d6b0ae62a3c7de8f53260e02d44c785d70f1e081c02ad3c903d9008e03280011e4e001c23d8d6f1ad63ae4011815b00aa3ecc29a85bf012e3eec11b9353107e21642b98fbd016a01ec3c78f7325de03ecb3684dd088a54bc0d38efa812f28d400340559d7201549738efa80ab000400384a10a76025c00080651e4e08dc75c93531086248404d8fbd260e175c41f805509ba001c23d84a1178a199c0ad85491ada35a40a786bf088a50647b980f92a6d026e03280011e4e08dc75c9353108221bc421888700aa13740ad8007094235bc6b584811ee64f8436c966d1f7e012404d405580ca0004003847b09422f14333853b1d72056c79380630a9235b46b480550066053c7b995ab07fa4e947c8883b108221bc0668fbb01f215cc7de40f9800208dc9d2884110de210c443892110760ff40318495260e02d419188990bba178c50c852b07b61192066c0650002001c23d84a1178a199c793879106da3d4c7de83db293e12542c281cc812f0c6c7dd405580023ae402a8f730b06053cad58f91012e1114ad1409b8b76204a04bc15b274a20fc42c8837256a4b8402f85d7000a081c87f835880ab46b4a2b88191f21001e00080651f5601547d985b90a463c9c0218df90942025c7de80071f7e0f8cb6a855b0f9e3eec7a9847d0cee09243ef851f04560df2003c065012e3ef47d580551f663c9c0218df91ada35a404d849502c6018c11b8669016a530c3cf8795107620fc42295ef106e18f40288403000e1004189409780ca010c6fc8f271f561b447dd96d5183d015604b8fbf0db201940218df900aa00747938fbd01f23eec7d593491ea608dc06680971f7e17040b182412b5204740a78b3f16ae061426184bd061e069c7c840f9812e1b7c7df40cd80ca025c7df80431bf23c9c2eb805101371b7c7dd409780ca00047d580431bf24db4420886f02c63c9c6b78d6b2daa5af47dd814f08fa19dc1fc89730a3d0156000806500aa3eec36f8fab08fa010c6fc81631ade35ac33b8a250a3e03f44b983f912ae066c75c405580ca00047d580431bf23c9c03182372daa530c7df8843107620fc42089211ff2216481486d91f7a569402a8f530bae162477d85292bd23e4431a8f730c7656a405e408180ca112c07e809701360204792409b800200748dc9529106a3bf47e0883d2b5e05547aa40818002019407e84790942340c6838f2b0bea09fc33e95af0db2443c2cb97110cde3cb42618a6306ae0ecc8e9856b0101025e032844b007a018c3838ecf1e4a57c479440818b7625da032c0012482019203fccbd0001019603f80970002074c37284790136019413986130cce3e5477f800100ca09cc1388081003a0524035883b107e519441b8fbd1f6e406406680f8812f000403f81d300361b9423c809b094206bc032866904e240443098093008a1a040cf8d531de205a47c781a3012e03e4ad98344833f0004250809b04e2))))) (q (q (q (ReplayFast.packedGroup 6 0xc428e813d2e1e12141e6810721ce111427c80310afe0d9c0a289df143a0052242c5350eb10f3627c970f21ce004423c8219079a15dc97784c108590cde3028010827b00443028337027a066c2428451061635c4091c03302450cdea958023006204f40088479090a0124183845108825c3419b84dd241a3eb41358a751f69121600e8fad1f2616bc9b5413d8022175c11b914f108624840cd9529027a1a2c81a898f0cce09749fd8f488903120411b9529027a3aaa240d14f107e216441b801d08f2056c08a847780be016422280050096137433841ffa29e40c4aa7413b817a3ada032c065027500060ff800088e71384000439d873a0002238c48b000111a627b800087db01941f6443d887a0002232c5e50001118e30e800088af562c00044538a3e0002227c66f000108f6032823c888f11cc000430d861a000221fc493000110ee28180008873123400044378ab20002216c9b7000105460a8800088530194572404180820002212d57900011086032892287f30fe4000441d80ca2ffa209c7110001103e03290a0881701948b1440980ca29a2203c06509d510160328476880701942ff43ff93fa00021fbd0e100010fd650c800087e7158c00042db85b60002163c2c700010fbead1800087d301944e3428385060002180c06506010f9e032880887b3223c00043d180ca1f521e4d12500010f1603284e8878756bc00043ad80ca187a087c10f00010b0616080008237019408d43ab80ca22c21becc2100010db64c4800086d3466c000436580ca308a1afd06900010d7603293ec86b70194b524355989e00021a9cc1100010d3e7f2800086970194b534349a7ea00021a2c0651e590d0eb88800086834d64000433f80ca5b8a080c10100010cf6b5a8000866f52bc0004323ad82000218fd543000104d609a8000835306a4000431bac4a0002189cc9500010c461e28000861f4bd4000430ba84a0002183cd0b00010c0e8748000840b081400042f78a66000217ad28900010bb6861800085cf441400042e5a77a0002171d38900010b86a3f800085bf52d400042cf80ca5322165cfd900010b0e45b8000857f448c00042b780ca415a048c09100010ad60328f38856701943744095812a0002157c0651a0102260448000808f011c0004045808a0002156c4ad00010a9e0328e94854b019479942a180ca3c8214fc0651e510a760328f2e85370194792428d80ca3c42144c0651a0d0a1e0328f34850b01946e6428180ca3a4213fc0651d2509f60328e8e84f7019465f427980ca3b3a13ac279000109ce13f800084e301941fa426d80ca0fda12cc0651e61093e13e80008497019478e424980ca3c6a122c06519fd0876032821c8127024c000408f811e000211dcff1000106960d28000835706ac0004087810e0002045c08b0001026604c80008457129c000421989420002024c0490001085e0ad961884270194795421180ca09ac792420b80ca3c8a100ca9f160e015c56e41eba6fa545a0e9c0010066342c2289425295e12ba0cdd52b0045055ea4c8000827b00042289425003a00442eb847900da210c81a892104ba1a2c86186670aaa147a008c13d002104de100813716ea1fec5b141378fda1fd45b0413196de18fc54240d9a33e0002008c011097e46ea05cc0651b95023603283f5080e2c02008c00100ca11e49de8457011a0c04008803301721fa493d86e8817301940468d0700ca000423c93bd08ae0234180874d00221144a9880b9041e2b8205cc00108f24ef422b808d08a2366436f8157224e322a046c001011a006c268408d8066023487b8001011a11e41b4803300224ef422b84a108a254c400d91270aea07b46ae94dd01720b6409b40b980021cfc17280d901720064022919e811b019400084a1011a11e400893bd08ae11441b4816920ae417ca98801b224e357409b80b989ea13f433c920c811b01940008479277a115c458926502d20c7c05c939500260044228803306d20874ae595310036023410f8221224e357428f813117f215a427e88d2826300040328479277a115c0b4801108a254c482b905f24ca22c40988137833e066a05cc065000211e49de845702d222c4932831f06d200cc00884a108a254c400d808f1fe235740f780190442134c28f8137111e02e4060920c82d3000402381f91fe1055e0118d532a5235ca04bc0650046372c6fa80971ba1053e03282ed05f20fda008c011027b130c8dd40fb841e008a008c001029e04f436a801108f2128436c8fe502ae05a40008065035e1b4490484fd14ca1374b8a81d301f6026c33983f481f70194796820f01f5074e032802303463cb46ff8fc32a523e5a0d1c00100ca026c0d18942835f00041e983d10125068e608949c82d3000436a84790db2068ca9681688347000436a814f0da23f940cf811d02ae11e414083692e2e188c0cdc02315562a9c3158aa882af000400884a1027a11e40ab819b09ee15e20cdc0010daa053c3688fe522de067c2a98157002213740cd419f81ca15c403289c7004654a44f7419b833636f46d788611bed066e08e94d71525055e2a98001002211e40ab8169abf610a20abc001003615a468686bd02ab0c0c17e81b0829f0afc000413d8cfa04f426091ba827b000423c851f0942004427b413180ca415c18f93d680231b54008812f08f2) (ReplayFast.packedGroup 6 0x10bc63a85cb0d0a1dc480381f5171207c446a88a10fa22094aef80ac82b303ec9b6883f106e1d74b0e844902c64ad414d820726da210481488431156175c0b1829f282a0b2416e86eb07a21e841ba83770662072c18f815904f1077605d827c837b02ec0de827c83a74db442090291076018c162824d2a4d06f636f8119037a081c0ee824b0da21b740e941dd837a03ec103812326da20fc41b961d0491074e07d802104b248e414341bd868a03ec091800b02320924105844926da058c41f8951256a20dc2eb875d022604e42f486ea8273058c9b6884120521e4c41d88c5007a1124365893718ea10c42e489928233092404c80bb01f60084224803d027220d4463805b00ba044408c81130172081c13e80fb0892006c0de831b222205cc05882890536123c219860b2b6e08120dec0fb007a11242a481bd0b7e09e4157829b0292509c4a881d3256906f607d844903ba018c01e847b0a920ff40de84530af2199c0a2895107624e9495a87271076066c96b8cdf086a24cc31781f520dd077607d84dd12a2052413c41bd8a6a03ec13e803d0892152413c829b055e0524a1381bd12a2074e0d3883a837b11d407d92b5028a0584075857b1f461baa0d3cff90e4e123ca3283710862172c3bc899683371c9c01e848f086610c444c85c90a5a265a09cc0bb04fa22ec41e80fb0892008409193a527ee05841188d2b0dd5048e04c80b88177048c09c82490176069c04c819a817702ec07d829d2b5605d414241a782720a6c97981a701f6103422c86dd053d069e09c80fb049256ac14d92f3081a1a0c05c8b7908b2168401f4139849204e40cdc0fb2b5602e209ecc1329ea024a09cc03d01f6112409192b3106a218c995820b2b2209e2091c249264a03ee008828c81af08640248323059611ec172830b00fe57742e1839d0216146492a86dd1926254caca40a7944e0c2a040c45505c101d623e867708a501c61d29285013501b603881bd161601b4552407195a22a54036c353064e09b2019c18b031200bc38e403184aa0f7a00ac5d1282d00460218011002a02e2008c19b041e004430280152a56175c0218dfb0062077c1d581dd0b62196c0198dd107da0f6c11a8c0b180a566c5a9879b136900ce00a8043190231f410c80330b9e100a019c19b002a010c01940318022181400a80431bf6066c01882351ba256cc019c3c3024636bc6fe931f1bcd00c6018819b002a010c107806d07aa0f8c1ed8dff1ba2130c00a8043190231f401980110bae11e421180711bce112c0f586d91bf901c600885f3006611e410c80490246135416e835706a20e9406b801880db066c0088605002a010c6fd820f0bae0a64441891b00da114409190e71bea57f49838dd1078637f2036c19b041e00443028015008637ec14c8885106e175c0188de7007a112c0f592b31bfa36bc26190e70db237d491681388063066c00880150086083ca9585d708f20d3c6f3844b03d637f41e18342802b54ac00a80fb00da01c427c820b00e21374135829b00da01c427c80110c0a020441d8ff90e7613d400d8031083601d40248441060e1c5419e952b08f208640d383bf0a7e1dfc18a948f05da02840c6946f04f101d6036807109f213d4008841b09ba006ca95847900ea1814040883b118a008c10582892a2e084454183f1042501d6036807109f213d4008841b09ba006ca958479043209141258a830422181406083f1098a10a2038c06d006246b4210806d2a5600442eb80710c0a0204421883b1082248446290290046082c14f951702c6097c10986d9068901c614480110c0a01b400d85d70432173c038844f042501c63758161053e0f44546406d802a066c107827d024600540cd820f049201d40cd4015803a54ac23c801500e201b413f815b022a438c41f883710b211da036c071002a0074036883f106e4064091824880db01c419b8015014e01b487182a6824754ac0e9843e80db01c400a801b003a54ac0088479081201b4871806b0be608c413d8145080a03f46c9935f0afe10fc15840a780e2005400e80a726d6438c14040a780e2005400d801d107e20dc80c82490842048c1854071802a007423c80310336029c038936b107e210441b9029203204f4124819d0872515c13c829b09ba16e4acc407180e20054105413d833600c400a801b003a004480c824905121084024844109a9029e038819b0062005400d801d002217cc040883f106e406410582490842515c18584dd04d607cc14d4081803a01a49b582a508061022038c19b002a007410c970f0492406419b8835107a13e400d80710b9e2a04a044071803a1bac204946b054208c491c80fd056900560cd813d00220054240807108361814a958d711ae60b0421f80a680e30044302801509020074072808113be3a7c7aa807107b6210c41f8841110e20dc43782912372073412e8f93031a0bb2040c367002a1204072811d027a54ac00884790066181c2f99457235a292c180808103ba0f9c15891cf1d1229dc2bc40818066515c0bc952b01023e4a1b3c0150902039409e801d0afe051401991ad088a49c402f401586ce04f4873844509f25c3c01880110c0a0f3485c9409002a05240b08ee12a523b6200ac9df002a00f44c78f48879b00442f9860709f200c423c8219149e0bc417491cf0f4e0c521b3c13d2e1e)) (q (ReplayFast.packedGroup 6 0x37ec0c88dbd1b5e051c01380611bce045c26e84490ae211bc90f41178b7e11ec6d78dfb00c2030401c853501724bbc1cb87b707160e7c6ff822707c65bbca55808b0ae2047454f40618b7e14d40088dd9004e06446de8c7d009211540af833d00c2185ca97809f09ba045a0c8c0111dc604bc0c88179007106a622a833d0c2e186c305830b010237f402480111bb20ff410c8c7d19020adc6d782c7012a09740d48df72a8e493c6de90fb1be90b1e120808b0216089cac982db0672144c0d842c588aa0cf430d830b0092086463e808f0646556c1208643006d057e05c82c102be0f8c52642c188aa0cf404082b78482107a0e9c16303a501c63f48070839f0c240e742b58cea1baa01cc01100710ac624e84108317104c0c540d7a5e6035a066c475019907ae0f981ea855f162c06542ad80222e12154c47b14890a9e3a883f2854b469406542a1a06a032a058c4a9019502be05880ae817702ec3ef429d828e44f2001c47b00050a462368468851b127421e42898102118a143c4990195030624e80c0818b1c0c0624285893a29aa140c81d019509fe7a180fa84f7580c065427783e648e212fc1f3127109560f99018802b1a5c00a424d900e202a125c5670e6d092623d9754848b11ec523423d80524e5a115c70701950846a9480ca841f46e4065420b893a16aa0abc2ad02ad01ce24e8072840b127488341fb849e53a20fac3071ab107ce10780ca83e30124115844283bf004469d41dd802234f20e0c3071aa506f60088d36836b00447bb415f88aa0c2c7f580110ae236bc0da814502be051c6fa8dbd0072289a0dac92710da3fac6fe8455067a185c30d860b0616086463e8c81039a063404a825d2e3e37dc0d4c5130a2a0b6a0a6c14f06ca0b7a091c0fd06f60afa04bc0991b7a053402f8549024637440c483db035237ec3d086e30839017e00880991bb215240918023000e26fc6d7805f014202c46de81b5137e36bc10780212b52175c0fd84171bce230445c88c3110e3fe441c946f08ae471a02fc549002202646ec8023137e36bc02f8097028a0594a7593d6812f152400880991bb2001c01189bf1b5e017c09180972b1a06d66e88499035237ea04bc9bf1b5e00842a48dbd0a52265426e841524a64ecc45c88c3000a3fe441c946f0382471a02fc1230046083c00880991bb2001c01081112dce0adc02f8835117640bc20b8dfb0bae17a42058096835311f404c8c7d0022376464082190cee114c36e8023137e36bc940903f005e0fe41ab8089133e560a0cdc2fb035642dc86e4199878e065e192826c82b303942b88237127a270a09cc0cb004504ae06581198dba008a065c11900f602640568307009202e40a4816102c6056c13c86eb0416032c13e411980f6026405c811901f6113495b82a8823303ec22692b7053e03ec03d844d12a24ad42eb840d023228d4105833f0dbe4d1c11e411984260a6c23e807b01f6113410c86df068a1f7c2fe407d8092086403e407b815a01ec36e82e305960c1c024821900361b44053812b0aaa110c81c82c7023104ae056902500f5029e10c86d12ae6409404ec2cb060e01242aa853908860fcc4ff407b815a01ec22a833d0c9601ec04e80ad05961154185859f00923fac5d8870b26f21b8c10c80ad073a0c2c1658bb10b3e0d142e280a712a609c4064409d80f602b4024821906460b8c13a801b05961154185955b04360cf4172864308f6574408c407b815a0fdc03d407d867a110c25a85552e7501ee05682e305960c1c024821901f6103400d912704ea04ac189830f00f611ec51c85bf0a6a4554b40822105660274221807d0a26169c5c2818307760d741f58761104501ee03d812b023200bc05681a905c609d4024821906460c1c07d840d00360904ad495b30b625bdc29e819704820c1c17182750596006c1878049043203ec20681b52b5256cc20f84a5064a110c5d885a7027200544d741399046026c1a2412b815a0b8c13a8049043204ac23d81390a765d54b4082250886280c26b817900f504e6056812b08f601fc17182750092086419182cb01f6103409c81b102160eac22186470d8e18840cc807b04825bf40f48383070a12fc2bd413985c60b2c1838049003609bc09a412b815a0b8c165818d0092086407d812b000e04e4017801907de33ec13b8442827304e41054007889a001a09cc0fb04fa33bc13c412b815a012419a811981f6103428083e9023a0cfc55140ad8232449c0564113843211c4340878508a502be00980af07b102ee039843c815b02e40ee8249015a152407d80bb089200f409c82790292509c1d88951256a20ec41f87271ff2231441b961d0eba069c18b811325ae337c218843508b61d240fa8933121e245446f88a109da064c265812a827302b405d82190ade086423d8bc50cce02c40b9831b0a9203ec017829f055e0a6c09c88c3108a0dbc2044139807a1124031802107fa487c3269137106623140cd40ad849202ec056820b01f6002c124844902b21bac0b693a512a24ad441f88370eba044c09c86df0689056612480fb08924db40b1883f256a20dc2eb961d040e17a208cc0bb0232048c0de81dd049202b6105803d01f61124031802107fa4db40b1883b107e21041d88951256a231446b88372052137c271961d0eba0c5c0898159091e16e416295272a82) (q (ReplayFast.packedGroup 6 0x11ec10c81130db2038a0a6c029004d051e021802681b3453c41f88bd205e008a01ac29321fa097401a823a80cf19a43e7849500ce14bc44d8b67125a063406c81ac827f081cb17413586fa15040d28219097a0c6437183b5265245cc1734047808e09d411d411782d20872085c2e905e609b2081c00701c3112c7b440d984ba024a06ac103019f0cbc0904083819e020c5a781c316c9033e0888083039606fc5ea40c5a3ae3e4a05cc65103fa0cb410e4097aa761ea201fc11d08f616fc29a803f0092033a01fd2f30022073c22c86dd007d013e01780eb01ce4f0439d817c804f02e40138df5009e37ec00480371ba208d40b2805d1bfa19a4ad290ef123e37dc4548bed0662025c02fc1a5027d01760138df500121b5402f4037804e37d40088dd9004200dc9988daf018a379c01e80d5106a579c02e40d5802237640138df5006e4cc46d780211719031600480111bb2009c6fa8037266236bc160805e806f00240138df500be013c6fd80111bb211246f380490102057c6fe911f0cd206a2004c0270022376401b80070892379c16280111bb200dc0138007009e37ec6fa80b90dc6002201bc0c5006e009c6fa80111bb24cc46d780d51bce012419e8335056e33f206ac0111bb2009c6fa93311b5e00dc0278dfb018a37f433483fd04f6124401186e31bfe0eb411c887a818b038401bc0c5004600dc36a8dfc806f031401184551bce11140278dfb004e37d40088dd9043202e43348491006e08ec0498045008e0354175821b01b236bcb02898b0ef6374206cc0111bb200840278dfb01723204ad983112bb2374206ac18d009e37ec0138df5017231f46408305061e0f2c6fb822729b609046e84037818a008c63e8c81006e03640228275004e086463e8c81011e04d41e782f7030a15c43c54037888a013c6fd80271bea00446ec80b9043600dc2eb80a91ba25814ae88dae806f013c6fd8669017211140088dd90042477411882351ba2195401b40c5888a00446ec8021009e37ec0138df5043231f431485df03e60a1c817891705ea11646e888c11172182c047809106460c0c12089211ff207c40c682751bfa5954a5d955b0f1e37fc16983eb07520e8caab81450662483c6de407188fa4a0433b801909b2114a027c0270022376436f804f0dba001a027c0111bb2013c0138df51bfe031403881911b7a41949a38dae80e337fc0388dfd009e11f40138011043231f46408df70fbe1f3c6c9928103f651ec1fc86530a02203473e8bb4818b01c46fe80111bb2008423e80271bea31f464085d7047a105c0f581f31172379c48b88d70c1607c428580d51bee148c06240d5887222ca062c4950b6e164a038c30d009f374423e80271bea086405c8c7d1902078c94082850cee37f436f83571bee114c6ff89ff0a8616dc3e79479298a0fe44b18daf223e05aa013c02708c200446ec80270172013c6e883db00c207cc81793d508b9019622680618daa008a027c3c3004f00446ec802118fa37f40278027004609dc6f380611bf6097c058860b022215c40f8802f151e1ebca044061802237640108dfd004e008c13b8de7009e019423d8c7d190201843df80c504ae15dc8e786031a3d009e6408219009e0f943718dff1bfa019423d8c7d0bda009c2b8811d1bee1f7c3e785bb16dd013e6fe804f1bfe01c4043c6e3004501c66e880111bb208641408a1b1bf5013e3f48271017237441ed8dfd00ca00446ec82191902021c02780711bee008c29a84a30502026c34f8dfa810f1fa4032847b04321f7c03985350006169cb7787e105da0bec28d8a1b0b3901c603887e904e202e46fe8dd107b6019423d8c7d1902013c6fb8535088e000c1be94ab0356042c0438a75042a19dc04e859d2c79027604e8183005e006406a81ec813b11ec2238011048a0aa42bf809d0f1a5904831409d88ca0aa2038c06508f600446ec83fd043202e41728445004202746fd81170046115433086550daa1b8c6f38dfd1bfe02ec2488669028e08ec0069487283a08c41648071007e37446fb879b07ba59e41298145123213746699371178a36f2038d5c707360e341c08070828f11ec03282e5022e008c36a82190dc602ec6ff865d0caa31f4640825d029a09040a3414d822e008c3718dff0daa37f404e8dfb017200fc6e88df7046a06b4a349678828f00dc0a6896a822f00446ec809d1bf6019423d82e5043202e463e862904be40bc2ef82f508b2182c460808f01220c8c03e81f1124209cc13a866708ea0884112955b205a1a2415982350f1e37444ba942a813b11ec03282e50022086464086dd0da211640309573013a10da032c4c500ca12fc070c0111bb21b441a486d51bf6379c13d802280cb16fc6fb85c308e601942628dfd1bfe1f3c2b8811d155d01962e18dff0b7e37dc6fe87cf08e616d40088dd9098a01946f380d78892139a032c54d01ad0186ab9847b043231f46408dbd00c215842e185bf062a2e5c6ff8df70f1a37f40bb8dae80c311ec36e802309ba31f4640806100ca1e3422984470ad2130c1f7830b01c24954a2e86df06ca007a032c0111bb211346de8daf028e0192030c47b0dba008c0f9821919021b4403f86df01760a2c6ff81a30ace1a7a013c0111bb236bc0c88dbd1bf6018401185df004e13741ae92ee804f009c20c88bf10b654ba030c0111bb2) (ReplayFast.packedGroup 6 0x324c111827f167d024600880831386047407d803f08f6005c048853b0aa602ac05385b50afa3dd424181b4815700440ad81611d521ef474b40a7898a2d1a048c011012206547724091807e026404180110b0603ec00b8f75046e029a041c011002e3dd400d80fb007e11ec0088237221220ec4208ff910de02440ee80831ef2170c3db86650afa141c0558521031a022c11783311dca052409640ab81060d1c07d823722120774420886f0122006c51d847b0022086427d8507062a159c8e785c7018603ec11b910910763fe400e80110a923dc40de81df1dca3da40a48195289a0dc40248b7b01561dd41b4953d036a1c8402840c38a4203ec11b91091076018c10895e91ef2008c36981b4810703ec11b910903ba210443780911086221c04180c30432034c066809481a7004c00680452b76048407440cd81f608dc8848843110e004412e82a1052a46147a086e30789030e00d803f08f6086427d8507062a15848e780c304ba0224069912d003d030e23d8219062a14e404a822f13ea01149c582eb0242007a041c01b147600fc23d8219031a022c0418155017a141c9b840bdab420c52048c01b01f611ec10c853b06de44448aa818d01065b840ee83b8810716d42e1887d1eb101e675d82171f8501b642c801d002228aa033d3e1089a021a01fc067023a086403c803f015e0404090832105e211ec00d806d178a4bc4283822501de0034048406d80ce047410c8079007e02bc036810102420bc423d801b07b20034add822d0a0e114a03cc06d00ce0864080812106420bac08e8fe308f6006c1d083a914760dbc05783d92572003404995bb044a01e2036c06d00ce0864080812106420bac7f1811d08f6006c51d836f01064ae4057800d012656ec11095f500f3159c18a406d80ce08640808121065e0c84175811d1fc611ec01f80c3005e4ae4057815f012656ec110821f062a159c2b0836080cf11ec036806700f2039c066834280f3045423d8a23017a05aa033c06d022a01e4118807b08f6004410c80170d4e039c07289c3017a04ecb2283fd00461b8c05d858f07c616ec03387cf1d02035c58984e70a7606844f78271072a1114b46830a81cf01e4118847b00360864a9a8009019a28ec0178113015e006407480e703b20b6408b82e504c6170c2b696b902c209c44a3411789ba11ec0088219002e111417a93e10dc619647bc827107660322066c24100f1030e23d82190a762f1411182210282004c048407783e6021a036c07900f611ec10c8549019a052c1a3806d154a16fc0d78aaf022e2a7c1f18125155a1dbc03b8381250a2a7455587190eed01de066847b043201b455285bf035e2abc0928aad0ede01ec03c814b022e2a7c1f083e3068e2a4c2a48a9b00ee030c55185610236114a092c12500f6086403c80cd029611ec0368aa50b7e06bc5578117153e0f8c1a38a930022005c1cd90170ada2a6c55580eb1546030c7658ea90162429a092ca93043201e4066814b08f601b455285bf035e2abc08b8a9f03762a5403d83e1068e09bc092817707120e6c2b68a9d15362a8c9c695010e6505de10c847b00da2a942df8a9300f203340a581af155e045c54f81bb152a09bc5e280112aa6046c1c082d505ae2cda08dc0cd08f608640368aa50b7e06bc55780790296045c11183a4822f0d1c0b2816906520e341ca8a9715562a6c55681f32d0901b6066814b152601e423d82190b6a0724133806d0c2a05a4288963104dd033603c847b002208642e186e305ca099c17a861506a608ec047857d0a2211d429d81b1043e5bf408d407980f611ec00b8079019a045c54c89df004d052e13883c5153d045e066807b08f601e400b800913be052a066c47b00f2033408b814b956a08640e281c715de2bcc1a985c302ca09b456d8329063a07cc57b82d115d503360668a98822f002400b807b0036086411b811701c903361a3807b043203340f9828f153e052c0438168829701ec1478a9f03e60ca418e8aab21122a6a066c47b00f201ec06682370011033654b8a9308f601e40048017003608640ad80cd1d12045e16e93d7147602ba066c47b0036086400b853b0f7a324c19d836f22aa059405b8cd9074d029e0138ee50de23dc2041c09107b20884223407f9f8a19a47e1402981f601bc4218841110e21bc14c81f31f0a3e0cb1b8eea802f1b4400d84870dbe01fc00b84c5005214d400182b1040a42dc21b4029802e131403f80290ea654643ac843680531b7c36e86d10432121c3ef80170052009c03f801101c2116404180a7011640fa041c0830045029e26281770bee31045eb40839f6e08ac7c7401780221b7403f80e10052009c056845904324bcc2168b15090e1b7c36880bb163e0b94341867700ea2f141d785610aca2af40ad801705de09bc1ec8ad3002600342c895bb212d005e58f8b1d0ede08643b5811702d22c6c56f8b0703e60f6c00b407f814e1b7403f86df0022086436884c3067a0c2cae68677146a01d4153814b019a092429b822d04e23f74350809b01063de20d1c145256a3de20a5c6d1029653d4128407f890e12fc262807e832f2abc55587eb15590386011844d01c106461c785b082fb07e410e40838046113404140ff81fe033a0bbc17717a6161c5ea41778b22310461f416b852203720b4c35304d905961a9819682bf)))) (q (q (ReplayFast.packedGroup 6 0x16c00c814500da009c9d2884110de021c1e2802903aa16ec41f88370eba210c443801713be008423d83f51e9201547c7402980b6005c036802713be02940ff8207013e16d405080bd007200640a293a51086248404480291ea21b54b478fb68053005c02d806d004e277c23d8028814b028405e805b00da009c043847b0036005c7aa8d731f6a111c283868125de476c3e1898f0e7250da04fc0a1017a00e402d8019028a01b401393a5108221bc00b89df010e09c41e2847b03a2027c0c68fb5088e14d42df90dd18121674110802f05da207a050c01700b601b401389df010e09c401c8019134a16ec04f80e502e63bf204fc1ff00ae027a036c08704e20f1423d82192a6a0264036810f0b1e02f405d8b130f9e288a04fc3c52382101c2618b0a8113008c0438089078a016c00b814713be0a92044c05b007200640a28011002e06040bf8023089a0564157802680b70064044817902fe01ec04c80cb015a00e401081450036009c011827d04f24e940408455014a20fc053944d10b20a6c02d952e811301ec04c8087068a032c05680390032051400b86eb004e0a7c01193a50102210c10989212d1d021e01c8043003205140138089055e021a044c0890123032c04340898072010c00c8145004e4e9441f88bd002e02240bf86e3004607cc817898f1ea9022601c80430032051401393a5107e22f400b80e5205e021a01cc0110072010c6ec406daa6a026408e814a80cf00447ba40398022005c7ba801d01f6006423d8011046e453c41d883f1ff2216401c817f02f23b94750932b2a5e3dc426e8645088d016e26e809f25dd00e607d80111e7a0f6c01f8019007205cc772802300b61b8c7bc4029803a111c29a86670051016e07d914f108221bc00e847b002258dc7b880559516199c223403f846e469201cc0111d42086423d801900d2060c5e28667002200e479e83fb1ef23da41088086807300444e18f3d01f6453c420886f1086221c11b8019028a0f6c1fa4029805e442442189210d1643cc2eb878f00a9006610c847b00722f14333853b0032016c0488029004200fc033827d046e43cc3c78d4280cf016c01481150162008c371809121c62104437815b022a00e403385b5200207540c690fb0789019e10c847b00722f1429d8019002e15f42bc806d076602dc64940398032047402d80910052008423d821900ce012404480a100723bfc334827929ae3c0474082371516045459f82411db500e610c847b00ce01240508019023a016c0488029029202ac12080390186288c59f82370425030ea13883b029219a497180bd167e08dc14d40bd822a04ea055c0290122509c420886f108624840a48017043211ec03380490142022400c811d00b60aa413882b5078a2d042c7968f14450286139867d07860282044c6e30272016c04880d90051019e00c805b012200a405682372c9e210c41f8921106e02242e180670db213742bd878f27a2288c3ae8f948113024401f805b005202b4b27883f106e20ec11b801900c6026400b806501121d740cf86d5144656acaf48e810a5e04ea044ce4f015a04741f189ef16822cfc120827080cb163c3ae8f96803300fc262801b1476016c0488029043202f426e84f309f6022400c8049015a08dcb2789db27c2019c42185d70892400c03289212b523e54b478f48803300bc19a8019012a05540824089815600bc00d8a3b00b60244014803f04ba022400c8cfb061602b411b964f27c2019c42189f9200502f623d80ab005e006c51d805b012200a401f8219077a034c9b8857b2dc2006467d830b015a08dcb2789c51086175c44395a92b0a028430a825d01160a4c10380d1003d02ae261803e814302f404a405b807e006c02d8049014228ec017801919f6130c18540a180b602ac18582ad014102ae00b80e500b60244014845500463aec0ad82ae8143005c072811d0142016c048830b168633ec74f8c931d11028602d80910052005c222844d06160cf401186190dc63f047e180a1023a3aec156815b1f6a14243e780e51695028600d8a3b005e0daa02dc029002e4ffc056801700b63e4c0148021018620d412a802280b702b40488063005200841fe80170c5202ac01e80c3106a031402d82070412044407295b3005e277c9fb93e1105220fc26e872701d202844388826818700a40488021002e20f445d93f721c608c44ef8d2b1d7502ae00b8f92814f185c19e4091807e020e04c802680db11ec10c9155003600442bc870506f101ae83c82be805300fc04c802708f60044041867d0aa6111c014814900d63ba2014c47b010619f4223855301f601b41f187e90022036c36a8028810701b43f4801b010628ec1568002810700447b8806b80da007407d803f0132004400b80830122453c408806b1d4e5a4c776409180da2104437809102b605840088ee51d420dbc79e40918b7603ec1f1801123aa0754772818d2222270a041c1492d1258da036c03f01320044041811d13860244053825b00da2d1c2df85c31f7101b6048847b00da19f42238c4280db0044048806d0a6a3dc2036c5b5014e0244041847b0afa01b43db80391f7101b6008803f0132096c23d85b50af2137400b827f00de01b441f40a78022020c4e1811d007e026423d801b0432005c29d8bc50156455405385b50af21c141bc80b72d7e) (q (ReplayFast.packedGroup 6 0x2039c08700021fa4049807301fe0274018c031026e130c02b8016813b06ac00087e9017e027425e80dc813b086400087e9097a00da039c0030fd2000404380930132086404e807301424ca401b87e1013e12dc37c830b067a0bb43b3876301aa03d405280c71dc6017a052c0030002026400f80a9031102863f480930cfa09cc09782bf06da3fa41978229070e007a04fc0370fc2119c38586f9041644d43b340738fd200040438093098601ca04ec2fb05d6093c1ff876b0ece1bf428d90dd0b5a1b540d9409386ca0ca41a58029081e1d9c2d683ff12f901ce0438031002e01cc2d6408d84820b7a035c06b0fbd021e262800080ff3e642248f7c80e7015c06a81368073000c00885bd1ef5005e01c8c29002e30aa01cc039188a1fd462b40398fde076a01bc0e300e61f82014c32904d9000601b80290462000410c87e900fe00e4064816902ca25e203fc037005208c43f494fd021100de014823100021fa401c896904321fa401b816504321fa4014823103ce0c740b440378fd200a411880390002078403f803706520c9c4a1865511fe015c0cb403981fa00e4994949280ff000c0148231079200bc01b83270652079400780fd00021fa44a181f304860acc34989572c2500de10c87e902d10006000802904620f240134001800600a403d823704620f243f48037000202346ce8e7d00db1a6c9a34001800600043e389e70f510006001814504324a0403a819d28f648d491d8c3d18e6000201bc003005201ec1f1823107921fa401b82710f8e023455d9281026601d201bc00300f600dc9d28843110e00a411883e30fd2364c0369281044e1f0412e87350e72588c14b4037800600a403d823307c608dc00880371e7e3df43d99281084e01b61c5837f157500de014807b046e1e3c2de89a90a42004401b4055a3a601d2027c96d121100e610c806c806f01d47ba4029800601543f4804f0052091c8498003006e05d43f4847f007203243f48b9929fa1fa49429414806f000c23f824704321fa42e281af010e01fa014c003009e01543f480370052171403c806f1615021e001909280f3000cba0406f8fd20f12014c02900061fa4046807a80530b0c0a88028806f000c0278055068e01e40438ee300f60f8c01b94d900de2aec1cc8afe80df013c03d83e3043201bc42182a5110e0a6414a820704ba008c49d8093161e03fc32e82008113000c37b87010f81021e03c808700061fa42e28011043225ac03f872d21aa4a1480b839f07120bbc075816f07b25afc27f408784321fa4044407980f21fa410c808700520e1c15f813c810f01e410c87e9010e0226035813c810f000c1618e7d000600442808abb157e0f8c19f40798006004428087e900f20e7c1cd80870b8a160c161813b1cfa504455d8acb102a1fcc5634087800600443f48087067e0f8c4b58abb161643540e38a9e810f000c0088501164a2c243fa8b2080f3000c3f480790b8a01fe03f8b1316221fb4585407f80fe2cec3fd8b3280ff1fbc3fa8b3080f3000c01482c31cfa2b2c55d87ef1591013e02a82190fd209c40b48395065201e402780030fd21714ba08b2e809f000c3f4805500f208640b4832904e20e5416782c32c26013c0ba8e7c809f000c3f48055059e08640b28169064e0b0c1a9835b06ca00440274079800608640b4832704e20dec1a9835b059e004403c858300720b0c23f807f0a0204ec73e941080ff000c00880eb208a0afc1464079800608640b4832704e20e541a9835b059e00442e28e83035e411423f80eb006e2c8c75a815b2821016e001814501e5015602d8afb00f22bbc3f787f50fe62be45798af7213e205425f805480f3016c57d82190fd205a40b283270652015457b87f1097e2bca02dc2190fd2016c036c039035d016e10c87e9096a016c577819902d20c9c02a405b800612e4579847d0ffa1fec57b824d15f1015654c8adb00ae2bc201cc21901761f741da86c50b4a024a015c5bd069900a6001818a8043012405c907b2839006617882fd04d9005e3f68c248007005c00d8019028a00e4010808700b60224014818102fe05e401393a5107e20dc42c802b1f86360c75f8f0100ca08dca9795e10102115426e8fb90006029c97785130f6100ae01c805b003205140148181004e4e94420886f107e216441b8843110e05e40bf834707c600ac11b81ff041a082402a8115017a2694740405580421d740e683f51de2063c0c98d511a9a3aac14e88972a5e00b639592e88057016c1f18039003205140148181004e4e94420886f107e216441b817902fe021c0108219002e039403c8ebb1dfa1d740e685bb2a5e3e4c0c68fb509ba012404a9757295500a60368087078a016c01c80210032051423d80170a92009c9d289df108620ec41f8841110e231441b88bd10de00a46be8055022a163c0b98f0100fe3e5c801803d243e4ad40d384dd0bae3ee401592ef0b7e0304016407f810e00a400c81450072016c04483c5002e01b401389df274a210c443883f106e21044378fc300aa163c0b98f011b063d6441d801b0092020422a8fc500fe0c2c02892e3131e175c7dc8207013901563ae83f51f2d00a601c8019028a01b401393a5108221bc41f8837010e0f14044847b002e00a43ae81d5039a16ec0c680551f6a3e4ca55808105da01ccb7740558072) (ReplayFast.packedGroup 6 0x84025828f267900860008345277e20fc42c883702c60094a8a84e52166045402583b7000a028c3948059059a08244458d81112d007e00180011f61002e001800100320d141e2800b003e3f347628d8b1b1a056c1e18fcf0cd20454ad580f91f39007e00097311d7d002e0008019004a0d141e2868300160084b9893bf0b72148c24b8cdd107621044d084e320520c3400f8ecd0ee219b4093894f08d500861e2800100063b14871883b1ff24caca3d8f06803f000403183fd249e4bfc7664019800200447bc400f8876009a006c9d1004500063f4800f078a000c0148069001a1fa400787c7043211f4138835120fa007c000812b0042210c45580191ea205b41199481066200c42ad818d0a42114c69281288033000c0008021108240a4014800d0fd2003c3e3821908fa0d4491d907d00d21e3c00c90be8003000c00f8fa90006003400787e90f8e1b74001802b001e0034014800100d21e3c7ad82650466204442188ab11ba0dcc4008331057e3f22015c003001e1fa4006812b0f8d00869b68028803f000c00687e9001e007c3e34001800200ac26180208057003c03740218006003400787e904321f1c23e83510f8a1cb4848827103e600ac001800f00021fa400682190f8e11f41a886290f8a1cb4138801112aa1b4435084c50c9e008419e810306c500ae5ee8bdf0c6e2f62014c0830001007e23e82848033000c0a28db7187a00bc8bb400f8482000c014800d0fd2003c39c802a801f000c01980190052003400087e9272a56a46c983c30b2a07bc00780370072007c9d69593067611d404581428073000c0dc80030032000400687e90052364c2ca8033272a0f0c01b95a9098a0df400f4037801a1fa484c82e720d500ce0018029001a1fa439a802b9b261f0200cc003005200643f4800d01122f441c883950432004400d814f06ca00ac01982db282d00ce9ca81e9177a0252015c001001a0dfc1ca808b044d00a6006896f0dba00a434d800c8053000412b84c5001a1eec3f489670da200849a3947b003d008623e801b043200343f4874f213241ac030805b13aa521a00fc003000202640c28e7d17550066001800d0fd227ea00bc4db2c3900363f480170032053c138800d064a0d94085808c802f005c00f80010132017200bc029003e000402480ad07c600842de800d002e00cc04c8011098a1b748208c2f02ce113402640298002012405683e3004216f41554017803e000402480ad07c602640088041002d007e02480ad07c6008400f800d040e1fa401c936d0056210c41f8887106e017cb0e807300523ac414c82970462097411395a9265203c4027402980e600a410c800d0fd201ac02780370dba016a039c05f0092008400682070da24db441f88372c3a02b401c8f9280bf003402f8049015a081c01c80111eea01ae006802126da210c46e8887009202b4103803907c616f4019806b000202e43f480f1040e131486985eb052e30bc616871703ee1ab4316861080d71d543e6880280bf0124056800d040e00e401482190fd2013c02f803700b61b74033405f809202b40068207007200443b94021804201260148001043200343f4804900be013c03082830512038a030c7df05ce00da02fc0b90cc60cf2010c0ad07c6008400bc0330052000400d8219001a1fa426284c3002e3094614874f0fee309c196865f02fa0acc02d8355017e0c62019c0290002086400687e9098a130c36e86d1002e016c01b402180220004056800d040e02640108039006600a410c87e90da21b7402d8037009e0cb40be903e80b70be4175821c807308dc0ff402180060082019c00300fd00863e98dda803f000c00f80010fd202640c48db7010e0f14000800d0fd22e845d487f7174e03c405c90d30cbe130c5d18ba50e6200843168b9f0071007e00180330372007a019c003003e003400087e900b6004404c84c100be04bc994815d009e02e467a80d5250a0cf408380330849016e25d8000803f007c014c4bd0001007e001801f06fa00043f4809902a6017a00fc01f001a00043f48219097a038c3ef82f905d61b5410e401f801a1fa4a7e809a801b00a40068001003e016c0308bfd0ffa13145f9406180021fe43fd8bcc80b700340008bdf17c21fdc2628bda803f0004262800303e60034014804f00021fa410c8099097a01ac53a96f100c200dc99482fb05d606ac1ff82e70242004c1138251045e0acc0cd8135003e09044ca8186809f0004262809a8053000426184c50fd20d94138800d0126013c7f1805b00e600a2049c001097a08643f483c7024600da039c05700e501e69b6883f117a09ac00e84df03a60212039c07316ea1fdc5b940738fda1fc45b8405b92ee015c09840419bc211246f7403182c609a2014c0290fda1fdc62a402998a61fc462b4021975e2e743fd8bac801b000c00087e904320264043928500e601e4049809d004200c40a78365065200a41518fe307821d9cb5c809505da472c37e87170e5e004c00685170c4e03b41178227023e11d402d8b8f17822edc5dd8b7f177e2e545dc8bb30ede132435682ba80631fa40398093013a021c00d82190e9a00c419780cf023a0bec17f804080431fa40398093013a4a141b4802102ad027683c82bf2739024e0008073010e08643f480ff012600c425e83d281270ca420740318062))) (q (ReplayFast.packedGroup 5 0x2c3d4400d8022032c119844d00d200ac0ac400980023f0a002c005001a008403d83db00f61b8c36f97590086002401189df03e601ec008914f108620fc4438837052600d412e82e301c1001600295b32b52279c1e182b7001a011c01086df02f61b8c001865b001a0084002801104320f5410e96f70656265400980af011e1704012845903e2169c411801500f900960068011067a038458b8aa0801b00840488099004e0084002801107b6003479e80110dbe56a41e18f750bae01440da400d80060264013800500420f6c0128029005600b47a781630dc6001c0069758805b0264013800500420f6c01280290056006c001802f05ba56a4ad98d9313ce175c0c894d9131a06dc0598006805708dc01585d72eb2000c36f8f931f5a0f0c15b816328620cf2015c01b2b520fe47aa40298006026401383db000a00a400b83932c4e3d3a014c0770041009600181c11ac2077468e844902c6005c16e813f2569008601080011b05008600183c50042095c23e800505ba00bc00d821907aa00940158ce306ae01d40fd83f92b660d7c01485f10c06151c03880ed008a532a015c021000a01b41e24025804200140128029803601d44b983f8804b000c0089045004a01540104025804211f400283c500220f540b895892b02092c34a8452804300141e282dd02f60084013800f803200040018fb1000200949b5883f1f2e22f40074021800a0f14014802103e100a600283c502f60044014833d08aa009c0018001067a111416e802f2b5256cc2eb96f7021a16c40d180ea805300141e28021856e0f0c1e2400f803a005c09f80848017000c15780b11b3a279c4ad400580161b8c02180270046003c008800b003a0014010936b107e20dc12a8f688043000c00e8f6b042209dc7be86cf1efd0016001801d004607cc00780fb07ae0f6c1f0801100862df40108ea31a7e350408a918f107e20dc42c8059000a50e41ac802d0095008600780110016008436f8f748043000c008800f00862df400e936b107e216401481df004100a6a8a8cc48043000c00780fb046e008c150825d05da06340f9801d26d620fc41b845f085600440218b7d004228f41eb83e10076075a010c001046e0a840f9801d26d620fc41b845f108221bc421882b110e211441d806307ae0f8405a866900a209843cf87950bb219ec44b890711f220b449f84010a4a0af4af788990d5e014a007c0230086002c00786df000611342b880b11c0a4cc46da400f8006113406580430022003c04b8159055d003e36f800b8016003c1e2400b800200641a2800b003e4efc41f8859106e058c01283d707b60f8409d84e5022a) (q (ReplayFast.packedGroup 4 0x14056400b80160244018400b800e002c436883d229e051a005c007001608dc0a3400b803e02040048007003a453c0b18843110e002c006803300ae0974176818d00561b8c003914f1086248400480150026006200ec02708aa026423f82030dc60074172401f800a051a009d3e10a9e4f42004c043004e007c00480cb0025007e0048005800e001401140098dc6007a003c009000e0532002c005007d000600080648007000c00080de806b00047dc4033800a0fd2018c001068900be0028372805b000c0c4402b800a0742014c0011b4500960008f588043001451f401d8006171200dc0051751005e00187c6802300440008f8a802b00047e2401380060962006c0050529002e0028298800f0024005801b00060004006801d0012004c9df883f117a070400a86dd000e4cc420b8ebf0bae0fe200ac6df0011004e004800100221b7c7bc400d801200349b6883f106e083c08c400d8012002e00080030dbe3ec2004c0031f5a00040028147001210ac0568067007a0ff400e8063002e4efc1038209041a20ec41f88c5047e20dc45e875d0b32487c04280e50a161d2c07b8fc30bae505403c816314be0b2416e8fb512063d542e088eb05720d0445083331df90026004800100461b8c7e14009800a000c0fa814700ce0a94004800d055e) (ReplayFast.packedGroup 2 0x580ad000e051c8a7883f0012000c41b800500010026002801880070034007800b015a001c0a3914f108622ac490883b046e018c3418043000a0024b808025002e4f44010816d2a12006c017802d06620c7c15f8035000600440148078801f0014138800d800a051c16e800b001d001637181470016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36746 : (runProg 6 (evenMask 217) (s36746,get4 s36746 0) p36746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h38 h44 h80 h82 h85 h104 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3288 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),Z4380,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5417,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2584,Z7022,Z2584,Z2584⟩⟩,⟨⟨(R Z322 u8 8),Z3545,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1193,Z4684,Z1193,Z1193⟩,⟨(R u101 Z1936 101),(R (R Z6076 u44 44) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7181 u44 44) u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3757,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1391 91),(R Z4836 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2165 u108 108),(R (R Z6465 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2935 121),(R (R Z7382 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z717,(R Z4028 u8 8),Z717,Z717⟩,⟨Z1531,Z5082,Z1531,Z1531⟩,⟨Z2381,(R (R Z6651 u44 44) u108 108),Z2381,Z2381⟩,⟨(R u121 Z3138 121),Z7758,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u120 Z3310 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u85 Z1072 85),Z4472,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1759,Z5671,Z1759,Z1759⟩,⟨Z2642,(R (R Z7046 u44 44) u108 108),Z2642,Z2642⟩⟩,⟨⟨Z406,Z3579,Z406,Z406⟩,⟨(R u120 Z1234 120),(R Z4741 u8 8),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6128,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 Z2794 120),(R (R Z7250 u44 44) u108 108),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z3816,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1423 91),(R Z4869 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2276,Z6510,Z2276,Z2276⟩,⟨(R u57 Z2951 57),Z7657,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z761,Z4112,Z761,Z761⟩,⟨Z1547,Z5141,Z1547,Z1547⟩,⟨Z2418,Z6710,Z2418,Z2418⟩,⟨Z3178,Z7791,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3376,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z4548,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z1815,Z5767,Z1815,Z1815⟩,⟨(R Z2672 u56 56),Z7114,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z475,Z3639,Z475,Z475⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4761 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u104 Z2055 104),Z6189,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u120 Z2839 120),Z7279,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R Z669 u69 69),Z3859,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1487 85),Z4910,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2317 101),Z6547,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2998,Z7693,Z2998,Z2998⟩⟩,⟨⟨(R u16 Z784 16),Z4192,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1580 91),Z5177,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u104 Z2469 104),Z6927,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3205,(R (R Z7830 u44 44) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R u4 Z167 4) u8 8),Z3441,(R (R u4 Z167 4) u8 8),(R (R u4 Z167 4) u8 8)⟩,⟨Z1155,Z4620,Z1155,Z1155⟩,⟨(R u37 Z1885 37),Z5852,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2692 120),(R (R Z7152 u44 44) u108 108),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z500,Z3712,Z500,Z500⟩,⟨Z1352,(R Z4793 u8 8),Z1352,Z1352⟩,⟨Z2124,Z6249,Z2124,Z2124⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7350,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u16 Z685 16),Z3887,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1513,Z5010,Z1513,Z1513⟩,⟨Z2356,(R (R Z6632 u44 44) u108 108),Z2356,Z2356⟩,⟨Z3091,Z7723,Z3091,Z3091⟩⟩,⟨⟨(R u82 Z925 82),Z4288,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u16 Z1623 16),Z5371,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2555,Z6998,Z2555,Z2555⟩,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3292 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z995 4),Z4412,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5457,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2588,Z7026,Z2588,Z2588⟩⟩,⟨⟨Z332,Z3551,Z332,Z332⟩,⟨Z1202,Z4704,Z1202,Z1202⟩,⟨(R u101 Z1940 101),Z6086,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7185,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3780,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),(R Z4850 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2169 u108 108),Z6469,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2939 121),Z7394,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4048 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1535,Z5089,Z1535,Z1535⟩,⟨Z2389,Z6666,Z2389,Z2389⟩,⟨(R u121 Z3149 121),Z7767,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3322,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4492,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1763,Z5715,Z1763,Z1763⟩,⟨Z2647,Z7051,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z421 1),Z3602,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u120 Z1240 120),(R Z4746 u8 8),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u101 Z1998 101),(R (R Z6141 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2819,Z7256,Z2819,Z2819⟩⟩,⟨⟨Z639,Z3822,Z639,Z639⟩,⟨(R u91 Z1427 91),(R Z4878 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2285 37),Z6518,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2955 57),(R (R Z7670 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z768,Z4128,Z768,Z768⟩,⟨Z1552,Z5146,Z1552,Z1552⟩,⟨Z2429,Z6906,Z2429,Z2429⟩,⟨Z3184,(R (R Z7818 u44 44) u108 108),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3384,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1130 85),Z4564,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u4 Z1822 4),Z5774,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,(R (R Z7121 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z482,Z3645,Z482,Z482⟩,⟨Z1307,(R Z4766 u8 8),Z1307,Z1307⟩,⟨(R u57 Z2067 57),Z6196,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2847,Z7289,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z673 16),Z3864,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1501,Z4915,Z1501,Z1501⟩,⟨Z2329,Z6564,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7698 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z793 16),Z4220,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1590 91),Z5190,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),Z6972,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3209,Z7838,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z247,Z3463,Z247,Z247⟩,⟨Z1168,Z4640,Z1168,Z1168⟩,⟨(R u101 Z1892 101),Z5910,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2703 37),(R (R Z7156 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z507,Z3722,Z507,Z507⟩,⟨(R u91 Z1378 91),(R Z4798 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2138 u44 44),(R (R Z6266 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u120 Z2907 120),Z7357,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z689,(R Z3980 u8 8),Z689,Z689⟩,⟨Z1517,Z5027,Z1517,Z1517⟩,⟨Z2362,(R (R Z6637 u44 44) u108 108),Z2362,Z2362⟩,⟨(R Z3102 u108 108),(R (R Z7734 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4308,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1643,Z5379,Z1643,Z1643⟩,⟨Z2568,Z7003,Z2568,Z2568⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3299 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1011 u18 18),Z4432,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1728,Z5550,Z1728,Z1728⟩,⟨Z2616,Z7033,Z2616,Z2616⟩⟩,⟨⟨(R Z349 u69 69),Z3568,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1222 u8 8),Z4732,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z1970 37),Z6098,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7232,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z565,Z3787,Z565,Z565⟩,⟨(R u27 Z1399 27),(R Z4857 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2195 u44 44),Z6486,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2943 121),(R (R Z7645 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4068,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1539,Z5115,Z1539,Z1539⟩,⟨Z2401,Z6682,Z2401,Z2401⟩,⟨Z3160,(R (R Z7778 u44 44) u108 108),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3341,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z4516,Z1095,Z1095⟩,⟨Z1787,Z5735,Z1787,Z1787⟩,⟨Z2655,Z7058,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z437 65),Z3615,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u120 Z1245 120),(R Z4751 u8 8),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z6154,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R Z2827 u56 56),Z7262,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z647,Z3833,Z647,Z647⟩,⟨Z1447,(R Z4887 u8 8),Z1447,Z1447⟩,⟨(R u37 Z2294 37),Z6526,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2975 121),Z7674,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4148,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1559 27),Z5156,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2433,Z6911,Z2433,Z2433⟩,⟨Z3194,(R (R Z7822 u44 44) u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3390,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1135,Z4584,Z1135,Z1135⟩,⟨(R u104 Z1845 104),Z5782,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2682,(R (R Z7130 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z488,Z3661,Z488,Z488⟩,⟨(R Z1331 u18 18),(R Z4773 u8 8),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u121 Z2096 121),(R (R Z6208 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7337,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z677,Z3874,Z677,Z677⟩,⟨Z1505,Z4930,Z1505,Z1505⟩,⟨Z2342,(R (R Z6575 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7713 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4244,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1597 91),Z5261,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2519 121),(R (R Z6985 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3231,Z7845,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3477,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1177 85),Z4653,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1898 101),Z6054,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2729 101),Z7162,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z511,Z3745,Z511,Z511⟩,⟨(R u91 Z1382 91),(R Z4803 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2148,Z6277,Z2148,Z2148⟩,⟨(R u57 Z2924 57),(R (R Z7363 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z703,(R Z3996 u8 8),Z703,Z703⟩,⟨Z1523,Z5054,Z1523,Z1523⟩,⟨Z2369,(R (R Z6642 u44 44) u108 108),Z2369,Z2369⟩,⟨(R u57 Z3110 57),(R (R Z7749 u44 44) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u27 Z938 27),Z4328,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1654,Z5400,Z1654,Z1654⟩,⟨(R u82 Z2574 82),Z7007,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3270⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u120 Z3304 120),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u82 Z1028 82),Z4452,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z1737 u38 38),Z5602,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2626,Z7041,Z2626,Z2626⟩⟩,⟨⟨(R u104 Z383 104),Z3574,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4736 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1974 37),Z6122,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2788,(R (R Z7241 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),Z3810,(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨(R u27 Z1403 27),(R Z4863 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2219 u108 108),(R (R Z6505 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),Z7650,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z732 16),Z4088,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1543,Z5127,Z1543,Z1543⟩,⟨Z2409,Z6700,Z2409,Z2409⟩,⟨Z3172,Z7784,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3359,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,Z4532,Z1115,Z1115⟩,⟨Z1811,Z5751,Z1811,Z1811⟩,⟨Z2662,Z7064,Z2662,Z2662⟩⟩,⟨⟨Z455,Z3632,Z455,Z455⟩,⟨Z1254,(R Z4755 u8 8),Z1254,Z1254⟩,⟨(R u120 (R u104 Z2051 104) 120),Z6169,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u120 Z2833 120),(R (R Z7274 u44 44) u108 108),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z660,Z3840,Z660,Z660⟩,⟨(R u85 Z1475 85),(R Z4902 u8 8),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2310 101),(R (R Z6542 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2979 121),Z7685,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4168,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1566 27),Z5172,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u16 Z2439 16),Z6922,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3201,(R (R Z7826 u44 44) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3415,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨(R u82 Z1140 82),Z4600,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5842,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2687,(R (R Z7138 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨Z495,Z3668,Z495,Z495⟩,⟨(R u82 Z1347 82),(R Z4783 u8 8),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u121 Z2109 121),Z6224,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7344,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z681,Z3880,Z681,Z681⟩,⟨Z1509,Z4970,Z1509,Z1509⟩,⟨(R Z2351 u38 38),Z6592,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3074,(R (R Z7717 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u82 Z920 82),Z4264,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u16 Z1618 16),Z5363,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2542,(R (R Z6994 u44 44) u108 108),Z2542,Z2542⟩,Z3240⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3508,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1186 85),Z4669,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z6068,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u101 Z2738 101),Z7171,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z524 27),Z3750,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1387 91),(R Z4811 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2161,Z6454,Z2161,Z2161⟩,⟨(R u121 Z2931 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z707,(R Z4012 u8 8),Z707,Z707⟩,⟨Z1527,Z5066,Z1527,Z1527⟩,⟨Z2377,(R (R Z6647 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u57 Z3123 57),(R (R Z7753 u44 44) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u91 Z967 91),Z4352,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1658 u80 80),Z5405,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u82 Z2580 82),(R (R Z7018 u44 44) u108 108),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3289 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),Z4384,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5431,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u82 Z2585 82),Z7023,(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨(R Z323 u8 8),Z3546,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1194,Z4688,Z1194,Z1194⟩,⟨(R u101 Z1937 101),Z6078,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2753,Z7182,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z548 91),Z3763,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1392 91),(R Z4838 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2166 u108 108),(R (R Z6466 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2936 121),Z7384,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4032 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1532,Z5083,Z1532,Z1532⟩,⟨Z2382,(R (R Z6652 u44 44) u108 108),Z2382,Z2382⟩,⟨(R u121 Z3142 121),Z7759,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3313,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1077 85),Z4476,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1760,Z5691,Z1760,Z1760⟩,⟨Z2644,Z7047,Z2644,Z2644⟩⟩,⟨⟨(R u1 Z408 1),Z3589,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1235,(R Z4742 u8 8),Z1235,Z1235⟩,⟨(R u101 Z1995 101),Z6130,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2796,Z7251,Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z3817,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1424 91),(R Z4874 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2278 37),Z6512,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2952 57),(R (R Z7667 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z764,Z4116,Z764,Z764⟩,⟨Z1548,Z5142,Z1548,Z1548⟩,⟨Z2421,Z6711,Z2421,Z2421⟩,⟨Z3180,Z7793,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3378,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R u82 Z1127 82) 85),Z4552,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨Z1817,Z5771,Z1817,Z1817⟩,⟨(R u120 Z2674 120),Z7115,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z478,Z3641,Z478,Z478⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4762 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u120 (R u104 Z2056 104) 120),Z6190,(R u120 (R u104 Z2056 104) 120),(R u120 (R u104 Z2056 104) 120)⟩,⟨(R u120 Z2840 120),Z7280,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R Z670 u69 69),Z3860,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1493 85),Z4911,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2320 101),Z6554,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2999,Z7694,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z787 16),Z4204,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1584 91),Z5178,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u104 Z2475 104),Z6928,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3206,(R (R Z7831 u44 44) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3443,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1157,Z4624,Z1157,Z1157⟩,⟨(R (R u37 Z1888 37) u38 38),Z5854,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2693,(R (R Z7153 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨Z501,Z3713,Z501,Z501⟩,⟨(R u82 Z1353 82),(R Z4794 u8 8),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2134,Z6250,Z2134,Z2134⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7351,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u16 Z686 16),Z3888,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1514,Z5011,Z1514,Z1514⟩,⟨Z2358,(R (R Z6633 u44 44) u108 108),Z2358,Z2358⟩,⟨(R Z3099 u108 108),Z7724,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u82 Z927 82),Z4292,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u16 Z1626 16),Z5372,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2558,Z6999,Z2558,Z2558⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3293,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z999 4),Z4416,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5461,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2594,Z7027,Z2594,Z2594⟩⟩,⟨⟨Z334,Z3563,Z334,Z334⟩,⟨Z1203,Z4708,Z1203,Z1203⟩,⟨(R u101 Z1941 101),Z6088,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7187,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3783,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),(R Z4852 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2170,Z6477,Z2170,Z2170⟩,⟨(R u121 Z2940 121),Z7633,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4052,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1536,Z5090,Z1536,Z1536⟩,⟨Z2392,Z6669,Z2392,Z2392⟩,⟨(R u121 Z3150 121),Z7768,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3326,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4504,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1765,Z5716,Z1765,Z1765⟩,⟨Z2649,Z7052,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z424 1),Z3603,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1241,(R Z4748 u8 8),Z1241,Z1241⟩,⟨(R u101 Z1999 101),(R (R Z6142 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2821,(R (R Z7258 u44 44) u108 108),Z2821,Z2821⟩⟩,⟨⟨Z640,Z3823,Z640,Z640⟩,⟨(R u91 Z1428 91),(R Z4882 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2287 37),Z6520,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2956 57),(R (R Z7671 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z770,Z4132,Z770,Z770⟩,⟨Z1553,Z5147,Z1553,Z1553⟩,⟨Z2430,Z6907,Z2430,Z2430⟩,⟨Z3187,(R (R Z7819 u44 44) u108 108),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3385,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1131 85),Z4568,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u4 Z1828 4),Z5776,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2678 120),Z7122,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z484,Z3649,Z484,Z484⟩,⟨Z1323,(R Z4767 u8 8),Z1323,Z1323⟩,⟨(R u57 Z2074 57),(R (R Z6205 u44 44) u108 108),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2858,Z7291,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z674 16),Z3866,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1502,Z4920,Z1502,Z1502⟩,⟨Z2330,Z6566,Z2330,Z2330⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7699,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z796 16),Z4224,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1591 91),Z5191,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2493 57),(R (R Z6975 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3210,Z7839,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3469,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1174 u21 21),Z4644,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1894 101),(R (R Z5927 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2708 37),(R (R Z7157 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z508,Z3724,Z508,Z508⟩,⟨(R u91 Z1379 91),(R Z4800 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2139 u44 44),(R (R Z6267 u44 44) u108 108),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 Z2915 57),Z7358,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z690,(R Z3984 u8 8),Z690,Z690⟩,⟨Z1518,Z5039,Z1518,Z1518⟩,⟨Z2366,(R (R Z6638 u44 44) u108 108),Z2366,Z2366⟩,⟨(R Z3103 u108 108),Z7735,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4312,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1645,Z5381,Z1645,Z1645⟩,⟨Z2570,Z7004,Z2570,Z2570⟩,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3301 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1016 82),Z4436,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1733 u38 38),Z5587,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2618,Z7035,Z2618,Z2618⟩⟩,⟨⟨(R Z350 u69 69),Z3569,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4733 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z1971 37),Z6102,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2780 120),Z7234,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),Z3789,(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u27 Z1400 27),(R Z4858 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2207,Z6489,Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z7646,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z727 16),Z4072,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1540,Z5116,Z1540,Z1540⟩,⟨Z2403,Z6690,Z2403,Z2403⟩,⟨Z3161,(R (R Z7779 u44 44) u108 108),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3351,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1109,Z4520,Z1109,Z1109⟩,⟨Z1788,Z5736,Z1788,Z1788⟩,⟨Z2656,Z7059,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z441 65),Z3616,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u120 Z1246 120),(R Z4752 u8 8),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u120 (R u104 Z2047 104) 120),Z6158,(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,⟨(R Z2828 u56 56),Z7264,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z654,Z3835,Z654,Z654⟩,⟨Z1450,(R Z4888 u8 8),Z1450,Z1450⟩,⟨(R u37 Z2296 37),Z6528,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2976 121),Z7675,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4152,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1560 27),Z5158,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,Z6913,Z2434,Z2434⟩,⟨Z3196,(R (R Z7823 u44 44) u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3408,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1137,Z4588,Z1137,Z1137⟩,⟨Z1847,Z5786,Z1847,Z1847⟩,⟨(R u120 Z2684 120),Z7133,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z489,Z3663,Z489,Z489⟩,⟨(R u82 Z1344 82),(R Z4774 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u121 Z2100 121),Z6209,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2890 120),Z7339,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z678,Z3875,Z678,Z678⟩,⟨Z1506,Z4955,Z1506,Z1506⟩,⟨Z2345,(R (R Z6576 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7714 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4248,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1598 91),Z5269,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),Z6986,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3232,Z7850,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z287,Z3479,Z287,Z287⟩,⟨(R u85 Z1178 85),Z4656,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1899 101),Z6060,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2732 101),Z7163,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z512,Z3746,Z512,Z512⟩,⟨(R u91 Z1383 91),(R Z4806 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2150,Z6278,Z2150,Z2150⟩,⟨(R u57 Z2926 57),Z7364,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z704,(R Z4000 u8 8),Z704,Z704⟩,⟨Z1524,Z5055,Z1524,Z1524⟩,⟨Z2371,(R (R Z6644 u44 44) u108 108),Z2371,Z2371⟩,⟨(R u57 Z3111 57),(R (R Z7750 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u27 Z941 27),Z4332,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1655 u80 80),Z5401,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u82 Z2577 82),Z7008,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3271⟩⟩⟩,⟨⟨⟨⟨Z35,(R u120 Z3305 120),Z35,Z35⟩,⟨(R u82 Z1030 82),Z4460,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1752,Z5616,Z1752,Z1752⟩,⟨Z2630,Z7042,Z2630,Z2630⟩⟩,⟨⟨(R u104 Z389 104),Z3575,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u120 Z1231 120),(R Z4738 u8 8),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6125,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u120 Z2790 120),Z7242,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3811,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u27 Z1404 27),(R Z4865 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2220 u108 108),(R (R Z6506 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2948 57),(R (R Z7653 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z733 16),Z4096,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1544,Z5136,Z1544,Z1544⟩,⟨Z2412,Z6702,Z2412,Z2412⟩,⟨Z3173,Z7785,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3372,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z4536,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z1812,Z5752,Z1812,Z1812⟩,⟨Z2663,Z7108,Z2663,Z2663⟩⟩,⟨⟨Z459,Z3633,Z459,Z459⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4757 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u104 Z2052 104),Z6171,(R u104 Z2052 104),(R u104 Z2052 104)⟩,⟨(R u120 Z2834 120),(R (R Z7275 u44 44) u108 108),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z665 u69 69),Z3841,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1481 85),(R Z4903 u8 8),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2311 101),(R (R Z6543 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2980 121),Z7688,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4180,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1570 27),Z5173,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u16 Z2445 16),Z6923,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3202,(R (R Z7827 u44 44) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z3417,(R (R u4 Z163 4) u8 8),(R (R u4 Z163 4) u8 8)⟩,⟨Z1141,Z4604,Z1141,Z1141⟩,⟨(R u37 Z1879 37),Z5846,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2688,Z7140,Z2688,Z2688⟩⟩,⟨⟨Z496,Z3670,Z496,Z496⟩,⟨(R u82 Z1348 82),(R Z4784 u8 8),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2112,Z6229,Z2112,Z2112⟩,⟨(R u120 (R u104 Z2895 104) 120),(R (R Z7346 u44 44) u108 108),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u16 Z682 16),Z3881,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1510,Z5002,Z1510,Z1510⟩,⟨(R Z2353 u38 38),Z6594,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3075 u44 44),Z7719,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u82 Z921 82),Z4272,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u16 Z1620 16),Z5366,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2544,Z6995,Z2544,Z2544⟩,Z3241⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3509,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1187 85),Z4671,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R Z6073 u44 44) u108 108),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u101 Z2740 101),Z7176,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3752,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),(R Z4812 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2162,Z6457,Z2162,Z2162⟩,⟨(R u121 Z2932 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z714,(R Z4016 u8 8),Z714,Z714⟩,⟨Z1528,Z5071,Z1528,Z1528⟩,⟨Z2378,(R (R Z6648 u44 44) u108 108),Z2378,Z2378⟩,⟨(R u121 Z3132 121),Z7755,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z970 91),Z4360,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1659,Z5409,Z1659,Z1659⟩,⟨Z2581,(R (R Z7019 u44 44) u108 108),Z2581,Z2581⟩,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3290 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z985 u81 81),Z4388,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5432,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u82 Z2586 82),Z7024,(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨(R Z324 u8 8),Z3547,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1199,Z4692,Z1199,Z1199⟩,⟨(R u101 Z1938 101),Z6080,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2758,Z7183,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z550 91),Z3775,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),(R Z4847 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2167 u108 108),(R (R Z6467 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2937 121),Z7385,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4040 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1533,Z5085,Z1533,Z1533⟩,⟨Z2386,Z6657,Z2386,Z2386⟩,⟨(R u121 Z3143 121),Z7765,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1083 85),Z4480,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1761,Z5710,Z1761,Z1761⟩,⟨Z2645,Z7049,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z411 1),Z3591,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u120 Z1236 120),(R Z4744 u8 8),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u101 Z1996 101),Z6132,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2804,Z7253,Z2804,Z2804⟩⟩,⟨⟨Z618,Z3818,Z618,Z618⟩,⟨(R u91 Z1425 91),(R Z4875 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2281 37),Z6513,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2953 57),(R (R Z7668 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z765,Z4120,Z765,Z765⟩,⟨Z1549,Z5143,Z1549,Z1549⟩,⟨Z2424,Z6712,Z2424,Z2424⟩,⟨Z3181,Z7795,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3380,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z4556,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z1818,Z5772,Z1818,Z1818⟩,⟨Z2675,Z7118,Z2675,Z2675⟩⟩,⟨⟨Z480,Z3642,Z480,Z480⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4763 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u120 (R u104 Z2057 104) 120),Z6193,(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,⟨(R u120 Z2841 120),Z7282,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z671,Z3861,Z671,Z671⟩,⟨Z1496,Z4912,Z1496,Z1496⟩,⟨(R u101 Z2322 101),Z6556,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7695,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z789 16),Z4212,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1585 91),Z5180,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6930,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3207,(R (R Z7832 u44 44) u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3446,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1158,Z4628,Z1158,Z1158⟩,⟨(R u101 Z1890 101),Z5872,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2697,(R (R Z7154 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨Z504,Z3716,Z504,Z504⟩,⟨Z1356,(R Z4796 u8 8),Z1356,Z1356⟩,⟨Z2135,Z6254,Z2135,Z2135⟩,⟨(R u120 (R u104 Z2904 104) 120),(R (R Z7355 u44 44) u108 108),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u16 Z687 16),Z3891,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1515,Z5014,Z1515,Z1515⟩,⟨Z2359,(R (R Z6634 u44 44) u108 108),Z2359,Z2359⟩,⟨Z3100,Z7725,Z3100,Z3100⟩⟩,⟨⟨(R u82 Z929 82),Z4296,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1628,Z5376,Z1628,Z1628⟩,⟨(R Z2563 u18 18),Z7000,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3294,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u4 Z1006 4),Z4424,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨Z2600,Z7029,Z2600,Z2600⟩⟩,⟨⟨Z343,Z3564,Z343,Z343⟩,⟨Z1206,Z4724,Z1206,Z1206⟩,⟨Z1958,Z6090,Z1958,Z1958⟩,⟨(R (R Z2777 u38 38) u56 56),Z7228,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3784,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),(R Z4854 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2181,Z6478,Z2181,Z2181⟩,⟨(R u121 Z2941 121),(R (R Z7636 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z724,Z4060,Z724,Z724⟩,⟨Z1537,Z5091,Z1537,Z1537⟩,⟨Z2394,Z6671,Z2394,Z2394⟩,⟨Z3155,(R (R Z7776 u44 44) u108 108),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4508,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1773,Z5732,Z1773,Z1773⟩,⟨Z2650,Z7056,Z2650,Z2650⟩⟩,⟨⟨Z429,Z3604,Z429,Z429⟩,⟨(R u120 Z1242 120),(R Z4749 u8 8),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u101 Z2000 101),(R (R Z6144 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2824,Z7259,Z2824,Z2824⟩⟩,⟨⟨Z642,Z3824,Z642,Z642⟩,⟨(R u91 Z1429 91),(R Z4884 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2290 37),Z6524,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2973 121),(R (R Z7672 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4140,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1554 27),Z5150,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2431,Z6908,Z2431,Z2431⟩,⟨Z3192,(R (R Z7820 u44 44) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3386,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1132 82),Z4572,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u4 Z1834 4),Z5778,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2679 120),Z7124,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z485,Z3651,Z485,Z485⟩,⟨(R Z1329 u18 18),(R Z4768 u8 8),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2086,(R (R Z6206 u44 44) u108 108),Z2086,Z2086⟩,⟨(R u120 Z2886 120),Z7292,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u16 Z675 16),Z3868,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1503,Z4926,Z1503,Z1503⟩,⟨Z2332,(R (R Z6573 u44 44) u108 108),Z2332,Z2332⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7701,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4228,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1592 91),Z5192,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2497 57),Z6976,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3211,Z7841,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3470,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1175 85),Z4648,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1895 101),Z6030,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2712 37),Z7159,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z509,Z3742,Z509,Z509⟩,⟨(R u91 Z1380 91),(R Z4801 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2140 u44 44),(R (R Z6268 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2917 57),Z7359,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z691,(R Z3988 u8 8),Z691,Z691⟩,⟨Z1519,Z5040,Z1519,Z1519⟩,⟨Z2367,(R (R Z6639 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3105,Z7737,Z3105,Z3105⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4320,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1650,Z5383,Z1650,Z1650⟩,⟨(R u82 Z2571 82),Z7005,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3302,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1019 82),Z4444,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z1734 u38 38),Z5591,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2619,Z7036,Z2619,Z2619⟩⟩,⟨⟨(R Z352 u69 69),Z3570,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4734 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1972 37),Z6104,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2781 120),Z7235,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),Z3792,(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨(R u27 Z1401 27),(R Z4860 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2214,Z6494,Z2214,Z2214⟩,⟨(R u121 Z2945 121),Z7648,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4080,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1541,Z5120,Z1541,Z1541⟩,⟨Z2406,Z6694,Z2406,Z2406⟩,⟨Z3166,(R (R Z7780 u44 44) u108 108),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨Z1110,Z4524,Z1110,Z1110⟩,⟨Z1789,Z5737,Z1789,Z1789⟩,⟨Z2657,(R (R Z7061 u44 44) u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z443 65),Z3619,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u120 Z1247 120),(R Z4753 u8 8),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z6162,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R Z2829 u56 56),(R (R Z7272 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z656,Z3837,Z656,Z656⟩,⟨(R Z1469 u21 21),(R Z4897 u8 8),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2304 101),Z6536,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2977 121),Z7676,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4156,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1564 27),Z5164,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,Z6914,Z2435,Z2435⟩,⟨Z3197,(R (R Z7824 u44 44) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3412,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u82 Z1138 82),Z4592,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u104 Z1850 104),Z5787,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u120 Z2685 120),Z7134,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z491,Z3665,Z491,Z491⟩,⟨Z1345,(R Z4776 u8 8),Z1345,Z1345⟩,⟨(R u121 Z2102 121),Z6218,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7340,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z679,Z3876,Z679,Z679⟩,⟨Z1507,Z4957,Z1507,Z1507⟩,⟨Z2348,Z6585,Z2348,Z2348⟩,⟨Z3052,(R (R Z7715 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4252,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1606,Z5270,Z1606,Z1606⟩,⟨(R Z2537 u81 81),Z6988,(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3233,Z7852,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3483,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1180,Z4664,Z1180,Z1180⟩,⟨(R u101 Z1901 101),Z6062,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2734 101),Z7168,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3747,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1384 91),(R Z4807 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2152,Z6449,Z2152,Z2152⟩,⟨(R u57 Z2929 57),Z7369,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z705,(R Z4004 u8 8),Z705,Z705⟩,⟨Z1525,Z5056,Z1525,Z1525⟩,⟨Z2374,(R (R Z6645 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u57 Z3112 57),(R (R Z7751 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z945 27),Z4344,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1656 u80 80),Z5402,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2578,(R (R Z7016 u44 44) u108 108),Z2578,Z2578⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u120 Z3307 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1040 u68 68),Z4464,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1753,Z5636,Z1753,Z1753⟩,⟨Z2632,Z7043,Z2632,Z2632⟩⟩,⟨⟨(R u104 Z395 104),Z3577,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1232,(R Z4739 u8 8),Z1232,Z1232⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6126,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 Z2792 120),Z7244,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z3813,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1421 91),(R Z4866 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2221 u108 108),(R (R Z6508 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2949 57),Z7654,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z739,Z4100,Z739,Z739⟩,⟨Z1545,Z5138,Z1545,Z1545⟩,⟨Z2414,Z6704,Z2414,Z2414⟩,⟨Z3174,Z7786,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3373,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u85 Z1123 85),Z4544,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1813,Z5760,Z1813,Z1813⟩,⟨Z2667,Z7109,Z2667,Z2667⟩⟩,⟨⟨Z471,Z3635,Z471,Z471⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4758 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u120 (R u104 Z2053 104) 120),Z6186,(R u120 (R u104 Z2053 104) 120),(R u120 (R u104 Z2053 104) 120)⟩,⟨(R u120 Z2836 120),(R (R Z7276 u44 44) u108 108),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R Z666 u69 69),Z3854,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1482 85),Z4904,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2313 101),(R (R Z6544 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2981 121),(R (R Z7690 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4184,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1571 27),Z5175,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u16 Z2451 16),(R (R Z6925 u44 44) u108 108),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3203,(R (R Z7828 u44 44) u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u8 8),Z3418,(R (R u4 Z164 4) u8 8),(R (R u4 Z164 4) u8 8)⟩,⟨Z1148,Z4612,Z1148,Z1148⟩,⟨(R u37 Z1880 37),Z5850,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2690 120),Z7141,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z497,Z3706,Z497,Z497⟩,⟨(R u82 Z1350 82),(R Z4788 u8 8),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2117,Z6231,Z2117,Z2117⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7347,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u16 Z683 16),Z3882,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1511,Z5003,Z1511,Z1511⟩,⟨(R Z2354 u38 38),(R (R Z6629 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3076 u44 44),Z7720,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u82 Z922 82),Z4276,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1621,Z5367,Z1621,Z1621⟩,⟨Z2547,Z6996,Z2547,Z2547⟩,Z3257⟩⟩,⟨⟨⟨Z300,Z3512,Z300,Z300⟩,⟨(R u85 Z1188 85),Z4672,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z6074 u44 44) u108 108),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7178,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3754,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1389 91),(R Z4826 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2163,Z6458,Z2163,Z2163⟩,⟨(R u121 Z2933 121),(R (R Z7380 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z715,(R Z4020 u8 8),Z715,Z715⟩,⟨Z1529,Z5079,Z1529,Z1529⟩,⟨Z2379,(R (R Z6649 u44 44) u108 108),Z2379,Z2379⟩,⟨(R u121 Z3136 121),Z7756,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z971 91),Z4364,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5415,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u82 Z2582 82),(R (R Z7020 u44 44) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3291,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z989,Z4400,Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5443,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u82 Z2587 82),Z7025,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨Z331,Z3550,Z331,Z331⟩,⟨Z1201,Z4700,Z1201,Z1201⟩,⟨(R u101 Z1939 101),Z6082,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2771,Z7184,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z554 91),Z3776,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1394,(R Z4849 u8 8),Z1394,Z1394⟩,⟨Z2168,(R (R Z6468 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u121 Z2938 121),Z7387,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4044 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1534,Z5086,Z1534,Z1534⟩,⟨Z2388,Z6658,Z2388,Z2388⟩,⟨(R u121 Z3144 121),Z7766,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4488,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1762,Z5714,Z1762,Z1762⟩,⟨Z2646,Z7050,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z415 1),Z3593,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u120 Z1237 120),(R Z4745 u8 8),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u101 Z1997 101),Z6136,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2806,Z7254,Z2806,Z2806⟩⟩,⟨⟨Z621,Z3820,Z621,Z621⟩,⟨(R u91 Z1426 91),(R Z4876 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2284 37),Z6517,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2954 57),(R (R Z7669 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z766,Z4124,Z766,Z766⟩,⟨Z1550,Z5145,Z1550,Z1550⟩,⟨Z2427,(R (R Z6894 u44 44) u108 108),Z2427,Z2427⟩,⟨Z3182,Z7796,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3382,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1129 85),Z4560,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1821,Z5773,Z1821,Z1821⟩,⟨Z2676,Z7119,Z2676,Z2676⟩⟩,⟨⟨Z481,Z3644,Z481,Z481⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4765 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u104 Z2059 104),Z6194,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2845,Z7288,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z672 16),Z3862,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1500,Z4914,Z1500,Z1500⟩,⟨Z2325,Z6562,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7696,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z790 16),Z4216,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u91 Z1586 91),Z5184,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2488,Z6931,Z2488,Z2488⟩,⟨Z3208,Z7833,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3449,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1167,Z4632,Z1167,Z1167⟩,⟨(R u101 Z1891 101),Z5890,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2700,(R (R Z7155 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z506,Z3718,Z506,Z506⟩,⟨(R u27 Z1377 27),(R Z4797 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2136,(R (R Z6265 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u120 (R u104 Z2905 104) 120),Z7356,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨Z688,(R Z3976 u8 8),Z688,Z688⟩,⟨Z1516,Z5020,Z1516,Z1516⟩,⟨Z2361,(R (R Z6636 u44 44) u108 108),Z2361,Z2361⟩,⟨(R Z3101 u108 108),Z7728,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4304,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1641,Z5377,Z1641,Z1641⟩,⟨(R Z2565 u18 18),(R (R Z7002 u44 44) u108 108),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3295 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z1008 4),Z4428,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1726,Z5472,Z1726,Z1726⟩,⟨Z2606,Z7032,Z2606,Z2606⟩⟩,⟨⟨(R Z348 u69 69),Z3566,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1212,Z4728,Z1212,Z1212⟩,⟨(R u37 Z1969 37),Z6094,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2778 u38 38),(R (R Z7231 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z560,Z3786,Z560,Z560⟩,⟨(R u27 Z1398 27),(R Z4856 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2193 u44 44),Z6482,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2942 121),Z7643,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z725 16),Z4064,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1538,Z5108,Z1538,Z1538⟩,⟨Z2398,Z6674,Z2398,Z2398⟩,⟨Z3158,(R (R Z7777 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3339,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4512,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1786,Z5733,Z1786,Z1786⟩,⟨Z2651,Z7057,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z434 65),Z3613,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 Z1243 120),(R Z4750 u8 8),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u104 Z2042 104),Z6152,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2825,Z7261,Z2825,Z2825⟩⟩,⟨⟨Z643,Z3830,Z643,Z643⟩,⟨(R u91 Z1430 91),(R Z4886 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2291 37),Z6525,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2974 121),Z7673,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4144,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1558 27),Z5155,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2432,(R (R Z6910 u44 44) u108 108),Z2432,Z2432⟩,⟨Z3193,(R (R Z7821 u44 44) u108 108),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3388,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u82 Z1133 82),Z4580,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5780,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u120 Z2680 120),Z7126,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z486,Z3652,Z486,Z486⟩,⟨Z1330,(R Z4769 u8 8),Z1330,Z1330⟩,⟨(R u121 Z2093 121),(R (R Z6207 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2887 120),(R (R Z7336 u44 44) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z676,Z3873,Z676,Z676⟩,⟨Z1504,Z4927,Z1504,Z1504⟩,⟨Z2341,(R (R Z6574 u44 44) u108 108),Z2341,Z2341⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7712 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4232,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1596 91),Z5258,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),Z6982,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3219,Z7842,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3472,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1176 85),Z4652,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1896 101),Z6040,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2714 37),Z7160,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z510,Z3743,Z510,Z510⟩,⟨(R u91 Z1381 91),(R Z4802 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2143 u44 44),Z6269,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2923 57),Z7361,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z702,(R Z3992 u8 8),Z702,Z702⟩,⟨Z1521,Z5041,Z1521,Z1521⟩,⟨Z2368,(R (R Z6640 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u57 Z3106 57),(R (R Z7748 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4324,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R Z1653 u80 80),Z5388,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2573,Z7006,Z2573,Z2573⟩,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3303,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1026 82),Z4448,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1735 u38 38),Z5601,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2623,Z7037,Z2623,Z2623⟩⟩,⟨⟨Z382,Z3572,Z382,Z382⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4735 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 Z1973 37),Z6105,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2784,Z7238,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z577 16),Z3799,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1402 27),(R Z4861 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2217 u108 108),Z6497,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2946,Z7649,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z729 16),Z4084,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1542,Z5125,Z1542,Z1542⟩,⟨Z2407,Z6698,Z2407,Z2407⟩,⟨Z3170,(R (R Z7781 u44 44) u108 108),Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3353,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1111,Z4528,Z1111,Z1111⟩,⟨Z1791,Z5750,Z1791,Z1791⟩,⟨Z2661,Z7063,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z450 65),Z3620,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1248,(R Z4754 u8 8),Z1248,Z1248⟩,⟨(R u104 Z2050 104),Z6166,(R u104 Z2050 104),(R u104 Z2050 104)⟩,⟨(R Z2830 u56 56),(R (R Z7273 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z657,Z3839,Z657,Z657⟩,⟨Z1470,(R Z4901 u8 8),Z1470,Z1470⟩,⟨(R u101 Z2307 101),(R (R Z6541 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2978 121),Z7680,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z776,Z4164,Z776,Z776⟩,⟨(R u27 Z1565 27),Z5165,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2438,Z6921,Z2438,Z2438⟩,⟨Z3200,(R (R Z7825 u44 44) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3413,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u82 Z1139 82),Z4596,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u104 Z1856 104),Z5788,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u120 Z2686 120),Z7136,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z492,Z3666,Z492,Z492⟩,⟨Z1346,(R Z4777 u8 8),Z1346,Z1346⟩,⟨(R u121 Z2106 121),Z6220,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2892 120),Z7343,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z680,Z3879,Z680,Z680⟩,⟨Z1508,Z4959,Z1508,Z1508⟩,⟨(R Z2350 u38 38),Z6588,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3073 u44 44),(R (R Z7716 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4260,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u16 Z1614 16),Z5276,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2541,Z6992,Z2541,Z2541⟩,Z3234⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3486,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1182,Z4668,Z1182,Z1182⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6066,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7169,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3749,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1385 91),(R Z4810 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2160,Z6450,Z2160,Z2160⟩,⟨(R u121 Z2930 121),(R (R Z7377 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z706,(R Z4008 u8 8),Z706,Z706⟩,⟨Z1526,Z5062,Z1526,Z1526⟩,⟨Z2376,(R (R Z6646 u44 44) u108 108),Z2376,Z2376⟩,⟨(R u57 Z3118 57),(R (R Z7752 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z954 27),Z4348,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1657 u80 80),Z5403,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2579,(R (R Z7017 u44 44) u108 108),Z2579,Z2579⟩,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u120 Z3308 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u85 Z1070 85),Z4468,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1755,Z5656,Z1755,Z1755⟩,⟨Z2641,Z7044,Z2641,Z2641⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z3578,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1233,(R Z4740 u8 8),Z1233,Z1233⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6127,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2793 120),Z7245,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3814,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1422 91),(R Z4867 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2222,Z6509,Z2222,Z2222⟩,⟨(R u57 Z2950 57),Z7656,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z750,Z4104,Z750,Z750⟩,⟨Z1546,Z5139,Z1546,Z1546⟩,⟨Z2415,Z6706,Z2415,Z2415⟩,⟨Z3175,Z7789,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3375,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1124 85),Z4547,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1814,Z5761,Z1814,Z1814⟩,⟨(R Z2670 u56 56),(R (R Z7111 u44 44) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z472,Z3637,Z472,Z472⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4759 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6188,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 Z2837 120),(R (R Z7277 u44 44) u108 108),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z668 u69 69),Z3858,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1483,Z4906,Z1483,Z1483⟩,⟨(R u101 Z2316 101),Z6545,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2982 121),Z7691,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4188,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1572 27),Z5176,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u104 Z2463 104),Z6926,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3204,(R (R Z7829 u44 44) u108 108),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R u4 Z166 4) u8 8),Z3420,(R (R u4 Z166 4) u8 8),(R (R u4 Z166 4) u8 8)⟩,⟨Z1154,Z4616,Z1154,Z1154⟩,⟨(R u37 Z1881 37),Z5851,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u120 Z2691 120),Z7144,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z498,Z3708,Z498,Z498⟩,⟨(R u82 Z1351 82),(R Z4789 u8 8),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2122,Z6245,Z2122,Z2122⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7349,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u16 Z684 16),Z3883,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1512,Z5005,Z1512,Z1512⟩,⟨(R Z2355 u38 38),(R (R Z6630 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3077 u44 44),Z7721,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u82 Z924 82),Z4280,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u16 Z1622 16),Z5370,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2553,Z6997,Z2553,Z2553⟩,Z3258⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3539,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1190 85),Z4676,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z6075 u44 44) u108 108),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7179,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3756,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),(R Z4827 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2164 u108 108),Z6460,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2934 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z716,(R Z4024 u8 8),Z716,Z716⟩,⟨Z1530,Z5081,Z1530,Z1530⟩,⟨Z2380,(R (R Z6650 u44 44) u108 108),Z2380,Z2380⟩,⟨(R u121 Z3137 121),Z7757,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z979 91),Z4372,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5416,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u82 Z2583 82),(R (R Z7021 u44 44) u108 108),(R u82 Z2583 82),(R u82 Z2583 82)⟩,(R Z3285 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36746 ok36746)
