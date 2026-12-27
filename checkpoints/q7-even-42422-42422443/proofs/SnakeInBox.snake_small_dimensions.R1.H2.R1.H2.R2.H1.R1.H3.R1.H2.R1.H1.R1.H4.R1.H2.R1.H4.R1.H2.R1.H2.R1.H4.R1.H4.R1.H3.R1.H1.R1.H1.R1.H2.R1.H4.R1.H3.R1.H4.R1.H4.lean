import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s28959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116991672963498036) (lf 57349) (lf 57349)) (node (lf 106114751783081) (lf 129754385727502) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038163) (lf 8191048004439824875540) (lf 14967038163) (lf 14967038163)) (lf 17249018041)) (node (node (lf 1216014783430770703) (lf 102266661453876) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1531963) (lf 15839158448) (lf 1531963) (lf 1531963)) (node (lf 9298154428528259072156) (lf 8781587012478017601562) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023611969)) (node (node (lf 12416393353) (lf 9150593952646429409308) (lf 12416393353) (lf 12416393353)) (node (lf 55531042054213) (lf 129757271015475) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443547845) (lf 8191345268403510935620) (lf 16443547845) (lf 16443547845)) (lf 3195179)) (node (node (lf 1008911880251736216) (lf 8855446078252865290324) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 6375989263) (lf 8781641045777941495816) (lf 6375989263) (lf 6375989263)) (lf 9372026984762366017742) (lf 3449251))) (node (node (node (lf 729663413244969092) (lf 1080973871060746312) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1532083) (lf 1112496870032703508) (lf 1532083) (lf 1532083)) (node (lf 16711950537) (lf 129754989756436) (lf 16711950537) (lf 16711950537)) (lf 141304224768237)) (node (node (lf 14161207443) (lf 139650862661696) (lf 14161207443) (lf 14161207443)) (node (lf 139100906021021) (lf 114361826730064) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699579551) (lf 140750106263680) (lf 140202699579551) (lf 140202699579551)) (lf 141304224751841)) (node (node (lf 8043618172539877081226) (lf 7379562412976084877352) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15503794311) (lf 8781289765007005958152) (lf 15503794311) (lf 15503794311)) (node (lf 6912811049) (lf 9445732879214366670928) (lf 6912811049) (lf 6912811049)) (lf 3547567)) (node (node (lf 125355601182852) (lf 135800021213210) (lf 125355601182852) (lf 125355601182852)) (node (lf 1513262256791076936) (lf 792718206342217742) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 141303419347121) (lf 12886040640))) (node (node (node (lf 1543626759) (lf 1117018061242564708) (lf 1543626759) (lf 1543626759)) (node (lf 1515687) (lf 1153019920830693396) (lf 1515687) (lf 1515687)) (node (lf 8255135771) (lf 8781641052375011262484) (lf 8255135771) (lf 8255135771)) (lf 9445872513900345131228)) (node (node (lf 117110136348821) (lf 139653010145376) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341855) (lf 936856486645727300) (lf 8523341855) (lf 8523341855)) (node (lf 15101321437) (lf 129757271687262) (lf 15101321437) (lf 15101321437)) (lf 3514795)) (node (node (lf 121508719730837) (lf 9372026945722454507560) (lf 121508719730837) (lf 121508719730837)) (node (lf 14027399305) (lf 8191047997842755108872) (lf 14027399305) (lf 14027399305)) (lf 15906726115) (lf 3244369)) (node (node (lf 1384489) (lf 103363220234248) (lf 1384489) (lf 1384489)) (node (lf 14698586323) (lf 936852086116188174) (lf 14698586323) (lf 14698586323)) (lf 2056419) (lf 1143997877564981272))) (node (node (node (lf 9740205152083657170950) (lf 123155772080156) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8120639541) (lf 1071941381091909658) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 882808891392950298) (lf 68725987057693) (lf 68725987057693)) (lf 140203773386943)) (node (node (lf 10671546503) (lf 9371657643955939688476) (lf 10671546503) (lf 10671546503)) (node (lf 12953575613) (lf 999913478498795600) (lf 12953575613) (lf 12953575613)) (node (lf 6913040483) (lf 1153035866433650768) (lf 6913040483) (lf 6913040483)) (lf 3260687)) (node (node (lf 87421577519247) (lf 9372026958916594040896) (lf 87421577519247) (lf 87421577519247)) (node (lf 1925339) (lf 129754989658120) (lf 1925339) (lf 1925339)) (lf 1135039063399366860) (lf 3342687)) (node (node (lf 1433647) (lf 666610813599121422) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 9445669792535699652622) (lf 16443482325) (lf 16443482325)) (lf 16980549861) (lf 810740301231980584)))) (node (node (node (node (lf 548883) (lf 1116994971498381370) (lf 548883) (lf 548883)) (node (lf 105564995961000) (lf 1112519959374577678) (lf 105564995961000) (lf 105564995961000)) (node (lf 16711868629) (lf 103365905383444) (lf 16711868629) (lf 16711868629)) (lf 17114833147)) (node (node (lf 927828394254614662) (lf 139650057355316) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 138001528627387) (lf 130853897633902) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332690001951) (lf 9445723842328297963546) (lf 53332690001951) (lf 53332690001951)) (lf 70926889525345)) (node (node (lf 17044376608787) (lf 8855473069064303984668) (lf 17044376608787) (lf 17044376608787)) (node (lf 11953940565910645915652) (lf 1071978769118249054) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526567) (lf 1062971571004227652) (lf 131407143526567) (lf 131407143526567)) (lf 3375413)) (node (node (lf 1335331) (lf 9372026976508780085344) (lf 1335331) (lf 1335331)) (node (lf 16040730831) (lf 9445732839631948070920) (lf 16040730831) (lf 16040730831)) (lf 1974385) (lf 3539325))) (node (node (node (lf 4630585349) (lf 1080980468130512980) (lf 4630585349) (lf 4630585349)) (node (lf 11363716797751741530132) (lf 990873288056397844) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1117015867253227720) (lf 8117450179329202356244) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 139105067180221)) (node (node (lf 15944596496403) (lf 131954818023496) (lf 15944596496403) (lf 15944596496403)) (node (lf 139100905971869) (lf 122058407919667) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161129118) (lf 129755526856772) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141303956250817)) (node (node (lf 6241361947) (lf 8486403086197690269736) (lf 6241361947) (lf 6241361947)) (node (lf 126458200129670) (lf 846758102933078024) (lf 126458200129670) (lf 126458200129670)) (node (lf 8121000009) (lf 1062971572614840412) (lf 8121000009) (lf 8121000009)) (lf 3260741)) (node (node (lf 1368103) (lf 135805658841139) (lf 1368103) (lf 1368103)) (node (lf 123709085573321) (lf 8117261024846317568014) (lf 123709085573321) (lf 123709085573321)) (lf 1153054011731837104) (lf 15033172035))) (node (node (node (lf 11208302727) (lf 1135039056821846128) (lf 11208302727) (lf 11208302727)) (node (lf 1466535) (lf 103366106759194) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 9445732846229017837588) (lf 14832853147) (lf 14832853147)) (lf 9335178535360133824700)) (node (node (lf 7822230218758660702340) (lf 138554572243056) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17114341567) (lf 129755525972019) (lf 17114341567) (lf 17114341567)) (node (lf 15101321425) (lf 140753327489152) (lf 15101321425) (lf 15101321425)) (lf 3211529)) (node (node (lf 34636696870927) (lf 8855446060660679245876) (lf 34636696870927) (lf 34636696870927)) (node (lf 13490495625) (lf 103365905285128) (lf 13490495625) (lf 13490495625)) (lf 132507057873125) (lf 3391829)) (node (node (lf 97318121824393) (lf 936823494652878856) (lf 97318121824393) (lf 97318121824393)) (node (lf 14698569875) (lf 1071960074937548814) (lf 14698569875) (lf 14698569875)) (lf 1859763) (lf 837755301926486044))) (node (node (node (lf 900812293645844612) (lf 138548935098396) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8120639513) (lf 16577429680) (lf 8120639513) (lf 8120639513)) (node (lf 12839492372788973043740) (lf 129754989805594) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445881518900173848766)) (node (node (lf 1253401) (lf 8855193845887406506012) (lf 1253401) (lf 1253401)) (node (lf 106115557171377) (lf 1071971067906097203) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772475619) (lf 1153042463503417436) (lf 15772475619) (lf 15772475619)) (lf 3227925)) (node (node (lf 8191210140077751713934) (lf 8486457146985404858440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14027432133) (lf 8117450172732132589576) (lf 14027432133) (lf 14027432133)) (lf 69826572574767) (lf 3309929)) (node (node (lf 97318524477583) (lf 98418103009294) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443416725) (lf 9445723835731228196878) (lf 16443416725) (lf 16443416725)) (lf 16443547829) (lf 1008898684836642856)))) (node (node (node (node (lf 1204357) (lf 1008911878976176192) (lf 1204357) (lf 1204357)) (node (lf 1080969475564880040) (lf 693635709898276884) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15101255833) (lf 999895884232376340) (lf 15101255833) (lf 15101255833)) (lf 17114816747)) (node (node (lf 1204243) (lf 131953878499386) (lf 1204243) (lf 1204243)) (node (lf 1126004373065261234) (lf 140749300564087) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424664186958) (lf 1071986464021921818) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926621089857)) (node (node (lf 10404368998033204142098) (lf 9372026939125384740892) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 117111747289221) (lf 5460875831733246869512) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121016421) (lf 1153051260133310532) (lf 8121016421) (lf 8121016421)) (lf 3408183)) (node (node (lf 15369314467) (lf 9150666050922397696102) (lf 15369314467) (lf 15369314467)) (node (lf 1695887) (lf 792714907807285262) (lf 1695887) (lf 1695887)) (lf 8657969233) (lf 10201686040))) (node (node (node (lf 10000343173) (lf 1117010364661170262) (lf 10000343173) (lf 10000343173)) (node (lf 12416622741) (lf 129754385776660) (lf 12416622741) (lf 12416622741)) (node (lf 1117015867253129368) (lf 9445615752638705991700) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304224719037)) (node (node (lf 46732801155093) (lf 123159530176596) (lf 46732801155093) (lf 46732801155093)) (node (lf 1135011022429913244) (lf 15839232119) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 70925010329693) (lf 999913478297469008) (lf 70925010329693) (lf 70925010329693)) (lf 9482770504547611443392)) (node (node (lf 12684861595) (lf 8855401018067335692328) (lf 12684861595) (lf 12684861595)) (node (lf 44535120437257) (lf 8191020976244990836744) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121098281) (lf 9445804943405474496604) (lf 8121098281) (lf 8121098281)) (lf 3162443)) (node (node (lf 11342766215) (lf 806225706286743560) (lf 11342766215) (lf 11342766215)) (node (lf 1080987069898670284) (lf 882802293517877262) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 111830139851395718072385586) (lf 16644137080))) (node (node (node (lf 1171591) (lf 1144052853146370172) (lf 1171591) (lf 1171591)) (node (lf 2023615) (lf 936847139119169562) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 103365905432602) (lf 14698569883) (lf 14698569883)) (lf 115457138711704186634616894)) (node (node (lf 2080579607) (lf 139654889193596) (lf 2080579607) (lf 2080579607)) (node (lf 12819226783) (lf 1071964470836232243) (lf 12819226783) (lf 12819226783)) (node (lf 1843421) (lf 999906882033008708) (lf 1843421) (lf 1843421)) (lf 3195149)) (node (node (lf 10671579279) (lf 8855337980866691924032) (lf 10671579279) (lf 10671579279)) (node (lf 1486246157188972610) (lf 999895883427069960) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 132507057823949) (lf 3178845)) (node (node (lf 101716705222793) (lf 1112510063367127048) (lf 101716705222793) (lf 101716705222793)) (node (lf 51132995510293) (lf 8191237152325639897102) (lf 51132995510293) (lf 51132995510293)) (lf 8121131093) (lf 1080949679992627228))) (node (node (node (lf 1269899) (lf 109962437656616) (lf 1269899) (lf 1269899)) (node (lf 16711622837) (lf 114361223217232) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 8117450182627737239578) (lf 139103322218709) (lf 139103322218709)) (lf 70927023841393)) (node (node (lf 10268893333) (lf 8265006121918684200988) (lf 10268893333) (lf 10268893333)) (node (lf 17248559293) (lf 1153057308252569680) (lf 17248559293) (lf 17248559293)) (node (lf 6778806341) (lf 130857722937454) (lf 6778806341) (lf 6778806341)) (lf 3473689)) (node (node (lf 12953313433) (lf 9150593976835685220424) (lf 12953313433) (lf 12953313433)) (node (lf 15906480325) (lf 9445615746041636225032) (lf 15906480325) (lf 15906480325)) (lf 110621361578709332299202606) (lf 3309935)) (node (node (lf 131403519221903) (lf 1112496869630050318) (lf 131403519221903) (lf 131403519221903)) (node (lf 9003002017000365523092) (lf 1071986463216615438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974935) (lf 1134999474403246120)))) (node (node (node (node (lf 1335431) (lf 1116998270033264704) (lf 1335431) (lf 1335431)) (node (lf 483379) (lf 135801498402836) (lf 483379) (lf 483379)) (node (lf 16711950549) (lf 882808890990297108) (lf 16711950549) (lf 16711950549)) (lf 16846119099)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187741) (lf 107764756963396) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658223678075989245982) (lf 120958896963676) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 141304359002337)) (node (node (lf 6862900449933387776138) (lf 8855446048566051340318) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1026937276696404100) (lf 7674485120582419595272) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7584145481) (lf 8781641085360360095824) (lf 7584145481) (lf 7584145481)) (lf 3375425)) (node (node (lf 15369314437) (lf 9372081032898448162936) (lf 15369314437) (lf 15369314437)) (node (lf 1712209) (lf 8117234003248553295886) (lf 1712209) (lf 1712209)) (lf 141303419363537) (lf 11678081070))) (node (node (node (lf 13221666949) (lf 1117015862219309152) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759956) (lf 1071955127537877012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241869851) (lf 8781587009179482718228) (lf 6241869851) (lf 6241869851)) (lf 139104664527069)) (node (node (lf 83418980840616371454885892) (lf 126458870415456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362592303) (lf 140750105870387) (lf 4362592303) (lf 4362592303)) (node (lf 1585337444088922204) (lf 999920075367235676) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3227907)) (node (node (lf 121508719730843) (lf 9371954888128416448552) (lf 121508719730843) (lf 121508719730843)) (node (lf 14027399365) (lf 846761401468010504) (lf 14027399365) (lf 14027399365)) (node (lf 13282196226605658472488) (lf 1153052362329292910) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3293515)) (node (node (lf 11745419399) (lf 1112473779482869768) (lf 11745419399) (lf 11745419399)) (node (lf 5839167571) (lf 129754184400910) (lf 5839167571) (lf 5839167571)) (lf 2007219) (lf 900803497686532120))) (node (node (node (lf 40134926082057) (lf 98966515908636) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653869361316282518) (lf 999883785980239898) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057755) (lf 999895884635029530) (lf 68725987057755) (lf 68725987057755)) (lf 141304358887615)) (node (node (lf 10671562903) (lf 8855446045267516456984) (lf 10671562903) (lf 10671562903)) (node (lf 175926223028280) (lf 990906273405468723) (lf 175926223028280) (lf 175926223028280)) (node (lf 17248821457) (lf 990906279848018000) (lf 17248821457) (lf 17248821457)) (lf 3326221)) (node (node (lf 14966579351) (lf 9298167925027583557696) (lf 14966579351) (lf 14966579351)) (node (lf 1679499) (lf 882808890184990728) (lf 1679499) (lf 1679499)) (lf 1135039063399416036) (lf 3162463)) (node (node (lf 876591) (lf 1071931485487259656) (lf 876591) (lf 876591)) (node (lf 14295916693) (lf 8117504219226196017166) (lf 14295916693) (lf 14295916693)) (lf 7852433461) (lf 900806796221415454))) (node (node (node (lf 43433863667727) (lf 136350717116456) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416524441) (lf 120958292983900) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 9445615755937240875034) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023808609)) (node (node (lf 12416393365) (lf 9150485866255372320796) (lf 12416393365) (lf 12416393365)) (node (lf 17248559281) (lf 1071977665580089436) (lf 17248559281) (lf 17248559281)) (node (lf 15369789637) (lf 8191291225207982391364) (lf 15369789637) (lf 15369789637)) (lf 3244315)) (node (node (lf 15101075613) (lf 9150620998433449492552) (lf 15101075613) (lf 15101075613)) (node (lf 6376005711) (lf 8781587002582412951560) (lf 6376005711) (lf 6376005711)) (lf 140203907735759) (lf 3391859)) (node (node (lf 1071961176731410598) (lf 990869989521514510) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761491) (lf 846761402273316884) (lf 1761491) (lf 1761491)) (lf 2023639) (lf 1135002772938129454))))) (node (node (node (node (node (lf 155653) (lf 1144013270727770164) (lf 155653) (lf 155653)) (node (lf 132503030849705) (lf 135805524885518) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134423) (lf 1062934184387100692) (lf 14430134423) (lf 14430134423)) (lf 1153058410315284664)) (node (node (lf 96217938911367) (lf 109963242962996) (lf 96217938911367) (lf 96217938911367)) (node (lf 67624193450011) (lf 15839133815) (lf 67624193450011) (lf 67624193450011)) (node (lf 9298167940976408625308) (lf 9445669799132769419290) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889590897)) (node (node (lf 1253513) (lf 9371954881531346681884) (lf 1253513) (lf 1253513)) (node (lf 11953940565910847266882) (lf 129757271711838) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1099008066820260036) (lf 1062970471492583492) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244331)) (node (node (lf 123158188507292) (lf 8855446079352376918102) (lf 123158188507292) (lf 123158188507292)) (node (lf 7449731087) (lf 9445723832432693313544) (lf 7449731087) (lf 7449731087)) (lf 8855513644349823500462) (lf 3187075))) (node (node (node (lf 1089541) (lf 1117002668079775816) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 936830091722645524) (lf 1466531) (lf 1466531)) (node (lf 15101141145) (lf 1071960075340202004) (lf 15101141145) (lf 15101141145)) (lf 141304224768221)) (node (node (lf 14161240211) (lf 123158724870216) (lf 14161240211) (lf 14161240211)) (node (lf 106115557138589) (lf 135803646214224) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194702) (lf 936856486444400708) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224751809)) (node (node (lf 1286173) (lf 8265006128515753967656) (lf 1286173) (lf 1286173)) (node (lf 126458200178888) (lf 9445372551661757775880) (lf 126458200178888) (lf 126458200178888)) (node (lf 8121098341) (lf 1071986467645800528) (lf 8121098341) (lf 8121098341)) (lf 3178821)) (node (node (lf 1026919682362589316) (lf 16577331251) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1513271052884099144) (lf 846761401870663694) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 132507057660081) (lf 13422911560))) (node (node (node (lf 2617368583) (lf 1144039659006836836) (lf 2617368583) (lf 2617368583)) (node (lf 1515671) (lf 1153057304226037780) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 9445723839029763080212) (lf 14967087323) (lf 14967087323)) (lf 9445872513900345131196)) (node (node (lf 6641530511650192507012) (lf 131956697071716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953575611) (lf 1112503470323793988) (lf 12953575611) (lf 12953575611)) (node (lf 15101321425) (lf 1071978768916922462) (lf 15101321425) (lf 15101321425)) (lf 3547567)) (node (node (lf 990895282651873428) (lf 8265042163909842763828) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1646729) (lf 1062934183581794312) (lf 1646729) (lf 1646729)) (lf 16846266603) (lf 3260753)) (node (node (lf 2751782921) (lf 103366106611720) (lf 2751782921) (lf 2751782921)) (node (lf 14295916691) (lf 990895281644732430) (lf 14295916691) (lf 14295916691)) (lf 2056403) (lf 756690508633669660))) (node (node (node (lf 9740205152083657170948) (lf 125354795368476) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4362543129) (lf 12617908275) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 936852086921494554) (lf 68725718556701) (lf 68725718556701)) (lf 9445881521099734106334)) (node (node (lf 14429708439) (lf 7379454319987958022172) (lf 14429708439) (lf 14429708439)) (node (lf 12953575601) (lf 1112511167710609488) (lf 12953575601) (lf 12953575601)) (node (lf 6778806307) (lf 999920076172542044) (lf 6778806307) (lf 6778806307)) (lf 3293455)) (node (node (lf 105014032031887) (lf 9298276011418640646208) (lf 105014032031887) (lf 105014032031887)) (node (lf 1794187) (lf 1071960074534895624) (lf 1794187) (lf 1794187)) (lf 1957999) (lf 3408225)) (node (node (lf 3154436111) (lf 693632411363393550) (lf 3154436111) (lf 3154436111)) (node (lf 14832803989) (lf 8191345238716696985614) (lf 14832803989) (lf 14832803989)) (lf 16980549845) (lf 837761898996252712)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135009370007896122) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1080969475564880040) (lf 1152999578522771470) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430150809) (lf 882802293920530452) (lf 14430150809) (lf 14430150809)) (lf 16980599019)) (node (node (lf 927837190347636870) (lf 123157785346106) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 138001394393243) (lf 135805659381870) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701855) (lf 1062971568185655322) (lf 69825498701855) (lf 69825498701855)) (lf 70926889525313)) (node (node (lf 32437673631771) (lf 9150620974244193681436) (lf 32437673631771) (lf 32437673631771)) (node (lf 112713432342661) (lf 130857722298419) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 8781650085962545086532) (lf 16040911015) (lf 16040911015)) (lf 3391797)) (node (node (lf 1368227) (lf 9298276029010826690656) (lf 1368227) (lf 1368227)) (node (lf 14027448463) (lf 1071986462813962248) (lf 14027448463) (lf 14027448463)) (lf 8657969263) (lf 3359103))) (node (node (node (lf 172037) (lf 1117009265149542484) (lf 172037) (lf 172037)) (node (lf 11363716797751741530132) (lf 1112510064172433428) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1008923978503880856) (lf 8191237155624174780436) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 139105067049149)) (node (node (lf 46731190509587) (lf 136352864600136) (lf 46731190509587) (lf 46731190509587)) (node (lf 864795044787683484) (lf 122058408616030) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9371954918370892693662) (lf 1071964475265761348) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9482770506747171700928)) (node (node (lf 6241361941) (lf 8855337967672552390696) (lf 6241361941) (lf 6241361941)) (node (lf 126458200178822) (lf 7231790284410349322248) (lf 126458200178822) (lf 126458200178822)) (node (lf 8120999977) (lf 8781650099156684619868) (lf 8120999977) (lf 8120999977)) (lf 3293509)) (node (node (lf 3154452519) (lf 639585917299965960) (lf 3154452519) (lf 3154452519)) (node (lf 8855446076609906966728) (lf 1062934183984447502) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1085498367919390896) (lf 15301959780))) (node (node (node (lf 1122439) (lf 1144046256076603504) (lf 1122439) (lf 1122439)) (node (lf 1466519) (lf 135802303758362) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 1071986463619268628) (lf 14967070931) (lf 14967070931)) (lf 9445872510601273245884)) (node (node (lf 7822230220957683957892) (lf 139654083887216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819325103) (lf 129755526881348) (lf 12819325103) (lf 12819325103)) (node (lf 17248821471) (lf 1153052358302761070) (lf 17248821471) (lf 17248821471)) (lf 3227913)) (node (node (lf 52228882915343) (lf 9372026952319524274228) (lf 52228882915343) (lf 52228882915343)) (node (lf 14027399305) (lf 882802293115224072) (lf 14027399305) (lf 14027399305)) (lf 139104396091627) (lf 3490133)) (node (node (lf 12416589993) (lf 936847137911209992) (lf 12416589993) (lf 12416589993)) (node (lf 981902380739747986) (lf 1153024868230365198) (lf 981902380739747986) (lf 981902380739747986)) (lf 1728691) (lf 900805696709787676))) (node (node (node (lf 900812294652502150) (lf 139648446742556) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12953526453) (lf 107764153450564) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441811996) (lf 1071960075742855194) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9408965512754617893054)) (node (node (lf 1261038683667218452) (lf 9150341751067296202780) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953559225) (lf 1071971072536854608) (lf 12953559225) (lf 12953559225)) (node (lf 15504007331) (lf 129757271785566) (lf 15504007331) (lf 15504007331)) (lf 3277077)) (node (node (lf 10671595673) (lf 8855392028460266979400) (lf 10671595673) (lf 10671595673)) (node (lf 14832771277) (lf 8191237149027105013768) (lf 14832771277) (lf 14832771277)) (lf 110621361578709332567834702) (lf 3211631)) (node (node (lf 131403519221927) (lf 103363622887438) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510330671253) (lf 1062971567380348942) (lf 121510330671253) (lf 121510330671253)) (lf 16443416757) (lf 1026913083346157608)))) (node (node (node (node (lf 1335429) (lf 1026926277485690944) (lf 1335429) (lf 1335429)) (node (lf 131954281685160) (lf 1112473780288176148) (lf 131954281685160) (lf 131954281685160)) (node (lf 16711868617) (lf 129754184450068) (lf 16711868617) (lf 16711868617)) (lf 17114816731)) (node (node (lf 1812111379) (lf 136351925076026) (lf 1812111379) (lf 1812111379)) (node (lf 1126003273486450842) (lf 140754065686656) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105784551419033653416149022) (lf 9445804907121590779930) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926620958785)) (node (node (lf 10404369013426501156891) (lf 9298275991627431346204) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1026937276964864197) (lf 792711608869699592) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6913040457) (lf 9445804930211334963268) (lf 6913040457) (lf 6913040457)) (lf 3424567)) (node (node (lf 15369412771) (lf 9298276037806919712880) (lf 15369412771) (lf 15369412771)) (node (lf 16040845519) (lf 846758103335731214) (lf 16040845519) (lf 16040845519)) (lf 141303419363565) (lf 10470121500))) (node (node (node (lf 1122437) (lf 1026943869671735392) (lf 1122437) (lf 1122437)) (node (lf 12685058197) (lf 129752305164308) (lf 12685058197) (lf 12685058197)) (node (lf 1117015867118911640) (lf 8117504222524730900500) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224653533)) (node (node (lf 46732801187861) (lf 138552693194836) (lf 46732801187861) (lf 46732801187861)) (node (lf 1135012671898681500) (lf 16577822908) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 70925010329681) (lf 129756332163152) (lf 70925010329681) (lf 70925010329681)) (lf 9482761497348356702400)) (node (node (lf 14832345243) (lf 9150548923247225389096) (lf 14832345243) (lf 14832345243)) (node (lf 4899512329) (lf 1062930885046861832) (lf 4899512329) (lf 4899512329)) (node (lf 7583899689) (lf 1071986468585324638) (lf 7583899689) (lf 7583899689)) (lf 3195211)) (node (node (lf 15503532199) (lf 1112470480947937288) (lf 15503532199) (lf 15503532199)) (node (lf 1080987069898670280) (lf 936845489046421518) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2023669) (lf 16912572540))) (node (node (node (lf 1237127) (lf 123155503644696) (lf 1237127) (lf 1237127)) (node (lf 1368215) (lf 1112503467505221658) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 882802294323183642) (lf 16846119067) (lf 16846119067)) (lf 115457138711701987074490430)) (node (node (lf 5838675991) (lf 7379400274593406222360) (lf 5838675991) (lf 5838675991)) (node (lf 17114325167) (lf 1112519962998456388) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474257) (lf 129755526955076) (lf 141302345474257) (lf 141302345474257)) (lf 3244301)) (node (node (lf 12819095707) (lf 8412724209487914467392) (lf 12819095707) (lf 12819095707)) (node (lf 1695949) (lf 129754184351752) (lf 1695949) (lf 1695949)) (lf 139104396091597) (lf 3195229)) (node (node (lf 828759099802173576) (lf 999873890375589896) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12544308438262509879316) (lf 1062957273728974862) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8121131061) (lf 1116978478823964700))) (node (node (node (lf 17985404932) (lf 123156577386536) (lf 17985404932) (lf 17985404932)) (node (lf 12953526441) (lf 114361021423696) (lf 12953526441) (lf 12953526441)) (node (lf 139103053717709) (lf 8191237158922709663770) (lf 139103053717709) (lf 139103053717709)) (lf 70927023841377)) (node (node (lf 10268893321) (lf 8855301932278463594524) (lf 10268893321) (lf 10268893321)) (node (lf 12953526449) (lf 129757137494108) (lf 12953526449) (lf 12953526449)) (node (lf 7852564549) (lf 140753327587456) (lf 7852564549) (lf 7852564549)) (lf 3490073)) (node (node (lf 15101075615) (lf 9298167929425630068808) (lf 15101075615) (lf 15101075615)) (node (lf 15906611405) (lf 8117504215927661133832) (lf 15906611405) (lf 15906611405)) (lf 140203907735787) (lf 3342703)) (node (node (lf 131403384938639) (lf 936826793187762190) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1153051256509431822) (lf 1761367) (lf 1761367)) (lf 2040055) (lf 1144006673658003496)))) (node (node (node (node (lf 1204363) (lf 1135012668542779456) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 103364025540628) (lf 417827) (lf 417827)) (node (lf 16711852233) (lf 936852086518841364) (lf 16711852233) (lf 16711852233)) (lf 9372081034554964132026)) (node (node (lf 10403094675) (lf 131954281152576) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472891) (lf 135802840907844) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025195735) (lf 122058408591454) (lf 123710025195735) (lf 123710025195735)) (lf 141304359002305)) (node (node (lf 8043492070650799079562) (lf 7895990182247599030312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026937276964839556) (lf 8117206978352254140424) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584145449) (lf 9445723872015111913552) (lf 7584145449) (lf 7584145449)) (lf 3408193)) (node (node (lf 15369412741) (lf 135798813253640) (lf 15369412741) (lf 15369412741)) (node (lf 53331750412361) (lf 1062930885449515022) (lf 53331750412361) (lf 53331750412361)) (lf 141303419363505) (lf 11677491246))) (node (node (node (lf 1613957) (lf 1135030260728823904) (lf 1613957) (lf 1613957)) (node (lf 93696104730989123072213014) (lf 1071938083161489428) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255168603) (lf 9445669795834234535956) (lf 8255168603) (lf 8255168603)) (lf 139104664527037)) (node (node (lf 99516339626131) (lf 131956428636256) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523358271) (lf 140750106288256) (lf 8523358271) (lf 8523358271)) (node (lf 15101321437) (lf 129757137469532) (lf 15101321437) (lf 15101321437)) (lf 3318163)) (node (node (lf 12684861589) (lf 8855473075661373751336) (lf 12684861589) (lf 12684861589)) (node (lf 1646789) (lf 7231817306008113594376) (lf 1646789) (lf 1646789)) (lf 1925227) (lf 3342667)) (node (node (lf 15503581351) (lf 96766150467592) (lf 15503581351) (lf 15503581351)) (node (lf 6107603027) (lf 1071953477867782158) (lf 6107603027) (lf 6107603027)) (lf 2056439) (lf 1008889888743620632))) (node (node (node (lf 9740061028098481635332) (lf 105563585773596) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362543157) (lf 1112511164086730778) (lf 4362543157) (lf 4362543157)) (node (lf 51133398294557) (lf 129754184499226) (lf 51133398294557) (lf 51133398294557)) (lf 141304358756543)) (node (node (lf 10268893319) (lf 9372026936926361485336) (lf 10268893319) (lf 10268893319)) (node (lf 1441222253865320504) (lf 990906279244038224) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1843409) (lf 999913479102775376) (lf 1843409) (lf 1843409)) (lf 3162383)) (node (node (lf 12819095695) (lf 9371954901322555981888) (lf 12819095695) (lf 12819095695)) (node (lf 1794255) (lf 936852085713534984) (lf 1794255) (lf 1794255)) (lf 1080994218402152652) (lf 3211615)) (node (node (lf 876603) (lf 1112519958971924488) (lf 876603) (lf 876603)) (node (lf 121510330785941) (lf 8191291195521168441358) (lf 121510330785941) (lf 121510330785941)) (lf 16980582645) (lf 1008893187278503966))) (node (node (node (lf 1215997190170861574) (lf 139649252048936) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16711622825) (lf 120958091190364) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 8117504225823265783834) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023808577)) (node (node (lf 1253525) (lf 8265105201110486532124) (lf 1253525) (lf 1253525)) (node (lf 9445602264933595545776) (lf 1153042459476590643) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134706081079493) (lf 1062963874422718532) (lf 134706081079493) (lf 134706081079493)) (lf 3277083)) (node (node (lf 15101075609) (lf 9371981927318366765128) (lf 15101075609) (lf 15101075609)) (node (lf 7449747535) (lf 9445669789237164769288) (lf 7449747535) (lf 7449747535)) (lf 140203907735727) (lf 3424627)) (node (node (lf 1071953480082833550) (lf 990890333842407438) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1827031) (lf 7231817312605183361044) (lf 1827031) (lf 1827031)) (lf 2039929) (lf 1144009972192886830))))) (node (node (node (node (node (lf 155655) (lf 1008908580441292858) (lf 155655) (lf 155655)) (node (lf 132504104607919) (lf 1071934784022142990) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038103) (lf 8781343814799604269076) (lf 14967038103) (lf 14967038103)) (lf 8389615675)) (node (node (lf 113811198828687) (lf 126455917625396) (lf 113811198828687) (lf 113811198828687)) (node (lf 11585104751532957909018) (lf 16577822896) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 1062970468674011162) (lf 1826911) (lf 1826911)) (lf 70926889590881)) (node (node (lf 1515673) (lf 8855464061865049227292) (lf 1515673) (lf 1515673)) (node (lf 11953868501719538221060) (lf 129757271220318) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 8781641078763290329156) (lf 1892455) (lf 1892455)) (lf 3309867)) (node (node (lf 123158188507288) (lf 9150666047623862812768) (lf 123158188507288) (lf 123158188507288)) (node (lf 1712335) (lf 1062971566977695752) (lf 1712335) (lf 1712335)) (lf 9372026984762365821102) (lf 3219847))) (node (node (node (lf 73733) (lf 1135017066589290568) (lf 73733) (lf 73733)) (node (lf 1466515) (lf 936847138716516372) (lf 1466515) (lf 1466515)) (node (lf 16711950489) (lf 1153024868633018388) (lf 16711950489) (lf 16711950489)) (lf 141304224768189)) (node (node (lf 7748434236364146507923) (lf 125357748158536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139101174472885) (lf 120958896275507) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 990899681972944964) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224686305)) (node (node (lf 1946378261) (lf 7822320299542938452008) (lf 1946378261) (lf 1946378261)) (node (lf 117661570236550) (lf 5682263782215928414216) (lf 117661570236550) (lf 117661570236550)) (node (lf 7584129097) (lf 1153051260938616912) (lf 7584129097) (lf 7584129097)) (lf 3195205)) (node (node (lf 125356406489220) (lf 16577429555) (lf 125356406489220) (lf 125356406489220)) (node (lf 1513271053890756686) (lf 7231817309306648477710) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 141303419117745) (lf 14228217940))) (node (node (node (lf 9597689991) (lf 1117019160754192486) (lf 9597689991) (lf 9597689991)) (node (lf 2023609) (lf 96767358427162) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 1062971567783002132) (lf 14832853203) (lf 14832853203)) (lf 9445872513900345000124)) (node (node (lf 7822122132367603810436) (lf 136354743648356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953575599) (lf 990899682174271556) (lf 12953575599) (lf 12953575599)) (node (lf 17248821471) (lf 1153043562209738846) (lf 17248821471) (lf 17248821471)) (lf 3383707)) (node (node (lf 1302559) (lf 8486403092794760036404) (lf 1302559) (lf 1302559)) (node (lf 14027399365) (lf 8781343808202534502408) (lf 14027399365) (lf 14027399365)) (lf 16040943843) (lf 3293521)) (node (node (lf 3825541129) (lf 882803942382665736) (lf 3825541129) (lf 3825541129)) (node (lf 14698602707) (lf 999902480899489806) (lf 14698602707) (lf 14698602707)) (lf 2056371) (lf 810733704162213916))) (node (node (node (lf 756688309476966532) (lf 131951865233436) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8120705081) (lf 12617932976) (lf 8120705081) (lf 8120705081)) (node (lf 12839366271999406669852) (lf 990895282450038810) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445881521099734106302)) (node (node (lf 14429642887) (lf 8412471988117571960860) (lf 14429642887) (lf 14429642887)) (node (lf 141300197744817) (lf 129756332187728) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 129757137567836) (lf 15504023779) (lf 15504023779)) (lf 3326223)) (node (node (lf 122606218076303) (lf 9372062987713613070400) (lf 122606218076303) (lf 122606218076303)) (node (lf 1925259) (lf 1153024867827712008) (lf 1925259) (lf 1925259)) (lf 62129856929839) (lf 3440993)) (node (node (lf 4228243471) (lf 806229005224329230) (lf 4228243471) (lf 4228243471)) (node (lf 16443416773) (lf 1062970467868704782) (lf 16443416773) (lf 16443416773)) (lf 16980549813) (lf 864783496760524840)))) (node (node (node (node (lf 1106053) (lf 1144016569262653498) (lf 1106053) (lf 1106053)) (node (lf 131953275027624) (lf 1153019920428040206) (lf 131953275027624) (lf 131953275027624)) (node (lf 15101255881) (lf 936845489449074708) (lf 15101255881) (lf 15101255881)) (lf 16980599003)) (node (node (lf 927837191354310794) (lf 125356808634426) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 138001528610971) (lf 140749300564019) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825364451359) (lf 8781650062872800903194) (lf 69825364451359) (lf 69825364451359)) (lf 70926889394241)) (node (node (lf 50029859676187) (lf 9150666010240467468316) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377215173) (lf 130857722863726) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 9445732872617296904260) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506485)) (node (node (lf 1859747) (lf 9372063005305799114848) (lf 1859747) (lf 1859747)) (node (lf 1827023) (lf 1153051256106778632) (lf 1827023) (lf 1827023)) (lf 7584211025) (lf 3383707))) (node (node (node (lf 565253) (lf 1144030862913814612) (lf 565253) (lf 565253)) (node (lf 12685090997) (lf 999880487445356564) (lf 12685090997) (lf 12685090997)) (node (lf 1117015867253227672) (lf 1062957274131628052) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224719085)) (node (node (lf 29139004497941) (lf 138551887888456) (lf 29139004497941) (lf 29139004497941)) (node (lf 1135012671898730676) (lf 122058408124510) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1843297) (lf 1153029268558577732) (lf 1843297) (lf 1843297)) (lf 9482770506747171569856)) (node (node (lf 1279072873654468628) (lf 9150485872852442087464) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1646665) (lf 7674512142180183867400) (lf 1646665) (lf 1646665)) (node (lf 6778593321) (lf 9445732885811436437596) (lf 6778593321) (lf 6778593321)) (lf 3342661)) (node (node (lf 11342766243) (lf 1112467182413004808) (lf 11342766243) (lf 11342766243)) (node (lf 1008921229322191048) (lf 8781343811501069385742) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1153054011731607728) (lf 15436177510))) (node (node (node (lf 10134610055) (lf 1135043454868357240) (lf 10134610055) (lf 10134610055)) (node (lf 1564839) (lf 882803943590625306) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 1153051256912085012) (lf 16846151899) (lf 16846151899)) (lf 2089087)) (node (node (lf 7822230220957885309060) (lf 138555109113976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819325087) (lf 129755526389828) (lf 12819325087) (lf 12819325087)) (node (lf 15101305041) (lf 936856487249707076) (lf 15101305041) (lf 15101305041)) (lf 3326217)) (node (node (lf 52228882882575) (lf 8265042170506912530496) (lf 52228882882575) (lf 52228882882575)) (node (lf 745551) (lf 936845488643768328) (lf 745551) (lf 745551)) (lf 139104127639781) (lf 3359063)) (node (node (lf 11879653513) (lf 1112503466297262088) (lf 11879653513) (lf 11879653513)) (node (lf 1744981) (lf 7674728318260832927758) (lf 1744981) (lf 1744981)) (lf 9224480056518695862450) (lf 1008892087766876188))) (node (node (node (lf 900812294652502148) (lf 131951999451166) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416622761) (lf 135802840809540) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766869) (lf 1153024869035671578) (lf 139103053766869) (lf 139103053766869)) (lf 2105473)) (node (node (lf 1261038683667218440) (lf 7379508363183486566428) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953559217) (lf 1112519963803762768) (lf 12953559217) (lf 12953559217)) (node (lf 1053968771944571042) (lf 1071978769722228830) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3375385)) (node (node (lf 12953313437) (lf 8486511190180933402696) (lf 12953313437) (lf 12953313437)) (node (lf 15906513101) (lf 1062957273326321672) (lf 15906513101) (lf 15906513101)) (lf 110620845065368920025317422) (lf 3260783)) (node (node (lf 105015240155279) (lf 103366106660878) (lf 105015240155279) (lf 105015240155279)) (node (lf 134705007206549) (lf 8781650056275731136526) (lf 134705007206549) (lf 134705007206549)) (lf 991351) (lf 1035920282600914984)))) (node (node (node (node (lf 1138823) (lf 1035933476740448320) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 96766955773972) (lf 1466419) (lf 1466419)) (node (lf 14430052505) (lf 1071953478270435348) (lf 14430052505) (lf 14430052505)) (lf 17114816699)) (node (node (lf 1812127763) (lf 139650460008506) (lf 1812127763) (lf 1812127763)) (node (lf 1126004372998078618) (lf 107764756545587) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664121374) (lf 107764757430340) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926084087873)) (node (node (lf 10404369013426366930962) (lf 9372062967922403770396) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 954875284611965060) (lf 846754804398145544) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6913040425) (lf 8191345275000580702288) (lf 6913040425) (lf 6913040425)) (lf 3506491)) (node (node (lf 12148088965) (lf 9372063014101892137072) (lf 12148088965) (lf 12148088965)) (node (lf 14966972559) (lf 7231790287708884205582) (lf 14966972559) (lf 14966972559)) (lf 132507192107217) (lf 10604339230))) (node (node (node (lf 13221568645) (lf 1035951068926492768) (lf 13221568645) (lf 13221568645)) (node (lf 16443220149) (lf 135805524934676) (lf 16443220149) (lf 16443220149)) (node (lf 1794139) (lf 8191291198819703324692) (lf 1794139) (lf 1794139)) (lf 141304224653501)) (node (node (lf 83417800140907063963435012) (lf 131955757547606) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564735) (lf 130854501072947) (lf 1564735) (lf 1564735)) (node (lf 70925010313297) (lf 1071971072335528016) (lf 70925010313297) (lf 70925010313297)) (lf 3162371)) (node (node (lf 103914386186389) (lf 8855446054063609479208) (lf 103914386186389) (lf 103914386186389)) (node (lf 5436416009) (lf 8781316786604770230280) (lf 5436416009) (lf 5436416009)) (node (lf 8120770601) (lf 1153051261878141022) (lf 8120770601) (lf 8120770601)) (lf 3244363)) (node (node (lf 11745419427) (lf 693629112828510216) (lf 11745419427) (lf 11745419427)) (node (lf 1080987069898653896) (lf 990888684574965774) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2056437) (lf 17046790270))) (node (node (node (lf 1368199) (lf 131951596797976) (lf 1368199) (lf 1368199)) (node (lf 2023591) (lf 990890334647713818) (lf 2023591) (lf 2023591)) (node (lf 9224371956933029675162) (lf 936845489851727898) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358985967)) (node (node (lf 5838725143) (lf 7379508360984463310872) (lf 5838725143) (lf 5838725143)) (node (lf 17114325151) (lf 1153029268759904324) (lf 17114325151) (lf 17114325151)) (node (lf 15101305041) (lf 1071964476071067716) (lf 15101305041) (lf 15101305041)) (lf 3260685)) (node (node (lf 14966579355) (lf 8855446067257749012544) (lf 14966579355) (lf 14966579355)) (node (lf 1794253) (lf 1071953477465128968) (lf 1794253) (lf 1794253)) (lf 139104127590605) (lf 3277149)) (node (node (lf 385059) (lf 129754385678344) (lf 385059) (lf 385059)) (node (lf 14832804051) (lf 8781532962685419290638) (lf 14832804051) (lf 14832804051)) (lf 7852564565) (lf 1144000076588236828))) (node (node (node (lf 1171471) (lf 125355600674856) (lf 1171471) (lf 1171471)) (node (lf 12953526425) (lf 135803646115920) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 1062957274534281242) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841345)) (node (node (lf 1253527) (lf 9150449837458353291292) (lf 1253527) (lf 1253527)) (node (lf 141300197695665) (lf 1071977664975962163) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307497681093) (lf 1153052359108067438) (lf 130307497681093) (lf 130307497681093)) (lf 3162395)) (node (node (lf 12953297049) (lf 9371954905720602493000) (lf 12953297049) (lf 12953297049)) (node (lf 1062970472298815684) (lf 8191291192222633558024) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 140203907735783) (lf 3482023)) (node (node (lf 131404458745999) (lf 936847138313863182) (lf 131404458745999) (lf 131404458745999)) (node (lf 1540295949585891350) (lf 9445804900524521013262) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 2089207) (lf 1008901983371526190)))) (node (node (node (node (lf 1335435) (lf 1144019867797536832) (lf 1335435) (lf 1335435)) (node (lf 417811) (lf 103366106710036) (lf 417811) (lf 417811)) (node (lf 14295834777) (lf 990895282047385620) (lf 14295834777) (lf 14295834777)) (lf 2072701)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (node (lf 103916399665309) (lf 114361826410547) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612375) (lf 15839232176) (lf 140202699612375) (lf 140202699612375)) (lf 141304358772929)) (node (node (lf 8043618172539944263818) (lf 8264925063722461151272) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15503843529) (lf 8190993954647226564616) (lf 15503843529) (lf 15503843529)) (node (lf 8121016393) (lf 1062971571809534032) (lf 8121016393) (lf 8121016393)) (lf 3440961)) (node (node (lf 98967322116228) (lf 135799215906830) (lf 98967322116228) (lf 98967322116228)) (node (lf 62128917192783) (lf 8781316789903305113614) (lf 62128917192783) (lf 62128917192783)) (lf 132507191877809) (lf 12080734260))) (node (node (node (lf 1105927) (lf 1144037459983581280) (lf 1105927) (lf 1105927)) (node (lf 1515699) (lf 1112519959777230868) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 8191345242015231868948) (lf 6376087579) (lf 6376087579)) (lf 139104664395965)) (node (node (lf 99516339658901) (lf 136354475212896) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228341807) (lf 140750105870455) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 1071977669405294684) (lf 123710025212113) (lf 123710025212113)) (lf 3326211)) (node (node (lf 14832345237) (lf 9150620980841263448104) (lf 14832345237) (lf 14832345237)) (node (lf 13490495625) (lf 7674539163777948139528) (lf 13490495625) (lf 13490495625)) (lf 909419) (lf 3178833)) (node (node (lf 15503515783) (lf 98418102960136) (lf 15503515783) (lf 15503515783)) (node (lf 5704933395) (lf 1153018271160598542) (lf 5704933395) (lf 5704933395)) (lf 2023651) (lf 1116976279800709144))) (node (node (node (lf 9740205143286557491204) (lf 109961632350236) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3825639465) (lf 129754385825818) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 1071953478673088538) (lf 68725987057749) (lf 68725987057749)) (lf 140204578824415)) (node (node (lf 10671546515) (lf 7895918118056491204636) (lf 10671546515) (lf 10671546515)) (node (lf 1441222253865320504) (lf 1112510068198965328) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 2105569) (lf 129756332261456) (lf 2105569) (lf 2105569)) (lf 3211535)) (node (node (lf 14966579343) (lf 9150666030031676768320) (lf 14966579343) (lf 14966579343)) (node (lf 1925327) (lf 990895281242079240) (lf 1925327) (lf 1925327)) (lf 1135039063399416012) (lf 3277151)) (node (node (lf 7181033507) (lf 1153019920025387016) (lf 7181033507) (lf 7181033507)) (node (lf 117112149942421) (lf 1062963870798839822) (lf 117112149942421) (lf 117112149942421)) (lf 16712114405) (lf 1116979578335592478))) (node (node (node (lf 1216014782356905990) (lf 123156980039726) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16711622809) (lf 122057602613299) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 8191291202118238208026) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023743073)) (node (node (lf 101715094446217) (lf 9371909845535072895004) (lf 101715094446217) (lf 101715094446217)) (node (lf 565315) (lf 1153042462899437660) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 8781587035567761784900) (lf 16443613413) (lf 16443613413)) (lf 3326235)) (node (node (lf 105563720745112) (lf 9150666034429723279432) (lf 105563720745112) (lf 105563720745112)) (node (lf 5436465167) (lf 8191345235418162102280) (lf 5436465167) (lf 5436465167)) (lf 131407411994799) (lf 3506547)) (node (node (lf 1071961176731410574) (lf 999877188910473230) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967038103) (lf 7674539170375017906196) (lf 14967038103) (lf 14967038103)) (lf 17249018101) (lf 837768496066019380))))) (node (node (node (node (node (lf 548871) (lf 1080966174479351866) (lf 548871) (lf 548871)) (node (lf 132504104607913) (lf 1071955127135223822) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101255893) (lf 9445426601454356086804) (lf 15101255893) (lf 15101255893)) (lf 8523833435)) (node (node (lf 783713206178758790) (lf 131953475846196) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105016045559963) (lf 130853695766579) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 8781641055673546145818) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590849)) (node (node (lf 1269787) (lf 9150611967044938924060) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 1071978764487606323) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911075) (lf 9445723865418042146884) (lf 16040911075) (lf 16040911075)) (lf 3326251)) (node (node (lf 123158188490904) (lf 9298240000213807661152) (lf 123158188490904) (lf 123158188490904)) (node (lf 14966989007) (lf 8781650052977196253192) (lf 14966989007) (lf 14966989007)) (lf 9372022478413690945710) (lf 3416479))) (node (node (node (lf 1409359877) (lf 1144024265844047944) (lf 1409359877) (lf 1409359877)) (node (lf 1387172460663054386) (lf 936830094340128788) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16711753881) (lf 7674728321559367811092) (lf 16711753881) (lf 16711753881)) (lf 139105067180253)) (node (node (lf 1220629) (lf 126457259802696) (lf 1220629) (lf 1220629)) (node (lf 139101174472861) (lf 120958896988252) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194654) (lf 999906881227702340) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224686273)) (node (node (lf 51129237069845) (lf 8265042157312772997160) (lf 51129237069845) (lf 51129237069845)) (node (lf 126457663258758) (lf 792714907404632072) (lf 126457663258758) (lf 126457663258758)) (node (lf 7584129065) (lf 9445804936808404729936) (lf 7584129065) (lf 7584129065)) (lf 3227973)) (node (node (lf 125356406538372) (lf 135803645329459) (lf 125356406538372) (lf 125356406538372)) (node (lf 1513271053890756680) (lf 7674539167076483022862) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1153054011731837136) (lf 15033524320))) (node (node (node (lf 10134560903) (lf 1117024658312331376) (lf 10134560903) (lf 10134560903)) (node (lf 1564851) (lf 103364428193818) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 8781650059574266019860) (lf 16846135515) (lf 16846135515)) (lf 9445872513899808129212)) (node (node (lf 7822230220957885309074) (lf 136355548954736) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953575583) (lf 1112510067393658948) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 130857722839150) (lf 1843423) (lf 1843423)) (lf 3178761)) (node (node (lf 17044242358287) (lf 8855337974269622157364) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912455598217) (lf 9445426594857286320136) (lf 114912455598217) (lf 114912455598217)) (lf 16846282987) (lf 3342673)) (node (node (lf 11879653543) (lf 1112496869227397128) (lf 11879653543) (lf 11879653543)) (node (lf 14430134419) (lf 129754989707278) (lf 14430134419) (lf 14430134419)) (lf 1859795) (lf 810733699330375708))) (node (node (node (lf 900803497552822404) (lf 136349911810076) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825541145) (lf 12617908343) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861148) (lf 999902481704796186) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445881521099733975230)) (node (node (lf 7895918115861830975622) (lf 8486258964412544385052) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17248559295) (lf 135805525426256) (lf 17248559295) (lf 17248559295)) (node (lf 15772459235) (lf 1071977670210601052) (lf 15772459235) (lf 15772459235)) (lf 3358995)) (node (node (lf 122606218043535) (lf 9372081002112122585152) (lf 122606218043535) (lf 122606218043535)) (node (lf 1053962173398220938) (lf 7674728314962298044424) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 69826572574823) (lf 3514795)) (node (node (lf 7449468943) (lf 96766553120782) (lf 7449468943) (lf 7449468943)) (node (lf 14295802005) (lf 8781641049076476379150) (lf 14295802005) (lf 14295802005)) (lf 16443547861) (lf 954855489308098600)))) (node (node (node (node (lf 1138821) (lf 900825487919087680) (lf 1138821) (lf 1138821)) (node (lf 131954281685166) (lf 1153057303823384590) (lf 131954281685166) (lf 131954281685166)) (node (lf 16711950551) (lf 990888684977618964) (lf 16711950551) (lf 16711950551)) (lf 16980598971)) (node (node (lf 7600842271574514024582) (lf 126456320278586) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 855787295844221082) (lf 140749502283904) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364418591) (lf 9445732849527552720922) (lf 69825364418591) (lf 69825364418591)) (lf 70926621089889)) (node (node (lf 10404224882845128286226) (lf 9298239962830412316700) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 125908377247941) (lf 140753327513728) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584145509) (lf 1071986466840494148) (lf 7584145509) (lf 7584145509)) (lf 3359031)) (node (node (lf 12148088995) (lf 9372081019704308629600) (lf 12148088995) (lf 12148088995)) (node (lf 1958095) (lf 9445804897225986129928) (lf 1958095) (lf 1958095)) (lf 70926084202577) (lf 3441023))) (node (node (node (lf 4630683653) (lf 1008923973604081750) (lf 4630683653) (lf 4630683653)) (node (lf 103916265447573) (lf 129752304607252) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117010369560772760) (lf 8781532965983954173972) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304224719069)) (node (node (lf 46731190542357) (lf 139651399532616) (lf 46731190542357) (lf 46731190542357)) (node (lf 1135012671898730652) (lf 15839232179) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 53332690051153) (lf 990906279042711632) (lf 53332690051153) (lf 53332690051153)) (lf 9482770506746634698944)) (node (node (lf 10537361557) (lf 9371846801737359360040) (lf 10537361557) (lf 10537361557)) (node (lf 5436416069) (lf 8117233999950018412552) (lf 5436416069) (lf 5436416069)) (node (lf 8121098313) (lf 1071986468451106908) (lf 8121098313) (lf 8121098313)) (lf 3457353)) (node (node (lf 11745435815) (lf 666607515064238088) (lf 11745435815) (lf 11745435815)) (node (lf 1080978823360118984) (lf 103365905334286) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1153054011597390000) (lf 16107266160))) (node (node (node (lf 11208351879) (lf 1144050654123114616) (lf 11208351879) (lf 11208351879)) (node (lf 1564823) (lf 936833390257528858) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 9445804903823055896596) (lf 14967070875) (lf 14967070875)) (lf 70927023726687)) (node (node (lf 1677910035) (lf 139654620758136) (lf 1677910035) (lf 1677910035)) (node (lf 17114325179) (lf 135805525327940) (lf 17114325179) (lf 17114325179)) (node (lf 17248821469) (lf 990899682778251332) (lf 17248821469) (lf 17248821469)) (lf 3178765)) (node (node (lf 10671579287) (lf 8486403099391829803072) (lf 10671579287) (lf 10671579287)) (node (lf 876635) (lf 990888684172312584) (lf 876635) (lf 876635)) (lf 139104396091621) (lf 3539287)) (node (node (lf 12416524425) (lf 990866690986631176) (lf 12416524425) (lf 12416524425)) (node (lf 46734814781461) (lf 8117450176030667472910) (lf 46734814781461) (lf 46734814781461)) (lf 8389599349) (lf 1080949681804935196))) (node (node (node (lf 1171595) (lf 102265856147496) (lf 1171595) (lf 1171595)) (node (lf 12416622745) (lf 114361021104179) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766813) (lf 7674728324857902694426) (lf 139103053766813) (lf 139103053766813)) (lf 70927023841401)) (node (node (lf 10268893333) (lf 8855247889082935050268) (lf 10268893333) (lf 10268893333)) (node (lf 141300197728433) (lf 1153035862406725683) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876069) (lf 1153043563015045214) (lf 1876069) (lf 1876069)) (lf 3408153)) (node (node (lf 15100797085) (lf 8855446071655795523656) (lf 15100797085) (lf 15100797085)) (node (lf 14832738501) (lf 8781532959386884407304) (lf 14832738501) (lf 14832738501)) (lf 110621361578709332567638062) (lf 3285391)) (node (node (lf 131404458762415) (lf 882803942785318926) (lf 131404458762415) (lf 131404458762415)) (node (lf 134704470204565) (lf 9445732842930482954254) (lf 134704470204565) (lf 134704470204565)) (lf 1040503) (lf 1080956278874701864)))) (node (node (node (node (lf 1204359) (lf 1080969473014235200) (lf 1204359) (lf 1204359)) (node (lf 434227) (lf 98418103058452) (lf 434227) (lf 434227)) (node (lf 15101239497) (lf 1153018271563251732) (lf 15101239497) (lf 15101239497)) (lf 16846250171)) (node (node (lf 82814444134824463330082835) (lf 109964048269376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115557187765) (lf 107764757454916) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424395685918) (lf 114361827197008) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304359002361)) (node (node (lf 10404369013426501148690) (lf 9372080982320913285148) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1026932878649892996) (lf 7231763262812585050120) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8121098343) (lf 1062970472297889872) (lf 8121098343) (lf 8121098343)) (lf 3350935)) (node (node (lf 15369412777) (lf 9372081028500401651824) (lf 15369412777) (lf 15369412777)) (node (lf 16040714383) (lf 7674512145478718750734) (lf 16040714383) (lf 16040714383)) (lf 132507192107185) (lf 11275427880))) (node (node (node (lf 1220741) (lf 1080987065200279648) (lf 1220741) (lf 1220741)) (node (lf 16443154581) (lf 1071938082557026324) (lf 16443154581) (lf 16443154581)) (node (lf 6376104027) (lf 1062963871201493012) (lf 6376104027) (lf 6376104027)) (lf 141304224522429)) (node (node (lf 83418980732527781374738436) (lf 125359358771296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362592315) (lf 130854501638254) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457348688) (lf 1153035865628344400) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195139)) (node (node (lf 121506572230805) (lf 9150593959243499175976) (lf 121506572230805) (lf 121506572230805)) (node (lf 1477224663142137864) (lf 792718205939564552) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13282196226605658701896) (lf 9445804944504986124382) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3260747)) (node (node (lf 15503515811) (lf 806229004821676040) (lf 15503515811) (lf 15503515811)) (node (lf 1728595) (lf 999895883829723150) (lf 1728595) (lf 1728595)) (lf 2007267) (lf 810731505138958360))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (node (lf 2023575) (lf 1112510064575086618) (lf 2023575) (lf 2023575)) (node (lf 1810525) (lf 990888685380272154) (lf 1810525) (lf 1810525)) (lf 141304358887647)) (node (node (lf 10268893331) (lf 8265042148516679974936) (lf 10268893331) (lf 10268893331)) (node (lf 9371810785588751483038) (lf 1153057307447263300) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17248821469) (lf 1153029269363884100) (lf 17248821469) (lf 17248821469)) (lf 3293453)) (node (node (lf 10671546511) (lf 9150593972437638709312) (lf 10671546511) (lf 10671546511)) (node (lf 1925325) (lf 1153018270757945352) (lf 1925325) (lf 1925325)) (lf 9298240007368016167116) (lf 3342685)) (node (node (lf 483375) (lf 135805524836360) (lf 483375) (lf 483375)) (node (lf 14295916741) (lf 9445615749340171108366) (lf 14295916741) (lf 14295916741)) (lf 7852564533) (lf 756691608145297438))) (node (node (node (lf 25840603750407) (lf 131952670539816) (lf 25840603750407) (lf 25840603750407)) (node (lf 16711688377) (lf 120958090969139) (lf 16711688377) (lf 16711688377)) (node (lf 139103053652125) (lf 8781532969282489057306) (lf 139103053652125) (lf 139103053652125)) (lf 70927023808625)) (node (node (lf 10268876937) (lf 8855337961075482624028) (lf 10268876937) (lf 10268876937)) (node (lf 17248559289) (lf 1071977669606621276) (lf 17248559289) (lf 17248559289)) (node (lf 15906676963) (lf 8117504248913009967172) (lf 15906676963) (lf 15906676963)) (lf 3195163)) (node (node (lf 15100780697) (lf 8855473093253559795784) (lf 15100780697) (lf 15100780697)) (node (lf 1695823) (lf 1062963870396186632) (lf 1695823) (lf 1695823)) (lf 132507192058031) (lf 3359091)) (node (node (lf 855780697969049742) (lf 1112503466699915278) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967038163) (lf 792718206744870932) (lf 14967038163) (lf 14967038163)) (lf 2023655) (lf 1080959577409585198)))) (node (node (node (node (lf 1335443) (lf 1008916277022687304) (lf 1335443) (lf 1335443)) (node (lf 1482931) (lf 882803943187972116) (lf 1482931) (lf 1482931)) (node (lf 16711852185) (lf 999902481302142996) (lf 16711852185) (lf 16711852185)) (lf 1711438235534573684)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021045) (lf 114361827221584) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612319) (lf 130854501613678) (lf 140202699612319) (lf 140202699612319)) (lf 141304224751857)) (node (node (lf 8043618171440365453450) (lf 7379508369780556333096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15503909065) (lf 1062927586511929352) (lf 15503909065) (lf 15503909065)) (node (lf 8121016361) (lf 8781650092559614853200) (lf 8121016361) (lf 8121016361)) (lf 3522881)) (node (node (lf 125356406538402) (lf 135799618560020) (lf 125356406538402) (lf 125356406538402)) (node (lf 12396716473473078771784) (lf 9445399576558056931342) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 141303419347153) (lf 12483387450))) (node (node (node (lf 1006706695) (lf 1035953267949748324) (lf 1006706695) (lf 1006706695)) (node (lf 1564857) (lf 1153002877057654804) (lf 1564857) (lf 1564857)) (node (lf 6107586587) (lf 1062970468271357972) (lf 6107586587) (lf 6107586587)) (lf 139104127525053)) (node (node (lf 99516339626117) (lf 138553498501216) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228243487) (lf 140754065784960) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490653) (lf 1153042462698111068) (lf 141302345490653) (lf 141302345490653)) (lf 3416479)) (node (node (lf 14832607389) (lf 9150666016837537234984) (lf 14832607389) (lf 14832607389)) (node (lf 1712329) (lf 8117261021547782684680) (lf 1712329) (lf 1712329)) (lf 16040960235) (lf 3211601)) (node (node (lf 8486285992611741450374) (lf 135801498304520) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430150867) (lf 882808890587643918) (lf 14430150867) (lf 14430150867)) (lf 2023603) (lf 1134990678310223896))) (node (node (node (lf 9740205152082650513412) (lf 116558702215196) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3825639449) (lf 135805524983834) (lf 3825639449) (lf 3825639449)) (node (lf 53332555767837) (lf 1153018271965904922) (lf 53332555767837) (lf 53332555767837)) (lf 140204578824383)) (node (node (lf 14429642899) (lf 8264852999531353325596) (lf 14429642899) (lf 14429642899)) (node (lf 1441222253865320504) (lf 999913472794427443) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 17248821457) (lf 1071971073140834384) (lf 17248821457) (lf 17248821457)) (lf 3244303)) (node (node (lf 14966841503) (lf 9298239982621621616704) (lf 14966841503) (lf 14966841503)) (node (lf 1695883) (lf 999902480496836616) (lf 1695883) (lf 1695883)) (lf 1135037413930598604) (lf 3318163)) (node (node (lf 1342130966965370914) (lf 1153057303420731400) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14832804037) (lf 8781587005880947834894) (lf 14832804037) (lf 14832804037)) (lf 16712114357) (lf 1144001176099864606))) (node (node (node (lf 1216014783430647814) (lf 131953073193006) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9150449853405299277976) (lf 15839133747) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811278492) (lf 1062963871604146202) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023743041)) (node (node (lf 10268876937) (lf 8855446047466539712540) (lf 10268876937) (lf 10268876937)) (node (lf 1613893) (lf 1153057309057876060) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 9445669822222513602628) (lf 15906676933) (lf 15906676933)) (lf 3490077)) (node (node (lf 123155906789528) (lf 9372026963314640552008) (lf 123155906789528) (lf 123155906789528)) (node (lf 7449862223) (lf 1062970467466051592) (lf 7449862223) (lf 7449862223)) (lf 140203773452463) (lf 3252619)) (node (node (lf 1071961176664227982) (lf 999897533097164814) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761431) (lf 8117261028144852451348) (lf 1761431) (lf 1761431)) (lf 16712114361) (lf 900818890849321012))))))
set_option maxRecDepth 524288 in
private def p28959 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c40e879f0f811efe386822b061a19ec337881b0036003c3df87c182f203123dfc7f1082e14d441245ed8f7e19bc3e0422b8f220c343f281790a5a1c342f687cb0fd61f640b9879d0ba61e5c3c987b50f2a02b4160822a8fd70c343f281790036003c06187cb0fca14b4186870d0036003c0bc80c5082e367c3f580590f2d1f2e3f2830d002a003c3e583cd02f201946c347d9843e0a9413585e504711f2e3cb830d0fca14b438687cb0fb220b433b88288fb3105c3ec47eb904e19dc41047d98a62365a3e5c015001e01940b98179098e006c29a87a5082e367c3ff87d90f96030c0568d7e8fcb14b438687a10f5719ec3da479f882e14d4413452d8e1a0c343cf852d098e18242fa82f50cce0b3c16987ab0fca1a443f747ab8f561a443d6c80703ae1fda3d5c531102d14b630485f5098e199c33182470aea134429685e10f561fb428887ea8f5717846d9452d8f5a0d941b1801d003619042a784ed0b9a0f2c20687a30f2e14b43d547ad882e1e8c3cb85210f591e7e3cf870d102a20ec3438683102d20ee4248691103520563d9830d0e1a1a1c3f285f51076147c2e088150aea14341268d9c903f1ecc34387a08f3f1c3440f879f1b7e1e626cec4c70cd1365e29a88208f3f0b246bc81d70f3d35e603882210c2a0a5240fc7b30d061eba3fac0b308be042c5ff430d8e1a1fd46e1830d10172074349883c861b1c343fa8daf1b2e17ec6bc87e910221a4441b85350a56202c40f8833085a0c346d64d798e1a36bc304868f0d26205c41fc7e5107717d428f852b102a204c417c57509ca143412686648feb365c386883f1b3a1fe46c982970fe9202e29a851f103e0c7c41a47db81a603444178d790fb51fe63fc883d0cde20ea3fcc6850cf221423facdbd0fea1a144058dbf03ae1fe26dfc06f040a36fa3fac06f100a0bb40eb8dbf0fe9370600e80150aea15ec0df4dbd9b7a20dc34288489b7b1a0c347883a9b3b1c346cb8dc1107f007400787a70d1e1a1433c8dbb107e36743f8483f8f4e1a3c34286791b7636f416487b30bea191c304854f0cca15d428f852b107d36f600e800f1b3a21426ddc36506b2212c42486470c12156c6dac5e10c8936c641b86771079366e0eb87f49b2f0d8c1ac8db108f604f43868db11b2d08ae068822a9b2f365c33c87a69b2f0d641b184791b2e1e9c00e800f0d1e1a4c6cd85b50c1236f440e4d9b803a003c6da86391b76366c40b4dbb803a003c6de4db58c8617946c94db38a561eaa6d8c70d07c60f846dd813f1b6218ac6e081811b8636d434786930fca205c40e85f505aa19942ba8db29b6b1c346e187e9102220f434885f505aa20dc33285751b69370e33c867b1021370600e800f054a06726dfc57b03f536ee00e800f1b7636f66dc819c9b4301c41108da09b7736bc23a81811b7a20446dd86910cf620dc41e85f50c120b5432185970cc936f634786790d2620743f288170c12190c2a7852b102536ee03887cd181204946284db9843e09ac11c4db78a9e190a6dac51f106936ce28f88149b630d8c1ac847f1b5e0a8c6c94daf9b5e20ec34388109b5f1a14349881a901b17d44064dad8bc2153c28185c10c8135e616a8d7890031f4c40080710036003c3de80c3015a36ae5fc812918391d3e2f286448d871794304864485b31d3c16c86c30e3d36a607d80c49b4f040c0324da5899a11ea6d1c4e50a053686161828e9af301c403780e31af1367e13585eb043e00740078d9e8e1b1c343d84d9f854a08e41f18d9d8c8e366e2a781a09b3317cc2ef82710c051dde05880ea8d8b1b143bb85b09b2f0d8c1ac813f08f536566c686ee9b270074007819c9b23090411f86650b8214326c7c35f002a0c9238dc71b1b1b1e1c38547098c2a199a115c25d042e070c384822a8e1f1b14387823a9b171c2c35f871b05b11c362f98d8b0e1a180a6c5c01d0bbe003c2ee81a28e1b003c13886f3803a0672360c21701d61bcc11486c10e19362626384a29aab03ac11d8d550dd936062ed8602901b0b243048d810ccd1fee3fd81d71019361e3d287910036003c3c980c5015e131c0b98d7f0f2936162e282589b0718242e64d8186c60d7c0b884a49aff01c40378b111662052c5924d7d8bea0b4c33386690b8a07ac12c4d7b90321a5441c4d79894205a26a2c2211a8935de30786409aeb08842fa86150b99351630a8d44909b1a34426474d8f1a1d320fec6090cc907ee0fd824d03f935ce26880fb027a061a6b8c18b037d1bae3b786ea8c97112408d46478c9616d432342938442183c1494d6f8bc6192215cc2b905be08ec6aa871889d717dc0db84eb0a1935b64ad89890d2226324c9c95d132619d44ca4d6b827a0fac23d469d8bce140a17ac69d0592199a13cc27903a50b9617a82e504b11da61fd83248d771aec3b447278efe1c9a6b4c27303a6093417d4d67909e20e434088189acb09cc13c81849ac701bc0454d61837613942864d5f8daa35763b787548e0b1aec3824d5b8a7e0d9a6acc5a30761355e22585cc8e031e14380470984761c246aac78d0e1d354e0e680689aa30db42ca8389075d353e3678d4d8f061b6a079c0f304b1352e3c186f49a931bdc3c286dc876b0e2c04543b387660d4c1da4d478bee06cc12c4d45859e0a526a1c397011d35060c88199004134fe0d9850c9a7b096c69dc217044d) (q (ReplayFast.packedGroup 6 0x1e840bd8790845316a4113801b001e1d8c20887b70a5205e406287d902e61e943ce87950f26174405680d101d61bbc35f870b045114a62d4800f06b20cb418a82a70d8236b429446c1844e16a4153867b0d82131c196835f002a1d242ba83268f6f089c3b184110f211eae1b2801d043e17943fa86408ec70cb46c745298a52204a360c00f06b20cb418a8dad0a52210a2d4c227082e101c6c742758c1209d43a443b98f421eac3d842a7854e1eba17ac01b001e36a2153c22706be005415382d9882e101c19242a7854e089c16c85f50c12131c17a42d982e20a9c11381790036003c3f882d90fb205ec06242d989a2006c007817901960ee41b2835f00de131c0bd81730d8220ac40087dd05c20b642d485848d8305cc0bd84db098e006c007817901960d941af8677105a1f5c3ef859105b23034100858487731f4c33b87d485b301c41dc84db0d820b645fe858f18090b660a582d88d83311c2c78c34877302bc05987b685b301bc268812917310a9e153822702e21fc440c8677103a0b642f0852310250b663f8881905b214bc40742d9898e105c00d8363081a0f2c36042a7844e05c434882a70bea1efc3f78809056e1d8c20b8423081a20ac3de883104c6034c2f883b905b20fd2360c5f50c120d941ac86670d82091c2e684e509a218242ad86408ec717d43f7860906ca0d643b184d1098e199c12387bb0c82156c1af801509ca17341fc83248f77208c2f0852510811d8e411851910891b0630485f506ca0d7c3f64647815a1b02153c67f0d2205c43f8884e844f05c411382a70fe21fa22d4c1af040207da153c227054e05c2296c015001e12de0818066854f09cc3d782a708eb17cc6c042a78f961ec2113c47502e2007400787e1040e0a94113852d0b51089e23a87e1054a0074007852d08ea1f8415282a7053605c410382730c8e0d941b1835f06b2007400785af07320b843fc81d3034a09540d781b30bc2161c30486670c82121422b847b0ff6107425b87c90ffa085c11344b784321f143ce822784c2174c113870b0d7e1bbc3b184b70f761f6c05680ea8f8b1f343e284b704c2174c1138d8d0ec51fee1af835907591fe61af83590fef0d2c1d647e18fc2191a3fac5cd0a9e13b23f1c3d50b99191e0b887f10f6111d623a8d9902e211d410f826d0bca08e41b183590c8e18243fa86448c8f191c23a8171043e09b42f2823900e20a4c115820705f603ec16382c50fc603043fb47e386be0d8c25487fb0ff21f8c33c8d9a8ff3202433c88048fc701c441c87dd0fc61f4a3fbc20708660d0c6b4464782e211d410f826d0bca065c11c836506c60d642ad86470feb0f8c3f9c13d08f511d60b884750fe317cc3f7c27b1b011fb633387490bdb0b4c2c144758f621fbc2f68475003a003c3f681a48fdf17b423a87f08fd31fa441b88470d26205a3f4cd7b0fd21a3c40847ed8bc205c41b2836306be0d643f687e90d1e17d430488110fde19123f8c61d02e20d941b1835f06b220dc42386790d261fb46dd88170bea18243f7c47b04e60b2433282fb040205d42c18433063e10b23f4c6910d2620da3f2c5e11b6d1c36126823f03a517b62f681710e1a1ec43f0c7a70d261e82386c2730592081c17d45ed88ea05c400e800f0456081c2f68175086635a41a586038a5a16ba2f6c22b00e20a4c1b1835908f61f943f08646845708ac6b34475803a003c2f185ed08ea191432385bb0c12180c38687e88fdb36c434786791095180e30181708fd300740078839109e19f429688468bdb178c038829302e217b43f487b10bea180a3f4c1710fd2359c3f5c5f30c0709ec30147e982e209cc3f287e78be6180a3f2c27306c60d7c038883910121f4c427867d108e081c17d82c70fba12a43f1c48b0216319a3d6c0fb018517b60b885e30bda09cc03882930f5a18243f18805107a19dc41b820705f60b146cd47e384e61a3c33c884b040e0bec16287fa8f5b178c2f680710526190c3d687e1803a003c386c70d0d1e19e4296884a8e1b0074007883d0cee1c323d6c17104e617d4164866505f608042cb87ad0f971a3c3d345ed84561824321801d001e17b440886910e1b14b441b45ed803a003c3478693102e14b62a781a484eb165c320417184ea17b438681710456182429687e910221a4441b85f50a3e14ac41a882f106514b6386869302e217b413a822b0d1e205c304883e8457370c4054171845603ec13a85ed0e1a1f640ba81710f960a6c3c9852d0fc11f5e40180b3105914b607d836306b2102c20a847b0a5a1f5a3e5c22b04ea17b438687cb0fc320343d386790f691f2e115817504ea03ec3ec85ed0e1a0d8c1ac840b08f6191c3e587a70d1e1eba3ebc0710fd21f9c3f087d70fea1f8a3e5c01d001e153c0d142758bda08ac3868daf0ff209d42fa82c901ea1f2c12c821f1b251f2e2f6870d1b7a1fe41158daf059205c42fa836306be1f2a114c217045202cc3d247cb9b8219a43e0c3fb09491efe1678d788f3f085c11445ed8456108c2f6870c8e9317d430486628bdb1e5c296c5350f450c363c3874884571c34186852d04561efc2f6866f0f6517b62f687f310a21a1c40e879f105a1f0405781790fa91f060bc882d10a20d8c1ac807100de12043ea846317fe2e642638173187a052c3ef47bf8e1a14b4115830d0036003c3df87f310a2) (ReplayFast.packedGroup 6 0x19240ec1031037073403546cd8e2e1b3240cc73f00db1b44039406b80d6003403644d386de0f7c01d8314834f0dac26983b0833f069c009819e83e701bc02781f30115205e22285cc8faf1abc3eb86b08def1e1437b4815803e0322406c06f089e059440648138d921b463c286d0902300ec18b479580e21e523aac7550ede1ca2407c44308f5203608d801701111e960a887a49017184c3334375804a0dd2404c04500620192403c8a1113219e444e46038982110c301480582060612401c0fb02fd200600687fa8ef31de42d847fd803206823fdc01903391fe623287530e7d018e1e6848080c3018c00080608fef02e4374c77f0dd11fd604981148deb1bd43c1872285230884148471988861c623f7c4cf08fd1fb62a385450b991f861b584d507591f7e07480c48fbb198425447db86d613543fb47d78bb619223eac36f1ad51f3630782908f9712c423347c987d603120d4c34d03511f1619683ac8db31c5c36c47bf87be11ea3a9c7850ea51ef62218657097e12a23ddc0710f4b026c32547a180de011404447958136113c08d478b879a16a23c4c35506a60e762fc85f509450e6e12485c90a190dd603986cf0da21e0c3c286f50d920444002805e837b06f41ba8789073a0e6c1bd837d095a0d541a9878b0f761e923c5c1bd06ea01441a987a0837b0dd41b78789037a1e2c1bc839d07360dec1be839917c634ac028833b0f2a16bc45443758f1206f43c5837906f60df41cc83751a111e6609f81868f2b0d641a981f101150dd61ba805117a517fe09281a886eb12b41ba835506a60fec25284a3065605640ae815f0bea1e944f7865d0a0e142c12c81050bfe140c2e683d5079610b4008801f1b3209ec0d145ff87c217fc216471f824a1c7a3c4c1bd06f20e741cd837b06fa115c25a87890f321e523c4c4ad0f121ef23d0c33b0ed11e2602884ad06a61e2469b833b0f420c9a3c4c35506a61e223dec35506a62fd45f787bb87f60cec25183230aea22a23dbc02500bd1bee3b786fa8f57166c2c2431187f6128a0dec3110f160dec1be84ad037a1eaa3dac1f70b0d1eae1aa835307f61294251865702ba1e965ea836f17cd06f61bd837d095a0e641aa835308ae0dd41fd833b09460c8c19285f50cae196c0de805100a6281c12c81050f4718042184791837607e2188c78b06f20e741cd837b06fa1e44188805117d51ab607d83e7018917f61ac835301110c46256835306760c9419385f907f20ffc2fe831108120f9469985070a161e8c2e6865505ce1ab43128bc506a61e82173c2e705ee09623d1c3590d3f089411180208bfb0d4c19d83250bf20c9c25683590bfa2fb434f81bb01151a7e58484ad06b20d4c3d184330c021a7a3d1cb0906b20d4c082869f895602222fec35306760c941ff83f90bf20c9c283850b0bfa1e844ff45fd86b217f43d1869f17d51e8e219810504b20b9c358859b0aee2edc2558d428bfb195432c85cd04b217f408284328d3f0d5c1ac83530c02096432c81f51a8616141ab83550d3e18042fe82590b9a0b3430d47a19ac615dc454479186f20df45e8805106b20d4c3c8808a8f3b1804359479186f20dec685837d0f222f423c5c78b06e60dc41bc837d095a0d541a987950f321e245e7479986fa12b41aa8353096a1e245eb47959a1a12d4680478b86e20de41bd837d06b20d4c3c58bd11a160144045879183e2329a3c5c3fb06e20dec1be84ad06aa0d4c25284a30cae05745ea478987f61d8e0ae84a48b5300b42d4473b80720dbc1f583148957055c0ad8258894f12ac1ad84a68af30d741b084a48ae715e42b983668e1317d416787088ccf17d4333472584f6074a05ec21f017a09bc11c428f84420a3a390c05d0db71b6c3c186c68e3b03ec0c342b9857236bc42688388e37090c11f81688e33130423f46cb8e760d42360c1e30e7d1afe1d086538db21c5c3a3452d89a211fa147c2cd051d0d7e3bf86ca85bf1ec434287a6844f19b4113428584320a1216dc71b05b50ae66d7881884c710f40a581108353024c088404183521e54020826302de1e4a131c1a90f2a01040388c5f0252134465f41e38f0a1c920d4c07118be01bc5de814b198a051c0a48a91151a0ae42608cbf02521e4c0bb81790f221e8413182df0e3a1c643c0878d0e261e2c11d81a903c61e640fd81f70ac60b4c32987b4857301c462f806f177a052c662814506c60d7c3e040958c7e11fa020c04116ae0d0c29640418d8205ac3c8816d0f42098c35f814500de2ef4548807118be2a34012803f00821e0c367807280831b6c37a804100f60d340f18111012a0ae238fc09300e60444385cd4b0d9d16a62d480728d831e4c35fc07118be0d8c1ac8123024a04a460b8cbf0c070f8c23d45a9860a010e36c87170e59010603e80810086010415c45298eb21e0c39e42a79a9e01f213ac71f0e421e22114c0ff00cd089e11487a302e2089c15385a90a52131c26887f106c6006c20683cb0c060ee400e800f0bea18243a4857504ea1eac2f081a48c0716a400d8363044e10341e582a709b6134400e800f0b5a16bc2a786030bea18242ba87ab0349180e11382a702e216a429487f10771174616881f68a53136c00e800f02f2081c17a87d90c0508a611384d1045110460cb82aa845305c43f882290f6109a60948bfa8453089c114826904ca))) (q (q (ReplayFast.packedGroup 6 0x4a436e8c6303c6026c6bc83049c0f0bf46f78c1b006e03ec05f8cdd153e2a8c27784fd09ee0c1c39686d900e604a463180710136031406183d903261734010845300aa014c6c68153109d37ee6fd8c969c0b0e0466d4dfb89a233741b98b5b007e009405f8a9f154637d46e38cdf0706079c3c187790dba1b7c0f1835f060a017c02e83cd038202bc241847b183618e440b80371bf537d61b984fd09ee37d2701c6270b9938060a8808e9bff11442e64dfd8c72205c1b34dfb831a06826fcc1511b1937de01b81a1003e03126fac81708fe11ec31387e29be714f437341138252044a6f8c81300e537be09583d10b5120be01d882e8d5b00e43564831807613fc4184ded862e0c541b384f509f60f0422685cc9b8700d46e14deb83920192503c6330aad0cf61b8833d09fe281a6f4c0350206370a6f3c3d10609379613685eb0471378e26e86b29bc300ec27f831a9bbf1acc35886090cd5377616786150cd5376e272850c9bb31a5c322478787061e1a6ebc35306ba156a6e7c089009a09623dec37100761ef26e3c53f0b2e156a6d3c6fb06a12a860198045039a369a05fc0bf192d05ae1ca84a8817f02fc5e08cdd02d61e042cb81f102da083a0b5c0bf17822a7c5518aa100a21dd41c88d6302d605b40ad815702a207a412c8143039608c401b819f033a09fc4ff801f064e106c0644aa199be14f405f8bc11542333417e8123027a04cc60d8c6301261dd40a2815d1b26336c21e86cb0dfa0442550c03b19ba0dc43dec4ff06760c5a1f2c5430a820f5e1eb83e50b9902fe6e38ccd1b9e337454f8aa3017e079464b4211887204520f2c0330b2e07341068211042607ac07987bc817f337429f8c970b2e048c69e86d30e4e0d7c3678d4d16b600fc01682fd19ba2a745508333060e16a402f805d09de07040e181c50ab6067c1b98cd907a2306c09780bf18c606840c486b9019e03ac376870f0292079403d40f3820203ca6eac40501cd374e36c80729ba30ffc0734dcf99be0e0c09181e7192e1de46e6c033039a372e0258da69b93062c0ff4dc799ba371c29f837109fe156c2cb8c969b8f337c64b838319ba0dc409181e7007613fc18d8779039a06840cf80190bd602f4032477996b61de469e4dc589ea17326e1c33d0096019a6e0c657094536fe0498127022136f612c8dbb81ba03840104db79a9a01f26d9c6fb0dc201f26d8c153023e36be3ac852c9b3f012c0104d9d87f60c8a6cdc84d060d365e07480b68f1f040c035474b887210dc631874b19b51c5e1e683148bdf17bc38b878e9b270dfc1c18cdb02ba2f026c8c2f902f9363e17c81848a4b1494293805e9b1b04bc69f4d87898e12926c0c4370d9535fe0c580209af70f742e64d79879a03126b5c12f0ef9359e27c85010b9935861e88308909f00dc4274d438ebe15b2004cd4b0872045400486e68feb10e43fa48418066210269fc09b0235209617188249a7b2d6c5ebc02500e52c260f88d62901b056412c47dd96b61f3601f807c8f7b209403247a581de03e412c478d871e0c923c0c1f10f011e1e01f878583ce01fa3c1c03f00fd1e0602889ee8eff0e44046477d813603123bdc615059e0a42002c14b04c6001403e41d1803e030a0e4c1c903a209623bac3910ee91de601f86cf1a9a01fa3bac05101111da61c987dc8ca317d46c845f1871a1da2182c2fd06090c2617e830886070bf4181430785fa0c1a1fac5f107e917be2f786508ecf04bc3d2475984421f323a5c39510191cce1c987bc8e2f1e04399423b8f0208ea35ec7170d791c1e38b87068dfb1c5c37e46e58e2e1b92389c7850e25002e3c2800a8e731d9c3a546ff8ece1bfa397c7750e5d1cde3c38778812f1e3404b46b98efe1ae2373c7830dcd1ad63c186b48e6b1e0c3ac45b18efa16c2399c77b0b610d4639b83508e631cd41a847138e660d42388c73906a11b9e398835084771c4c11d46b78e2208ea04bc6e7012d002e35b800a8d7b1af400546b98d72002a35ac6b50015281e01a831683fb17d40fe464b80e2192a4ffc5f71ac10476038811c823301c408c411f80e2047a090c0710241021e037808693df01bc6a1408f80de023a331c5f50cc50a5611082948cd717d433546658bea199208dc071023519a62fa8668814b08940524239843e08e22ebc5d71a7916fe2fb8d3e8a1b17dc286408d80de0232044c06f01110ed603783b483e70e5c0f9439b8b7e0e6a0b8c66d02e11dbe1e6847a8edb15bc24a876d0ebb1dbc3ae41bf8a1606fa428c04b01ee00c41a18066909f096407c8231018521360f186c8909711243df48498a020c6a3dfc4d10f7d211e1c78366902f111c40b4845838213bc0d0473b86761cea421c0f7006221060e680648f7f0dbc3df483f80960d0c081883d8066019a41dc443098220e61c687c0905703dc40481d1039212ac415817c8f4b01bc3d2408b80de13446b980fb07c60bcc0bf84ab009e07a4045883786a60d6c23d483589a220ce03781510c96060c00b809f05c60bcc043877183d209623afc75f0ee120c61b7882f87be0c6a416c64f0add1d8e1ca844309821d8a415c4ab00de0b8c1008259009a021a414c03506de0f7c413c3490629208607b8820904b0bcc02348238d921b7402e807d01d201260a2817e808f011c024421185c607bc108404980920962410c0c5002e) (ReplayFast.packedGroup 6 0x1441c883249e3b16441d3485790ce218c29588569e370cc41d04e1d801a387278cc3870759384608f8e1102353c5e1be83a09e2b052c3e6493d8c7e18f4281492d8282031a18dcd6700760c6a494c93d125a145c4944f13807e3a4402f4f11827e0aba787c0d902d1036e0148d9b1e15035e06d80d700413c3618386c107413c2e198802900b93c261be807e9e0f0df4390c03f0e4201fa782c32f066a2712781c13f0c6e11f2002cd4b1a9a0e040024f018da21cfc1d14eff8b263ada666c02d19993bf606f80209df7141c1954ef98bee17d42c34ef7807e01ea77ac37d074525e601783049213147c484493d8a62146c4bc45198a3214bc299893c9de70d841ad8ef18bee17d42c04eef807e017a776c03701853bae04c80c29cd300dc06380c5043e39a2774c3890b320eaa153c03f054d1eae32b87aa892f05141f984969abf04ac76a8d5f08c93b9e21b83790e25120e204832488fb11f41aa84829dcb0b440fc4ee387160eb2770c64f09293b7e176820e9dbb04cc3254edb889e05542524dbf887236fa76cc75508d1202626e82f1030d058e3aa846482c3058c0b088089daf194c1d24db19b62046a07ec0fd045e030a76ac02b025601ca769c6c106093b460948ecf805a01ca766cd99033915662ac83570ac13b2e2bb8ec98376143234fc44f023906d6010869f036a0962763c60b0c1a0d9a762c0390676387a761c00d00320692760c1f51d7f056c0464ebd86d613541d84ebb80a20e446b14eb986f20e7c29484909d6f14fc2ae4eb58c12199a759c36d07551f2e21b87ca8f2b052c21e879500f93ac6221839306cd3abe2cb83970b053ab61bd858d07453aae257839e9d530b543354e7b899e39ea753c1511a7d3a961ae85798af2128c16a86649c97392c69f4ea382ba0612750c13d01153a7e09988329d3b0d842ad4e9b8266112423d4e9986c211ea74bc4bf1b813a561ea83e116b535ee1f78d7a9d2739f41d040f5820a03d412c4dc187263702748cdb70d8d3a3e09781551a7d2a8e2b0855b0c162a8a746c03d1d113a2e35c86d29d130e540ae80889a9f353c3c34e8785f2084a742cdb70e793a0e37287469d03076403f4e7f8dce1cf273ec6cd0e8d39ee31984789ceb2c240278e749cf310e43894e7782ba1e020b5c15d02d539d63c081f109560bcc0e582089ce71b74738c1e3060939be29f85849cdb1c8c3ef47958dca1b2a0b2c1650f2939ae6a68e4c9cd3026412c4d439a861c42733c3e70191399601080bb0349398e0e0820c9cc31b3402f4e5f89ca173272ec44d089613d272dc3ff06491f7e014830500ba0f343ef4e599b3210b2720c3e71c8137ce08f8df30235395e02583430be139561fd850d0655394e29e81de9ca3182c2e64e4f8d7a1cb41834e4d828a1f32725c2cd023d379e0178de69c9314f42b64e4780aa13ee286832289eb13d427d85cc9c8b15b43af86e29c870f7c720c33b0629202602287710392202271fc4bb08f1202607e88089c7b110c1b984bb08f60f841ea8e209c770f946f64e13813604dc7094e3986fe1b9a3b8c0890ee2358a71bc26f047138d602288409c6712ec23d477185a21dc2718c43506cd38be04d811e9c5b0d9c08f8617052138ae3648e298da22f5a713c1930041389621e81109c47133c23c4d9387fe096239cc04d009e09622d8c3711b25110601d835508a611446b3831a887f10fc22083d30e7216c2710cb5b06cd387e1b883e70629387600c81a29c37051403e4e19826e1df270bc05504b106a60d4807c9c2b026c0188e1387c603fc0624e11859a0a421fbc3f70795383e03e8d4f00e538361b9863907da1202705c11f1be70b343ac4d9389fe371a66fc03f00b933366668072992f14fc423481b8086358205fc0bf0206206c64b4cd98702052c040481b99b2206c05f47a182ba0e543d04cdd87e614141954b09872e2c2266dc103108133661a180be999b010c1834b5b8a862a8e2a085cc84c7024c0928262953f06740d084fd04711de608184d1030e0b8c179804710811dae6f986ce817f1de43b58b5b017e325a3a5c4ef060d02fe66c806f017e337454f8aa30e960e440288775064e0c945848d63028a05740a883f319be07a429e8cdb1b2614342e385c10a8211544098c1b095a333424982fd1a7b1c4c3ad4c1b86e20d9a5e0c53d0e252d6e3b58b5b1a7a2f0460d8ccc97831dac5e04e09806e0312703c3f9079538161c087829bf7070402f4bc1819a33723bccbc10ed62d6c66e80cd199a0ccc3bc40cd86e203326e2c41f030d35e61fc809d079534f666e8373017e2a7c5518333199a13443df83df0906111c22283130c723712631c01f034120461c18784819b13fc40840c7819a0044063476b865a0cec66682fd0ef22f0460d8cd9192e01441c880bf153e2a8c58488130eea1d2c6b18cdf081a131c26e8d9303c214f41958cdb19c21c4c282858b0c9e1dac2b84c1b95462a7c05f87791782134464b881380a20e443ba8d6303d212ac17987dd820a061a3bcc2fd16b600946fd8cd91bde306c07d8e07192e1de466f82fd1bde306c01b8b5b004a02fc66e8dc706aa204c06283cd0b520c14094872318c635346c6814502aa38143ee4813806e2d6c01f801f0136068463181c102521edc4098d3c8ef30bf46f78c1b006e2d6c01f8025017e0e0c0f3877900fe)) (q (ReplayFast.packedGroup 6 0x112436e81e30f7e134466b847b079a3d5a730ce610e5936ce6d98dbe9f33136c1d94f97808a2c227cac09b02313e4e09780ef029e136c0bf4d7f80aa35fa30fc12b16b90c3e187850306e60fc2302c6690e120b2415745cf81c605a216ec4db076109d614a82cb0415099613285cf0c0a0b7413a861e850b18141424f9185a619a27c7c2cb05293e365e5814b19dd0a9e1538bd68adf0e0c2b747d38ebe1d141d241dd8c4e14e203cc07700f21ad40ee86e68f871f0c29887d28f93003c00d87c89c57009401f8e2b00bd3e2e2cb8eb69f1313bc66641119f060442138c27104713e1e1b283590ab93e162ce8ebc9f070d3403e47978f2e14c43d84f819a9e2f5a7bfc63f0ab9025609f80949efb1c9c3984f7b8f4e00827b8c33f076508a601882289ed70d2c793c1031e4d123626d84850cda193c460866905920b542464f2b8bba1faa793c04b10793c5631e85cc9d970144010405b80b632a26cec3ff1593142c12c477387023c522b8cd4d0e7a15ae19a83a2875b01443a285710ebe0d3c2b5405b80b60eb467d877315912b3e1c68d9c8adf15bc03f4acd87f63caa564c33516d91dce02d832d0ee5016e1d68cfb0b122b345648ecb17a60df41d1873f0e7a1d043688d4d06be016c5b6802517ae00fc7bb812300fa01740a280e919a60bb40c080f31daa3daa079c783035600fc03e802500ba034415f8f2680b70eb467d837d00b62b2c5678f71185a00ac76a80731a06048c0928c7519a61124176820903c202040a2817d0306047426b82cb0b4e07ac0794f71806203dc032803d00fe078441282089eab07c475d4f4d81e638d2765cecb075a33ec2c48acb159e3dec7a683a70e7e1b445eb8f551d761dd40f681e902a21e9463a812518593d56091818705da334a7a6c3ad19f63dec2c48f551ee234241bc84b30746344439f82f90da23d340c34f7b95422db273fce7f073d3dd601f80e9028a3a46748805c9ee305747518395040a02327aacf551e6e34227aac3ad19f6016c5658acf0966344417c81051eaa08227b6c03f004a0e8c39f873d0e821b446a6835f17ae01f402e8123028a03a40c04f6b89a2340a7a6c12317ad3b2e1d68acb159e137473a85a6875b136c1d6478f84fa11d21d6cf4d067e1e3c5b6859d1a1e169402d8acb159e0e146f88f6b075a0dac6818f6d17a61dd40288325064e038c4ff8ecb0ee2171c2db81a1033e00dc6cc826f07e210ca7b6c02503c20e0c3c186dd0da201cc76a81230e3a30b27b5cf4d00b608227a6c33f0f1e2db42ce8d0f0b4a34442c482051e9a19343278d09070e0eb41aa83108ffb00343fe4f4d9a1e3db45e983830f0e14f40f3856f8dc61d7c2b74df1803213ac193478f86961dce02d878e8e0f15b43838772876b0e141a0820780960c9a02dc1c104063dd467d8f7d1a06081c02d810316d9016e0748f6d01f62f4c616803f004e04ac6f8805a840f3d341968f7d1a063dd467d859d1a1e1694688820704060ed47b684db1ee22f4c0c28d09070605147b584370c9e12543b086e500f90ed601e83b517a600fc7bd4f4d9ef63dfc5e98f7d1a063dd467d859d1a1e081c7a64f51870a3d427a6c03f038200947a6805f0d921b4476a80fb18593dfe7ba8cfb04063db27a6c025070600fc02f8f130d9205143688f4d02f93df67ba8cfb1ea70dac7a94f759eea3dee0e68b6c9eeb080c7ba8ebb17a53dd60e08589007e0df47ba4f7981d212b40c24f7786fa00fc1d18e7d00bd3dd619a8f73874639f43db4f71870a3c641fd84c306aa0c8c25284a30b7e0b542e086649edf35343c34f6d80a20ed27b5c4af096233ec2d28d109ed31b747b3c6d11da91e6617687989ecb105c0354f63813e053c08d4f61846606727afc13b05e20aca796c1cd042517ee29e8f2c8a7313f427b85cc8a6f17ec6cc85390a6e0704277819e8edb02246b1814503c21db27aeced71da915c61c887450e7a1d7c39a8495092205141f9808f0656078428285709eb705bc3ba4e9d82ba0fec047832b094e0784282864d0ae120162578379074906f61d181bd074d181e1aa8e9c8bdf00dc11981a3003e088c0c5884e89c301c4051845102360d9c0a2837700f9123626d880487770dec1d142c186fa0bf41d1873f0e8a1cf40f187130ebe353418283070ada15bc04083bb0baa138430382c1091a17ba78cc4c31e313d66014833106093d5e01683049eab07b40f480f5095606122a5c37306c2152c2404f53870a13347a8c33f07593d3e1bb87e08edf048c3b74f4d824601ca7a5c4d907653d264ff83129e6b3cd461c833f1e920db46254f499e6a30e41bb8f4789b60eb27a2c1510ee9374e1b4833906291d5e2338dd30ead3d0e1aa83ac9e83028c1e54f3f867617c279ec0510be13cee31a855885d30ba40e582129e73110c73dc3731cf53cd61be8b9d07320de479a8f3782ba1dd279acc3506f6311a3bbc25f0eed3a4e0128e929c2f014c70b4f3381363822798c25303a53cbe00286ce9e5b193c2b54f018b123c02795c443071a128a794c331007e0df436786d31a9a0d7c03f807d00be3c2c06882bf03563c9e1338d549d2700fc1be8e9300b93c9600f80130191205601b881503493c8e1bc8f1a9e4307340cf47438e860e823e6c73f0f99206609288188d7f1afc03947cd865e0e8236dc03f06fa1f3436d8f0a9e3f) (ReplayFast.packedGroup 6 0x28dc01682fd150e087410d8037157a002c35a86c90d9e1c8c7678ed10246298455d809b13b20cc43ef4abd807a00fc42189d88fef00b410e82171daa0f443fb481b806e3d823e3c02d10363b522f7c21d042e17bc51b802b1daa04ac36986e901720f342718b0a874b12d41d245ef956a0df455f86dd150e2af44ec803f00fa0514012813b0466087410d82170bde01cc3e38e8a8bdf08cc4d482150252298404d8d3f1f2a1eec776861908a203bc3d28d67038e17ba55fca87135208543688ed5146e00e455f89d917ae048c0948a61156a01c404d87bb16cb08cc6bf87a51dd92afe76a8a37157b073455a8233033e13fc5854abb8252298455a809b046603dc7764ab9905200d457a8315043a085c1e683e7146e3b5401587f782561fdc369476f9eae1dbc7674aa385fa16a23a3c37d05fa087410d803f066200a41d186bd0e8d23561c28206906b0dac2668ee29057110c71f4827889204e424047bb82620a1c0a981188ed70554227813102350b0621b8d5e828f0b0467081471ed62d922eac36d0ba912e60198d5287db16747cc42c187da0b0439f814716ca2afc55d8ca109722f2c77a858d19ea079467944b9828e2d94160873f1f2e2352160c6d1097233a4160876b19ae3b3c6508123028e2d9455f8abb10563094092883518d90b065e582c119411df67b18258858312e467481e30ed6335c016830709de00b455c8abd19e60dcc6e38cf50b1a14f40f382c08ed7051c5b284b9105233a225cc6d1028e2d9476a8c2501ee12e46e18cd68ecb03dc6e144b9828e2d943688ed5184a00c40f18ecf1da23d5c0918c6d079a1df225bc045096d0fb60a38b65065e37a466b423b871a0d9a0a3c82719ae0ccc0a3416583c21e0a0a6c36d1ab1051e03c8ce109b601e4670838500f23384679814706da0ec20a3ccf300f233842d18ca082130cfc771408b807e208a03cccf3104e335c03c873f03c63d641e680290da201cc09182fd011630940928def18da33a422484d101b70dcc23d408b904e335c01480790e7e078c18384ef0da201cc0918f590e7a353417e80fb0116036c26884c719d233bc768814d1dce31b45e5853b1d4e0d542af40db879a048c23e8ce91da23ccc636408b904e335c03c873f03c63d641e680290da201cc09180fb018e179406d84d10115036e67486451da218343078e2f18d9022e4138cd700f21cfc0f18f59079a00a4368807302460bd439e8d4d157e2aec41b8e3d19de05345e58813194101e64138cd705fa2afc55d8079007a00fc5e5808b19de0de41d084ad095e33a406d8c6d087a32844098b09024633d43b58ece811701e401f8e8d179501e64138cd700522ae455e8079011631b40848bcb06fa3bd41d08165095a33a41f68cef08861eec36786d31a9a0d7c3c1807d1e16017c15f81ab028e099c11d876509711eee2c484ef157e2aec0398123024a309467983731c1a11ec1ed8aa287db1624277882719ae0bf43ca853b19e60dcc2ad4109811631b403c882719ae00a417e83ed184a04946f78ecf19d21b4c1af81090f0314941d1410986f204221f6c3ed06f20dec6778cf502ba1e0465043ed904e335c03c808b18da0e8c0b28ce90b1213bc55f8abb19e60dcc3dd83db07da2a8a3ddc82719ae01e40458c6d074605946748cf306e604f42c483a1095a13bc303847a82cb00a476886d306be1492045c0790116309409787bb179605943b38cef19d220ce1bc84af07411eee612809b025e13bc77a858919e615643038e0b1a7d022e4138cd705fa37bc67484d101b6022a0eec5271c55036e0998abf157620cc6504079904e335c17e8ccd024601e461281251bde31b467484d101b5042667783fb0ec5036e4138cd705fa37bc6748abf15763284419808b979607746794079904e335c01483070e463534666812305fa2afc55d80db19de0de41d084af19d232840458bcb00f201f463681450f75036e4138cd700520c1c39686d901b63e3467440db904e335c06d8029060e03a466681230e460bf426084431d1e31b403c8bcb02ba05fa03ccd4d06fa1e0c03e810d021201e246acead19e902ce05988d49f430cd445443af870a0ce41d74f9f80a23cfa731c1e11cc5209e4138cf29f3b101c1914f8d97ae04a46368e43889e3a3a71dc44902661efa70fc27d0fcd11a621b8468904f20c46748737017e209c1bb838d19de12bc721882707222f2c01f838d06b60ddc4188ce90e7e1cf43688d4d1f1a01f463681451b1a3b54612474388ca0de46ae8742904f1cdc05f883119d2209c71d833b1c3e003401c8c251daa1b4439f8f9c9c3f0dc455f8abb062a387c1e683e5184a0d9c21a8d5e9c770dc455f8abb095e33bc19d8f3f001a38ec18a4f9d8e6e02fc79f8cef06f2390e19a83a09bc3003479f482780de00540388bcb18da00fc0948bd70d9e353479f8f8c8e6f0ce406646b7870a0eba2eac5a3075d138e1b88de0887700d441343cf86de390a0a6c381007e01f40a6807f057e12147c68c6d00522ae455e873f0e82078c1af8307060a017c02e826703561adc38783cf0dda33a4075cde701d50f3e0a285d505fa2ae455e84491dba36340488c2500160f3c2718737087601e27cdc3fb08553e3603a8cef1f1a13861c0807c83bb00fc1b98abf157604cc7cd878719ea14fc2708ca11b8e07747c54f9b8266)))) (q (q (q (ReplayFast.packedGroup 6 0x395c516448d8f9a1f143fb8067016a28bc1a584db0766167c51f84b109191f363e288831cae1f343fb8a228f9b019c05a83830fee28b4294c53d095e0bf477387cc892b14a424a48d583ce077a441c8510f8b1f1444187f7144627244d7488391aa019c05a802d05fa087410d888291ab17bc4da89c1025e026c038899b042a22963dd85e88f8b019c05a802d05fa087410d87c5110700fc35c86df0f0d200e26d88028f8b019c1c2833f0fee26bc2f789b5013601c417e8df1006e008401e85ed02461f1242cc4b11dc11ade19f86b6908b0db426d83aa8bd300dc5b240678bde1fdc033838905fa17a42f6803d007e211419f8882908b019c1a580670fee0bf42f485ed007a216466682291089220e10a899b136a26bc192807101360ffc01b8d7f025e136c07d884f10c704bc0a98f950586060242cc32d0bd20bf42f6803f0bde1fdc0338859136a27044d78135110521662f482fd0bda00f42f787f700ce0cb410b82291422286c098884502062164431819700d517a62f787f700ce085409185e9065a0ccc4418a11143626bc46a84db0206061c0bf806b05c20bac0a78d46910717bc1c482150f8a08a44cd89b513820c94193809b0f76136c07d83ff0a1609643efc2eb030d1f162f7802d05fa087410d8017001a00f435a87230f8a0c241e680cb018a09bc07b8017042a266c4da89c10f76385a3e2c4ef009627041198ec28bd3048c3fb8067005a0bf410e821b0bd21f7c00b800d007a1ad439187c5060917a617f82fd043a086c10b8845060e1c8c35a803f135e0d0446a8d51114a220c28385e90a0521162778a2f0b2a14fc1b6855a8fbf048c2f78067005a0bf410e821b01fe00dc3ef89b5007e274c35a801f0d8e1c8c02f8845060d274e17e821d043600fc35a86c71cd91f7e04d8071024600b417e821d042a086c6bf87c51eae1c8c35a803f1336270411987bb0f4a030a3e2c3cd1b5103fe1a0822880cf00b43e287f70bde019c3ef89d31422012c2f880ff14b20cbc419873f0da2078c767830502460f340638233148d274e3ef87f7042a274c4cf8a2f03ca28524e9c7df00ce1f1435e83cd13a6276601e822893a700b417e821d04361ad4391832f06091f7e03389c90bde1fdc4d787df136927261be802d05fa087410d803f0d6a17b4391873d1eb2117c78d47df80ce1f1401687df025e026c01f89c90f7627024e4c215007a00fc4cd838f064a0c9c1ff850b109d1f7e1be82fd043a086c35c86df00fe01f40a28d8d086a076439840678bde1fdc3e2802d05fa087410d8a23149e026c3ef8123153a1dac3dd8adf070210dc03389c9007e1ae436f8e810e61019e4d382150062019a3efc7f714461f1417e85ed007a00fc11489c88bdf04a4768870b0bdd1f163e28343025204ac091832d005a0bf410e821b13a61ad436387230e7a3d5c22f8f171446293c4e4809b006e1f7a4e9c32d007e27244d789b51382390c4e980fb10661cfc0f18f57079a1f6e11980c68f8b0cb417e83430bda3b3c3fb803f0d9e1b444e489af1a961cfc41985ef13a6390c4da46bd806203dc6b545ef843a086410845ed843a086c0168e8b1d9d0d1e2f6858081730e143ed40b5843a086410d85ef15d20d1c56882fd005a1af476786cf1a961ad401f89d9070a0d0405a8a61022a10e467040b58bde2ba41a38ad105fa00b410e821b0d7a3b3c36786b5070a00fc4ec8341007a01c436986e9016a2bd43fb8a370062328205ac07106820e1419288d51352087410a821706d611241b384e90f8a04dc51b80b9016a0f3407484cd08660fe423c85db1ca11f16224836b06820e1410e821719ae28dc05c83cd1b491af61a38ad1005a0bf42f78ae9043a086c55f8a3716161ae436f87c514c21af40a2807d0702055458346bd957e28dc3e28a61068e2b4401682fd043a086c2f78ae916161ae436f86bd024634fc21a844f160e0e0474086ca8f8b0d1c568802d05fa087410d85ef15d22afc51b8b0b0d721be436f86b50e461b3c7688af506d61354674814b160e0e1c22187c50edd33a610e82191f06045a585c03f13b20e141a08031161633863f08af499af00c40388ca1813637c40104abf824617bc574812b024a2bd455a8a6106d613542248abf08fd2c2e4d48215024604a45308ab501361eec033c0f701fa011c0334ab989ca16fa1a3cb0b13b217bc574834706d22ae2585c5ef15d2087410b802516162bd46508a371daa04ac36986e901720f3401d8dd2994300e42f78ae918db0da47204b0b8bde2ba4543c34509a517be2f78af5150e2b4455dc33b09a52a1e55d8a37005617bc57a837d065e2a1c36787230e7a01cc7ab83a1156a048c1e684ad16152a1e54382fd157628dc01585ef15ea087410d86b5007e276455a8bcb89a2040c3cc4abb8bde2bd455d87231352085409e84d117962b443eac36f07d61f54612c445088e0c6a5e5cab5065e3d5c1e68b0b88fa2afe31f8b0a957717bc57a8abb0e762b4255dcd4b0bde2bd4543821d0432086c17e802d0d6a00fc4ec8abb02462afc5308ab501ee0bb43cc817d09820514583843d022d2afe0918e14957b026c08f8d3f059a00c407b8f631bd52aee016821d04360bf435a803f13b200c42f78af51576384c5304abb9a9617bc57a821d043200140878b07028a04f407b84c102fd17be2f78ad10fee) (ReplayFast.packedGroup 6 0x19c1c5848c81fb224444a8567111d019e1c880fd040a1684022806300ce086410b80891ac60b4410180bf02c2189c3f28759111a22044378d990bab14ac44942059f2e018c55a40fd872203f20e4c64f119503f603380631f2e011410c82170112358c16881e1156a03f431981fd0eb2225444088911b32224c2c6867715dd03f61b98219043615742ac853b06c213bc41381de80c7019c1b98057005a18fc07e85970b46072408689f310220cbc4cd873f09de1b440f1855f00e60c141b0806283930e4402280fd0b46019c31f82150432086c01680891ac6078410281c902c2269c29e81df0e0a1b5c0398123056638d411680d90ee105860f083730432086c17e837b02c2157c277853d03be1c1441384350e2105860f0858906e60cbc0b041c9808a358c0f4808905a203f42cb821513523d320b0c219043614ec1b081df0e061c1439386d70e8a1dbc25683a681fb019c31f83730432086c2ae85590a760d84277882703be07840e6820c80cf019c02b89eb01fa019c1c8888281fb2a94033c06700ae17543fb81c90b4605844f080fd09de286a0b0c5d507220582380c10302f9072638080570fee27842f789e30136267410a89d309de03f44cf87bb1f26072207ec5ef13c600b407e89f3089e0cbc4fe8a05860e1b0441949d380ae156430389d28e0305841ae8a050ab9058624681608bab015c10c821b13f23e5c57a85d50b462b64408873f0e02073429e81df03c2276617682088bab015c4fc8f9715ea019c01685d506ba0e2c4ec855a8bab015c4fc8f9715ea14f402282190436358c0f081df0e0a1d144088ad90baa0ec42118e3480cf015c1a98067154a27ac441c5ef008a02240a88a4680cf0db41a98057110615442cb80670fee05844f08a1b839a2846119819e82c31fdc2f78219043601140b080891ac6078429e81df0e0a1d140a88811149d019e1a982190436019c4fc8af5008a14f41978ead1ac61cfc0f08a289107220c2ac8a05839a273a4e9c7f70bde27844f181350136047c14f8f20939f086410b821313930a6c15288809107015c1b6835506a600b427789c90f8e17bc07e804502c202240a8888281fb17bc3e38215133a27844f181350136047c07e8287008e2af24e4c06713f2266c7cb8af482c301140448f97042a26a451b816114c11e561c087948c0b1d2430242658d0e09922fdc37f0bf524a61c68e548a33146449440fd806203f24ddc1f11d5d26d60298dd491ab0bf46f74097843a025a3fac02f1ac10ebe1b483ae8e8f0e3c77d470789ae3c0a301c3971d810fde22583f68ac300e4720410f824e1fd2086c0b5140901de1ae855c80cf0db41b98ad880af015c03b802d05fa019c4e483730c7e26ec01f8a1b016a14fc75b855f0b121654277870680cf015c03b8067005a086410d856109de180c3a3863f021a043c46a474785fa087410d8a11139d180e17e821d04360db41b98ad9139e0cbc01f8e4e8ac3015c03b8067005a0bf42b08dc7016a0e0c3a389cf03ce00fc301474780ee18fc08785588ac30db41b98ad9139e1d1c2c485910ab218d457d405780ee015c4e4863f06e6086410d856109de26d42ae88d59d6e14ec1b088d5016926d62b084ef00ae27242c480b90e0f00b44e98a6e8ac301dc02b89c90c7e0dcc10c821b0abe158429d853f0b1202d40f3870703be141438283b50e8a2044537405780ee086410d805706e618fc086853b06c214fc05a810f0ab213bc46ac8d5104f00b438187050e4e1b5c18480631d9d043e086853f016a0d8429d80770c7e0dcc0168219043616240f3870703be1c0c38287270dae3b3c0918481079a0c14289830880c7048c031410d80ee18fc1b9802d05fa086410d855f0aba13bc2d18597016a0e0c0f3853d03be1c0c38287270dae1b8c38883091d9e020408683cd104e220a02bc05700ce086410d89b50a7614fc05a81e703be1c143a28811021d26d6033802d136a13bc51f85a30b2e2b644cd80b4947f07344cf8076936b019c4da8ad906da168c2ad49b580ee0cbc4da81cd133d26d610c821b0b12165c77a89b5016928b629e8a298e02077a383c3830432086c0f3870703bd286e1c181e70c05284601f83331c9d274e1be89d2934308544d0853893b32b64277899a91a3233c450868711a1274e19786b98d720e8a4e0c3731efd267e1768212904b0e0c3c144b9904a061a1a0c04b068212e2441c99b149d1ae636083068c07087410d86b90dbe01fa03bc067154a01dc523844900e20dcc01682fd043a086410d8c97016a14f40f381df0e061ae401f899f138101de17e821d043201dc5548381029610f408b86fb0dc20d440ec8cd880ef019c03b8aa506e6049444181230c051f161c384c90299043e4e78a770f8a2b6203bc2fd043a086410d85ed1d9e1b5c36787051a96043c08a8077069e077a4cfc04b19b6298c522813113920dcc4cf49c980ce29da4d7c449026611fa4cfc4490c7e14b2441c0671452220c4d78a2f133e085410c821b0172288c1978a1503ca02d475689b58e7e1c040f38e5293370cbc18386c11d59220e50a82fd005a087410d803f0d721b7c0338a29145e0dcc3c380b51f1618fc50d4811865e3ab23e6c43709251f161c2848d86821752033c7c50f9a12341a5802d05fa087410d89d90d721b7c0338811016912363fb87c5091a)) (q (ReplayFast.packedGroup 6 0x34ca6acc58d198d286e0288391064e3aec0dd8a1a845f08bc06344b7806612da449c37f1125354e26084430ed135463ec818099eb05143ba4cf3883a061a677c43907a2049c2324ce98462031a670c7f70e7933662fc85f5094d335e39f883296cb01445b24ca1827a0312583c15d160d318e07d87db82761f6a5b2c3fb02ba131c253832b0afe023a173c2e703012c2e1bc8eaa960f195c1fd84a6822f054476e41018066040408b4afb858a0bea57ac01f1dd92bbe1648668948f0f8c5234ae98a160caa56fc18d09d92b66317847895a3014455fc3fb06552af632e861a860713bc1814ab581962a9600f81a4953b14ac4634a7d843e088c2dc85c90a06068a530c135023d296616581f8949f007c0ce4a47846624b2522c1f50efd26ee1c889ba947f027c0904a37813604d47764a2d88920472514c4070901286e3ba8ee51d752856505847b0c7a205a505c47f08fa0f8440b408d83da0234163820e93fb066c71349f98022318a4f9c21f044606924f5c1cb0462067a4f3c03d1bf61ff24f1c4390252119a4f0c2330276274e17682b2939f0d541b0855c939300dc4e4819f1d8606940e381cb1342088c3f249c9843e08c40ab4771809e1dc20abc0510eea055c3b849bb8bee17e4028832a9357054408e49a998d604a467349a786e615642a5855e82c70f440b18de6934b054422481330c96047400b89a11b5d268e64684b3192526860f6815b010d1bd66f386f51b7d26761bd83791a55220e25784b517110ff60f880e10c0614fc1cb85970b0a220c10785c505f2199a0b3c63f0ab103c6026816707fa026407880e6914b17dc195407786a601da44ac379112710f43734815846620540cf888d81d207040304203833e3b0c1018d62909b0ccc5ba47f7886e14f471c47e1839603f2382c439086e31f2180c46708d60d3418083a0843b087c11082b084370894110811e84330dec79a40dd81ba03647764083866200dc0cf81a50382007c77680cb01d20f34030884d1eb1018e25983a080af018c02b808313cd085609981510c96005c0444117839e0192041c0830fee0db41c5821d0432086c01682fd042a135431f813f0fc211f423f832d079a0f041b084350892111c182855f0e46352c35a803d0112051408b89a08c2f136c771421580c61fdc1c582148bab0a541658d62842b08544d185d50e0a04c40a8809b01121eec0068019009e185c3d282eb02f9222604d8135006e08cc06547f78106018c3fb8a6e910b114c6ff4229808a08a23fbc7f709de018c016888506e618fc09f871914fa0de4197863f06e60c1c393874107460e842c484ad13820d8423f488580c6268c3fb82150baa1c146fc84531103114429c47f781061fdc1b9863f027e157c1b0852c90df0c14360c6c1074d1fde2fe80630e0b28543fb8a768bfb04ec2f7c0370466069400f80fb1dd9175652285ef14ed159e1aa83610abd12ae39f88048107298c031c0570106018c4f54217870a3af20efc3cd01f63822031c08300ae018c4d5802d05fa077c2cb85a3021a27cc1bd88110e7e1cf436881e300e63d6409183cd0a7a1b9c21a845b13f20dcc31f848083bf018c02b808313560ccc10c821b005a12ac1b6821709de0c1c666872b0e0a159c086853d03be078476f45678246015c4ce82150a7e3adc4e0862913f214e42f787f713c6278403880a31149085e255836d00ae020c03189ab0666267410a82170ab2371c2ad863b0c7e18d40868b5b13f2282c2f787f70b16278c4f080a3026a08cc01b89470a1f3bb420e80ca8957015c041806313560ccc01689f309561564277899b060e0434393853f0e8227044fc85ef0fee20cc4f189e11c8627f2255c05713e6085c31f863513f2282c3fb859113c208cc443408381063aea042ced700e5020e04280830b46165c05f81e1156a086410d8811145a1cfa070c39502ba0232042cebb010616842cb820303d207b407089ff0aa2152410a8219042e01441c8877506560214071822d11010216037808502a20a541aec61906cd038610a8219033e1ff41168d9901c222342ea886e81c30a7c07080890fca05442dd829481fb08b40cf40e186a60d742af4083810603f4106820f04e603841a9835d1bae15740cb84ab05861d62255c219042e2202070c215011a358c16380e1009e269412c40fd8106085444181e903da12ac4ff850f04260be417985670bfa03f230bc06f04b2013404c80208bfb17d433483950fc9159e3ac856681fb086407e8ab48a1f085444184ab13fe07b4041850e8acf17f4148450f8432085c55a81971102221c44282910ace185444444ab83da07a40418215110615646eb84ab04260bcc3f285bd0a1d12ae2ac8215110607a40e582150a1e1dd42de84aa8bfb16ec30b84ab04b2157402685fc911f0ab409882948e0701443818774905b0a5415547e58956373a041cedf133e0854441882d0eea07b40f48083010a1f92416c559139e20b410781e903da072c3ba82150106021407181571a8e0caa287c21903d207b4286875911222234287888e910707c41cb853f13762c242c2820d041e023407082d504e6351a3f2c1cb0fc920b610c82171391209e1ea84808fcb08546ed87038656038e2fc80e304b1123631a8eb4840b0dcc31f813f0e3105861bf882c80cf0bcc109406380ce015c03189ea80cf) (ReplayFast.packedGroup 6 0x4a463480fb0136390c0628ceb079a3b4c419469d86fa00b466680730da61b441af873f0746149c7778b608093020c0168b6107c604f407d80c71baa1794268837d05fe01247558f850a06220c2e082f90c8501260e080491e25020e17f813b05da24b432581c1038e020c34e871d16ee345c715812901f628dc63f469d82760bb411982ab1d4e00b47b0872d0d9a1a744eb8b7709aa060c3cc82cd0f49020e17f813b125a08cc176802d05fa139c0418b7f01f628dc063878b1685020e441874b0105139e07d8a4688e70dac22483e31b4907760ee8ccc88e31c8c3968d4d0d9a389a236c3831ee90f4e09d88208283050458f87fb04662f1a0a0c14117ca0f4c5e380371406280417f813b05da08cc32582ab0382071c23684ef034a007c776820f05961e92236c02d060e333439681290d9a2eac790806087a705045e3813b05da278411983d30e3a2f721e9c2ff010636b407d86a48283280c500813d028207340324141978e04f458f82ff0dea0f4c5ee802d05da2784119864b0c6e1fc40418bf309de24f42c8899b09ce05045f8846d08e211cc3f48846925b073432546f58dea2f745e3813d10411bd62c483e302811bae4088bf082832f1c016870702820c1c393874107460e9c1bc84ad17d603ec1fd8e59125905062778140816f379c3948d5d0dd60f4437a809319de05147bc80b69f370c1c18289a789de0f344d341b9827e0bb431f82b302ce065c4cf41b5836a06e412c4f4d89b60532717ce2f16353a0610582678482099a407c3730ab2273c407847e9c67308446a8ce49c2b2ccc46a8b7e801707540054883807e1c8c39687271a9a1b343a08e148e1f02bc18240ff809603fa377c12900090afe1c28f4c84cf08fc0ff41ab84ce00fc3c1807d03560afa362c88316fa12cc5c1443f84aa07fa1e9c3e31d010ef6221813d1c650c3609d82ed030d0a0e2638f9a82930d84240411386f62fb204bc3bd0dda1bbc38780970d8a0c340a4843f0506044c1e947c189860e143e04d55870634ba15fc0d1057e35527d4c96f0d162532407c1231f1112f625e880e9ecb026c09780c290430bb438e44b99dde13bc6cd406581ee00c403284b901ee00c47b288209f4f1b746a681e30e7a0c1422f8f168d831b041834e638e461cb46a686cd1cc51e2e094878a8d3b00b434e81c11ddd385666f837d1e2e01f407484ad1c293e9631f83730abd398e7778e630f0505961c081650415278e25a86d51aba278a7d1c1e11f2f070410549358b1e0eea491c935127219fc4914f938c7e269a7c6c2c90b093e16183830509de0f346fb4f6b83d63daa6d4c2251b513e0e09a8d3e9eff0a541564f7d843e088c0ce4f6b83de09627b0c307060a13bc1e68141806e08cc0a08ab49e9b0cfc1d5469d805a2844119881b09de007c1838eed0e5a03a43668cde8c9700dc1198a111036007c0c6869d019504e609c89f90c953d2e27787e08e171c2c5eb4f3385de082a790c0e9146d3a8e32688070cf61a0445e4e8d842a0d4c4d24e89825e3a32027c0e103da131c0ae8cd91d12013c1ca80f50fca0bcc7514f0389660e7a77dc15510713bde0f381609b4f0ccc5bd4cdb887a369c131463d8c5618f440b85cd07aa0fe441b83cb002e0c92421c1cd0ffa336a38cc2ed09aa060c1b582af1c160b3426a836b01b2060c38c8168908307343fe88428e3b136c38e47fb806e03dc0e687fb10813b9626a836b08fd389e01f8cdf0f6e03a40e0817d1c4e0822748c03f1d213b861c48f849daf12d44f14af584662bd2760c4ef079a27e40cf8eaf053e047a75ec01f0026032a757c4d11b5d35462688d509d5704f46fb4e71879a39c44114ea7843e08841554e8f86fa3bd474180809d1b026c4274af595ea206a745c09b19413a0626a8ebd027a20da736c3cd1ad539562f985f50d61384e109820f038207847094e53886a3df26cec38f0d661abc30086591c2e0c946ce832681b303640c34e519c2e17c2709c03f1c561edc09186c70306353470940d981b2060a727ce4109be1c1c20e87989c8316947a546a58d4a061a71fc0371ad538f644281209c730f3471aced30745363e0a28d8e9c5f23545884db7828a36da713c14503c23bda70ac14503011dbe36881e30edd384e0a2807a8fc70f843f14e0b889204e423f4e09966a0f445c04a37846628da6ffc12500e5194e3298bd69bf705440c14def828211f23a3c747196510fe21c843e9bd713743574a2d826628b26eac4d107c611f214dc2c305361d624d5c133089226aa650c0fb07c632826a8c13f1aa236ba6e9c18d004136a610f80c8960f14ac4824747865e1d1a40ac22d04fd1d1e25b8b5300a236a42c4802d0b1a16446638cc909ba2c1c6608815060e1c9c3a088331976327417887070c6e3c441f083d50d5e1acc6ba84090e8d20566d48591199213bc2938c9d102a1b241af81e30e823d5c41983cd0e0e32ea40ac2f109ba0bf403080e9102a0f347ab85a90e461c9c0918d4b0e820604419814502a232ec62d83e3087a17fc60948158e0e20546e7ccbb11aa304a6d4c02d1b9e331c1bd8da89b9f0e5c6e7837916ca33026e7c02d1b530e8c39f87410da2078c1af80731eae0c1c1e684ef193a205460988d5015e049465d80611b52316a6d7c13f08f936a60e089f9022d2c1e26e8b06896f0d0c25b4d6186f2))) (q (q (ReplayFast.packedGroup 6 0x9241258247047a209436b871714ba2bcc21c837d1daa357c36784ad096a35345878d8f00f9209601d80fb10491c5e4f28977007601c440189d504460894010803d020e216c1be8249048e08f41258221024604bc09986d715e62f5c3678d4d00fa051409087fb06760d5438b82c093cb25dc01d807104460894010803d10b60df4110811904361fcc0a2835515e601f436e86d11daa158451848af8442087c45749d9844608944ec493d849208f4111893c90b700ec111822510b627660378eca90b700ec42d8a00934f088410f82ed12fa0ab415589fb0c3a18d40988a0d1dae27924bec221043e18fc09f82b08e17049438585fe858312bc16049778076216a49ec21f03a60672496c32f00151fee110822514ba1fec58148af8c6a0ab242dc223043e13fc0d246a5839a1a92421c373192d210632b84c50d5d209610f82251ccd208e19a86bf80561afa401c223044a367a3fdc44f02411fce224821a8f3b0cbc5b5478b81360a2c53047818146359a3b0ca2908fd13a6274850c8e3b0b543bf404987f20122172c2e51bbd1c66307864483a3074440d40498146012237ec5a10df913ce1b984f28e031cfc78d46fd8c66156237acb5b1f491bae37e87608daf28d451882588d7714f444946a580663df234ec12518c917b6610812b19c916f62fc842c8a6f00b436881e300e60c1c1828123134d147e1f18e7a8a13048408d8131052113ce31f8e0a89e3162c2fd44718c563c52236c5bb1b090f6e09d823305550d061ed809d018901961198064838b14644be89770a3e24aa0e1c86510b619fc43541a986e61fca0c4cb39024a2ca209cc6dd0dbe35340f1835f0e7a1e041834065806e0192055c13b0c7e3752054c4db0b3a3dc204bcc6902523392041c0eb13f101261ea83ca8017002c0248ccd09de210a024c0830016012409180a911aa025c05580bf01723392055c00b0106048c02480a9012e23545e583411a2d025e46a8033039a3df404b8ce515661de2054c0a9068230da054c1231842025e0e682ed13b2267c0f085891d1e0514380400b8092020c00580971c2a02a47a98b76815300b403986d10e7e0bf42d483cd0d3a3bd438385911719025e016800b00e61b4439f86d306be1b5c35d8ccd007e38ac29285150a563bd404b80bf067e39040554097805a01cc3678ccd1c561454368873f0da60d7c01f85251dea14ac0e08d4d0dae1aec04b88d50152345c4cf833f0b4a02ae29b88aa81530bf42d4802d00e61b3c6a68e2b03821b4439f86d306be333401f85251dea025c17684ef033e337c0748d4b079a04fc09c81c3035205146a84097986e267c4ec859d03c22094625400b805a048c0058b331c2a275c4ea812516c22d0c1768449012e3d8c07580a916ee1354770836b030627645c5847b028a07841c183cd1ce60202054c9d513ae025c2248f6301d60bb401684d101521c9c3a08ef5102216242c88b8b041602ac5c640a988920c1c7608304801702a40058e33007e048c0168c21024a02fc63484d51dc20dac2248cf108f60e0c738400b9842048c016800b0e4e220c3a082f91dea05062c8814680170bf400583048153048c01682ed028202a40c488d51a2e136c0c38e13030603a42ce81451aaa3a420c4c123005a30dc61f8471060a117c26d833f114502a609182ed007e00b417e8189024a070c09c84ef060e1c8c3968d4d0d9a337c07480a90d6a13440c0814503aa01ea09cc44905da00fc09c84d506d6061c0c1847b01d210740a28f4f1d2104e62248f63012e0bb47538ae709a203ac0cf89f902721dac08f81451a3a0a7c1c08daf00fa0f3473941c398fe13447708183030e11b46484189986e13547708187030611b4625414185da048c01682fd06fa220c182800b145e28cc0a08c3f1f4e117c78b8e930e8206ac1af8eee801700fc0054141805a0bb44418305079a1c1c18384ef06fa00fc62685911eee3bd40e0873d0e8235341af807d19be051407481390302300c260814b1889020e0418bc700922e6c46a8be505fa16a426883cd199a13bc176813f0fc21c1c757847517e6216c430869310cd033e2218838810701245cd88d517ca00b40918125178e2eac1768449012e020c5ee871909aa3b84727836b030e060c0fe8bf117e611ec0aa8beb0c9e107445740839402280c2248f63012e03ac067808281d7072c0e38258819f13bc18387270e82266c5f884491ec60bb426880cf07460de477d8bea819f280c50085890b22082c5f980ab9ed618dc3ce4083812e11247b18a0314021f8412c81c70105025e0a982871459020e26884491ec6280c500819f13f208d43dd811f04b20a2c14f818b1b5e382c1e683d506ae0c142e6872709da14243a086ea801702ac0578f0719be002c3644065860e0c1427783cd1569012601b82ff0092073442087fb1efa13bc11b8ccd0a06048c2de80648093050404180490d4a1bd45b0802d00e61b3c17e8ccd09e613c42778083006e029c01f8e2b038207140e181a103121ad401680730da60d7c66f80cf05fa00fc2f687270d9e352c2d48ab119ca025c07546f5817e2d840918037005a00fc672812901f6136c6348d6b1c860f3467583050702078c41146a5828201240418037027a02fc1b580fb07c6200c38e8ca11ad60ef4171809902d101260418037005a1a74091804919ca) (ReplayFast.packedGroup 6 0xeb61bf83ac955f00dc73245618ac202fc19f8aae8a4b0d7c3938525060d2abe2b080bf1566327441a8ce515422d8455784db009e3b8c720854b06d2051c2588cd30666228a579c61106cd25ce7d489729567158405f833f0ac202fc559836919a63c9c5b08c9d15ab0ccc0054ab78666235255acf710aea128a559c561017e17fe26d8f508bdb0e042a5456195662d842b08ce50bfe152c2f68c690e2f2ad44e245ed95662d842b08ce50bfe152c38b8cd30bda2f5c55ac6d10e7e0cd44194ab38e2e37a466945ff8e2e334c2ff8c2114530cec07d83e7050517fe2b08ce50bfe1c5c6698ab3155e3b543678d4d0676131c79f8f3d159e00f45e3837d00fa051441c884b86aa113418a8a29062d17fe38b8de119a5158638b8cd30ac227b42a545618e2e334c1b78ab51a96212c5e3856109a20f7c6108e9b18d210f467a85fe956b1b3c38b8cd306de158426883df079e308474d80231bfe31a2425c71719a60dbc6a5856109a20f7c6108e9b04c631a22f6c123109617b4556c03901f61f761f38d6a8e2f1c5c5b08331193a002c3ee8f5519e11f7638b8b61193a0cc40058aaf0fba013c2a547dd8e2e2d8419882fd0fba339467088328fbb134438b8b6106620dec3ee83a10e7a327400582fd15662abc74f8c690a7a22523eec71716c23274198800b15662abc2568e9f18d23a8421e8c2119ea1c7a38bc3990e2e0cbc0058c9c8c070df401f8e851e3507ce0f986030fc90bde17b87dc8f570e4c3d54aab8cc20b8c16b4aa985f237aa2a5c54b1b9a326a3aac3070eaa119a276c18d0a0e13b2553c5a10c66273c3f7474b874639f466f454b96be152c3a58bc519d600fc55380bf06fa0d545548aad06e60dc46718cd1004a0cc446a8c1f1e522f5c768812318ce34fc0a28fa700f91d2e3a58ced1eaa326a3a5cceb154e02fc1bd835506e60dc46718cd10662235460f8df918ce1c0e29e8a008a9733ac2a587bd19a1152e5af8c9b19d62ad455380bf0052152c5e2837d007e04e43c38ced0b2e371c731874a8a972a9c05f8ab500520bf4555806f1eaa33b41bd88110b1a266c29e873f0e8a1cf437386d103c61d7c75d8391086a2f5c18281e103da07a41b3812308b60f342b684e919c6145428887030a9621dc13d88c6956b2a9c19a80be88d70f4423543478b020d1c4054aa7954e326a558c03918d92a9e1c284db029a33aa518c36914612a5e19688d494c315dc4ff42158716085205bc02f016d29760a2812302fd29366298ca702962ec2520c2d11e1d004e00c801300d126664cb899312c7265c4cc495f92c6264c4cb895e92c719dc33f867112c526663458998932f1a4433d899692bf19dc337895e932f1a1c4cb4a358cde19e44ac4a33840209cc57d4a31868a3d1a02fc03f00be28be0d58cde8afb15f40dd84e88f17114c3c5471f80561c7a3f7c6330fdd28b62728326945313941eb4a1d801a00546f6423b889e01c411d4a01805a0bf421c8a00941b0fac1de4a018dce1b3c37449fb801a01546ed831693db3cfc00683ce93cb03ec141462d889611341b083930cae164c77f855b0b0218b472f49e38c6a3bfa4e2c12917ad1aa635487e68f3f097c058879e9387270c4e289570cfe26324e2c67d0d2a25924e1c6910d1e19dc4ad49a7806e08cc0d2492d8cde227a457cea3118113b62a084ec8907106c241485b9ac60b44044482586e618cc77f41578722055a374c12900e5037e1e380df01490ec61c583b089c300fc27046d786aa0b722d4c05107220c9a180c13d01f616a2125c3010dd2092c110821f14d62a5c352897d05da1b5c4e28ac5055a22bc0918131004a187456a807313c6293240cc39316c9200e10f82250f591ffe1be87828b530f8c06343018dd216a43ff832f100623541808223043e069401b8a1c90071ba42d487ff065e0c040168223043e2a9c1b987f31b8e29240d28ab7006e3ab440c8a1c86030cbc01686d7024601cc368873f0daa357409d8221043e0bb4156861d12fa22bc1808afd0b2224d477a8af707fa269a180c02d00e61b4c39383070da21cfc36a8d5d11aa0c0425a8a408fff092c2d484ef0ffe048c66686a51e091ffe37485a90dae092c40182f909de00b43528f05060e1c9c3a089c300f23ab42c88ab71dea1ffa401c6e90b521b5c277824b005a1a9478283070e4e1d044e18ead11062adc3ffc3fd13d91fee31f8dae8b5316a43fd8249047a074c111821f006e06723fdc6e9065e285c46a8a7912fa29922d4c0330b511fce09987f28f7314fc1b98eb08b53087c11287b901ee030c6d48123079a0bf419785a88f730cbc17e821f1006285c1a181030ffe1ee405880ad0b511ba61cc824b15961ba44ea8717125a2a0238bcaa10e8d1ba61258acb06622a0400586e906f60de45868e7716051ba61258acb15020cc400586e902463b3c368873f0d9e352c78d87170ff605140ae816d160610f425785ff15e635cc51847fb84962b2c54083310eea002a38bc22514ba054408b87fb095e2bca374caaf0daf088410f82ed0555092e4bb8a8100760f3c4bb871714ba216c01d8249048e08f41258af30872209436b81271daa1b3c6a580050bfe2c0c0a286e9079a0cec263831506aa20e2374c97715e609241258247047a209436b871714ba3b5436986e90056049c0498d9710b625dc6e189d5007e)) (q (ReplayFast.packedGroup 6 0x325419880b31932033c0a2813900f902ce5d7837d107e2d2401f83d10165049e60489ed19320e3426383fb1db63144093833b143a02fc41f8b49066a050c42e46c798a210f438f45ed886e12bc35d45478a8e0d9a0eac73b193102461c882fd14d2299409e876718a202442a5843d03aa1ad40a384b30bda0e8464f873f0a6e18e427688168d6b18cc57d45ed80a20e44259864f126a163c75c8cdd075907561b9806f06921fbc1b38c9f028e14ec2c784b31cfd02461b9813d072201bc22187631c1a0d9c2008b5a80ff01fc2f6897918a101fe19980291d9e048c5d78a1d0a9601fc363872319be3bbc182830701d207041e680af09de37dc604407f870200a417e803f1a9a1dcc270807f18a2051476e809103aa1ad24bccbaf0d9e35343b98a1d0a9517b626d89790da61c9c5d78a8d19320ccc369835f0d9e35340128a6714c6235466f8eef181206ac72185ec951b3a6c1e683331ead28764bc833f1e3125e61b6856091db12cc0a348d3871228c244ac38b029906b60d680208c231844331484b86e6110c3198f3908fe208e1e68123154520662cf82be8ea30e3479f833b143a01542748ace8d7b0bf43fb46bb87a2357a356c4b11abd10ee2ca8eb2877b0a2c30d434980de0e5c6ad40b7824e02da114c4d70c6611f2059c2fd06623d6439187270e8220cc1d0854b096a051c05985610cae0e4c1988f590e4e1d041d185890e46353429f858503c201fc5d740b3874212b41d18d4d175e01fc03e8145193e159437384351071024e1ab8e98806b171c2e0845480630e141b3402f806233140178a91151a024c656802d045232dc01a8cbf0166395c5ab8bd706923ca45de4349845232dc01a8cbf016600c46628e5716ae2f5c368873f012632b45b28ead1032332a114c02f182e08a465f836b0062331419ec3e3077908a60188cc5012632b40178c170166395c19f8b5701ef03ec14183cd06662a8a059c031198a00bc60b81291c86317a049c02f182e00c45148cc4808314fc1c98c1a806300d465f802f182e2a3c0208a93006204a435d403180621cfc3688092806302cc1a48cb7006a32fc2578379086e00bc60b803118be026c04986d51aba11941e686bd16ae3c6c3568cac81273b3c5eb8cad16ae0cf4664403180622ef41a48cb7006a32fc2578437000a1b3c3a88ecf138a11946568b57079a024c21d40b3805e305c09d8146806300bc60b882316ae00c41a48cb7006a32fc07b82291b860cb40598cac904733240178c1710463b146564823804a0d2465b8035197e12bc1bc802f182e0bf419887471e361cfc36881e31dce03ec4e28bd71eb20c1c29d8c5f02460f342778df902a2051c06383551f2a0a7c2af434999920d245de861786da0cfc30b4349805e305c1a480ff16ad0d2601a8cbf104635343b98c5f005e305c04d8a8f00822a4c1a44823804a00bc60b8a8f00822a4c36786e90d77317c04d8349828e0b063dd85e8822f2f0439f41018d761b3a05ccd99086500d60178c17027a00d2059c02d005e305c419873f0da2078c76883051cda317a01ac0fb06022bec2688d7302fe0a9413582c705f500be0178cad022e040408b80b9022e00bc65689ef196e0d2401a80b305810c561318d490ee5045e18a8cbf005e32b408b84d2862b00bc65689ef06291f3625786eb82561afa18ac3150dd633143d0c4c70df7113c77d46eb996e045c3758cb7095e2d5c37cc12b104515e609585788dd70df41bc8bbd1e7a331218acc5f196e045c18a8bbd1e7a3c7c66283f306f212bc67a83448af312bc1bc8822868b36fc37587cc862b045c5ab803f06fa36cc0178cad151e2a4c0a2814b198a131c2f88839159e00344254117805e0cec656411186d20d1478c4101905232fa059c3cd062a024e1b88cc8808b00fc198837d0e461cb43938d4d0d9a1d0403e8f0b1e2e051407484ad02fd00be0228b5701662ef401f8a97197e00bc62f8093024a3b3c3678d4d1a9600140888cc5028a20ea017ca97197e00bc1e684d11d360dcc664402f952e32fc099804516ae02cc5de802f09a2040465b833112f20df40f1808a82032a5c65f813308923b940a3863f199102ce54b8cbf1ea60e4465b804516ae2a5c65f80b3198a0de43a3837306620bf454780411526040462f8125056e333436786d109de225439f853b074616242ad410186e6134422481171d36028c1f08e2081671d1c1b984d10082110c1ca8c9707f60d9c2a18578816302c405780b28163234c05888ec808b2a5c65f804518be134466484f3028d01160178125008a2ef403986cf000a02e672b8cc4808b02e465b832f0f42331421e80b9196e0de454b8cbf0e8e024c092802f05fa01140a28e250df21bec3938351060e14ec2778fa5028d011602284d10206021c0c2817f058a04fc08082fa81732a5c05c8cbe96cb0cc472b8b56952f2a5c7938ab716ad2d861f0882a93df0e1451841f583ea27ba5afc6e902523cba587c21f04da09624cbc6970e91264e4af8993132e2582506c36f14190bde26e82f692bf19344af4a358cf628d23f7c3730fdd0ade0158dfe82af26ec0ab4265856e0992276c4f709d91aa613b86a8961b026c725479f8bb21e7a024c45100912c0e2d08f3a95fb057c6a94afb827a3752572c24b15c91db61bf876c95ef0e3474e45e9827617a2559c0711c59) (ReplayFast.packedGroup 6 0x48c10181670e0218dc13683350b120bb4268820900162e941be803f0d6a3bd4074873d1b6e0602104c58905da0e642d3807503e22c24104803d03823dcc1bc88e084db1c04315816705da0cd44738213041e07b414a82ab04da055a380c16711d60cd417688ed0e02163464848ed91ce07c410748eb82ce162419a87011eaa239e0058c748e0331d4648837b1c723aba0b3c2ed06e618fc1028aa713a63c443848f8b02ce16246cc83350e020eec39f853718e631e426884b30c9e09d64c6898f0d0e256a0b3c9c102ce150c0cb82748e0331dc64689a30a6e0de438048e199162eac73b8c5a8ecf36a440b83730682380c24047558c7e1d9a020ce5d0081068e13582730345140e2da85028e8700a435c46e38bca08e236fc55d0ab61874277875486270da418945c589da35e42e6456d895e10dc3a145258f0e1b8c3af86df004a00fc29e81e707060ccc2e285250ad922ce2578f5c90970de41988f1b074612b42598589028e203e319880e8f3f0f1c19544e99afe13a23bbc3c50a7112fe25f884a8e9f00a46cd8eee8e9b01542858326873f1fe41cf472f896a3c72041c09f010509de13b87e68de30b2440546ed85a236f22efc79f1b2a1dda1fac44d09450ede154874e866f1bb4378874d0e5e0fd419b83b705fe0fc2138c5df04e103960728efc908b18443a4855c8fe70cd475643a586f6163c1d244b984962b02101c5c900ba080c56543b585f22102101c5c900ba092c560836d010e1ada02ec24b108a2b94101805d13ea27641998037144a235456d897d017d0176422820304960ccc572805d0f0e2bac1da800f006e289446a8adb0f721fcc570877314a10ed60148f7d13e6070425c405d807e00a436e86df076a1b440f1835f006e3b3c7ab805d015e2892422c0871007136c7b842039006092c4e583851006092c4e584db1006275412589cb029a080a411c16902fd200e35282028c8310dc2578756898b131418845c9810e0ebc4bb8ae48b73106c20b86b2876b00fc36f835f0f6e07047be42038406092c5384203810e085c2dc8203076916e61c28a81010e0cb442243b594f229ac46a8a17006e29e4535821f044a235450b80fb1006208c0644221849208f4459420392ee2a020fcc95f1332259a043c5b9040625dc1258249048e08f41118221043e29c40138a6b0b2a00b40fc8a89076a074c4de819d033e0ccc00684ef0a9e0c1c156821d0e4605b46a680870f0e27a21dac5b90496080c5388595076916e65408203840616942d1856105da16e2101cae50d4a16242cb89770496239c5608aeb0a7a0ccc10189f50706079c3c385c51c89080e35289770496239c560802905fa165c575853d0b92092410f806f00a20e44494820315c213bc2a4855106fe0c1c72983668b8b00a419987870dba1b7c0f1835f11c20c1a2dcc5c50b72088410f82ad055604fc32048e9867616a2473c9cb0b462752472c33f0b51238e19c85a891c3145477743b587360ed246fc16902f923761988f769167074c53e486b86621ad2337c8bd117e19bc460485f969e04ac593485d90ba23ac47c85331219217642e88e30a5e23a242ec5350a6223da3b8cc59024a30423b3c14913811d8e16486668e97184c6ab473b9a0204ac615471786621b02385c33316e51be661f86c7824a321235ac37d0e951a763a38ca88d0b0d8c01045218702336a084c2550ee103ce07981088a3b04a40928c4280ff0d6403f451990d221ac33788668a2f2394475852311d112a64868527120d123e3428673122911ee1ac836308f506c60c685cc81e7048c0d880f286a70d4c1aa84a88917051c2a584b3017d122602a838f15d107560ea86830cde2442231cdab02561a72230c12b183105261ab814883ab243c4898677122d07160ea81c50a32147429a893a88bb35fc286429185221174473851711d111762988908852323ac486851b121507560e285191322148449f41b188c6118445841ad85860a42093c127035a23ec2478902835b122c24488fc824f237c46e848711c10426079886108ba217a079c8691166117c45f40b3882a0c9a03fc1b10359009e03f8c95004e152c41f8b4901e632640848c091c76314418a843d01662eba084c07f192a0754079c07f192a009c2a5883f169203cc60480fb00722ac41f38d6b017e1c5c62840f380fe325407989ef017d03ce41f8b49004e152c21b80b3175e0e0425786f8816720fc5a48775028a05443858c5080ff20fc05980270a9601fc64c80bf095e2d24198837900521bac6048f1b01f61cfc36881e30dd23d5c62883cd1c7d02ce26d856101230db47a8408b80520e0471588d5016601ca03fc83f1692009c2a5807f017e0de4198808b175e1d1c3ba8091028a05443638c088117158441f807f169202fc19880270a9600a41b9808b18a201c42248133192e1fbc64f81470b1e12cc7bb86030d8207040a284ef019f27e476e408b907e2d2403f80bf004e152c18a814b1812180c35a88ec80ff20fc5a4807f06d613540844027804e287405f4027907e2d240678c950052009c7218c51014e299c5318f37175e022c64c8f291da1022e41f80cf192a3cdc5d7837d16920cc401480270982110c09e808b0ede0dcc64e40cf9452009a059c6d306be1b3c6a680f2804f302450e80bf1e6e2ebc1be883f169200fc01384c7024e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cb46a686cd00be1af461c405f806e00cc5968a250046003c006854d0aaa017c137836680bf289c5118377072e017c5cb425d806e00342aa854f057e17c461a40d387261602056c43f006e003c27f854d0aaa178415d83f107820d9c06980ad11aa0e141c68cf8815b034c2a685550bc213fc15d81cf03360664011854f09de0ecc21b83cd0c3a02b4258825d0c6a02fa243ced90fe9097667f87f502563b62056c927128625bc4ba853112e2107c35188d7129a02b433f80bf0dbe18d467f40d38aaa00dc2f084ff087e0aec1f885cb077e073c0cd80330332003427b854f06521a5c37f83371d920b6c06988bb0a6614bc49b89390ad22472069c7bf102614d445a8487132a252c20f825d11b6016406948139282121c49847bf8a6614bc43d84871266246c2b4c6a30ad2082c65a42db909a33e215dc54f07661efa12dc25b128e24ac4bf895104ba1a0415d425b84b6146c4a2897b129e097416d425b923e2484497825b05b71a5415dc2bb05b634ea3efc969124a146c4b547bf8f7e13bc3e347bf8046003427f8ac1158604ac2f88cf90fbe14e431087be8fbf003400883f907960d6c19247bf886e187467f871589621d5a37fc5f7001e15342aa838d06ce3b1c225853884df09bc19246f1889a14e2365c4b30d5316444b74697870a0eaa1fbc7e307ed19ae45388710a3622a224ec5f3085110fe00784f70a9a15542f08203087e0e441b389bb102d10fe2aa854d001e19ac1ad884709ee127400882030c4e10fc29c87e31c0d10fe128843e8cd717842aa854d001e080c00684f706ce09bc4528816893b153c0cc820d05a718fc01341f588260f2a0e7c203093a0cb430485f5033600dc01981990046003c00684f709fe15342aa85e10a9e13bc29c8697039e211c228866b10161bc440b870905aa0b4c0fa8645055600dc09181990a9e082c196803309fe3e245a5869998162ec46298315194d19ae30e86350c661a64231854b0cd630646308ccf16b20c543208bbf076202fa335c4631999073e30485f5006e00443bb87491d5219ac6ee86350c6638f40e7814308c60a4234bc5f50dfd12760cc84f70a9e127438a86990d361a5c36586a91bbd1b2e38a869909fe155477486cb0f57092c02e8ac08d97155424e86090bea066427b854f0d951c5624e86090bea066427b85550a9e199c12386cb8d9614e224ec00f001a15342aa871507260d9c24e83248e2b15342aa819909ee17842a78715038a1dde34b8475047e07f238ac5f5001e0e6c37fc38d0e960d9a365c609066e265c3a4866b0d53073c0e24337801e00341c78325078a325a137c5f90c1a1dda020c04106e20c5a0e7c24d0cb21432076c1ef0f5501ae17e86ca8027073c019806b002609bc0ce40d381a60cdc07646a38d4609da2eec4dd1b310a162ee86a8825b0a1409686ff0e29174e70b832a84bf097c2e94739896212bc641464780f22ffa047c739011d174e2e986468f5b16040dd85848ef325bc493851b12d906de12c80eb1ae206dc0ce4473826e11ca38bc35b1e8506a603c8123164a06a459e8b3910422cda37cc539013a1eb22f7c63504663d7a240c4471d8e12020d4c12300f22c940d48b3f16722d0c2f789e1166d17be37c8b3b005a17bc2778635168e12d419785910d811be627f85ee8d8f05740c045e5879a10ce1198ebd134d06c6314863b09c613fc1ee81b1134d08262778b02835301e45928b4306e626e44db80fb09a20c0457d83e3067a06a42f28633168210d440b8b471b3216442598433085a0cb41f98eb90c9e13b45a24189930a261c343895482070f7c757407980f204940818209014e06241a5812300562d0c31f8b3d1d5e0f7c3638b3a8413040c09282090df23152104c2090df3080c092834b02461be2380c8bf117a1a1c44c46f99796292c3bc4209841204941a581230df220a462946f98056009c363c32f0e010d2e0958079024a2cfc1a1881d18ad040e03c81250256029c0918f5308c62cfc52b8a5502060d2c26d817f030e0bac16380471079059e3f280f50fbd01e60b38079024a048c36380bf09a2294c5288c7f06e618fc6fa856708fd11c65058a1507aa11c2363cf5302cd09b62fc85f70645059e092812b18ae04ac03c812518f6029c0b385a30df1059e0538463024a0bb4095807918f6048c64287c5041e136c0c38183112a290203cc16700f204ac092826d0f7a31c2136c123024a00ac0958079014e118c0b3826d0d8e0cc438b8ba906fa1ad40578e348e2f295c52a8157102612b47a587168d8f1b1c638833105da16342c88c8719120ff45818ba909de220c18346c78b120dc42c68591190e322431a8eb684db0494095807918ad059e03c812b0d8d01e60b38561024604940b38a4914960dcc03c826d18c101e6091812502ce1efc19888e70a96110c25f884b00f1239e0b380270662048c092802b0f7e13445248a4b06f238d405786b510262e8a425c33106e613443b7847f0e7e089c42583bb0a961ee463547bf8b1a16442b08c6b104a051a136c7bf07be30920b3c1250246059c3df83df088a111c757824b07be18fc1b78a5f0635059e19a8167024a00ac091826d0e02314a470cdf50acd1c0612582050c7e0dcc2688daf08fe0f341b089c10b12159c71a837914b637d2315c5370e7d09b60b38209824a316a0b3c1250056) (q (ReplayFast.packedGroup 6 0x94412a85f50f690dde07d8a36866f11342a3432986de20ba18ec0710892210a16dc13102aa1a7a137c0ad1c2100c61b6859f0061074601b823302760742112cf2b1d99071607d83e3027a1d9a0b2c02906622812069c65f1cdd02b611280a30a71017e0a78a3e8047008c31a81990a9e3a1c013403189be0ec2011c02300be15542a782be8047017c21f8037004613fc30e80ad01a600c467f83291a0d00c605684ff087e00dc011861d006233e467b84b1038900c605684ff00620cb43d5843f0b22059439f81cf0e5e34020e7c3791e0505962a7855509fe00dc21f81cf0066003c2a686d10ea609bc259898902ca193c5638b691a0a2f5c423825d0c1a2202137c73b04b72f5c5b54165887e00dc00784ff0a9a155430e87cb0c9e0974095825b185e306442386291101018e1bc806281a700c419684ef004610fc183872d0db21c8c6a680ad006600dc0cc854d0aaa153c069826f05b633340b28cae85b73b5415dcc3b096230d2137c32d060e1c9c3a0826f0f8e1cbc4198c4884df0cb436287270e821fcc13784b30b2234ac65c8ef507fa2f8a137c72d0db22f5c0918d31005e051c1fe82ed11062fa211dcc43096630f2056c4ff0f56003405640d380ae00c419684ef00460c1c01984ff0f56017c0e78037033215342aa854f199a09bc095812901a62ff461d8b2d017e08ec61a8c0d144e1cb436687231a9a3d141768b9712460e0451740d380620cb42778023060e1c9c3a0803713360e8439788331e6a034c624426f80620cb42778ccd004610fc18387270e821c8c6a684ff00661eac01b81990a9a15542a7826f02ca266c36083a10b220de469880d31a5905966198b7300f202fc11d8f4505da34540b28bd884df00c419684ef004610fc65782698d8202c62c8802e80bf00c4196843f006e00cc011800f0a9a155427784ad00be080c05885f704d20c741b38ec70a72114413783070e5a1c9c36c87411d9e0d2c15d8129186630f47918b2e85772ff45928f23180109be2aa854d09fe10fc018805f040602c4134800f063a3b1c1b385f70a72114421a84ad065a00dc011861d04ba1d5c6148757038a1afc1bc8d0084bb0d2c12e4269867e00c212ec269185102c6018800f0a9a15542a780b107521b5c1b340b1806210fc01b800d0022105c206832b06ee0d6c1c783cb0162097423186290a720d2c515812914250976091803109fe105c2068011079610fc02f84ad065a00dc01184ef023e183c29c825b060e1c8c393874107422bb457186bd15b9096e563812b144102c60188417081a0044006832b06b60f2c1c88421087e017c0cc85e10a9e0a440bc816f016204c438c81208163153c0cc8033042600c4196843f006e13fc27781430c5214e46668699138d017e00684ff00be02b637f838d157d017e26487aa8063003c006854d0aaa02b4018838d06ce126c1924031815a137401b8033016200c402f825b066626c4137425b806e13fc50f826e8063096c018805d04dd00c612d80ad095a10fc011800f09fe15342aa861d04de00c456284350575096e0588337015a12b421f80370066008c27f861d09de0b6c0e2833304b62dca02fc337087e00dc27f8c271866017c61a40b1866e02b4256843f006e008c27f861d0162071426d80ac838b33dc613839719f102c619b80ad03360664011854f09de0c1c666805d0e56048c3af840908d602c412e8505066e10fc1378d151a3613c468c40b1838a106421280b10fbd11ae21f803704de30ca204c4ef0a9e017419b80ad006e06643e3866b0a36083426d8c0c866f02b401b80330332008c27f85e10a9e13bc2048337066a11aa28dc4f704ba3b2206ac0d50bbd0ca66868329186111ae45488710b2214c445586a10d46084c0174337895a187419b832f060e1ca43938d5d0e8220cc598812b08d5102605684ad087e00cc01184ff09de10245be8b6906f20cbc78644098a9e10fc27f83350812333c31a8d070b2222a2204c335049602b4256843f004613bc18387270e823c6c12e899c84df003c006854d0aaa00c41c2826e872f10dc15dc12b0ead096e09583d1086e121a056c0ad0496097412d40d3839e15342a786ff01a5096e056825b006e008c00684ff0a9e187427782bb066a0e5c20483070e4e1d0419a88330f8e17c46234409985e04ac32085f11a150e5e19a858d13360eec4b7873f095e1b4476a85f118550aee12d80ad006e00cc011800d09fe187415d832f0be20cde5958b6b065304ac32042bb815a096c01b8033004613fc27782bb13363ab45958f670e7d0aee5b787c71669096e056843f039e066c01981990046003427b84ff0bc2153c27782bb0be2096c5b4899b1701096e19a825b1d920cd44ce83290d72340465286cb04160be468343298b221634698863519cd096e0e283290ef21a8c204825b0fbe17644a3891f0a36251215dc0ad049609760e7854d0a9e0cdc2fb82ba815b073c2a6854f04ba02b419bc38f0b0102b612e80ad087e15542a785f70d2e2b6c15dc00f0a9a155419b88470c1a14e212ec0ad087e00cc011800f001a13fc2a685550a9e13bc15f85f119ee2dcc68c8d1505fa0ccc183837f0e461c9c6a687870a7a2f6439883911c6102b601b84ff0aaa153c056825d057e309a12ec0ad04ba15542a782bf00bf00dc019802309de2cb419983070e46) (ReplayFast.packedGroup 6 0x7842bf8f25079a106c358839e86eb1b1436184af191210f41ba46c3991e2444696452b938635b44c2867b12a912a664789c517110e7e2a5814709520de44e184b3073d06364f5803700be165c2ac8dc706b20ff41c7853f1de2080c033840b0132385c0518d7f0042152c78787bf031e206420d841707b206343108147096622dc28bc8730a5622f2254c1471786270c747440b8b2e07bc73786590d8506fe28b84a90a622c1a033c037154a019a04cc037002e007c04c80eb033a08c412c8f6b037d028e01b8d7f04b2385c1ff87a501cd019e01b8eed1d86032c205850f0649017e1c782030f96019c051805e8e4333346868d07186211ae1bc87cc83f324ac1378f1682430cd41978b7081a7257c0fc899308d61a0c4b240a38b2e08fc49986e3032e156202fc38f0a7e165c77889370ab2181c3ec805f0425019e1c7853f0b2e3bc410184ed0146048427e888501a60e3c1018121014601c429f85971de2019c0f5c1cb1c2e3502033c53f04060e3c2cb8ef1014607ac033428d851a12cc2578ccd1a0d0a3649c8ccd1a0107ae1018213041a0bcc0b6817503d6385c6e8825884df1cfc39e86d11a9a3c2400080728243028c29f85971de21564303819f00be034e0f781530241017e075875900bd028e29f85971de2004400f809f014606740d28539039603ac7b580d280cf0e3c29f85971de2080c276872109fa22141378f63023e1dec14687ad08da03ac0334939896a31243e38d0c92572f0c5df87c717251f2e1c7853f0b2e3bc410184ed013604bc495872103de054c27e87cb1cdd24de27e81971b72084a390c7210ab124ce2cb81ef126524ae04d8037040624ac06580c30a1e102c192801900a603ac0ce49339cde0b2410549318b2e07bc73782c9041d1efe1c7853f0b2e3bc449781ef0f7d24be0718e170f1924ae04d8071046e08c44428b0d1be6385c4fe855892530ccc6f3492788260caa492c63b0abd248e02885a9081a0caa490c32f1695245e0af8661094d127e2cb838f03e2127c3bf8e6f05aa3ad21a0c03f1e260d040a28916923f221464b491d8a0e160248dc315186504e60148138922f13bc3038d8c922b1cf441e8f76893f165c1c7849e892b0de424a83a0893f07c41a4877f093e39ba489c8bb0d0622f2250c4a106552446094843906e9242e1f98490845f04ec11740419e7e0cec00680150081146e28d89c49213052c2578602920f0de41a2c4af0689081e1a182069207102c3c6448787a2121a47ec159136923ee21b86ba91f304ac0b148f7825223d67978ed091db122412c47f9895e10dc3fc8804822b045439f40ef806e08cc09d80ef1dd523ae0f782e3041d058e258843702c5239e31f8102911f223c4e948db82522e8a46bc71b0309230e03c8b928f9304cc3e448b589ba00ba404c809005d1f262248db082431f24090487986e60cf243ac68f11e902e62688afb060203ec1f1863301711f6e3c5801f134d1da60a886d68e77057c3b44337866e1cea3e4c77b1cdd0fae1138eb686df21dc43a852310f10d060148e61060d0c6e09e80fb00760dbc1f583410f9213442de883709020c6a1eec0fb0fb5076e038809b0b9200ec11983dd1ba613e476141158dee1b4409484391cf21ba40ed80030229229e0d4812916b9225609481a8910700dc745478b846604ec77643ef973604ac5f243dd8f1635ec44441b189c60fbc1ee8b5b06e213fc0d84645976a23545c843f787ee17322d9c6231c450fd6066841709c507961eb865d07e907362cb853f03ca07342d985bb1de23a1c4cf864500ed1de61b985930ef11f6e1f387da860708cc09d8eed018e007c1e68303134d2206098828b02391f7e2a187de90f7135c27948718b263cea435c145109b10e438f484b827e11c241ecd4d035512ae77384aa905f13cc01348298d9e3b522a2c5450fc5059e26881668d3b1a745dc482196d608145ac47198e3220ca40ccce91cd1204e7b18e88866f0e4c19b47df889a0d9a3e5c5f5013638f43bd8d7511120f047c147bf85aa39ba3dac1c10ff91de629f8a068ecf3a5423c474d8c722d823a5c09b161a2aca1cec3931de60e7239dc3931de2355c1b3473182460312396c5970c523ada0d8c1b10abd1cae10483068e53028429c47218c0e37ca1cfc437073d1c66002873c8d370b2434d8eb488bf117c18246ff88863a5a36fc4cf101d1b6627f85588bd71b4439f87f2831b06840cf818d0bd6173236bc12f1f291b360a583810252383a22ec3c5078e325c22e46cb80121cf2352c32f0e5d1a8e6538747176d1a8633a867b1199036e22480da8a071704281466790162bcc333469f953a230a34cc03d1c1d1a5e1c2836906720c944fd83228cd70cfc78f449d8bf21272316c02910d517de41986bd0e79160e0d785828bcf0bc435945d79b16175a2dec5f30b79178630485db1bb1116622c86e68bbf079c5d945d984863cc22e5c3611d490ed62cd83b48ad317d43a5454d86da2062235c67f08d5151e016830688770e2421d44bd86d612f229ac5db0d4514ce1c7874c82730cd409c452f9caa367228dc0291e5113c60288af689bf0d54316449b86e62a9a235c58912c50c3e2f3830e83cb1a940f2426b858609ac14b82fa887f01e460c4425858a3e32204c4d104b907f616a81fc876332ac0f38bb08753009439043978bee))) (q (q (ReplayFast.packedGroup 6 0xcb409a41f580be17e42ac84fd06aa13b415683bf0c4216e426e86af0d6607d46ba462186e20efc196805f0566048c15680d70ab213bc03387090cf6034c21082ad0e120cb4159855909de048c33d821d01470a3405143bf80be0acc09882ad077e35146f543bf8a66017c156806701ae0e3c29f83710e120efc2c2440581a619c21dfc2ad05960acc1df8f5b03ed0efe1568709056615642778405024619ec4b983bf115118565a6833319451016310821d077e226c34688c8877f1a541df8404843b226445d867f1181028e0518ca281af08740e381cb00be15640c88199040613bc1c7853f1de2019c1b8835905da274c09182cf0b0a3dac376853101ae0cb40c28aa90842034c33d42cf85da0ab41678615058514c61c781ef1ed6385c07283248a1f11b44658673119111b6347867d119d0f6645d88bd0a6221ca161c2ed111d08764cf805e83170cd4259879c826b385c72d825880cf017c09d806681bb0f641e540c3922622fa033c05f06b20d5406e823300ce0ac415982c30186165c2a88a11134e0a542ec8273031611b2061c0c300cf017c119838f0aaa019a061c38f0a7e3bc402f8233043a0acc06185e30d11030e02f823305660ac416180c281bb08cc01b838f013604d47c18b0d1afe143c10d80dd04da213a243cc351a2a121c67c46a186f200fc09c87728d3f15ec38e880a8d0b13f4276838f0a7e0cdc1b186850a711a262fc80ca8d0f3cac3d840cb806e032c2878eed0a6609e40ce801912051a1620084a48cf71c8405e46758806039a338c0bd02421c82310c121017918262dc852e8bf3004452745e38e1a09cc07645e180e2247a0fcc1f90bc21a4433f88ce8bc3231c33d88ca8baf1c9424484130a65173e46488c70d0e226a2e2c2590b8a105424445c58a6624ba2c1c011154912e64bb824b0972272c5128ab715b515b620580be8ad30f141e0842c89bf037c01044a182a624ba247c38f031a2912226c051071e358c2bb892283130624226898b0d222562226c68b0d121a0c4ab44058d2a19f44b343bf8ce21a244ad43b98242369c67f43979ad20ee40a3436f91a21a84496889c85a30cac2068326856b113455e4291871e15d4250427590d2123c4304271806e01c404d8d7f1d1109be13a8a35131619d44ab42658bf22292130c38f13760e5a11ccea311a107e644d889d0cee22820f5c70d039907560298dd0839b0dbc34f85310a4e23120e1c891118e2324132889a836f1eb40fb858481930e3c2bf80c9077e0caa02fc05f004d03b62ec80ed03a5063616a82d10b0905d620b832481db351c2c140c98bc6360a05ecd1b18761f1c67f40bb82da084a051cccd0e161f1c15d405f80be02fa04cc8850235017e1c7853f0b2e3bc4101805f014613f40768143006e026405d80c10326065c05e82311266385c4fe86851f0e171431086091b321eb412c8dd107fe05bc21640998b2e23ac02f80ed028600dc1c7853f0b2e3bc4101809901920bcc0b681751c2e37447b581b68193080c1c7853f0b2e3bc402f80ed0286026401b80a30426071c0f587a51f0e03240c68621044e051a0c6c3d90a7103b60c682e301d9063602f818d08c6028c27e82030b2e13b429f81c3039a065c1388db904160e3c14882b510ba15fc19b831f06aa36220e6c05f0386063423180a309fa0e3c29f85971de2080c27680ed05f209dc0ea80eb146610140ac8e6f0ad2361a076c1c300be063423180a309fa07341fe838f0a7e165c77882030b62102c0fc81cb01da1f9c13041f98b6213bc1c7853f0b2e3bc4101820b03c224ac13781f906fa12b41d18591028e0ed426f8dc10c42100429c41c380be063423185b1014613f41fe85970386065c1388db91c6e08e4105871b03c20604256856d065a21722b6c4ef03f106362cb8037014606340c98203071e14fc7788197126602641188e17004213f42b682f904ee1e5c3d7456d8b2e028c0c6819704250ad63e187ce8387028c27781cd00be0ff42d8818d08c6152c49581c3056a102e19a832f16b10ad638c856d18c20f445fc41d58b2e0ad40ea439f9c2e0cb42998d930f190ad62aa80231b6a1bcc76341d5828e1644148820d121a15fc0ea429389ba14ba0e1cb5d183a0c54632418d871e14fc2cb8ef1040600dc06181ef1cde197c37c40c3806e080c04c80c30a1e14cc3d240a380be0e3c29f85971de2080c6e3855906b20a4c0c680a3028600dc4f582b5013235fc0e18258856b07bc0af8aaa83871e9447e40a3831a017c2cb85591b8e0d641c7853f1de2070c20580a308c60e7a051c203006e27ac04c8d7f0146056442741c3831a017c2cb85590c0e0e3c29f8ef10406067c0e581c308c603b423a826105c603ac20281591b0d09860a38591121a23cc263869311fd03b629f80ed09960be406c80ea83873b0c01b81a5003e143c2f8418d80be165c2ac838f031a050c23185cf03860ad40f782e31cde19642f081470b222434477890511e609842eb45cf88c6050c1cfc2710dc6072c0df41c380be063423181430b2e15641c7853f1de2080c0cf80eb073e3ad42c282010386051a1cfc2f909ba03620c6c59711d606344f580371b8e0d642cb805f07fa0e3c29f8ef10406026470b8d7f155e09643d28dd1071e14fc2cb8ef10f4a385c091814502de05b42e787bf0426083c195832d031e) (ReplayFast.packedGroup 6 0x14e41fc80230f1a006404e80a10b0a07bc2988295045a0aaa04ec2a902ee06743f8842e80cf13b41c7853f0b2e3bc410180011b8e13f42f08f8b00be1cb44f18067013a048c050858503de0a5406f82ab046603b206fc53f0b2e0e3c4f18dc71f16048c050858503de13b4778820309fa178439685390fd2325c1e4852b0bd2027a050ceb50e121044499409d871e14fc2cb8ef1040600046e384ef00be1cb429c89e30b6202841dc867b013a03ec3c540a180ce165c02f80a102760482050c0df01410486101838f0a7e165c77880011b8e017c396853900ce1fa464b83c1078a0f244f18347086a13b427e85e11f161874277849f0b62035409080f3090e04b42588c7b12362f62096c38f0b2e14ac4988eb4824313bc2d8828d0b2e1fa41c7852b1d6a24cc6a083210d510356196842880cf13b41c7853f0b2e3bc410180011b8e13f42f08f8b00461874277805f0e5a14e44f1849f0b62366423a8f2b04fa1c6c0ce83f90302074400c801d064a048c2418c97065a19ec21a806701e6121c66680250e2a33da033c4ef051a16444c188d91232252406a89808003017c1c7853f000218a42aa85530c6a019c1528763033e1eb42c282730402074a033c05f000218ec2aa86350166154c1c780671d6a24c40f540f396ce2dd45b981631659039e715802517b21c143ab40df81be243434988f281bf1a5443a40d99a0e30c43e68d0c8143240447f869111e101b6348852312a5019e1c7853f0002154c778805f0aaa18a431d806706aa13b43d6806d0972173405083f901b217643868b0f1d860c9420b8583079503661aa89f90ffa05d41e540b39b321fac0cf40a180be000431d838f0a7e154c778862909da019c03684b90b9a15541aa80a10006067c4fc87fd05520fe41928cf30795028602f80010aa601b431a855501fa1fc40fc802e80db14fc0008553071e16143d68ef100be18d42aa86290c76019c1b8835509da1f840f7820308ea385c1cf82590b9a100c05083250796105c20e8dd1029e01b406c409f813e01e415d8c32813f03b425a8647024a08ea036c14503e2048c05d81c103f2070c33d83751176148c45e400180ce0dc41ac805f09da0e3c29f809f010e164c2cb8551000208d4116806d052e0a8c13081210af615d4164876301ce174c70b85c3031e06541f880b300420b4406f810701e6028c01740f381e621f443088bf1162222c42982bd015e04b2090c53f013e165c02f800100da0a5c13085931b3208b411a8551010e0d54276838f0006186c4fc87fd0b9a04840bd82e102e60b4433a8ac8824300bc03fc0a30cdd01b604f85930002017c11682350aa2165c043806709da0e3c03685f50af615d438482af01ce065438681d30ba601fc09880de81cf17d41c787fd1ae20cac1ff83f904b2197c2e6406d813e164c0008d9900be08b42a88597010e019c1aa838f0a7e000c4fc87fd04ca01b4168836f0a1615dc073885701da1eec3be40e7853a05dc0b78dd105ae0962036c05f013e165c2c980011b3214fc1c78087045a000c2a887fd04ca019c1b8806d01ce0aba076c51d00f2301a073c183030e036416685c480db021c2c4838f024604c40f982390ce2070c09080ed0e7e1b4428b8bd70d89000604f85510b2e164c043858900ce017c1c7853f1d86067c13285d90e1a175c000827303a6351c1cf8003091214cc0d78709081a0ac409181311ac601b40518165038501b645b88bd0a2222e2000c09f0aa2017c0cf859305660ab41408709000206f2001c70d0bb2074c6a381af0b0d000602f81310246027c2c985970bae07042c4806706e212b4226836f038604841d3873f0da21bdc03680010006039c6448c4317d234b418a8b828387320c61d8b7b1a420c545f041bd80be027c2c985970aa2067c2eb82ad0e12030c01741658d8a194c076c1bd07460de462488d51a59039e254821106f23dcc5a340c384de028e0b284b1096a32c204fc06706e20d541ac805f09da0e3c29f8ef10ab213bc27e80a3043e08b40c9819b013e0a5c15184251c2e0e7c01080e705da03b43b182770b860c3c06184ad02e6047401781c304f71024134c85f069600a41348c0c838721a4433868310c9030e079802f0186059665c84b3195d039e29f8ef10f5a186c3948258813f017c2ac80a30336064c116821f09de0e3c29f8ef100ce0dc41aa835901ce027c076c6550cb214e470b802101420f1c476409f8a7e017c1aa837100ce156427780a3045a027c07387091b320abc09181c3005e164430a8ccd1945039e1c78ef10f5a161407386af0bba1aaa073c21f1b32034c07381230a3a0abc05e82cb04b23d8c12e8647168e0594647409f80be1564051819b0326065c116821f09de0e3c29f8ef100ce0dc41ac89330416385c1cf8f6b0042039404f85d30afe2aa46cc80d301af19ec12e851d0c8e1f1c60340a380be1564277838f0a7e019c1b880d70972028c2f1870d01da0acc156827b0246039c6f1870883eb185419a892081cf1aac20240a380be17e403380d70972156427e84ef071e14fc778837103ea0b8417582f10fce039c38482b1024605e41cf867b0146030a073c38f1de2385c3d6858104b2039c0b9817b1ba1039e1df82591c2e16e418f80f501ce053c287867b0a3a0f6464787391911143e28780c28b730e3c09a43bf871e)) (q (ReplayFast.packedGroup 6 0x11c420e8257104501b6000897d027e18fc27e831d06e613b41c78f1100da09441448817104e14e2036c4d1027e18fc1b987fb08fe205c12b89bb04da10740b48184800320fc000405f809609941a18134803305d401740038b9e000c34586911199000e44e8683113d000600184c70001000e001800100be13b429f801900da156c2af80870c7618a404f82610b99027e1c784010896129442384a3002a0a42036c05f0002000c00c80d500da027c175853f0141027e27e84ed071e14fc2f1855d066e0a9401186f280db017c00c89e30006000429f80d5013e01b4050c26101421cec056406d89da01b204fc4ed0a7e0914036854f013e028622586f0813f211c050802e80db13f429f833707d600ba00cc05f0006006406a80010f120d54036873b013e02b61c78e1707f6129414884a2813f0e3c07e822d1aca3b0c148831080ff36642eb819e80db017c00c887100060354000878906aa13b41c785590c7618a405985cd08021224252891702b20964175802f00da22ec4638693113501b603686950d1e2272036c06d1179019e1168193033636f200cc05f00060354000878906aa0e3c00c86610cba14e42008489094a056412c82eb00be000400180d5003219843c4865d0a721004244838f06aa12940ac8259045a3b6c2aa8f7e803315441aa838f0a7e1eb41a9858502d61742001c001098e017c000838f0a7e165c778820309da000c3968dc71f1614e427e86850802112c19b818d0946006c00a83cb01920bb40ac80eb0415000e02f800104060d541c7853f0b2e3bc427680030ab21f8431d86290b9a100424484a5122e2032001c38f0a7e165c77884ed09fa155400182db0ed60a2c056400386aa0e3c77880030f5a0d4c251818d05d2038a001c2ed071e198432e82cf052a17340cb82af080202ec252400180be0e3c29f801900ce000c0b982e105d61dd406a80cb081a12240e98001054a12340cf854f036d0006033801900be00044f1800305d60b8406a80cb081a12240e983f5013e05cc0bc817b095a058c1c7853f0abe3adc27782850186037c03f866704f61462065c38f0a6609b409a409f871e0cb4136839e80ff006c00a817105a237446a3400380ce006402f800113c60e3c29f80d500fe157c31482a50ec6000c0cf407f80be019c06a80190002278c276838f0a7e13f413b807f0c52008c2a782a50ec63bc421285e3033a1eb42c085cd036e007422e8349078203d4216409d93760e3c17581f2800709cc001407f80ce017c00089e3003213f413b84ff09de03540b1838f0a7e0b84175807f013a199c00180c301be09d404f866e818708cc344409d80361e9c3c9809f0466032a03fc01900be0b84033800113c613f413b84ff09de0e3c091813b0ce20274333807e813b0b7c3d9406780320bb402f401980be00044f1838f0a7e019c0b180c3095a0fd400c855b0abe1624226861d0c52027421a8455078a122406e83db01e60aac07381230772070c1d3873f0ea6119c6448be91a5a2e0c3508d0681e7122406e83db0b1212b41c7822d0552074c3fe8325065a108c0be814502ca102442f834b181a180c5c840e79d86067c15583250382048c196816f01ce03ca0b7c3a70e7e1b443a984671d9e096c5e78c2916d20c54638416582ca32c46578a6f14e62d34651808b176505961d3873f0da23b3c0bb40dd85420a7c0cf870d0bb209e446f409d8a7e157c423822702dd00660b284fd00be019c061800113c603541fa816309da0e3c29f80dd0c52008c2a782271de2325c2e68435068e0f241e283c1003201447ad848f13fa20b200cc22709de12b40fa801908420c840fc89fd0c9a1c240c782aa80331e34454889700321a4404e8195115636641554195853e1c240ce812d8fe207e206ec4fd09de030c02f800113c60fd4256806702c60e3c75b844d02ea325c21a80dd08aa0f140968d9906de19342ba870906460abc196818f824633346518a4d092a329a0bbcbd7169504b61568709025a0dba0bac171103e1a1a061c00100ce058c02f89e3018600ba0b7c53f0abe278c423800f003a269c0d280ed05521e4a0b2c05f0002278c033802e82c7017c276853f00e2325c130845108a60354442853912490356111823d049212e40e9881a8187019c02f800113c60e3c29f80c30ab6157c31d86290166035464b8455078a12242b482790ffa0cac2ba8121900e3a8c4578693119d0356007801d045606843868eb48187019c02f800113c60e3c29f80c30a9e0354247848d0146087206ac54f0a7e035423a823f091a06da06ac1f91d6a1c3405183d88187000402f89e31d6e028464b80d509fa019c090869f018604b66cc87e7055a08fc30c82948243048409680a30e0104b63f3842711ad048645688a30d1a225a06ac06700be00044f1838f065a09b409086290046153c49e853907d6325c1e283c1065a03543c7842a8243000402f89e31d6e028464b8087071e0cb4136832d09fa037429c83c5078210ac70f80d481bb184c30c836f1b320ab2050c00f003a089415c406780be00044f184ed071e14fc2cb85b10e5a371c7c582031de214e427784fd0bc2019c1fc80a100360d8c11380dd01bf0ee406b40a189da0e3c29f85971de2371c27e85e10e5a14e47c589e3192e0d1c1e483c101420c846a0821281430e3c29f85971de2) (ReplayFast.packedGroup 6 0x2194436885501a2097a00bc1fb017a005c43f83b10bbe037a02cc02f03f61d240fc80b10fe211d443f887700be04141d880d310aa00b435c80591241035e098811c801f000c007863f028e000c07e8535001e00043a480dc801f1ef40078109028d008e43f81d71121003e08482ed1e5a0ee4001800101ca035c011800f01da0704079837b07761cf43a0811906be018407487db01b200b47778bef173e11ac5f440f397ea344c5c7802d1eed03b630386291422067c4fc829f076e047c07681be801f163469b8bf51a62344c5c7800f005a0de423589090a4e313c1a08c92804718a401180f281af349c5f080d719fd03ce27782ed1e5a003c2c683bb0e7a1d041af8119026a04ec11983db01e62234085413586f60364016899a82332e0c5b886bd1711042e105819d05963722007cd371a62003c68941098002000c3a480fd05360bb40858607017e042429a80d48217000c07e82ed000236d430680bf05da14d414d874901aa04260bc8173023a1644465886510da22442a5810b0c9e31aa07ec00100061d2407281f881e708cc1ed8eed018e3d9414a83c304a214e202fc4b5133a017a073c0fb03a1017e0c586c50e86017a072c7f11d0211d206fcd1916f22adc61c40d3869a086435d899c814301e462081291809017e25a84b31a01000e36c800280270dcc1b08447088a14e42ab40038026034c0008aef0006017c050802e81af14945bd40d380060dcc2ae85430026273c2ac84f709de01dc17182f31f0e0004069832d01ae134423f847902461f8c6668ad681af00040098559000613f413b8aef0141034e1368e1701ca0c9c764820c8143134428740178b1632d2001c83f0002000c009805f00ee156427784ff01a616ec1368265002e035c0e08197035a037c5078af115ae02844ef40df95de03540bc817302f6105c08c80c708c6146206bc24504a20bec12a800103fe0832069c55909ee01dc00980030002034c6b48f8705c60392069c003004e004c17982e31c2e156427b80770002000c02f8aef041a3b2416880d5028d017e13b84fd0ab1004e00180130be617d40698146809719a4331823f0b6a1f9a00cc0190199004e0098003004d004e2ac84fd09ee01dc00180011f0e084c0e587eb01ca093c0a380d31afa083a001c9cf0006004c1b9813f0a59004e2ac84ff00ee09b4132804b065a17d427e84f70002004c00d80fd01cd004e2fa85f313c20bb40698a4315ae235457f40038ab213f44e7800100060dcc4e0813f029221141b28b5b0a8611fc1e184190026017c17582e102e6142470b829513fa0ac202fc0d3005d004e4e78373027e11fc4e083650292156403b800113a6105c0cd84e91f39000e2ac84fd09ee01dc000805f06ca2d6c06b800305d60b8470b80df01fa0d0c009400381ae000a06fc5bf0f3e350206bc05f0a86156427e8b5b06ca13dc27f8077000227841768f2d01be0394161820b033608b476481ff1c2e0cac1e38d7e80bf03cc17082eb1c2e01dc06b834300be0c9c0d9801281af000403b855901ae03cc17082eb1c2e2bbc2ae835909fa13dc4e780fd032216fc0cc8d4106560c9c16883c7082a173430d8299051600740bf40fd80022bbc2ac84fd04ee13fc27789cf005e143c051817302f205ec28c81d110be03f4084811b023a09ac2fc410984d2097207ec3350c2903ce06b80038ab213f427b84ff00ee0004079824d047e14343f38003040e1c32001c4ef01ce377430282ad07b6048c0cd8dcb000619c2079c55909fa13dc03b80010cd2039e01780d301461f9c10e8241081e108427d40d78ab213f427f89e105da3cb406b80df85da1564277823f0fce039c1058197059e0ab4069828701bd039e11f824f05da0b2c6be82af01a604c406f40d78aba0d642ac84fd09ee13fc27789cf00ee000407280d7041503960c881cb0b7e03ac0cc80e50ba5035e33481ff1d92090402a83270fce174c19680d307f2035c1de85cc811302240b980d481bb134406ac0d508da231c33c88ca81ab230445e86771175032630f8b2881870e3426240bb888e16ca056c97703610286198874e80670924019409f8722248a04ec4d90a9901b61f18dee80d30dcc6fe404180821d42023c4c709e100ce1298108803b36ec0b4401b848a09540e94013806601a400980468033106c271400f805a2812000c83f04060064000806d0f72027c1c7801504ca0074007801b09da14fc04e82051b420ad41fb84fd0ef2068c57e82fa8033000403683730e9a0064000806d0f72080c04e838f002a099400d831d09da14fc1fb82b5051e20ea00cc00100da1ee404f8203013a0dcc29f8fa513c6006204ec38f000201b43dc801504ca006c27686390139027e1c7800100da1ee400a826500360dcc2768dc71f16080c27e809d8c4e0fda03fc425036d01b603680010a7e3e9404e83731b8e1de4276838f0ab6157c03f80871bfa003c00e81a10e1a3ad41cb409d84a20282036c06d013e000412884ed09fa091c40b8843003a003c11f809d038a1c3454f409f813e02861c7853f04aa26ec7788ef90b2e07da04fc06d09fe00043d584d1104a13f427688171086006c00a800f003a122c7bd409d89fa0dcc276838f0a7e3e2c10186271bfa205c29c87e30036381a036c001063a0dcc276863f12fa01b417082eb013a04fc26880cb1d5e)))) (q (q (q (ReplayFast.packedGroup 6 0xf45f5883308d61cfc5cd86d1007203ec1f389c51ad62eaa01ec33b0a660e3c26383fb159e245c28380f503ca0a0a004c58d0109001e003820300122d640aa803d06f60094053839915322efc54a856d007e16343f98f730d6a20f439e4155873233540008cd2807b00f42b189bb009b0e44028815713923aec17981cb01f208c44ff827f124e16a201ecf5519a90026003800902aa01345958b171daa1b4439f86cf1a9a0dec2c68ead100a0cb45b585f1007a1e120aacb5908c22f5c368873f0d9e35341cc83350e5e20cc0aa800117aa344c3ff8e2b05f216847d1415588ae343c1c78bd31a12016c68887ff0996195c1da82f903c21f5c30585848013001c0318009009b11840ad40099eaa30bc7a28168800f001c026839905da0f6c140837700122c5c59d837d02522db400085ef16de2dc429e86cb0749002600487f30e7e1cf43688d4d138a0562004c2ed07b60a0409d83990012000432581c1066a2f4c715812918e900265ea8c7706fa04a44e286cf1a9a00240ec87fe809b27841768f4507b6183c7c78eba800f080c003804d02aa058c0b58f55185d05ae4dd8e7502d331dc435877482c7001c1768c2d16da058c1be8bd282c72f4c76a86d10e7e1b4c1af86cf1a9a00fc087415596da30b42f58ed4809b3d141018007185a01341be83790f422f42026cb6d1daa1b4439f8335074220cc25686fb1a11001e0038163026201340aa812b172a2cac0b2c7871d061fca0aac1551daa1b4439f83a50d9e14f41bd87f316e2168431a858d1eba1f4422c890e82c70e640008b6f185e0bb476a8f450d9e1b4c3688bd51a9a0d7c39f803f06fa043e3ff81e1066a15ac3db85891f2d001e22b825d000e043a0adc5eb17ad001e02681551daa1b3c6a6800702b32cec3c38ba482ab2e547c08b2a800f10e429e837b1daa1b3c3688d4d00121b9c39f81d7000e3c243f98b16809b0bb403789bb009a055c1c8823f045a1f842a8854f0a920ab41ae82c2821f0e640008b6f185e31dc5eb84390d9e1c7c6a68d4b028a043c3ba8bd503ae1ffa0a4c37b1775042e1bc810a826b16bc00085ac825b0bac1708258823f0c946f884de823b0554098818282331ccc758816d08ee2102089c43d028a1c7a085c37d0225042660a8cc30bda32f206fc02f0212037c0134109998200bc0848cb3197612bc6f48b5319660cec26e8335114504266598cbb095e10dc53f8a830d3a32a435d8c1301f613740848b530662180c52e808a821332ec6548437095e1aec4288c1281fb04ec03240f3824637ec1a540ed81f604ec0c340e780522372072cb0d1025037e26b813f05e2037c6e2870681bf135c31b85e681af054c14380d681bb0cec7d040d98c9235bc42440198cda006206ac0330fc9034e01483310d71034676780bd8da2028e39f881081130dcc31f89c1139e1d9a03bc45b1781016630886630c260d9a025c39100a2193c1bc84b30e7a017c1d6873503c214143bf84970655008e3e9816080371b44767401993122bbc3a4804b0311004e009801b1962004c00c81b90a95006e00d8f450026152c00c813f0c7e00040dc83730026330c01184ad139e11fa011c13f0156163c3b884d111fd006600c8f4500350066009801b0032152c6588ae315c2013200cc0130a96006429e801906f6092c00980591972329c5008c588033092c009800100b2330a009c0a30032006c01180770112328c05f839100a20dcc10180010c7e04fc0098c55089226ac7008a590ec206ec19540138a7a18fc1c8802d05fa29d41b9837f087a224c38887230ebe004c2fd87551f3611fc282832d1f39028e0448019037202fa044c0770032008c327801b00a20e4405e80a3011232ba05ec0510c9e19b400089a10cd2232a044c4370a7a1db203bc58b0045017e1c880510b1e12cc1bf864f0e8a1cf41d6875f0e6a14140b0832b069e242a00cc01b0cda000402f80190045018e5508b5880b3016400d405f8cd23e440ad877e80b326ec02640238002080c0118cb5017e000400d8aed009b3b7c0f681e905da084c03782e901d61f940268dd700ee350431487288047006c01180590002335401383790966006c550800116c600b41b9866d06623c6c39f874103c60d7c29b88450a8e18e427780b31bae279c04481f880b3000466a802715420de42598b631e361cfc3688bd71e8a26a2011c02303720004545813f0c7e0dcc10180130a59008e00d84b30002016402f8063004612dc5aa4023805a0de419886b909de008a031c66d0161008e2fe802280bf19b400082ed1dbe084c7c8832f00c61cfc0f1866d0a8e13bc096855880b3080c0008cab05d2055a00dc66d0035008e65e88fb1829006e10180028033163c0e440179a9a1b9c2b28782800720fc001400f938614ac00786930d022652007c52b1386258433c895c8007000c00b800f05a5005e00b800f000207ec0018749005e016429a801b0bfa006200dc0010e92016414d853501aa05e40bd8023017e13f427b8629046607443c580c700360f0c2e640238162008a02cc1f90fe2039c01340199ad2073200bc00f0002000c3a4801700320fd406a802e802f003c00080030e92005c2778dd700b200bc0fc80d50fb2067c76181eb0bb209cc6a382d080b3176c05940178e92005c02c85350fb200bc06a80b102f205cc0bd88c7110e) (ReplayFast.packedGroup 6 0x80c004806902d6056c1c880511376055c4d08cd5048205b20a8c373072205420adc1571e8a0bcc26881051ae61e6421f815a82db04fc0b3416b9a0a0dec2c6856b0e7e1b445eb81230b1a3cdc0ab8d0100960bdc683415180de110c3ef83670a8212ec1fd87e31e72172a0a4c4bb159901a61018007001201a40a48bd515a60df419a8d0f09a2335417680890b123db20a4c203000e002403484d1029205444f880390fe62e5439f86d117ae01e42798bbe82a30dcc26881510c7e04fc23f816b139d05461b984d1073217ac5eb812309360544001816b866a05a62c4803f06f600941dd86b50e7a03a46a68e1b02fd054619e87a1087d052619a8bd30b1a0eec39e8d4d004a0dec1cc8f7703821ffc0f08cd305da3db410584d70b4d01a65e781651a0900e626883e3017204f457d830105ea03ec04988370452366421680691bea0c7c56f40098072002208fc34d06f23cd438f8c8c821f0dec6b0408586f6163c04241038b420b9201cc39100a201bc7a28ebb00760cec01c811e8013001c101800880fb0e843a0835f0e7a353401287ff1dde07840e082f9041500d62c6859117e900260b587bd006a04fc1ef83cf06760ca408184d1001100d6697816517c9005e6ee86050c6a0aba006c6350069002624e8837001a28b431e40078012001c00b839900022d4a00bc00700122d4c00380091696005c03e8f9f16a101f65aa8ec508ae217c2c6810e802f005c0568b50802f2c4c5aa81fb03ce14f43cd858d0955002603e80070732031c03e800719560dec00b8009194e1fcc2c681438e8a1d7c023400980fa001c00b84af004a32ac1bd81430012314a0a1c1430af2302a0a1c39100a238040a88a6d040603ec3b4809b03aa0b2c138401780fa001c00b8399018f00046544017800e01f4655807d000e2ec40128017194e1e8462985eb0dd1005e1be84af086e031c6058ed51eba1b3c00b858f116a1ea2063c03f004a1b3462980fb025e02940a284e11a9a1cf401383a51011029609780fb1b1a1b5c0bf817d06b613741358f65018e003416c407d800e01f4052833b0a663c7c2d48f9f040626ec1ff8027025a0e640008ebb0aee15fc06f84b503f2103c10e40dd8252316a052c33b143501f60038399014a01f400080dd040600f41cc8001198103765dc8025007e1b3462d400982520022052c39900fa00040528cc1015b080c01e40a5873200045dc84af066a11ac7498c1301d228dc64e407d8f7a0e646ac85ab01b9017e1be8148806b16845544021831a0072003c00700be01f47aa8203000e017c03e84571e6e055c7a28ebb0eea090c0a280ad006a00841f980a5166a2e1c4838b44814b115c79b8f451d76055c12180ad006a00841f98775028a0dec0528b8516860d1459940a588ae3cdc05288e8815b3d141798f3708ae02b40a1856108ae3aec12180211d760cec08285a9030e101c0b740ad9d7600e619d80390b5101f6101807d02d202b40b68171163e16242c88b8d02e600f45c2417386fa0bb40b983dd166505ce257812b00561afc320832d0c3a0a4a0b8c0ad171505b6101807d02d202b458f803d13ae0df45c2816d100a1cf437781db168505a60568560807b00f40b4416d966622cc5c240ad873200045908171015a0e6400085890b222e3c31a86d8815b0e64000816d06fa0e6400089db095e3d740568b3482e30e640008b6282db05a45c3407d840601f20aac267036901f619d807d07ba03340aa407d80fa1ef40aac5631666163476a86d10e7e20140b48b84821f1fe41e684e280fb3b142b0405f800e01f4087820300be00d419d85a91f3e158c22b80a50eea05147a28155095e322c4268c4482ab3d141bd802502aa0022052cebb1e8a0e440378ec90afa05b201ac3e702ae04141174021872201440378f1f06563b24275857d0b8e00d41b380a5061600820b7c3711e9105b601a8c1a80bf158c22b8f3702ae3d1475d81e1067616a401c814305ee051c2a5805f074900e619d803907ce27fc18c410f821e05ae19d80cd0ac105a619d838d1e7e0fec2638acf04da003402a8ddb0a1a0c5c2e083551072128c0af86651ca203d43d1404186e20cec020410f867603341bd84570b1a043c2b8878717d615ac514873f07de38a20aac1290256300a087c02506f6115c2578805010a1cf46a6878707ba0fba03ec00700fa080c7aa89bb1e6e1dd40ab8f45028a043c6998c8d09fe013421c871f0fc2308a087cf4513760cd4419846b0e7e1b444e2804d180901f6003815500fa1ef401d833b066a043c6998a291e7e2b3c62580550256376c3da8e2a821f009401f84af0d9a11ac7498c91189603a43ee4041871a09b4020407d840600f419a8399000200fc1be807d02d20be40b58c8b138a1b3c36986d11a9a0d7c39f810e82d70e64000803d066a01f40b482f909ba0cec2cd852f071e09b40ac856080fb00941cc8001007e0df4366883308d61cf46a6807d028a15841ee8099180505a65828b011a6a058e19a802506fa12d42c8872f1d261bac48a403d872600f419d826c82b3035c312863109f2359c44283d707f23d0204cc38f067609b409880d709f21404442809911021e0206bc33b00761f8418b80cb06aa035a041c44f01ae020c3b54155800e080c0aa8bf1066a0dc45048ec500822e742358bec82ab0cd41cc80011406)) (q (ReplayFast.packedGroup 6 0x6c0048205004d011e3b7802f0e7e24d200dc0090036011c002808319760e64031802e8107002400d802f000a020c047409f87320df41bc86a2811f0bfc1cc869d150629fc0b14083800a00241cc801b005e011c031c2ff0002013e2d68012808f002400d802f000a0e64027804700c632f2023c7a118ae29ec53b833106f624d42c7873f0e8a1cf4368875f1a9a0adc0238bb50c5a06ac073404f8012006c01780050662235425a804f1826131c0138e4302760374430404f896a001419888d5001200a41cc8001009e017c78d873f0da2078c4e28ecf060a0c1c09183cd09de009c21987a117ed013e002833111aa0024041804f1829020e00484c702ba009c66c8395040603ec078813b0d8e04b417082eb011e06ec568404f86f624d42c7814280370014004801b009e027c17884dd073200040418cbd01a217bc0798c0e81070014004801b0106027c19888d501420e6400085ef18290286002833111aa00241cc8001013202842948c1081430bc426e80ec813f0024013409986f60de466140838996013c0ae83950732006c000800900a20fec07084a70656196c3c8404f8732006c0008009000a0cc4027802705e21374076864500be0cc4084858d1ed901860a78270809f132c1cc800100be0cc401382f1023a03b40278bb5174202dc5c8404f8662001c7b6812303b9006e0048005003619b419882ff0732037c2c4802705e232ec34e8a8314fe33045858e8300c1001e0c18007030d00e60948aa28037001400483311b9e00241cc800505fe029c7218cbb0d3a2a0c53f851b18b5002600d8009000a080c01c8082809707b475f4039809e0e64000804b00a20e647a28157134200e43ba824105e60414268814500ae061c0918ecf0da21cfc068811f09163c6a04bc6330662203c256862b1e35012e1cc8051137600040ab89a10095020e00d8009040601440ab89a10482015c2b0406985fa045c4084057827e0e444dd816680730f8c02889bb02ae268409e80f90482206201ac53d0f29006e00480050406020c1cc83310016000408583730052026400d8035074638d439f83cd0da214dc767863f09a23a6c46180fb0b7a00e200dc33100160e64000810b0132015c014803f0272134404b80030b123bd43168e3500d21cfc057801a8133168436f409786e600a4198899b102213bc39f85370ede11bc0b486068107002400283310016020c1b983990002110c26082050ede1cfc4088bc881070cc41be800b097e0dcc22184c1040a1dbc39f8141074501f60fe882a80ef10042e687ed1239013609c8e4d10710026002800906620e640008f55001500260048005040601f4041833100ee013c4dd80511e8a055c4d0804b012e1cfc3688ecf009a028204bc8330d4a34da03bc02906f60cc417e88110e7e1b440f18ecf00ee0c12041c33100fa0bf40418399137601447a281571342090c12082f301ea03ac04b899f102a18042d34097812e0342041cf371e8a043c6998c91022a20ca03ec9bb00fa3cdc7a287751a56321c0a2843d0e3e0134620407d86f60cc40ab8ebb05e60784082858d07461cfc3a286d10ebe3b3c0918187013e141472440678e4603f2025c24104861374300810280130014101804b00ce0024198800b11aa2e7403e810b1c862eb409489c51546333436883cd09de1cfc07d84c707f61a942168bf50b4215643038777018501f619888d5173a01f401a85ef179101f607d803700520cc41d186b91c6a1cfc27783cd0da217f46b588db1d9d0026198810d11aa0df401f813900d216442c487ff00160e64004800303b228043d08c9280130df4198803f02721ffc0f0802905f201f410580090382078c22f8e2a80d30df4014833107461ae471a80e70c5a1cfc27783cd038203a40d586d113f228ec76780370e61019e1988be700160df401f813919ce2be4086802905da01842c48591001234c40f1872a80c30df401483311c6a039c3168f6d035612b405786be80970dec002802906620bf4408858d0e7e38d43688ecf00ee0cc4408873f0da23b3c1bd80290b1a38d41e6874106be1d143af899b09de002c0b2804b173201e40578061178614545818be90bf61e845f1404b824610cc5e14009807e1b2436e8eef1f463c22003c14501d21b6a002c00500122d2c0038abb169d002600280090732031c0048005000e329453682031956019c2c687f30e7e1b445eb812319520544653804b005e18cc26788e10fdd019e0048005195605945d8400995760022031c0011975002600280070f7a32ea002c009000a080c0038b6900c60e640008b6c80c7019c0ab810509a21e64031406796da2c5c5b7858d06f614f40f38b59104204fc24d8b710966008a020c53d1ded00161018009000e2aec002839900022dfa002c067000a2c6c5978f371e8a2df43ba8113167d00160338b7f165e2e044e8853d03ce2d7406684ff065a2c0c2c68ef5170600143a280830ebe05845be4005967e01e415b86cf000a01045be40679d8a2dfa004c0091eaa0024003820300ce0e640008d0317a6016c268837d066a334c1768f6d0b22344438386370c11019e004800704062aec1cc800117ca0e3c19d826d0a6600f41cc80011a52158417683dd187e0c5464280710132035c098814f02a61284033850101d603d440a82b3055618046bb4009800e) (ReplayFast.packedGroup 6 0x4b4572811701fa1b3403080a0812702940008092814b0004077801480c302940a9806081df214408c409380ea2b5203fc16500b5011600080f0804303ec0228a470041011609e83e30979008601b84db071203ec09e830107c60dac0228afb194208dc049847b0902190c00f859900fe00840c040eb840604ec17680ef15ea06040af80ea81cb130c1c980e482f70bf46c0417586da059435b4015802a0594000836d0d6d005600a80e981e202a602d880280bb03a40c14015815201d40ba805d02f602a403a833315aa235400a8cba80bb02a403a805d02eb0ccc0058c1280bb05ec054807500ba2b54660405d862a01d456a833311aa32ec03a8ad500ba2a140ba8c5a82f702a403a81798666002c08740e5867e0fec07241778b3a0eca0bac4cd06d60e2403889af1d3605bc7638544815302a40b5c83f16a5005619f85f1002a0dac10b8149088615ca0aac83f023103965678717156902a60548dcd0231026e04d812f00e2168c01b816b01ca3d8c0e3815480ff1a6c03f4173907e01a2074c0e9030d05c617e879482df01c42248366808b0dac1c4804481b33b1c06c4155841a084c162815482d7114422985390c0d05a604d8071137e0b0401340d98076036200ec4cf003900ce1208032829f053c75b4167887600020b2c5950001039609780e482c7353c3744161834237940d2415d88a622020adcf690f0d05461aa83aa81d303a40a280251d21053e1b68000828f167c0d34143827e18fc7724005800a272a0a0c0051a4504e600289cc826f0014529412d800a2b9a05fc005017d047e0028aea823b00144fb4119800a2dda08bc0051a3904560028d248227001461b410f800a32ca086c0051945042e0028cb4821300146574103800a29d207ec0051a2d03e60028d1481eb00145ba40f3800a2d9a078c00519f503b60028cf681cf001467c40e1800a33fa06fc005179903760028c2681af001461a40d3800a30e2068c0051865033e0028b2c819b001461d40c9800a3032063c00519f903160028d1e818700145bc40bd800a346205bc005196102c60028c6e815f00145fe40a3800a2e9a050c00518fd027e0028c808133001463e4097800a31ea047c005167902160028c54810700145b94077800a2dea034c005169901960028b9680c700145ef4057800a2f6a027c00517b1013600289f48087001458c4041800a2f72014c00517c1008e0028bb2803b0f8456c4005907e0012004c9a71572206a003c4d1027a35cc1f180fb006e0bd4062817f1c32007c163801c800b008c0048007000a00a4020832f073200040214041865e0104021cf45001501061978f450262010431f887b040a042c02b873f03c600b47cd40419e8a04c417687a10216005c026800d00ae1cfc3a281e30ebe151c7ab84ef0bfa38bc704858d009e2df40208b82805300141978399040600140038009004600a403180010086002a031c32f0086002c09f863f040a126c197810b0c56015e40883a1170e12cc5c740438722014475d885b03d2015a014c009000a00a47aa832f0732000400540298046001c002832f005201a409d802d00c62e04374804300c901a60348b8111aa2cd2034c029005a204439f86d10dd20adc597406386f600b42c6899b1c6a13bc2f24045889204dc3a540238012001c002804500c601a419780231d1a002a011c13308920e6400083730fde2694085854b162a2d8c0a3848b0a7a079c2c7802280d3018c0228009000e00142b082ff08160e640008b630a962ce417e853d11261cf4391854709de1bf40a38141039d018e02284c10886001c00282ff07321584000837316c6102c3b780a280bf1c8c3fa4045808a1582023cf55171501160038005065e017c0238b5d005a0e640008b630a961634257804d008a21bc091809b03bd011e02f83990002011a02fc8a7073200040688b62809f116c034404d9d9e03443688b8119ae2e1a023ce43008b032455180d11c1100a65a281a901a1006e3d08b36801300240038b5280130024003800505fe2484003839900022d541bd8005005a006c5a88029005e12cc2c780850d8238d409184ef079a023a014c63309ae203c2c4862b0745006e1b98443097e13040234009800e0e640008b55000a0bfc0048b511242001c5a785f7000900260038005073200045aa8b4f005a1e8459b80bd0dd1001e0028009009e00a4003801b01620bfc04f833107461cf46a680d309de0e6434e8cc10ee613840738c5b028a07040674029800a013c004801b0886130417f83990d3a0df401f804c800f006c26b866d00120e64002804f00520cc417f8045013e037c2c48e3507460f3439f86d100c61a9c02f80070d39018e23e805f82463b3a022c005009e002402f83cd1eb20e6419882ff1546048c022869c80bf006c004804f00be018c1fd86fe80c70e642d5405f8012006c002804f09ae080c031862f0c46017c1c986ff0cae0e7403b405f800a002400d804f08860e6426b874706620bfc02f8d5907461cf441c8e6b0d39018e22184d707321d1c198847d08f2048c1ac83570232017c76786d10e7e35641d1404f8012018c00d80050732000417f804f0732000404c808300520cc426b8633012e11f42c48e38809f013c017408f9f26009a041c1230662025c7808ece80fb110c1b981491076147c1f1807c80c7))) (q (q (ReplayFast.packedGroup 6 0x44c00b800c811700440668aad00420382040c43710b101ce0088073019e03d402f80810296031c0474081823214f40f38011019e0e0c04086e51d8a03cc0bd8083010f02ac05f4073811603ec26d807316a60c342b04073870a0cfc04584db003e3acc05c8087011601cc0b480a481170044599833f003e2c9a039c01100e62ccc39b8b2a80e72ac40538b6c80430e0c29e80210f0d01b631f806c80bf00ec039805f017a136c0488d2e80bf00ec039805f00ea001a02fc0111882004460a80d3099a28f451c8c4b00be308a039c0bb016600ec0088073188e30bc6258011182a00440698f3509b628ec05a801f065a022c091805d05da308a039c0b30076009403980c516be027c063c377017d01ce01d80c700e6324403983770ac1031e059803b004a00fc366838509b634cc0a68cc2817702cc01d8025007e004405d80c70d9a311c55880c4818f00ec0638ab1023e0c6c05e40c78022034c5438c408177004405d809f1562301205dc011155a034c5188011155a0e1406940b3807601160618011166a03ec26d8b55061a0112038c33f159e0e1413680870b4a01c200ec0bb003a1732044ce47064901ee2d282be80bf168c044402b88ea107c1b584788023017c01d802b00221ef40a0402b83ce00aa008c02b03ce01ec02f803b002202cc06386d306661c9c46a8f57017a0f3426887fb017d01ee015805f0076079c0a0402b81de036c1c1807b00be004401580f081df004406d83830f061b743688ed500f6017c07e8ae51c76028418a803d022d036e03d805f00760502065c11f0079005600a80c680f7017c008803f0002080c06580b30d9e1b4c6a6872700f638140a280c5107600f405e8929018d02ce02f80011daa02cc05e40cb80be00441c187830dba1b4476a802b01961ef407640cb80220e0c3c186dd0da2017c059c0bf040a017c00884d109e6239c03c8ecf01620c54073405f80be00ec19f80cb01b6007c69984db067e036c1d9801f01963d4c01d801100ea03bc059801b1a0903be008803b01960cfc06d8e41003e0c5426d812b1a7212c44308c910262158206dc03b0196004402f8cc307023d4c65e8ed50d9e35343c186d51aba04ac1538145062a317421b8a8b0406136c19f8075198e027401784b1004e119435d813102ba0f341d886630626049c1fc84f48197032c06d40b385fe02ca06dcf53067e004403a89ef01b6149465240db89b6007c1d980b395aa016a02fc11100be136c19f80b30766007c02d40b381b6017c01d8075076202ca06dc05f1ea600ec06d81111a09036e19f803b00be3b543678d4b0406136c3d0803d18ee36fc0a280d98e2e1f0202fc05f0a4a0042065c15b0021017e7a9803b067e004403a805f156e32f2059cf5300220e0c3c186dd0da23b5465240718ca2394202fc01f15a900ae199802b0f060ea436e86d103c61c3c7674011907e017c008404580762d8a008c011008a01c4053c36d1696168c35b4071907e0044079805f8f7a01160aa883f002227bc5b6401b86d23d42008c07505fe005441f801b04060044005811913ae0cb426d8e410e2e0e147a98b7f008a2e143e083fb0be22b3c0af84a30ca2385a022c3d1014e121421b8044802320fc02f80b3010613441b98011079a3a6c038401180be20fc059808309a200447ab87231a9602fc10284f301ea098c04740b3803601862d1880280bf2354008c83f00360cb400f8011019601841c182fd016616240f3853d1a861b9c289805e819710e421b808f0f4203d2059c01b065a007c00883d1107e018401580b3011e0e0c38140b385fe0bf43d080f5002601dc3fb8723017e0824184401f8b463e62008c203107e029c09c808309a20dcc03884f30266036c3e48011003e37d40b0407180c220fc29e82fd011e02fc290820501e9006e41f8071169e01841c1801a812705cc039c36d0bfd006e29e82fd00362d443fb88288037280400d407182e605ac26d8071105e01e2038c16b02e601841c182fd1d9e1b3c29e86e7004e10d40a14061907e0bfc00a80c309b602445c5403b802a234c01d404596662e343568b84807700540008ae5007a00ec00080a115ca04b400a8117008a1d9408c803f004a1b3407e84d10fa90116000811700760284089831502a900ee01d8001021d00ee3d08015067600542e48e3b155a01c4000803b103a045c096811301fa04641c0802b02560a9c03981450d9e1b546a68d5d1c0a0784030811509ba0be42cd838f008a14bc30e80d908d20d5c1e6858506321954280864880c310dc01d84b11abe02fc1e6813102ba110418c87810235011617c84dd0676166c0ac852e80431b940bd4015802a0394022401580c2005403a8045067e136c0b38177004202cc01f80251a12340c366809318e902ce00a804509b60cfc0b380ff00c22db2022c04500c30184072806100ea00040bc80ca806f395c01b822107f6131c07d89e5159e10c472883e91b46180405940cb9cae0462030c01500c20cfc26d816702ee032c04980ef007e00b462d86cd198103be03a833f09b6059c0bb80211975032e03a801500c20cfc26d816702ee008407f8093170a2dfc5a1889511e902965a88b3711ee2d3a049c4db01f6218c1c7833f025e02941368092814b021c0a8821a8127032c121827080c300b400a80750002029401f8093000e) (ReplayFast.packedGroup 6 0x2c04a8053107e01c4199801511aa01aa00ac015067e3cdc04a800b1c8601a409480ad00a620fc07b80708017005400587c51e6e20fc001400b9e6e00543e28387090a28c456a80e50015005679b801b1e6e0054016803c802b3cdc03d84c7017e008479b806d012a1e84032883f005600541998038812b3cdc04a8035070e132404b814d00e5025e79b807d012b02441b584c11ea1024679b8029040a02fa047c03b008a193c041408b9ea2298420383128113135404a408787160b7202acb4b01e601541c58f4d16d9010e69e84908017002c021400380062c7a041c003164101f60018be480f7000c08e407780062f4a03ac003177101ce0018bb480e3000c589406d8006037a035c003172101a60018ba080cb000c051406380062c5202fc00313590176001806480b7000c5dd40578006018a02ac003162d014e0018bb0809f000c5db404d8006015a022c0031639010e0018bd08083000c5f8403f80062c4201dc003164500de0018bce806b000c027402d80060132015c003008500a600180408047000c014401b8006008a00bc119002e03d40018f370085005e00b808300d2000c0798001018602fc35e87230086006c03b85a1160613bc2a3832d0b5227fc55c8f328037000c07982fd0002030c1bf84370a7a0d443ae804319ea020200bc7bd02310056001806507a2037a008c83f0006020c58d838b169e3d345bf400d801a1344425400d8b8e16dc27b86f480170e1c263833f07f63dc438b88390946057c0384003801620fc001800d09860242006c00b107e000c00a8011001a21e4041400d802a20fc001800b001a158c008807d1d8a14940764011907e0044067801501a2003400189ed0a4a037200ac83f0006004400a80170f4202ba00bc83f0022005400b80ce802b20fc00a81390006006c034402181f603aa00ac017002a20fc0018e43026e006e07d84c701d602fa00bc0250dd21b3c7b7800c802b0094006801502c6021200ac83f1c86000a005c017107e000c0088075002a043c089800b141a03c2005cae500160cb400d4015802e20fc001801100ea0dac19e8b33002a304a00dc4bb07c6127422183fb0be220e40a4842b00aa0b543d24017802e043c0108ab10036005c00685251951008600b80111825006e41f8b53002f20fc0088075002e006c5bf8c3f15622b54681401b81fa005e00b883f000600445998e430036051403a883f00222ccc08c8ab116da002c44a832d005a20fc001800d07061a642f8401b80ea20fc0088b3302322ac45b6800b065a000c26180d8802f005c00d8025001a20fc0018e4302c6028200dc017107e000c03a84c315622b5402d8f70802f20fc001801100ea00560898111002d003601d800d107e0112006c0150042003441f80030022006c0158737185d00ae0068ab11955006e2618387067e0fec2f88acf011209b434b80550736139461780fb003610c2010c00d107e000c2618015070e05340888d0e802b20fc001800d070e01d426180150022305441f8003001a130c048883f0006003419f85f100aa2b3c26183fb01f610c46ed838704da0bfc1cd801b8e4a0fec07d843113ca17c40298055006e38740af80c105ce366200ac14d15a9003641f80030076003405e801101a601f40a0400d801a005401d883f0186009400880d30006390c07d809f0dd21b4c3938333060602fa006c83f000600ec0654007899a01b2001c00300362ac4006800700e6017c0158cc11952316c2398021197500ae001801b15620034039807515aa02a200dc00d000601cc008807509b6304c56a801b1859005e56a8c2c801b000c39b800d00e6149402f400d800e000c008800d18a62fec1e98c60801b000c008800d06ee0184605400d8406004460c8a9b0006017c2b180750136009a003c00d004e00340018073007e005c3b986dd03c6001c17e87950a7615841b685a30ab613bc1998546800f01cc00b802516be000c0158ab1001a01d40038cce805700340018073004a004400b8b5f1ea6307200bc54b001b01cc02f8d4f020e000c039805f0706004403a800d002e133401a82ed027e1e6402e8183020a0cb47878e410e2e0b54269802b02420ccc618403580060f4c0064017801a000c1e9800d00e60094374800300be0e0c0088c3d0ee6052c21e86e10eba005c61483690ac61a5c1f984990926193c256807b1885005e001807300be0e0c767812309b60bb4199805c801b01cc01286e90022003460780031562003403980250dd200fc02f8ca519720bf401a400d80061334008813f09ce304c31f87fb12fa3b941ea84470ace286429c4003801a000c0398025007e017c0088017015e2d7c089853d01a220c40b880dc802f0034001807300be021c03583e7002d01ae012838301161dcc21e8b5f0dca03b429e806a8117025c01080b0810f0f8c00bcc63017d003600880d7001a03e40438116801b000c04c8073004a058c02f40038022000c06b80bf00e6017c44483e70a4a039a001c00309a2220c00684f3017d003600881128007000c05f801106ee0342001c0bf00060ddc00880c8800701cc01f805f002201d41018017028a0034045864f06ee079c29e856f02261624001400d80be158c00881311b2203ec09882ef0019005e02f807307061384370875d0102022c17782a70246158c0088377001b)) (q (ReplayFast.packedGroup 5 0x1a00dc01b13de00843de801b803617fc1b680e880270084762800b000e17bc05f40078036009400f8013000d00164728004800f001c0174027800e286c0024025800a001c3a340239d760012010c007021d007e00381348037001c0864019800e042a00bc0070211005600381028023001c064400f800e02da006c007010900261c88004800f0014004838b1e9a158400484db1ee200144dd800500121694176838b006628c47a6800d0406001c3f2816d03961f841168dad1002140c2ea82ac8013001400783fd025a003c1018008801f001410180bf1d76055c08282f3001e072c3f082e9102a298420985a8801f001410181571d7601441c8832b13fe1f82006c0050716012a004ce750009001e7a28005801200140078075001e00340038ab100ee003456a88510005003e0ba8006801b004400384db107e000c00a800f001200340358ed50da61c9c494807e802b3dc40034011800e0cfc1f6800e8013001c0078175001201f2007c00d0012001401b80730012004456a8061000d00364f78006800b20fc00240099ea6001e05f807b005a00a4003803506e60032003c83f000a00040144005800e005404e801b0032000c002800f002a005c1bf8437070a0cfc6f8802f0962193c029853d05fa0ccc47c804300d60fcc00483228037001c39b80148033006419f80148033001c00f8014802f001c00a8061004d005605f8015001e001c00280030f7a008c036833311f2017435e802500cd005600780070006009400280bf002a01b419986bd00361c8c3954015800e02fc31a802d00f60dc427f84e307ca157a007c007001601341c28f4d009d001e001807515aa01dc4f78028800b010402d806100ad000e001800516a5000e002811900063d4c5bf4003800a00840028003008e0dfc2b18437000a000c08c838b00662754028877510b6051429e800700aa0bf438985610eb602045c685a505d2038c3354007875e3aec1b486970672022c4714005800a02fc30b8063000b001400580f50c2e0112002c00506da005c007802b01120d84222844702ea25f47d2853900be277c4dc8015024a001c4d9400f800a05d400c863b000a005c00587490062005c04985a3133e0bb43f584db001d00c60028017007627744ef838b0126168c174808d01a9006600280190b46024a00cc005002e0db40a78011010e002c01d808f010612c42c584db0031005e39b805506da167c31a80310bde273c2ac803f011213bc3e38010800b005c1b98139000a0032015c4d5042a13cc03140158c7e0e2c0a3806f06da002c26a8835027e016400a87fa8043002c5c24015883609d2005cf37015a) (ReplayFast.packedGroup 2 0x2008c0018005067e15dc7cc400380020cfc0134001907e000400b801b0006004c55b80108003001c00d8013002201e4767801b004a001c0068091001e000400c82fd0201001e005801b004a0dcc004816f0a861504224801505fe080c02487e3003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28959 : (runProg 6 (evenMask 217) (s28959,get4 s28959 0) p28959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h22 h38 h52 h72 h80 h82 h85 h99 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u21 (R u6 Z1098 6) 21) 22)
  have u30 := (R u22 (R u21 (R u6 Z1103 6) 21) 22)
  have u54 := (R u22 (R u21 (R u6 Z1105 6) 21) 22)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s28959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4458,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1232,(R Z6158 u54 54),Z1232,Z1232⟩,⟨(R u99 Z2207 99),Z7183,(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u108 Z3097 108)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4826 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1447,(R (R Z6482 u24 24) u54 54),Z1447,Z1447⟩,⟨Z2380,Z7375,Z2380,Z2380⟩,Z3274⟩,⟨⟨(R u80 Z608 80),Z5175,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1726,(R Z6677 u54 54),Z1726,Z1726⟩,⟨(R u82 Z2587 82),Z7754,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3519⟩,⟨⟨(R u80 Z826 80),Z5798,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u37 Z1973 37),Z6872,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2853,Z3861⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4574,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6196,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2266 108),(R (R Z7245 u30 30) u54 54),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3186⟩,⟨⟨(R u65 Z447 65),(R (R Z4858 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1536,(R Z6503 u30 30),Z1536,Z1536⟩,⟨Z2427,(R (R Z7642 u24 24) u30 30),Z2427,Z2427⟩,Z3302⟩,⟨⟨Z670,Z5363,Z670,Z670⟩,⟨(R u99 Z1801 99),Z6746,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u52 Z2657 52),Z7811,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3620⟩,⟨⟨(R (R u82 Z932 82) u86 86),Z5890,(R (R u82 Z932 82) u86 86),(R (R u82 Z932 82) u86 86)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z7056 u24 24),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z2900,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4682,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1380 91),Z6230,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2296 37),Z7281,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3205⟩,⟨⟨Z504,(R (R Z4888 u8 8) u72 72),Z504,Z504⟩,⟨(R u27 Z1572 27),Z6538,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u80 Z2465 80),(R (R Z7679 u24 24) u54 54),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3337⟩,⟨⟨Z716,Z5414,Z716,Z716⟩,⟨(R u99 Z1851 99),Z6774,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u101 Z2732 101),Z3691⟩,⟨⟨Z989,(R Z5985 u30 30),Z989,Z989⟩,⟨(R u121 Z2096 121),(R Z7120 u30 30),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2939 121),Z4118⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4761 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z1398 27),Z6285,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,(R Z7343 u30 30),Z2345,Z2345⟩,Z3257⟩,⟨⟨(R u91 Z555 91),Z5072,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u80 Z1635 80),Z6610,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2490 57),(R Z7711 u30 30),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3386⟩,⟨⟨Z761,Z5749,Z761,Z761⟩,⟨(R u101 Z1901 101),(R (R Z6836 u30 30) u54 54),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2805 u86 86),Z3757⟩,⟨⟨Z1148,Z6101,Z1148,Z1148⟩,⟨(R u108 Z2155 108),Z7151,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2977 121),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4502,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1248 u72 72) u86 86),Z6164,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u108 Z2252 108),(R (R Z7227 u24 24) u30 30),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z348 u72 72),(R (R Z4837 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1477,(R Z6486 u24 24),Z1477,Z1477⟩,⟨Z2389,Z7387,Z2389,Z2389⟩,Z3278⟩,⟨⟨Z619,Z5183,Z619,Z619⟩,⟨(R Z1737 u38 38),Z6682,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2633,(R Z7760 u54 54),Z2633,Z2633⟩,Z3563⟩,⟨⟨Z830,Z5849,Z830,Z830⟩,⟨(R u101 Z1987 101),Z6877,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2859,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4606,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1330 u30 30),Z6209,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2270 108),Z7251,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3193⟩,⟨⟨Z460,(R (R Z4864 u8 8) u72 72),Z460,Z460⟩,⟨Z1545,(R Z6513 u30 30),Z1545,Z1545⟩,⟨Z2432,(R (R Z7649 u24 24) u54 54),Z2432,Z2432⟩,Z3308⟩,⟨⟨(R u6 Z680 6),Z5377,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6753 u30 30),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u52 Z2661 52),(R Z7834 u54 54),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3637⟩,⟨⟨Z936,Z5946,Z936,Z936⟩,⟨Z2042,Z7062,Z2042,Z2042⟩,(R Z2907 u116 116),(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4714,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1384 91),(R Z6250 u30 30),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),Z7286,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3209⟩,⟨⟨Z509,(R (R Z4899 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1586 91),(R Z6557 u54 54),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u80 Z2470 80),(R (R Z7686 u24 24) u54 54),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3352⟩,⟨⟨Z738,Z5634,Z738,Z738⟩,⟨(R u108 Z1859 108),(R (R Z6818 u24 24) u30 30),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2780,Z3708⟩,⟨⟨Z1021,Z5997,Z1021,Z1021⟩,⟨(R u121 Z2109 121),(R Z7126 u30 30),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2943 121),Z4142⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4766 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u27 Z1404 27),(R (R Z6452 u24 24) u30 30),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2354 u38 38),(R (R Z7350 u30 30) u54 54),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3262⟩,⟨⟨Z565,Z5084,Z565,Z565⟩,⟨Z1643,Z6621,Z1643,Z1643⟩,⟨(R u121 Z2525 121),(R Z7722 u30 30),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3415⟩,⟨⟨Z776,Z5756,Z776,Z776⟩,⟨(R u101 Z1932 101),Z6842,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2815,Z3799⟩,⟨⟨Z1180,(R Z6122 u24 24),Z1180,Z1180⟩,⟨(R u108 Z2159 108),Z7162,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2981 121),Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4526,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1252 u72 72),Z6169,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2256 108),(R Z7233 u24 24),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z406,(R (R Z4845 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1495 u85 85),(R Z6491 u24 24),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2403,(R Z7395 u54 54),Z2403,Z2403⟩,Z3282⟩,⟨⟨(R Z640 u5 5),Z5189,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1756,Z6731,Z1756,Z1756⟩,⟨(R u52 Z2649 52),(R Z7767 u54 54),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3574⟩,⟨⟨(R u82 Z913 82),Z5863,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 (R u99 Z1997 99) 101),(R Z7041 u24 24),(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u52 Z2876 52),(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4638,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1347 82),(R Z6222 u54 54),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u108 Z2274 108),Z7256,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3197⟩,⟨⟨Z475,(R (R Z4869 u8 8) u72 72),Z475,Z475⟩,⟨(R Z1551 u86 86),(R (R Z6523 u30 30) u54 54),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2438,(R Z7662 u24 24),Z2438,Z2438⟩,Z3315⟩,⟨⟨(R u80 Z700 80),Z5393,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1831,Z6759,Z1831,Z1831⟩,⟨(R u52 Z2665 52),Z7842,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3661⟩,⟨⟨(R u91 Z970 91),Z5962,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z2061 u72 72),(R Z7108 u24 24),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u57 Z2929 57),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4730,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u91 Z1389 91),Z6262,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),(R (R Z7332 u24 24) u30 30),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3234⟩,⟨⟨(R u27 Z518 27),(R (R Z4903 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1596 91),Z6561,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z7692 u30 30),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3373⟩,⟨⟨(R u80 Z752 80),Z5713,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6824 u24 24),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2791,Z3742⟩,⟨⟨Z1032,Z6008,Z1032,Z1032⟩,⟨Z2135,Z7132,Z2135,Z2135⟩,(R u57 Z2949 57),Z4175⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4789 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1424 91),(R Z6462 u24 24),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,Z7356,Z2367,Z2367⟩,Z3266⟩,⟨⟨(R u108 Z595 108),Z5141,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u80 Z1648 80),Z6628,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u52 Z2544 52),(R (R Z7730 u30 30) u54 54),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3436⟩,⟨⟨(R u80 Z809 80),Z5771,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 Z1937 101),Z6847,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2831,Z3824⟩,⟨⟨Z1184,Z6132,Z1184,Z1184⟩,⟨Z2168,(R Z7170 u54 54),Z2168,Z2168⟩,(R u57 (R u27 Z3015 27) 57),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4542,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6188 u24 24),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2261 108),(R Z7238 u30 30),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z434 65),(R (R Z4852 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1529,(R Z6495 u30 30),Z1529,Z1529⟩,⟨Z2408,(R (R Z7637 u24 24) u30 30),Z2408,Z2408⟩,Z3293⟩,⟨⟨Z665,Z5294,Z665,Z665⟩,⟨(R Z1762 u97 97),Z6740,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u52 Z2653 52),Z7806,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3614⟩,⟨⟨(R u82 Z925 82),Z5872,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z2011,Z7047,Z2011,Z2011⟩,Z2893,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4662,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1356,Z6226,Z1356,Z1356⟩,⟨(R u37 Z2285 37),Z7270,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3201⟩,⟨⟨Z484,(R (R Z4884 u8 8) u72 72),Z484,Z484⟩,⟨(R u27 Z1558 27),(R Z6529 u30 30),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z7673 u24 24),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3321⟩,⟨⟨Z707,Z5402,Z707,Z707⟩,⟨(R u99 Z1845 99),(R Z6768 u30 30),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u52 Z2672 52),(R Z7852 u54 54),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3668⟩,⟨⟨(R u91 Z979 91),Z5968,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u57 Z2067 57),(R (R Z7115 u24 24) u54 54),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2934 121),Z4082⟩⟩,⟨⟨⟨Z161,(R (R Z4755 u8 8) u72 72),Z161,Z161⟩,⟨(R u91 Z1393 91),Z6273,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2332,(R Z7338 u24 24),Z2332,Z2332⟩,Z3246⟩,⟨⟨(R u91 Z544 91),Z5038,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),Z6605,(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R u108 Z2478 108),(R Z7706 u30 30),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3380⟩,⟨⟨(R u80 Z757 80),Z5736,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 Z1893 101),(R Z6829 u30 30),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R Z2801 u86 86),Z3750⟩,⟨⟨(R u22 (R u21 Z1046 21) 22),Z6021,(R u22 (R u21 Z1046 21) 22),(R u22 (R u21 Z1046 21) 22)⟩,⟨(R u108 Z2147 108),Z7146,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z2956 57),Z4214⟩⟩,⟨⟨⟨Z320,(R (R Z4796 u8 8) u72 72),Z320,Z320⟩,⟨(R u91 Z1428 91),(R Z6470 u24 24),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z7361,Z2376,Z2376⟩,Z3270⟩,⟨⟨(R u80 Z603 80),Z5154,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u80 Z1652 80),Z6667,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u82 Z2577 82),Z7743,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3445⟩,⟨⟨(R u80 Z819 80),Z5780,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u37 Z1960 37),Z6861,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2840,Z3835⟩,⟨⟨(R Z1196 u85 85),Z6145,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 (R u99 Z2198 99) 108),(R Z7177 u30 30),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u121 (R u91 Z3041 91) 121),Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4466,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1234,(R Z6160 u54 54),Z1234,Z1234⟩,⟨(R u99 Z2211 99),(R Z7185 u54 54),(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R Z3100 u116 116)⟩,⟨⟨Z343,(R (R Z4828 u8 8) u72 72),Z343,Z343⟩,⟨Z1463,(R (R Z6483 u24 24) u54 54),Z1463,Z1463⟩,⟨Z2381,Z7376,Z2381,Z2381⟩,Z3275⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z5177,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1733 u38 38),(R Z6678 u54 54),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2588 u116 116),(R Z7756 u54 54),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3521⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5819,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u37 Z1974 37),Z6873,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2855,Z3866⟩⟩,⟨⟨⟨Z35,Z4578,Z35,Z35⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6201,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2267 108),(R Z7246 u30 30),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3187⟩,⟨⟨(R u65 Z450 65),(R (R Z4861 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1538,(R Z6504 u30 30),Z1538,Z1538⟩,⟨Z2429,(R Z7644 u24 24),Z2429,Z2429⟩,Z3303⟩,⟨⟨Z671,Z5366,Z671,Z671⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6747,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u52 Z2658 52),(R Z7815 u54 54),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3632⟩,⟨⟨(R u82 Z933 82),(R Z5906 u24 24),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z7057 u30 30),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z2901,(R (R Z4010 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4690,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1381 91),Z6232,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),Z7282,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3206⟩,⟨⟨Z506,(R (R Z4890 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1580 91),Z6540,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2466 108),(R Z7680 u24 24),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3339⟩,⟨⟨(R Z722 u70 70),Z5610,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z6776 u54 54),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u101 Z2734 101),Z3692⟩,⟨⟨(R u52 Z999 52),(R Z5986 u30 30),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u121 Z2100 121),(R Z7122 u30 30),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2940 121),Z4126⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4762 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z1400 27),(R (R Z6449 u24 24) u30 30),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,(R Z7345 u30 30),Z2348,Z2348⟩,Z3258⟩,⟨⟨(R u91 Z557 91),Z5078,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u80 Z1640 80),Z6612,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2497 57),(R Z7718 u30 30),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3388⟩,⟨⟨Z764,Z5750,Z764,Z764⟩,⟨(R u101 Z1902 101),(R Z6837 u30 30),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2806,Z3759⟩,⟨⟨(R u21 Z1160 21),Z6105,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2156 108),Z7158,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2978 121),Z4266⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4506,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1249 u86 86),Z6165,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2253 108),(R Z7228 u24 24),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z349 u72 72),(R (R Z4842 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1483,(R Z6488 u24 24),Z1483,Z1483⟩,⟨Z2392,(R Z7389 u54 54),Z2392,Z2392⟩,Z3279⟩,⟨⟨Z621,Z5184,Z621,Z621⟩,⟨Z1751,(R Z6701 u54 54),Z1751,Z1751⟩,⟨(R u99 Z2639 99),Z7761,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3564⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5850,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u101 Z1988 101),(R Z6881 u54 54),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u52 Z2864 52),Z3880⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4610,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1331 u18 18),Z6212,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2271 108),Z7252,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3194⟩,⟨⟨Z466,(R (R Z4865 u8 8) u72 72),Z466,Z466⟩,⟨(R Z1547 u86 86),(R Z6514 u30 30),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2433,(R Z7650 u24 24),Z2433,Z2433⟩,Z3312⟩,⟨⟨(R u6 Z689 6),Z5378,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6754,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u52 Z2662 52),Z7835,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3639⟩,⟨⟨(R u27 Z941 27),Z5957,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2058,(R Z7065 u54 54),Z2058,Z2058⟩,(R Z2908 u116 116),(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4718,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u91 Z1385 91),(R Z6252 u30 30),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),(R Z7290 u54 54),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3210⟩,⟨⟨Z510,(R (R Z4900 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1590 91),(R Z6558 u54 54),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u80 Z2471 80),(R Z7687 u24 24),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3353⟩,⟨⟨Z739,Z5649,Z739,Z739⟩,⟨(R u108 Z1862 108),(R Z6819 u24 24),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2781,Z3713⟩,⟨⟨(R u82 Z1026 82),Z5998,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z2112 u97 97),(R Z7127 u30 30),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2944 121),Z4150⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4767 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1421 91),(R Z6454 u24 24),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2355 u38 38),(R Z7351 u30 30),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3263⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5085,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u80 Z1644 80),Z6622,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2529 121),(R (R Z7724 u30 30) u54 54),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3417⟩,⟨⟨(R u80 Z804 80),Z5757,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u101 Z1933 101),Z6843,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2827,Z3820⟩,⟨⟨Z1181,(R Z6125 u30 30),Z1181,Z1181⟩,⟨Z2161,(R Z7164 u54 54),Z2161,Z2161⟩,(R u121 Z2982 121),Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4530,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1253 u72 72) u86 86),Z6172,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u108 Z2257 108),(R (R Z7235 u24 24) u54 54),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z411 1),(R (R Z4846 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1498 u85 85),(R Z6492 u24 24),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2404,Z7397,Z2404,Z2404⟩,Z3283⟩,⟨⟨(R Z642 u5 5),Z5190,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1759 u97 97),(R Z6736 u24 24),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u52 Z2650 52),Z7768,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3575⟩,⟨⟨(R u82 Z918 82),Z5869,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u101 Z1998 101),(R Z7042 u30 30),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2887,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4650,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1350 82),(R Z6223 u54 54),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u108 Z2275 108),Z7266,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3198⟩,⟨⟨Z478,(R (R Z4874 u8 8) u72 72),Z478,Z478⟩,⟨(R Z1552 u86 86),(R (R Z6524 u30 30) u54 54),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2443,(R (R Z7664 u24 24) u54 54),Z2443,Z2443⟩,Z3316⟩,⟨⟨(R u80 Z701 80),Z5394,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u52 Z1834 52),(R Z6761 u54 54),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2666 52),(R Z7846 u54 54),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3663⟩,⟨⟨(R u91 Z971 91),Z5964,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2062 u72 72),(R Z7110 u24 24),(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u121 Z2930 121),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4744 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u91 Z1390 91),Z6264,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),(R Z7333 u24 24),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3236⟩,⟨⟨(R u27 Z522 27),Z4911,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1597 91),Z6564,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2475,(R (R Z7694 u30 30) u54 54),Z2475,Z2475⟩,Z3375⟩,⟨⟨(R u80 Z753 80),Z5732,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 Z1889 101),(R (R Z6826 u24 24) u54 54),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2793,Z3743⟩,⟨⟨(R Z1040 u116 116),Z6009,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z2140 u44 44),(R Z7134 u54 54),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2950 57),Z4178⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R Z4792 u8 8) u72 72),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1425 91),(R Z6463 u24 24),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2372,Z7357,Z2372,Z2372⟩,Z3267⟩,⟨⟨(R u80 Z596 80),Z5144,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u80 Z1649 80),(R Z6662 u54 54),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u52 Z2555 52),(R (R Z7731 u30 30) u54 54),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3437⟩,⟨⟨(R u80 Z813 80),Z5772,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u101 Z1939 101),Z6857,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2834,Z3825⟩,⟨⟨Z1193,Z6137,Z1193,Z1193⟩,⟨Z2170,(R Z7171 u54 54),Z2170,Z2170⟩,(R u121 (R u91 Z3029 91) 121),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6189 u30 30),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2263 108),(R Z7240 u30 30),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3155⟩,⟨⟨(R u65 Z437 65),(R (R Z4855 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1530,(R Z6496 u30 30),Z1530,Z1530⟩,⟨Z2409,(R (R Z7638 u24 24) u30 30),Z2409,Z2409⟩,Z3294⟩,⟨⟨Z666,Z5332,Z666,Z666⟩,⟨(R Z1763 u97 97),Z6742,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u52 Z2654 52),Z7807,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3615⟩,⟨⟨(R u82 Z929 82),Z5874,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z2016,(R Z7050 u54 54),Z2016,Z2016⟩,Z2894,(R (R Z3995 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4666,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u27 Z1377 27),Z6227,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2290 37),Z7271,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3202⟩,⟨⟨Z491,(R (R Z4885 u8 8) u72 72),Z491,Z491⟩,⟨(R u27 Z1560 27),(R Z6530 u30 30),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2462 108),(R (R Z7675 u24 24) u54 54),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3326⟩,⟨⟨(R u80 Z709 80),Z5408,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6769,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,Z2700,Z3670⟩,⟨⟨(R u91 Z980 91),(R Z5981 u24 24),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u57 Z2070 57),(R Z7116 u24 24),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2935 121),Z4094⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4757 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1395 27),Z6276,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2336,(R (R Z7340 u24 24) u54 54),Z2336,Z2336⟩,Z3247⟩,⟨⟨(R u91 Z546 91),Z5053,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1628 u24 24) u30 30),Z6606,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z7707 u30 30),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3382⟩,⟨⟨(R u80 Z758 80),Z5737,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u101 Z1895 101),(R Z6831 u30 30),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2802 u86 86),Z3752⟩,⟨⟨(R u22 (R u21 Z1051 21) 22),Z6024,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨Z2150,Z7147,Z2150,Z2150⟩,(R u121 Z2973 121),Z4226⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4798 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1429 91),(R Z6471 u24 24),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,Z7371,Z2377,Z2377⟩,Z3271⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z5165,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1654,Z6669,Z1654,Z1654⟩,⟨Z2584,(R Z7745 u54 54),Z2584,Z2584⟩,Z3446⟩,⟨⟨(R u80 Z822 80),Z5782,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u37 Z1961 37),Z6862,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2841,Z3837⟩,⟨⟨(R Z1197 u85 85),Z6146,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 (R u99 Z2201 99) 108),Z7178,(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,Z3052,Z4418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4486,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1236,Z6161,Z1236,Z1236⟩,⟨(R u99 Z2214 99),Z7186,(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R u57 Z3112 57)⟩,⟨⟨Z346,(R (R Z4833 u8 8) u72 72),Z346,Z346⟩,⟨(R Z1470 u30 30),(R (R Z6484 u24 24) u54 54),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2382,(R Z7385 u54 54),Z2382,Z2382⟩,Z3276⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z5179,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1734 u38 38),(R Z6679 u54 54),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2594,Z7757,Z2594,Z2594⟩,Z3524⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5847,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u101 (R u99 Z1985 99) 101),(R Z6875 u54 54),(R u101 (R u99 Z1985 99) 101),(R u101 (R u99 Z1985 99) 101)⟩,Z2856,Z3868⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4582,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6202,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2268 108),(R Z7247 u30 30),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3188⟩,⟨⟨Z455,(R (R Z4862 u8 8) u72 72),Z455,Z455⟩,⟨Z1539,(R Z6509 u30 30),Z1539,Z1539⟩,⟨Z2430,(R Z7646 u24 24),Z2430,Z2430⟩,Z3304⟩,⟨⟨(R u6 Z676 6),Z5373,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6748,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u52 Z2659 52),(R Z7816 u54 54),(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3633⟩,⟨⟨(R (R u82 Z934 82) u86 86),(R Z5910 u30 30),(R (R u82 Z934 82) u86 86),(R (R u82 Z934 82) u86 86)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7058,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2905,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4698,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1382 91),(R Z6245 u24 24),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),(R Z7284 u54 54),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3207⟩,⟨⟨Z507,(R (R Z4891 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1584 91),Z6546,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2467 108),(R Z7681 u24 24),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3341⟩,⟨⟨Z724,Z5612,Z724,Z724⟩,⟨(R u108 Z1855 108),Z6777,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u101 Z2738 101),Z3694⟩,⟨⟨(R u52 Z1009 52),Z5990,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u121 Z2102 121),(R Z7123 u30 30),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2941 121),Z4138⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4764 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u27 Z1401 27),(R (R Z6450 u24 24) u30 30),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2351 u38 38),(R Z7347 u30 30),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3259⟩,⟨⟨(R u91 Z558 91),Z5082,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1641,(R Z6618 u54 54),Z1641,Z1641⟩,⟨(R u121 Z2516 121),(R (R Z7720 u30 30) u54 54),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3390⟩,⟨⟨Z765,Z5751,Z765,Z765⟩,⟨(R u101 Z1903 101),(R Z6838 u30 30),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2810,Z3760⟩,⟨⟨(R u21 Z1162 21),Z6106,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2157 108),(R Z7160 u54 54),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2979 121),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1250 u72 72) u86 86),Z6166,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u108 Z2254 108),(R Z7230 u24 24),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z350 u72 72),(R (R Z4843 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1489,(R Z6489 u24 24),Z1489,Z1489⟩,⟨Z2398,Z7390,Z2398,Z2398⟩,Z3280⟩,⟨⟨Z622,Z5187,Z622,Z622⟩,⟨Z1752,(R Z6702 u54 54),Z1752,Z1752⟩,⟨(R Z2642 u116 116),Z7762,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3569⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5851,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u101 (R u99 Z1995 99) 101),(R Z6882 u54 54),(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,(R u52 Z2865 52),Z3881⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4618,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u82 Z1344 82),Z6213,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2272 108),(R Z7254 u54 54),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3195⟩,⟨⟨Z471,(R (R Z4866 u8 8) u72 72),Z471,Z471⟩,⟨(R Z1548 u86 86),(R Z6515 u30 30),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2435,(R Z7651 u24 24),Z2435,Z2435⟩,Z3313⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5379,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1818,Z6756,Z1818,Z1818⟩,⟨(R u52 Z2663 52),Z7836,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3641⟩,⟨⟨(R u91 Z964 91),Z5960,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z2059 u72 72),Z7066,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R Z2910 u116 116),(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1387 91),Z6254,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),(R Z7291 u54 54),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3211⟩,⟨⟨Z511,(R (R Z4901 u8 8) u72 72),Z511,Z511⟩,⟨(R u91 Z1591 91),(R Z6559 u54 54),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2472 108),(R Z7689 u30 30),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3359⟩,⟨⟨Z742,Z5710,Z742,Z742⟩,⟨(R u37 Z1879 37),(R Z6821 u24 24),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2784,Z3716⟩,⟨⟨(R u82 Z1027 82),Z6000,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z2117,Z7129,Z2117,Z2117⟩,(R u121 Z2945 121),Z4162⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4780 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1422 91),(R Z6456 u24 24),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2361,(R Z7352 u30 30),Z2361,Z2361⟩,Z3264⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5117,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u80 Z1646 80),Z6624,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2537 u97 97),(R Z7725 u30 30),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3432⟩,⟨⟨(R u80 Z806 80),Z5769,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 Z1934 101),(R Z6845 u54 54),(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2829,Z3822⟩,⟨⟨Z1182,(R Z6126 u30 30),Z1182,Z1182⟩,⟨Z2162,Z7165,Z2162,Z2162⟩,(R u57 (R u27 Z3003 27) 57),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4534,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,(R Z6185 u24 24),Z1254,Z1254⟩,⟨(R u108 Z2258 108),(R Z7236 u24 24),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u1 Z417 1),(R (R Z4848 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1499 u85 85),(R Z6493 u30 30),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2406,(R (R Z7633 u24 24) u30 30),Z2406,Z2406⟩,Z3284⟩,⟨⟨(R Z643 u5 5),Z5191,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1760 u97 97),(R Z6737 u30 30),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u52 Z2651 52),Z7803,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3595⟩,⟨⟨(R u82 Z923 82),Z5870,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u101 Z1999 101),Z7043,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2888,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1351 82),(R Z6224 u54 54),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2276,Z7267,Z2276,Z2276⟩,Z3199⟩,⟨⟨Z480,(R (R Z4879 u8 8) u72 72),Z480,Z480⟩,⟨Z1553,(R Z6525 u30 30),Z1553,Z1553⟩,⟨Z2449,(R Z7665 u24 24),Z2449,Z2449⟩,Z3317⟩,⟨⟨Z703,Z5399,Z703,Z703⟩,⟨(R u52 Z1837 52),Z6762,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2667 52),(R Z7847 u54 54),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3665⟩,⟨⟨(R u91 Z973 91),Z5965,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z2063 u72 72),(R Z7112 u24 24),(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u121 Z2931 121),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4747 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u91 Z1391 91),Z6270,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2325,(R Z7335 u24 24),Z2325,Z2325⟩,Z3239⟩,⟨⟨(R u27 Z531 27),Z4981,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1598 91),Z6566,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u80 Z2476 80),(R Z7695 u30 30),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3376⟩,⟨⟨(R u80 Z754 80),Z5734,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 Z1891 101),(R Z6827 u24 24),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2796,Z3746⟩,⟨⟨(R u22 (R u21 Z1043 21) 22),(R Z6018 u54 54),(R u22 (R u21 Z1043 21) 22),(R u22 (R u21 Z1043 21) 22)⟩,⟨(R u108 Z2144 108),Z7135,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2954 57),Z4186⟩⟩,⟨⟨⟨Z300,(R (R Z4793 u8 8) u72 72),Z300,Z300⟩,⟨(R u91 Z1426 91),(R Z6464 u24 24),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,(R Z7359 u54 54),Z2374,Z2374⟩,Z3268⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z5145,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1650,Z6665,Z1650,Z1650⟩,⟨Z2573,(R Z7732 u30 30),Z2573,Z2573⟩,Z3441⟩,⟨⟨(R u80 Z815 80),Z5773,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1957 u70 70),Z6858,(R Z1957 u70 70),(R Z1957 u70 70)⟩,Z2837,Z3830⟩,⟨⟨Z1194,Z6138,Z1194,Z1194⟩,⟨(R (R Z2194 u35 35) u44 44),Z7172,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4550,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6190 u30 30),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2264 108),(R Z7242 u30 30),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3158⟩,⟨⟨(R u65 Z441 65),(R (R Z4856 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1532,(R Z6501 u30 30),Z1532,Z1532⟩,⟨Z2420,(R (R (R Z7640 u24 24) u30 30) u54 54),Z2420,Z2420⟩,Z3300⟩,⟨⟨Z668,Z5333,Z668,Z668⟩,⟨(R u99 Z1797 99),Z6743,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u52 Z2655 52),(R Z7809 u54 54),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3616⟩,⟨⟨(R (R u82 Z930 82) u86 86),Z5882,(R (R u82 Z930 82) u86 86),(R (R u82 Z930 82) u86 86)⟩,⟨Z2019,Z7051,Z2019,Z2019⟩,Z2895,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z4670,Z88,Z88⟩,⟨(R u91 Z1378 91),Z6228,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),Z7278,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3203⟩,⟨⟨Z497,(R (R Z4886 u8 8) u72 72),Z497,Z497⟩,⟨(R u27 Z1564 27),(R Z6531 u30 30),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2463,(R Z7676 u24 24),Z2463,Z2463⟩,Z3327⟩,⟨⟨(R u80 Z710 80),Z5409,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u99 Z1848 99),Z6771,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u37 (R u21 Z2716 21) 37),Z3689⟩,⟨⟨(R u91 Z982 91),(R Z5982 u24 24),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u57 Z2074 57),(R Z7117 u24 24),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z2936 121),Z4110⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4758 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z1396 27),(R Z6282 u54 54),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,(R Z7341 u24 24),Z2341,Z2341⟩,Z3251⟩,⟨⟨(R u91 Z550 91),Z5065,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1629 u16 16) u30 30),Z6608,(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z7709 u30 30) u54 54),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3384⟩,⟨⟨(R u80 Z759 80),Z5747,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u101 Z1896 101),(R Z6833 u30 30),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2803 u86 86),Z3754⟩,⟨⟨(R u21 Z1055 21),Z6026,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z2152,(R Z7149 u54 54),Z2152,Z2152⟩,(R u121 Z2974 121),Z4242⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4819 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1430 91),(R Z6473 u24 24),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,Z7372,Z2378,Z2378⟩,Z3272⟩,⟨⟨Z605,Z5171,Z605,Z605⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6670,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u82 Z2585 82),Z7746,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3449⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z5783,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u37 Z1962 37),Z6869,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2845,Z3840⟩,⟨⟨(R Z1198 u85 85),Z6149,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2203 108),Z7180,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u108 Z3090 108),Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4498,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1245,Z6162,Z1245,Z1245⟩,⟨(R u108 Z2250 108),Z7187,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z347 u72 72),(R (R Z4834 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1476,(R Z6485 u24 24),Z1476,Z1476⟩,⟨Z2388,Z7386,Z2388,Z2388⟩,Z3277⟩,⟨⟨Z618,Z5180,Z618,Z618⟩,⟨(R Z1735 u38 38),Z6681,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u99 Z2632 99),Z7758,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3525⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5848,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u101 Z1986 101),Z6876,(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2858,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4586,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1329 u18 18) u30 30),Z6203,(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u108 Z2269 108),Z7249,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3192⟩,⟨⟨Z459,(R (R Z4863 u8 8) u72 72),Z459,Z459⟩,⟨Z1542,(R Z6510 u30 30),Z1542,Z1542⟩,⟨Z2431,(R Z7647 u24 24),Z2431,Z2431⟩,Z3305⟩,⟨⟨Z678,Z5375,Z678,Z678⟩,⟨(R u99 (R Z1814 u97 97) 99),(R Z6752 u24 24),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R u52 Z2660 52),Z7817,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3635⟩,⟨⟨(R (R u82 Z935 82) u86 86),Z5922,(R (R u82 Z935 82) u86 86),(R (R u82 Z935 82) u86 86)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7060,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R Z2906 u116 116),(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1383 91),(R Z6249 u30 30),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),Z7285,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3208⟩,⟨⟨Z508,(R (R Z4898 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1585 91),Z6548,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z7685 u24 24) u54 54),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3351⟩,⟨⟨Z735,Z5613,Z735,Z735⟩,⟨Z1857,Z6778,Z1857,Z1857⟩,(R u101 Z2740 101),Z3696⟩,⟨⟨(R u82 Z1016 82),Z5992,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u121 Z2106 121),(R (R Z7125 u30 30) u54 54),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2942 121),Z4139⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4765 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u27 Z1402 27),(R (R Z6451 u24 24) u30 30),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2353 u38 38),(R Z7348 u30 30),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3260⟩,⟨⟨Z560,Z5083,Z560,Z560⟩,⟨(R u80 Z1642 80),(R Z6620 u54 54),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2519 121),(R Z7721 u30 30),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3401⟩,⟨⟨Z768,Z5752,Z768,Z768⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6840,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,Z2811,Z3763⟩,⟨⟨(R u21 Z1164 21),(R Z6121 u24 24),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2158 108),Z7161,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2980 121),Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4514,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1251 u72 72) u86 86),Z6168,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u108 Z2255 108),(R Z7232 u24 24),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z352,(R (R Z4844 u8 8) u72 72),Z352,Z352⟩,⟨(R Z1494 u85 85),(R Z6490 u24 24),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2401,Z7391,Z2401,Z2401⟩,Z3281⟩,⟨⟨(R Z639 u5 5),Z5188,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1755,(R Z6706 u54 54),Z1755,Z1755⟩,⟨(R u52 Z2648 52),(R Z7766 u54 54),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3572⟩,⟨⟨(R u82 Z911 82),Z5852,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6883,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,Z2867,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4622,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1345,(R Z6221 u54 54),Z1345,Z1345⟩,⟨(R u108 Z2273 108),Z7255,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3196⟩,⟨⟨Z472,(R (R Z4867 u8 8) u72 72),Z472,Z472⟩,⟨(R Z1550 u86 86),(R (R Z6522 u30 30) u54 54),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2437,(R Z7661 u24 24),Z2437,Z2437⟩,Z3314⟩,⟨⟨(R u80 Z698 80),Z5381,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u52 Z1830 52),Z6758,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2664 52),(R Z7840 u54 54),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3656⟩,⟨⟨(R u91 Z967 91),Z5961,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z2060 u72 72),(R (R Z7107 u24 24) u30 30),(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R Z2911 u116 116),(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4726,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1388 91),Z6261,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),Z7292,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3219⟩,⟨⟨(R u27 Z515 27),(R (R Z4902 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1592 91),(R Z6560 u54 54),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2473 108),(R Z7691 u30 30),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3372⟩,⟨⟨(R u80 Z751 80),Z5712,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u37 Z1885 37),(R Z6823 u24 24),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2790,Z3724⟩,⟨⟨(R u82 Z1029 82),Z6005,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2126,Z7131,Z2126,Z2126⟩,(R u57 Z2947 57),Z4174⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4787 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1423 91),(R Z6461 u24 24),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2365,Z7354,Z2365,Z2365⟩,Z3265⟩,⟨⟨(R u80 Z592 80),Z5123,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1647,Z6625,Z1647,Z1647⟩,⟨Z2541,(R Z7726 u30 30),Z2541,Z2541⟩,Z3433⟩,⟨⟨(R u80 Z807 80),Z5770,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u101 Z1936 101),Z6846,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2830,Z3823⟩,⟨⟨Z1183,Z6130,Z1183,Z1183⟩,⟨Z2163,Z7166,Z2163,Z2163⟩,(R u57 (R u27 Z3012 27) 57),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4538,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6186 u24 24),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2260 108),(R Z7237 u24 24),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z429,(R (R Z4849 u8 8) u72 72),Z429,Z429⟩,⟨Z1527,(R Z6494 u30 30),Z1527,Z1527⟩,⟨Z2407,(R (R Z7635 u24 24) u30 30),Z2407,Z2407⟩,Z3291⟩,⟨⟨(R Z644 u5 5),Z5192,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1761 u97 97),Z6738,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u52 Z2652 52),(R Z7805 u54 54),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3613⟩,⟨⟨(R u82 Z924 82),Z5871,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z2000 101),Z7045,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2889,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4658,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1353 82),Z6225,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u37 Z2278 37),(R Z7269 u54 54),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3200⟩,⟨⟨Z481,(R (R Z4883 u8 8) u72 72),Z481,Z481⟩,⟨(R u27 Z1554 27),(R Z6526 u30 30),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7666 u24 24),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3319⟩,⟨⟨Z704,Z5400,Z704,Z704⟩,⟨(R (R Z1840 u35 35) u44 44),(R Z6767 u24 24),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R u52 Z2668 52),Z7848,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3666⟩,⟨⟨(R u91 Z977 91),Z5966,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2064,(R Z7113 u24 24),Z2064,Z2064⟩,(R u121 Z2932 121),Z4070⟩⟩,⟨⟨⟨Z141,(R (R Z4752 u8 8) u72 72),Z141,Z141⟩,⟨(R u91 Z1392 91),Z6272,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2329,(R Z7337 u24 24),Z2329,Z2329⟩,Z3245⟩,⟨⟨(R u91 Z541 91),Z5014,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1603,Z6568,Z1603,Z1603⟩,⟨(R u80 Z2477 80),(R Z7696 u30 30),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3378⟩,⟨⟨(R u80 Z755 80),Z5735,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u101 Z1892 101),(R Z6828 u24 24),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2800,Z3749⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),(R Z6020 u54 54),(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u108 Z2145 108),Z7136,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2955 57),Z4190⟩⟩,⟨⟨⟨Z317,(R (R Z4795 u8 8) u72 72),Z317,Z317⟩,⟨(R u91 Z1427 91),(R Z6469 u24 24),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2375,Z7360,Z2375,Z2375⟩,Z3269⟩,⟨⟨(R u80 Z602 80),Z5153,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u80 Z1651 80),Z6666,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u82 Z2574 82),Z7742,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3443⟩,⟨⟨(R u80 Z816 80),Z5779,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1958,(R Z6860 u54 54),Z1958,Z1958⟩,Z2839,Z3833⟩,⟨⟨(R Z1195 u85 85),Z6140,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2197 108),(R Z7176 u24 24),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 (R u91 Z3040 91) 121),Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4562,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6194,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2265 108),(R Z7243 u30 30),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R (R Z3180 u30 30) u54 54)⟩,⟨⟨(R u65 Z443 65),(R (R Z4857 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1533,(R Z6502 u30 30),Z1533,Z1533⟩,⟨Z2424,(R (R Z7641 u24 24) u30 30),Z2424,Z2424⟩,Z3301⟩,⟨⟨Z669,Z5342,Z669,Z669⟩,⟨(R u99 Z1799 99),(R Z6745 u54 54),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u52 Z2656 52),Z7810,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3619⟩,⟨⟨(R (R u82 Z931 82) u86 86),Z5886,(R (R u82 Z931 82) u86 86),(R (R u82 Z931 82) u86 86)⟩,⟨(R Z2032 u38 38),Z7052,(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z2899,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4674,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1379 91),Z6229,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2294 37),(R Z7280 u54 54),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3204⟩,⟨⟨Z502,(R (R Z4887 u8 8) u72 72),Z502,Z502⟩,⟨(R u27 Z1570 27),(R Z6532 u30 30),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2464,(R Z7677 u24 24),Z2464,Z2464⟩,Z3331⟩,⟨⟨(R u80 Z713 80),Z5412,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u108 (R u99 Z1849 99) 108),Z6773,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,(R u101 Z2729 101),Z3690⟩,⟨⟨Z985,(R Z5984 u24 24),Z985,Z985⟩,⟨(R u121 Z2093 121),(R Z7118 u30 30),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2938 121),Z4114⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4759 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1397 27),(R Z6284 u54 54),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2342,(R Z7342 u24 24),Z2342,Z2342⟩,Z3252⟩,⟨⟨(R u91 Z554 91),Z5066,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6609,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u80 Z2481 80),(R Z7710 u30 30),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3385⟩,⟨⟨(R u80 Z760 80),Z5748,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1897 101),(R Z6834 u30 30),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2804 u86 86),Z3756⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z6028,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z2154 108),Z7150,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2976 121),Z4250⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4822 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1446,(R (R Z6481 u24 24) u54 54),Z1446,Z1446⟩,⟨Z2379,(R Z7374 u54 54),Z2379,Z2379⟩,Z3273⟩,⟨⟨(R u108 Z606 108),Z5174,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1712,Z6672,Z1712,Z1712⟩,⟨(R u82 Z2586 82),Z7747,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3456⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z5785,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u37 Z1972 37),(R Z6871 u54 54),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2850,Z3854⟩,⟨⟨(R Z1200 u85 85),Z6150,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7182,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R u108 Z3094 108),Z4430⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28959 ok28959)
