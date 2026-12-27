import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s39862 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277083) (lf 1044923081460056096) (lf 155653)) (node (lf 88255274414894044227608580) (lf 963877535123947578) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197630113) (lf 7822257249148155150376) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500754985) (lf 120958292295748) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5436088335) (lf 3342687) (lf 8707863098672456384560) (lf 5436088335)) (node (lf 7315267629) (lf 123154631360608) (lf 7315267629) (lf 7315267629)) (node (lf 1071978770998018190) (lf 8264952088618760306734) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084202605) (lf 8117288045344570212364) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 32437673631771) (lf 878294296783290396) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751766697) (lf 9371657643955939688476) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846151899) (lf 1144019866925006912) (lf 16846151899) (lf 16846151899)) (node (lf 9298276040562678857908) (lf 720654010268516366) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606352326811) (lf 1026927928699289640) (lf 122606352326811) (lf 122606352326811)) (node (lf 9150449853405299277976) (lf 9298023790048298139676) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838113) (lf 1112477078286237708) (lf 8657838113) (lf 8657838113)) (node (lf 140204578693311) (lf 8781442893991406600212) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 873787397950750854) (lf 3522857) (lf 9445732852826087604256) (lf 873787397950750854)) (node (lf 1368103) (lf 1008911878976176192) (lf 1368103) (lf 1368103)) (node (lf 1468229558448218118) (lf 9298113868637915480104) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 128108608659625) (lf 135805256138832) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 29139004497941) (lf 3309935) (lf 1044956066809086020) (lf 29139004497941)) (node (lf 130303739076749) (lf 1144039659006836836) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704818709) (lf 8264979113515059462196) (lf 5704818709) (lf 5704818709)) (node (lf 70926084153393) (lf 8117360102938608271372) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 8043618172539877081226) (lf 963877533110681628) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3557072917) (lf 6641602571436743295004) (lf 3557072917) (lf 3557072917)) (node (lf 139103322218653) (lf 9150611991234194735176) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315284664) (lf 8560081961807954444302) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8191210140627843072142) (lf 963877534184423468) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3959791645) (lf 9150548916650155622428) (lf 3959791645) (lf 3959791645)) (node (lf 15504007331) (lf 806241099852414990) (lf 15504007331) (lf 15504007331)) (node (lf 70927023743041) (lf 9445732846229017837588) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 8707755005684329529380) (lf 13356032135)) (node (lf 10920724719606218145828) (lf 1026930679290298440) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5436416069) (lf 7084360466799689891884) (lf 5436416069) (lf 5436416069)) (node (lf 16846282987) (lf 639588118269378572) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525703317) (lf 3187075) (lf 8560280150977884684358) (lf 117108525703317)) (node (lf 131404458762415) (lf 1144052856904466556) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108007568553951382) (lf 1144013269855240244) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007219) (lf 9445624755439914237964) (lf 2007219) (lf 2007219))) (node (node (lf 6241394717) (lf 783713205909569566) (lf 6241394717) (lf 6241394717)) (node (lf 2023609) (lf 7895990175650529263644) (lf 2023609) (lf 2023609)) (node (lf 123710025195735) (lf 9298276022413756923988) (lf 123710025195735) (lf 123710025195735)) (node (lf 9372081034554964132026) (lf 1071934784022380558) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6510092321) (lf 954870335063883822) (lf 6510092321) (lf 6510092321)) (node (lf 1564735) (lf 1134992876326748188) (lf 1564735) (lf 1564735)) (node (lf 134705812644005) (lf 98416626008090) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304358969537) (lf 84667764604954) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11543879818) (lf 3260741) (lf 1153018270220582960) (lf 11543879818)) (node (lf 15637749925) (lf 1117009265149542484) (lf 15637749925) (lf 15637749925)) (node (lf 663621) (lf 9150485875051465343020) (lf 663621) (lf 663621)) (node (lf 69826572574823) (lf 9445399575458545303564) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671546515) (lf 864774700667502616) (lf 1153052355081388112) (lf 10671546515)) (node (lf 4362477615) (lf 7896161310237346398232) (lf 4362477615) (lf 4362477615)) (node (lf 6510256153) (lf 9298194943326812946490) (lf 6510256153) (lf 6510256153)) (node (lf 8389566565) (lf 8781713105571002810380) (lf 8389566565) (lf 8389566565))) (node (node (lf 990879889489084564) (lf 1116999920575774750) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362543145) (lf 9297969746852769595420) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329693) (lf 9372063005305799114848) (lf 70925010329693) (lf 70925010329693)) (node (lf 1153060609606910172) (lf 8117261028144852451348) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1008911880453062808) (lf 963877534721294388) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325179) (lf 954849989938020382) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526567) (lf 1071946878650048548) (lf 131407143526567) (lf 131407143526567)) (node (lf 3547567) (lf 738678305187987488) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 891800692518862880) (lf 286739)) (node (lf 99517413499043) (lf 1035935129162006586) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620231053472) (lf 837761897184313384) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 62129454227497) (lf 127555362160708) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5436219405) (lf 3457381) (lf 8781713125362212110384) (lf 5436219405)) (node (lf 368653) (lf 1135030260728823904) (lf 368653) (lf 368653)) (node (lf 7584096337) (lf 7822284274044454305838) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913489) (lf 8781370831999322030092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1270046982634954770) (lf 878297595318222876) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 105564995961004) (lf 7084306414808068325404) (lf 105564995961004) (lf 105564995961004)) (node (lf 9224371956933029675162) (lf 8412670170690432434248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974935) (lf 8707583856803861233678) (lf 974935) (lf 974935))) (node (node (lf 122606352326799) (lf 1116999921246863400) (lf 122606352326799) (lf 122606352326799)) (node (lf 138001528610971) (lf 8486403079600620503068) (lf 138001528610971) (lf 138001528610971)) (node (lf 123710025212065) (lf 1112485874379390988) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881521099733975230) (lf 1044916484390289428) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630683653) (lf 3260715) (lf 792723698934480932) (lf 4630683653)) (node (lf 11342766243) (lf 1035935129564659776) (lf 11342766243) (lf 11342766243)) (node (lf 127008023044231) (lf 9371954888128416448552) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899593) (lf 135805658841168) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83417800140907063963435012) (lf 3457393) (lf 1153043558988234820) (lf 83417800140907063963435012)) (node (lf 129754184654988) (lf 1135033563021803622) (lf 129754184654988) (lf 129754184654988)) (node (lf 134155184283858) (lf 864790092018352180) (lf 134155184283858) (lf 134155184283858)) (node (lf 111225898279995991999184944) (lf 8781442889593360089100) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 2214830107) (lf 1026927927893983260) (lf 2214830107) (lf 2214830107)) (node (lf 828761849185206420) (lf 7822194192156302082076) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1135030266232520860) (lf 1135017065582559304) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8523849851) (lf 990869989521653774) (lf 8523849851) (lf 8523849851))) (node (node (lf 2214846489) (lf 1035935128222482476) (lf 2214846489) (lf 2214846489)) (node (lf 4362510365) (lf 9150593952646429409308) (lf 4362510365) (lf 4362510365)) (node (lf 59930430971973) (lf 98415820800014) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889590849) (lf 720660608143589402) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11275534470) (lf 3178813) (lf 1062939679261327396) (lf 11275534470)) (node (lf 10920940896786848227366) (lf 109964249923656) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15638012103) (lf 7084387488397454164012) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930605) (lf 8707502790911056789516) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 954848893111279762) (lf 3359103) (lf 1044956066809086032) (lf 954848893111279762)) (node (lf 855780697969049742) (lf 702645112269930520) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6510272597) (lf 9298059835337991585850) (lf 6510272597) (lf 6510272597)) (node (lf 2023603) (lf 1062926485121794060) (lf 2023603) (lf 2023603))) (node (node (lf 6241361933) (lf 878304192522305566) (lf 6241361933) (lf 6241361933)) (node (lf 1564839) (lf 783712104586002460) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 9298167937122211463254) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389501021) (lf 8781641049076476379150) (lf 8389501021) (lf 8389501021))) (node (node (lf 123705863954589) (lf 1026927929101942830) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523358271) (lf 9372080982320913285148) (lf 8523358271) (lf 8523358271)) (node (lf 1099005867797004452) (lf 1112485875721568288) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304224555201) (lf 1071941381092048922) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1215997190170861574) (lf 3227975) (lf 8560181059691454447664) (lf 1215997190170861574)) (node (lf 15637881001) (lf 1144030866671910996) (lf 15637881001) (lf 15637881001)) (node (lf 761925) (lf 1008900882047959084) (lf 761925) (lf 761925)) (node (lf 1648379043718676526) (lf 693631312992616460) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 14429642887) (lf 1008889888743620632) (lf 9445795937305731367006) (lf 14429642887)) (node (lf 3288703017) (lf 9150548914451132366872) (lf 3288703017) (lf 3288703017)) (node (lf 8120967241) (lf 900825486107148352) (lf 8120967241) (lf 8120967241)) (node (lf 7852564533) (lf 666610814739972110) (lf 7852564533) (lf 7852564533))) (node (node (lf 1302559) (lf 878296496611885096) (lf 1302559) (lf 1302559)) (node (lf 8120639529) (lf 7822257242551085383708) (lf 8120639529) (lf 8120639529)) (node (lf 6510338081) (lf 1144039658134306916) (lf 6510338081) (lf 6510338081)) (node (lf 70927023726687) (lf 720657309608706068) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11208532131) (lf 1026927929504596020) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 9298167906335885885470) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 98418102501424) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326223) (lf 792721499911225376) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1062937480238071840) (lf 1335431)) (node (lf 125905692598437) (lf 1116999922454822970) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 864783494948585512) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 130849266237491) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812111379) (lf 3424615) (lf 1062958370958917700) (lf 1812111379)) (node (lf 3288702989) (lf 1035953267949748324) (lf 3288702989) (lf 3288702989)) (node (lf 14295916691) (lf 954858786031042606) (lf 14295916691) (lf 14295916691)) (node (lf 62129856716849) (lf 738667310071709708) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120407060603027) (lf 878304192388087836) (lf 120407060603027) (lf 120407060603027)) (node (lf 483379) (lf 8264898035527627112476) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 8486466154184659615816) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023639) (lf 738668409583337486) (lf 2023639) (lf 2023639))) (node (node (lf 105014032031887) (lf 810742500255236140) (lf 105014032031887) (lf 105014032031887)) (node (lf 137451504287898) (lf 7896161312436369653788) (lf 137451504287898) (lf 137451504287898)) (node (lf 123709958095008) (lf 98415686582284) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023841401) (lf 990873288056635412) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1171591) (lf 3440943) (lf 8707655926492527198244) (lf 1171591)) (node (lf 11745419427) (lf 1116999922857476160) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 1035920280788975656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425576) (lf 1071986461069115443) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 83418980840616371454885892) (lf 3391859) (lf 1071986461069115460) (lf 83418980840616371454885892)) (node (lf 3288719375) (lf 138547794247792) (lf 3288719375) (lf 3288719375)) (node (lf 134155184283796) (lf 954862084565925940) (lf 134155184283796) (lf 134155184283796)) (node (lf 1007733) (lf 999876089398984716) (lf 1007733) (lf 1007733))) (node (node (lf 1946378253) (lf 1116978478823964700) (lf 1946378253) (lf 1946378253)) (node (lf 1098977826827436180) (lf 774704905331245084) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701911) (lf 1008922872280514644) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599019) (lf 1152999578522910734) (lf 16980599019) (lf 16980599019))) (node (node (lf 6509830175) (lf 1135001673426501676) (lf 6509830175) (lf 6509830175)) (node (lf 8389140509) (lf 1026906484464451612) (lf 8389140509) (lf 8389140509)) (node (lf 107598678076773038304280612) (lf 1071934784022142990) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926621089889) (lf 8707583863400931000346) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13423149208) (lf 3350935) (lf 8781713118765142343716) (lf 13423149208)) (node (lf 128104447402149) (lf 1144024269602144328) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925327) (lf 7896071249239915102252) (lf 1925327) (lf 1925327)) (node (lf 139104127639725) (lf 5903624713299868942348) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 3539327) (lf 1062971565098647632) (lf 1237015)) (node (lf 8781505959783715618958) (lf 9150395792063801491480) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510272585) (lf 1008908578629353530) (lf 6510272585) (lf 6510272585)) (node (lf 1859795) (lf 8560280119092047478796) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 954870333990141982) (lf 86322065875085) (lf 86322065875085)) (node (lf 2023591) (lf 6862999529118679597084) (lf 2023591) (lf 2023591)) (node (lf 8265145767599913156766) (lf 1026943867859796064) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105067180253) (lf 8707908115977032499214) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 106113677893785) (lf 1135014320159031342) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341871) (lf 8264916051025648255006) (lf 8523341871) (lf 8523341871)) (node (lf 61029942616135) (lf 135800424103968) (lf 61029942616135) (lf 61029942616135)) (node (lf 1157564759124213952) (lf 1062934181703188506) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 927828394254614662) (lf 3211609) (lf 1044931877553176624) (lf 927828394254614662)) (node (lf 163830319906850) (lf 117660831318102) (lf 163830319906850) (lf 163830319906850)) (node (lf 761869) (lf 8486529189186280128556) (lf 761869) (lf 761869)) (node (lf 140203773452463) (lf 8559982881516640485388) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520954929301) (lf 1035935126880305176) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362477609) (lf 6862900449926877265948) (lf 4362477609) (lf 4362477609)) (node (lf 12691792315561036808216) (lf 9371900858127027437632) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16712114389) (lf 5903651735997144842254) (lf 16712114389) (lf 16712114389))) (node (node (lf 52229017165839) (lf 878307491728326696) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416622745) (lf 9150422815860589019164) (lf 12416622745) (lf 12416622745)) (node (lf 6510321745) (lf 1144050653250650224) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711701987074490430) (lf 738671707312914452) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 29140078370853) (lf 1116999922052169780) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862469153) (lf 9298275992726942973982) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129454243941) (lf 1071953475719815216) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195157) (lf 8191147090228696973344) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597579) (lf 3375401) (lf 8560280130087163756576) (lf 1597579)) (node (lf 1026915284316102818) (lf 900825487919087680) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630279) (lf 9150485872852442087464) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 135802974240838) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403111059) (lf 3211631) (lf 129749620490308) (lf 10403111059)) (node (lf 7315234829) (lf 1117018061242564708) (lf 7315234829) (lf 7315234829)) (node (lf 8043744303020015894674) (lf 1135002771931398190) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084186193) (lf 8781388846397831544844) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6862900449933387776138) (lf 900827138327379996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1466531) (lf 9150341751067296202780) (lf 1466531) (lf 1466531)) (node (lf 121510733455517) (lf 1008916275210747976) (lf 121510733455517) (lf 121510733455517)) (node (lf 141303956283625) (lf 7305703364793423233038) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7010483411371519295630) (lf 864785695783780396) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8389140539) (lf 9150539909450900865052) (lf 8389140539) (lf 8389140539)) (node (lf 6913040483) (lf 1071933684510515212) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808625) (lf 1153002877057892372) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 1044925280483311652) (lf 10134610055)) (node (lf 15503515783) (lf 1144021520621748288) (lf 15503515783) (lf 15503515783)) (node (lf 57729259987013) (lf 7084333445201925619756) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 6051171644292049518604) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 3424633) (lf 1044943972181082182) (lf 99516339626131)) (node (lf 91277957943850287122137102) (lf 1135043454868357240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609976631495) (lf 9298167918430513791028) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023669) (lf 1152998479011282956) (lf 2023669) (lf 2023669))) (node (node (lf 2214830101) (lf 1144000076588236828) (lf 2214830101) (lf 2214830101)) (node (lf 1515699) (lf 6862972507520915324956) (lf 1515699) (lf 1515699)) (node (lf 1576329145255452758) (lf 9298185950421209350228) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 17114816731) (lf 990869989521752078) (lf 17114816731) (lf 17114816731))) (node (node (lf 6509830173) (lf 837765197531136046) (lf 6509830173) (lf 6509830173)) (node (lf 8388976669) (lf 1035913683719208988) (lf 8388976669) (lf 8388976669)) (node (lf 128108474425509) (lf 98416223453204) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304359002361) (lf 7305703371390492999706) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1155085) (lf 3547567) (lf 999895880608284720) (lf 1155085)) (node (lf 101716705222821) (lf 1026937272601968724) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925339) (lf 9371810775139363586092) (lf 1925339) (lf 1925339)) (node (lf 138554371817644) (lf 666609716033650700) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 10268893331) (lf 878288798956634136) (lf 1071984262045827152) (lf 10268893331)) (node (lf 35737416622125) (lf 9298023787849274884120) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839069209) (lf 1026922977138868282) (lf 5839069209) (lf 5839069209)) (node (lf 8389599349) (lf 9445732841830971326476) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506840682645) (lf 1026907585788018718) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362543157) (lf 7896017197248293535772) (lf 4362543157) (lf 4362543157)) (node (lf 9371950412022486253726) (lf 1117015860944175200) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664527069) (lf 6493947549655459119124) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 864779649745649816) (lf 864790093830291508) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575583) (lf 810734801861902366) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777095) (lf 806241101328810020) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195139) (lf 8560280126788628873242) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2214715405) (lf 3211615) (lf 8191345257408394657840) (lf 2214715405)) (node (lf 1417261) (lf 1144031966183538774) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 1116987273641852972) (lf 13893165199) (lf 13893165199)) (node (lf 1144045712696787118) (lf 6051252709085342334988) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12416393365) (lf 1144021517937393688) (lf 12416393365) (lf 12416393365)) (node (lf 91882494649641645491191848) (lf 8264852999531353325596) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14832853203) (lf 9371954901322555981888) (lf 14832853203) (lf 14832853203)) (node (lf 16980549813) (lf 8117261024846317568014) (lf 16980549813) (lf 16980549813))) (node (node (lf 86441664369572614550765582) (lf 963877533915988008) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16711688377) (lf 8265006121918684200988) (lf 16711688377) (lf 16711688377)) (node (lf 53332555735073) (lf 1112467182681440268) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358887647) (lf 7305703368091958116372) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88253503491431971867082756) (lf 878307492936286266) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744801) (lf 7084333443002902364200) (lf 141300197744801) (lf 141300197744801)) (node (lf 66528037642343) (lf 5369266227) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 891800691847757856) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3293467) (lf 1062937480237973536) (lf 286725)) (node (lf 95119098552483) (lf 1008913531397734458) (lf 95119098552483) (lf 95119098552483)) (node (lf 869299194036617376) (lf 8264979106917989695528) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273269289) (lf 135804450734148) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5436219407) (lf 3539297) (lf 8781650074967428808752) (lf 5436219407)) (node (lf 368677) (lf 123158389456992) (lf 368677) (lf 368677)) (node (lf 925777) (lf 810743597954924590) (lf 925777) (lf 925777)) (node (lf 62129856946257) (lf 8191075021639542636556) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10404224882845128286226) (lf 774704907143184412) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 864788446912544936) (lf 6346436651858344083484) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967070875) (lf 9298276011418640646208) (lf 14967070875) (lf 14967070875)) (node (lf 991351) (lf 720654011073822734) (lf 991351) (lf 991351))) (node (node (lf 88521357582479) (lf 1035935127954047016) (lf 88521357582479) (lf 88521357582479)) (node (lf 1531963) (lf 7822320292945868685340) (lf 1531963) (lf 1531963)) (node (lf 70925010214945) (lf 806234502648332300) (lf 70925010214945) (lf 70925010214945)) (node (lf 140203773386943) (lf 81369229721620) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 8781713116566119088160) (lf 1409392645)) (node (lf 3154452519) (lf 1008913531800387648) (lf 3154452519) (lf 3154452519)) (node (lf 127007486189767) (lf 8265105207707556298792) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 129754385449040) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46731190542357) (lf 3342703) (lf 1062970465587003460) (lf 46731190542357)) (node (lf 96768634421388) (lf 1144039662764933220) (lf 96768634421388) (lf 96768634421388)) (node (lf 51132995510293) (lf 837768494254080052) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129454063665) (lf 8191147079233580695564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1286173) (lf 1008892087766876188) (lf 1286173) (lf 1286173)) (node (lf 93091568007182266614972436) (lf 6862963500321660567580) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103053717661) (lf 1035937872975020104) (lf 139103053717661) (lf 139103053717661)) (node (lf 1121531563521933496) (lf 8707655914397899292686) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140077751713934) (lf 1008913530458210348) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389091373) (lf 9371909845535072895004) (lf 8389091373) (lf 8389091373)) (node (lf 15772442787) (lf 1112485874513608718) (lf 15772442787) (lf 15772442787)) (node (lf 70927023611969) (lf 6493974574551758274586) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11342651527) (lf 3424567) (lf 990882084149657636) (lf 11342651527)) (node (lf 89464347826477860678582308) (lf 1035937874786959432) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729796874309) (lf 8264952087519248678956) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 8117206980551277395980) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 3219847) (lf 9445732873716808532038) (lf 117110136316053)) (node (lf 131403519221903) (lf 6641530511643681980440) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108003719927611542) (lf 8265006138411358617658) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056439) (lf 990868890010124300) (lf 2056439) (lf 2056439))) (node (node (lf 1946329101) (lf 878297595452440606) (lf 1946329101) (lf 1946329101)) (node (lf 1564851) (lf 8264925057125391384604) (lf 1564851) (lf 1564851)) (node (lf 123710025195679) (lf 9372081013107238862932) (lf 123710025195679) (lf 123710025195679)) (node (lf 2072701) (lf 1152999578523009038) (lf 2072701) (lf 2072701))) (node (node (lf 87046201075363972919820312) (lf 963877534318641198) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4362592315) (lf 1144000075715706908) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 98416626106394) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358772929) (lf 990876586591420442) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1171471) (lf 3293509) (lf 891809488611885104) (lf 1171471)) (node (lf 12416589993) (lf 1117009268907638868) (lf 12416589993) (lf 12416589993)) (node (lf 761937) (lf 9298113870836938735660) (lf 761937) (lf 761937)) (node (lf 62129856897071) (lf 5903651734897633214476) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429642899) (lf 878307490654584856) (lf 9445732885811436437596) (lf 14429642899)) (node (lf 62126769446959) (lf 8265096191712208519192) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120868937) (lf 1116994970223247418) (lf 8120868937) (lf 8120868937)) (node (lf 8389566549) (lf 5682263785514463297550) (lf 8389566549) (lf 8389566549))) (node (node (lf 990879889489084556) (lf 1135014319085289502) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362543129) (lf 9371756723147742019612) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051105) (lf 1035953266137808996) (lf 53332690051105) (lf 53332690051105)) (node (lf 1139548161054703836) (lf 9445426601454356086804) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1335331) (lf 1008905281906409524) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 9298113863140357341214) (lf 12819226783) (lf 12819226783)) (node (lf 131407143297191) (lf 98418102403120) (lf 131407143297191) (lf 131407143297191)) (node (lf 3383707) (lf 8191093047033168429088) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1161947396767268868) (lf 3211553) (lf 990879885126402080) (lf 1161947396767268868)) (node (lf 125905692565667) (lf 102263910432826) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933327044768) (lf 9150422822457658785832) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500738633) (lf 135805256138820) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436219425) (lf 3539301) (lf 108857020432452) (lf 5436219425)) (node (lf 892973) (lf 1135030264486920288) (lf 892973) (lf 892973)) (node (lf 5839167571) (lf 8265006131814288850990) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 9445453618654073847820) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87421711769747) (lf 810733704162213916) (lf 87421711769747) (lf 87421711769747)) (node (lf 105564995961000) (lf 7379454319987958022172) (lf 105564995961000) (lf 105564995961000)) (node (lf 1810525) (lf 8486457146985404858440) (lf 1810525) (lf 1810525)) (node (lf 2040055) (lf 9445453619753585475598) (lf 2040055) (lf 2040055))) (node (node (lf 122608365609119) (lf 1135014319756378152) (lf 122608365609119) (lf 122608365609119)) (node (lf 104466155454618) (lf 900805694897848348) (lf 104466155454618) (lf 104466155454618)) (node (lf 141302345490593) (lf 98415686483980) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881518900173848766) (lf 1062930883168206868) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 792723699739787300) (lf 4630814725)) (node (lf 11745435815) (lf 105562445316160) (lf 11745435815) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 8486529186987256873000) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899561) (lf 140754065293392) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 1062977062656868420) (lf 83418980732527781374738436)) (node (lf 129753983254668) (lf 1144040762276560998) (lf 129753983254668) (lf 129753983254668)) (node (lf 120960574963860) (lf 9298023803242437673012) (lf 120960574963860) (lf 120960574963860)) (node (lf 111225344864161882050265136) (lf 891789696731480076) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 15944730714125) (lf 1035935127148740636) (lf 15944730714125) (lf 15944730714125)) (node (lf 1098979476296319140) (lf 7895981168451274506268) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1135028616763703452) (lf 1144024264971518024) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389615675) (lf 1044913185855406094) (lf 8389615675) (lf 8389615675))) (node (node (lf 35736342749209) (lf 94567329038380) (lf 35736342749209) (lf 35736342749209)) (node (lf 8389140533) (lf 9298167905236374257692) (lf 8389140533) (lf 8389140533)) (node (lf 59930430971941) (lf 135799216144398) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889525345) (lf 8117288053041151606810) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13423018118) (lf 3244349) (lf 1071946878650286116) (lf 13423018118)) (node (lf 10920940896786848227364) (lf 1117002668079775816) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 15570903238) (lf 837764096207568940) (lf 15570903238) (lf 15570903238)) (node (lf 68726792429613) (lf 8781289767206029213708) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 954862087250813074) (lf 3383707) (lf 1062970465587003472) (lf 954862087250813074)) (node (lf 1071961176731410598) (lf 6641602569237720039448) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839167561) (lf 8265096210403906191418) (lf 5839167561) (lf 5839167561)) (node (lf 2056419) (lf 1071933684510752780) (lf 2056419) (lf 2056419))) (node (node (lf 88521223397525) (lf 864777999202385950) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564823) (lf 9150368772665060474908) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 1026938370301657174) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792889672658419804) (lf 9445723835731228196878) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 106113677910169) (lf 1035935128356700206) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341807) (lf 6420223629252828135454) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260004) (lf 98417028661280) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141303956119745) (lf 891797393983979546) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 113811198697607) (lf 3260743) (lf 8781541988576371720240) (lf 113811198697607)) (node (lf 8560118009301034123428) (lf 1008923977362178134) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 892997) (lf 9150593961442522431532) (lf 892997) (lf 892997)) (node (lf 1648386740367253550) (lf 693631313797922828) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7895918115861830975622) (lf 1008913529116033048) (lf 8781713156148537688168) (lf 7895918115861830975622)) (node (lf 4362477613) (lf 9150593950447406153752) (lf 4362477613) (lf 4362477613)) (node (lf 6510157849) (lf 8265096213702441074752) (lf 6510157849) (lf 6510157849)) (node (lf 7852433461) (lf 666610815545278478) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022454287) (lf 878297596123529256) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639513) (lf 8264979100320919928860) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329681) (lf 9298276031209849946212) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711704186634747998) (lf 8117288049742616723476) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 15235063971) (lf 1035935128759353396) (lf 15235063971) (lf 15235063971)) (node (lf 4362477601) (lf 9371954882630858309662) (lf 4362477601) (lf 4362477601)) (node (lf 9076870068535266164902) (lf 135801497845808) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 7305703374689027883040) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1071944679627030560) (lf 1597575)) (node (lf 125906229469349) (lf 1135009370007896122) (lf 125906229469349) (lf 125906229469349)) (node (lf 1859779) (lf 8412616109902717845544) (lf 1859779) (lf 1859779)) (node (lf 66528037642281) (lf 130853897093188) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3539303) (lf 120952453726276) (lf 10134659219)) (node (lf 7315267629) (lf 1035953271707844708) (lf 7315267629) (lf 7315267629)) (node (lf 14698602707) (lf 1008901981559586862) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186217) (lf 8117306059743079727116) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 102815008776339) (lf 864776899690758172) (lf 102815008776339) (lf 102815008776339)) (node (lf 417827) (lf 8412471988117571960860) (lf 417827) (lf 417827)) (node (lf 68725718556701) (lf 963880278936961096) (lf 68725718556701) (lf 68725718556701)) (node (lf 2039929) (lf 8117306060842591354894) (lf 2039929) (lf 2039929))) (node (node (lf 122606218076303) (lf 878300894926897196) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362559541) (lf 8265096193911231774748) (lf 4362559541) (lf 4362559541)) (node (lf 1153045214564941984) (lf 135799081926668) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023841393) (lf 999880487445594132) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1237127) (lf 3522863) (lf 8781442902787499622436) (lf 1237127)) (node (lf 15503515811) (lf 1135012668542779456) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 9150620980841263448104) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 5460875833932270125068) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840616371656237060) (lf 3252619) (lf 1153051255569743940) (lf 83418980840616371656237060)) (node (lf 7449485359) (lf 138551552344176) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 9371900851529957670964) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 1044912086343778316) (lf 958563) (lf 958563))) (node (node (lf 51129237069837) (lf 1116999920441557020) (lf 51129237069837) (lf 51129237069837)) (node (lf 466983) (lf 9150359765465805717532) (lf 466983) (lf 466983)) (node (lf 53332690001951) (lf 9150593983432754987092) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599003) (lf 891790796914212878) (lf 16980599003) (lf 16980599003))) (node (node (lf 53330676293663) (lf 1135014320024813612) (lf 53330676293663) (lf 53330676293663)) (node (lf 3557138461) (lf 9150611967044938924060) (lf 3557138461) (lf 3557138461)) (node (lf 107598382910851810972958756) (lf 1153057303823384590) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70926621089857) (lf 8781370839695903424538) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1155211) (lf 3375425) (lf 891809487940780080) (lf 1155211)) (node (lf 11879653543) (lf 963886881576763476) (lf 11879653543) (lf 11879653543)) (node (lf 1695883) (lf 8265006130714777223212) (lf 1695883) (lf 1695883)) (node (lf 139104127590573) (lf 6051198665889813790732) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080579607) (lf 702645114081869848) (lf 1071978764487606352) (lf 2080579607)) (node (lf 1071961176664227982) (lf 7084387477402337886232) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120967255) (lf 9150593969139103825978) (lf 8120967255) (lf 8120967255)) (node (lf 1728691) (lf 8707854071681992327180) (lf 1728691) (lf 1728691))) (node (node (lf 121506572230805) (lf 963877533244899358) (lf 121506572230805) (lf 121506572230805)) (node (lf 2023575) (lf 7084360458003596869660) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194654) (lf 9298185957018279116896) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224719085) (lf 8781695092272004923406) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123705863938201) (lf 1144021519413788718) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341855) (lf 9371720695450234617886) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563847118798886) (lf 1112510064977739808) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1157564758855778496) (lf 1071941381092147226) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 927837190347636870) (lf 3227993) (lf 1062946276331094064) (lf 927837190347636870)) (node (lf 163831125229612) (lf 1117010364661170262) (lf 163831125229612) (lf 163831125229612)) (node (lf 892941) (lf 9150611975841031946284) (lf 892941) (lf 892941)) (node (lf 1144045712696983758) (lf 8707556834106585333772) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268893333) (lf 107212585173016) (lf 10268893333) (lf 10268893333)) (node (lf 62126769446953) (lf 7379409283991684235292) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691900407449786056728) (lf 1008911877164236864) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 16712114357) (lf 6493947546356924235790) (lf 16712114357) (lf 16712114357))) (node (node (lf 17044242358287) (lf 900812293779554344) (lf 17044242358287) (lf 17044242358287)) (node (lf 16711622837) (lf 9297996768450533867548) (lf 16711622837) (lf 16711622837)) (node (lf 8657838173) (lf 1144052852273938544) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985967) (lf 738671708118220820) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 55528357437477) (lf 1135014320561684532) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268019740704) (lf 8486276985408123666472) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500755045) (lf 1153019922709741616) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227925) (lf 8560081971703559094304) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335443) (lf 3408169) (lf 8781641058972081029152) (lf 1335443)) (node (lf 1026919682362613922) (lf 900827140743299136) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 56630687899719) (lf 7896161319033439420456) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751488355205353373736) (lf 120958292295760) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161240211) (lf 3244399) (lf 130849266335812) (lf 14161240211)) (node (lf 97318390243469) (lf 1117018065000661092) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 1144009971320356910) (lf 1744981) (lf 1744981)) (node (lf 70926084186161) (lf 792710504794947596) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 8043492070650799079562) (lf 954848892238331932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1466515) (lf 9297915703657241051164) (lf 1466515) (lf 1466515)) (node (lf 139103053766813) (lf 9150593976835685220424) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956185273) (lf 792711605111881742) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191075032088930599054) (lf 878307491996762156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 3959857197) (lf 9298113862040845713436) (lf 3959857197) (lf 3959857197)) (node (lf 15504023779) (lf 1112519959240359948) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808609) (lf 8191345242015231868948) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 1062939679261229092) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 954873085252239432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 8264925065921484406828) (lf 5436416071) (lf 5436416071)) (node (lf 15906726115) (lf 6493893502061884063756) (lf 15906726115) (lf 15906726115))) (node (node (lf 117108525670547) (lf 3449251) (lf 1062958370958999622) (lf 117108525670547)) (node (lf 97318524477583) (lf 1135043458626453624) (lf 97318524477583) (lf 97318524477583)) (node (lf 118211661586583) (lf 9371954894725486215220) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056437) (lf 891789697402585100) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521685) (lf 1144021518205829148) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564857) (lf 7084333436405832597532) (lf 1564857) (lf 1564857)) (node (lf 1576312652513853470) (lf 9150621005030519259220) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 17114816699) (lf 999877188910710798) (lf 17114816699) (lf 17114816699))) (node (node (lf 4362346521) (lf 878304193596047406) (lf 4362346521) (lf 4362346521)) (node (lf 11658630516849915559964) (lf 9150620974244193681436) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 130307497681061) (lf 990890334245060628) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304359002337) (lf 792718202181648410) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 3020136461) (lf 3178821) (lf 1044931877553078320) (lf 3020136461)) (node (lf 11879653541) (lf 1026937276360065108) (lf 11879653541) (lf 11879653541)) (node (lf 1794187) (lf 8265042159511796252716) (lf 1794187) (lf 1794187)) (node (lf 1135037413930598572) (lf 8117234002149041668108) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671562903) (lf 878294296514854936) (lf 1153049056546455632) (lf 10671562903)) (node (lf 3288719405) (lf 7896107267041817853976) (lf 3288719405) (lf 3288719405)) (node (lf 8120885273) (lf 9150611983537613340730) (lf 8120885273) (lf 8120885273)) (node (lf 8121131109) (lf 8707908114877520871436) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506840682637) (lf 1026927928028200990) (lf 121506840682637) (lf 121506840682637)) (node (lf 3825639465) (lf 8264952078723155656732) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 1135030259722092640) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 693635711039127572) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1008894837821505688) (lf 878307492533633076) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114341567) (lf 7084387480700872769566) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777063) (lf 98417297096740) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227907) (lf 9445723842328297963546) (lf 3227907) (lf 3227907)))) (node (node (node (lf 3288457229) (lf 3244383) (lf 8560280138883256778800) (lf 3288457229)) (node (lf 3288703013) (lf 1026943869671735392) (lf 3288703013) (lf 3288703013)) (node (lf 16040845519) (lf 1144008871808729132) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712428351662) (lf 6493974566855176880140) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12416458905) (lf 711654512359882780) (lf 12416458905) (lf 12416458905)) (node (lf 97318524526761) (lf 8412426952121298173980) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846135515) (lf 1026926275673751616) (lf 16846135515) (lf 16846135515)) (node (lf 16443547861) (lf 8191048001141289992206) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357615255) (lf 1008898684836642856) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416524441) (lf 8412580074508629049372) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313249) (lf 806229005090111500) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358887615) (lf 792714903646765076) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274414894044227608610) (lf 900822189384204346) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115288670369) (lf 8264925063722461151272) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454243913) (lf 12013142084) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162395) (lf 87966299488288) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155655) (lf 3326235) (lf 1071944679626932256) (lf 155655)) (node (lf 99517145063587) (lf 1026922978950807610) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231119024) (lf 8412553059507934543912) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66528037642341) (lf 122057803939908) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288604685) (lf 3375461) (lf 8707908134668730171440) (lf 3288604685)) (node (lf 3020201997) (lf 1117015862219309152) (lf 3020201997) (lf 3020201997)) (node (lf 6510223433) (lf 8264979110216524578862) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946225) (lf 8560009903114404757516) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1270031589472165906) (lf 878296495806578716) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 864788446912544936) (lf 6420223628153316507676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569883) (lf 9372062987713613070400) (lf 14698569883) (lf 14698569883)) (node (lf 1040503) (lf 8191075022739054264334) (lf 1040503) (lf 1040503))) (node (node (lf 122606352326807) (lf 107213658914856) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341787) (lf 8265042150715703230492) (lf 4228341787) (lf 4228341787)) (node (lf 106390194929471084095471648) (lf 1112479277309526028) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445881521099734106334) (lf 990873288056537108) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 9445795903220870905888) (lf 2483134469)) (node (lf 6912548903) (lf 1026926277485690944) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 1008898683024703528) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915945) (lf 130849266335795) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46732801155093) (lf 3375473) (lf 1153042459476590660) (lf 46732801155093)) (node (lf 129754184655012) (lf 126456924340326) (lf 129754184655012) (lf 129754184655012)) (node (lf 121510330785941) (lf 9297996781644673400884) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926083956785) (lf 8560081960708442816524) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 18143888236565) (lf 1008913529384468508) (lf 18143888236565) (lf 18143888236565)) (node (lf 101716973625493) (lf 7084324429206577840156) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135030266232520916) (lf 9150620998433449492552) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153058410315186360) (lf 8781442890692871716878) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1318945) (lf 1026915282369413164) (lf 1318945) (lf 1318945)) (node (lf 8389091357) (lf 8412724189696705167388) (lf 8389091357) (lf 8389091357)) (node (lf 8634112179769926238370) (lf 98415820701710) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590897) (lf 720660607338283034) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 13490135175) (lf 3473719) (lf 999889283538616356) (lf 13490135175)) (node (lf 10920940892388331929636) (lf 1035937878545055816) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7047028805) (lf 810742498443296812) (lf 7047028805) (lf 7047028805)) (node (lf 68727060930661) (lf 8190993956846249820172) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136348821) (lf 3391869) (lf 8781713137456840015942) (lf 117110136348821)) (node (lf 131403384938639) (lf 7084252369413516525592) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553853078) (lf 864793390553235514) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023651) (lf 999876089399083020) (lf 2023651) (lf 2023651))) (node (node (lf 51129237020685) (lf 878300893987373086) (lf 51129237020685) (lf 51129237020685)) (node (lf 1466535) (lf 8412499009715336232988) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 1008923971792142422) (lf 140202833862871) (lf 140202833862871)) (node (lf 8658067565) (lf 8191345238716696985614) (lf 8658067565) (lf 8658067565))) (node (node (lf 88521357631641) (lf 1008913530592428078) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592303) (lf 9298275991627431346204) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611234) (lf 1112511164086730778) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224751841) (lf 1044919782925172762) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 3154239495) (lf 3162439) (lf 8117459201921619902512) (lf 3154239495)) (node (lf 128105521225897) (lf 1135023663659057236) (lf 128105521225897) (lf 128105521225897)) (node (lf 893009) (lf 8265105209906579554348) (lf 893009) (lf 893009)) (node (lf 69826572574767) (lf 6051225687487578062860) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671546503) (lf 954870333587488792) (lf 9445777921807710224476) (lf 10671546503)) (node (lf 7583703087) (lf 9150539907251877609496) (lf 7583703087) (lf 7583703087)) (node (lf 5704851481) (lf 1144016568390123578) (lf 5704851481) (lf 5704851481)) (node (lf 8389566517) (lf 5903624714399380570126) (lf 8389566517) (lf 8389566517))) (node (node (lf 990878240020267148) (lf 1144001176099864606) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8120705081) (lf 7084387479601361141788) (lf 8120705081) (lf 8120705081)) (node (lf 6510338129) (lf 9150621013826612281444) (lf 6510338129) (lf 6510338129)) (node (lf 1153060609204256988) (lf 720657308803399700) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 303139) (lf 1008913530995081268) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 1008893185466564638) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 135801497747504) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162383) (lf 8560027928508030550048) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3244321) (lf 999887084515360800) (lf 1138823)) (node (lf 125906229436579) (lf 107214866874426) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027619828400288) (lf 9297996775047603634216) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500738601) (lf 129754385449028) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1225023082331373580) (lf 3359079) (lf 990900775847247940) (lf 1225023082331373580)) (node (lf 7315234829) (lf 1144037459983581280) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 864786793483468846) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202577) (lf 6493992581253686394892) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 102815008792731) (lf 878300893853155356) (lf 102815008792731) (lf 102815008792731)) (node (lf 105564995944616) (lf 7822176177757792567324) (lf 105564995944616) (lf 105564995944616)) (node (lf 68725987057749) (lf 954873079682203720) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089207) (lf 6493992582353198022670) (lf 2089207) (lf 2089207))) (node (node (lf 87421577519247) (lf 1144021519011135528) (lf 87421577519247) (lf 87421577519247)) (node (lf 137451705688242) (lf 9150485866255372320796) (lf 137451705688242) (lf 137451705688242)) (node (lf 141302345474209) (lf 135799081828364) (lf 141302345474209) (lf 141302345474209)) (node (lf 9408965512754617893054) (lf 1071938082557165588) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3326251) (lf 8117360116132747804708) (lf 1105927)) (node (lf 11342766215) (lf 107215269527616) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 1026913081534218280) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 1112519964609069148) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83418980840616371656237074) (lf 3539313) (lf 1071984262045827140) (lf 83418980840616371656237074)) (node (lf 1062946280693858444) (lf 136348770959472) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134154714497172) (lf 900818889037381684) (lf 134154714497172) (lf 134154714497172)) (node (lf 111225898279995991730552880) (lf 76971183210508) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1946378261) (lf 85771236016156) (lf 1946378261) (lf 1946378261)) (node (lf 1098979476296319124) (lf 8264916049926136627228) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1135030266232471708) (lf 8265105231896812109908) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8523833403) (lf 1062927584633323534) (lf 8523833403) (lf 8523833403))) (node (node (lf 53328528793625) (lf 107213927350316) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362444829) (lf 9371954881531346681884) (lf 4362444829) (lf 4362444829)) (node (lf 57731139018789) (lf 1112516660839645198) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926889525313) (lf 8191075029336124031002) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13423149190) (lf 3277117) (lf 8560280132286187012132) (lf 13423149190)) (node (lf 97318121824421) (lf 1117002671837872200) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695939) (lf 9150422824656682041388) (lf 1695939) (lf 1695939)) (node (lf 139104127639781) (lf 9445372553860781031436) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 954862087519248530) (lf 3441023) (lf 1071977664975962192) (lf 954862087519248530)) (node (lf 1071953480082833550) (lf 7084360455804573614104) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120885333) (lf 954865383100809274) (lf 8120885333) (lf 8120885333)) (node (lf 2056403) (lf 1152998479011381260) (lf 2056403) (lf 2056403))) (node (node (lf 88521223397517) (lf 878307491057238046) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023615) (lf 9297942725255005323292) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 9150621006130030886998) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768237) (lf 8707863079980758712334) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123705863954585) (lf 107214061568046) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341791) (lf 756691606333358110) (lf 4228341791) (lf 4228341791)) (node (lf 1099008067021611172) (lf 135800424005664) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 1157564759124410592) (lf 990876586591518746) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 113811198828687) (lf 3293511) (lf 990888681219424304) (lf 113811198828687)) (node (lf 3959808045) (lf 1026938372113596502) (lf 3959808045) (lf 3959808045)) (node (lf 565261) (lf 9298167914032467279916) (lf 565261) (lf 565261)) (node (lf 13503584177088541540398) (lf 8117261023746805940236) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1253401) (lf 1026904287253135384) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 6346391615862070296604) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120967193) (lf 954868681635692608) (lf 8120967193) (lf 8120967193)) (node (lf 16980582645) (lf 8117234003248553295886) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165851) (lf 878300894658461736) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526453) (lf 8412553052910864777244) (lf 12953526453) (lf 12953526453)) (node (lf 53332689952801) (lf 1117019159479058534) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457138711704186634747966) (lf 8191075026037589147668) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1017911383462019235) (lf 98965375549492) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8657575985) (lf 1035914783230836766) (lf 8657575985) (lf 8657575985)) (node (lf 9076870067985174806694) (lf 990890336124108848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522833) (lf 792721500716531744) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 1153009474127659040) (lf 1204363)) (node (lf 125906229502117) (lf 1135014320964337722) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 8486403086197690269736) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129453998121) (lf 135805658841156) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403094675) (lf 3211625) (lf 122052099571780) (lf 10403094675)) (node (lf 3020201997) (lf 125353654616164) (lf 3020201997) (lf 3020201997)) (node (lf 14430134419) (lf 9298167915131978907694) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 8560027917512914272268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 120407194820755) (lf 878307490923020316) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482931) (lf 8486258964412544385052) (lf 1482931) (lf 1482931)) (node (lf 123709890978005) (lf 9150548940839411433544) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034793) (lf 8707601871202370748430) (lf 8658034793) (lf 8658034793))) (node (node (lf 122606218043535) (lf 837764098019508268) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362559533) (lf 8412670146501176623132) (lf 4362559533) (lf 4362559533)) (node (lf 140752589668512) (lf 1112510063635562508) (lf 140752589668512) (lf 140752589668512)) (node (lf 70927023841377) (lf 1062930883168305172) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1368199) (lf 3178801) (lf 90165322743844) (lf 1368199)) (node (lf 11745419399) (lf 1135014321366990912) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 1116985074618597416) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129196200) (lf 5682236762817187397644) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 86321931657363) (lf 3375481) (lf 990900775847329862) (lf 86321931657363)) (node (lf 61026184060943) (lf 139647305891952) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839151175) (lf 963869283820683316) (lf 5839151175) (lf 5839151175)) (node (lf 1007715) (lf 1062926485121695756) (lf 1007715) (lf 1007715))) (node (node (lf 6241361947) (lf 1134992877333479452) (lf 6241361947) (lf 6241361947)) (node (lf 516135) (lf 9297933718055750565916) (lf 516135) (lf 516135)) (node (lf 69825498701855) (lf 9298167936022699835476) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980598971) (lf 8117459183229922230286) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214830105) (lf 1144021519279570988) (lf 2214830105) (lf 2214830105)) (node (lf 8389042221) (lf 9298185919634883772444) (lf 8389042221) (lf 8389042221)) (node (lf 107598678076773038304034852) (lf 806241100255068180) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70926620958785) (lf 738675006653104154) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1171595) (lf 3440961) (lf 96762392510512) (lf 1171595)) (node (lf 128104984289447) (lf 1008922874092453972) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794243) (lf 864785693971841068) (lf 1794243) (lf 1794243)) (node (lf 138554371817700) (lf 6493920523659648335884) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5838675991) (lf 878287699444989976) (lf 1153043558988234832) (lf 5838675991)) (node (lf 1450033) (lf 837753101091291160) (lf 1450033) (lf 1450033)) (node (lf 6510272537) (lf 9298167921729048674362) (lf 6510272537) (lf 6510272537)) (node (lf 9224480056518695862450) (lf 8781641047976964751372) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572230797) (lf 1008893187278503966) (lf 121506572230797) (lf 121506572230797)) (node (lf 9076653869361316282518) (lf 7379508363183486566428) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161129118) (lf 1035951067114553440) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224719069) (lf 8781713106670514438158) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123708011454621) (lf 837768496066019380) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575611) (lf 783713204097630238) (lf 12953575611) (lf 12953575611)) (node (lf 108203214755541699262988326) (lf 1112516662047604768) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 1157563659344150720) (lf 1153006175592775706) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 927837191354310794) (lf 3342681) (lf 1071953475720052784) (lf 927837191354310794)) (node (lf 163831125213218) (lf 1117010368419266646) (lf 163831125213218) (lf 163831125213218)) (node (lf 14966972615) (lf 1035922479812231212) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712696983726) (lf 8781343810401557757964) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10805780631) (lf 1116999920173121560) (lf 10805780631) (lf 10805780631)) (node (lf 7583703081) (lf 7822131141761518780444) (lf 7583703081) (lf 7583703081)) (node (lf 12691900407449651839000) (lf 9150593972437638709312) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 16980549861) (lf 693632412504244238) (lf 16980549861) (lf 16980549861))) (node (node (lf 52228882915351) (lf 954855489308098600) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526441) (lf 7379562406379015110684) (lf 12953526441) (lf 12953526441)) (node (lf 6510321697) (lf 9372081032898448162936) (lf 6510321697) (lf 6510321697)) (node (lf 141304358985951) (lf 8707601874500905631764) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 55528894308389) (lf 1144021519816441908) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 774711502401011752) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273498697) (lf 108863664209988) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277077) (lf 8707655924293503942688) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597587) (lf 3424553) (lf 9445723845626832846880) (lf 1597587)) (node (lf 1026919682631049378) (lf 954870336271843392) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1468229559387750471) (lf 8265096200508301541416) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 136904835916005) (lf 122057803939920) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7748434236364146507923) (lf 3260783) (lf 140746078945348) (lf 7748434236364146507923)) (node (lf 130304007577765) (lf 1135032459752079460) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241820741) (lf 7084387492795500675124) (lf 6241820741) (lf 6241820741)) (node (lf 62129722499121) (lf 7305703363693911605260) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8043618172539944263818) (lf 954870333855924252) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1482805) (lf 9371702679952213475356) (lf 1482805) (lf 1482805)) (node (lf 139103322218709) (lf 8486529204579442917448) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284712) (lf 8117360104038119899150) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8191210140627843104918) (lf 900827139401121836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3959857181) (lf 9371900838335818137628) (lf 3959857181) (lf 3959857181)) (node (lf 15369789603) (lf 1153057303689166860) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808577) (lf 8560280123490093989908) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13355835527) (lf 3473717) (lf 1071946878650187812) (lf 13355835527)) (node (lf 1384489) (lf 1008916280780783688) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 783720900679024684) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846266603) (lf 639588117464072204) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136283283) (lf 3473785) (lf 1071965570347958342) (lf 117110136283283)) (node (lf 131403519221927) (lf 1144050654123114616) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609976533143) (lf 1026919678603984948) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 8191246158425383026700) (lf 2007267) (lf 2007267))) (node (node (lf 2214830093) (lf 878294296917508126) (lf 2214830093) (lf 2214830093)) (node (lf 1515687) (lf 7379481341585722294300) (lf 1515687) (lf 1515687)) (node (lf 1576329145255452702) (lf 1135023662652325972) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 16846250171) (lf 1044913185855504398) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509830169) (lf 878307492130979886) (lf 6509830169) (lf 6509830169)) (node (lf 11658900736126495326236) (lf 9298194926834138529820) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 134706081112293) (lf 1112510064172433428) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304359002305) (lf 8117360110635189665818) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 94568470126730) (lf 3195205) (lf 1062946276330995760) (lf 94568470126730)) (node (lf 128104984289445) (lf 1035944475614822484) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925259) (lf 8412616112101741101100) (lf 1925259) (lf 1925259)) (node (lf 138554371768492) (lf 8559955859918876213260) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10268893319) (lf 878297595049787416) (lf 1071986461069115472) (lf 10268893319)) (node (lf 3288719401) (lf 8265042148516679974936) (lf 3288719401) (lf 3288719401)) (node (lf 6510256201) (lf 1035930176393625658) (lf 6510256201) (lf 6510256201)) (node (lf 8121131093) (lf 8781695091172493295628) (lf 8121131093) (lf 8121131093))) (node (node (lf 121506572181645) (lf 1035935127282958366) (lf 121506572181645) (lf 121506572181645)) (node (lf 3825639449) (lf 810733702350274588) (lf 3825639449) (lf 3825639449)) (node (lf 6510338141) (lf 1144037459111051360) (lf 6510338141) (lf 6510338141)) (node (lf 1153060609606975724) (lf 7305604288900155785236) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1008911880453079196) (lf 900827139937992756) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325103) (lf 9298023791147809767454) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 98417297195044) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293443) (lf 6493992592248802672672) (lf 3293443) (lf 3293443)))) (node (node (node (lf 5435940877) (lf 3277151) (lf 8707854091473201627184) (lf 5435940877)) (node (lf 401453) (lf 1026943873429831776) (lf 401453) (lf 401453)) (node (lf 14966972559) (lf 9372062976718496792620) (lf 14966972559) (lf 14966972559)) (node (lf 9372022478413690945710) (lf 720652910756888588) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 828750302635278484) (lf 878288799225069596) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751783085) (lf 711654510547943452) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853147) (lf 1116998268758130752) (lf 14832853147) (lf 14832853147)) (node (lf 16443547829) (lf 8559982882616152113166) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357615247) (lf 1008913530189774888) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622825) (lf 864776897878818844) (lf 16711622825) (lf 16711622825)) (node (lf 8657838161) (lf 1112473779751305228) (lf 8657838161) (lf 8657838161)) (node (lf 141304358756543) (lf 8117360107336654782484) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274378863047984037892) (lf 900827140340645946) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197695665) (lf 8412499016312405999656) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129454243881) (lf 7986610244) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195163) (lf 990879885126303776) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286727) (lf 3440927) (lf 1153009474127560736) (lf 286727)) (node (lf 125905424130211) (lf 1026927929907249210) (lf 125905424130211) (lf 125905424130211)) (node (lf 1153027620231119008) (lf 8486340035802906968104) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129454227529) (lf 135804584968260) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5436088333) (lf 3391845) (lf 8781695110963702595632) (lf 5436088333)) (node (lf 7315234853) (lf 1117015865977405536) (lf 7315234853) (lf 7315234853)) (node (lf 7583965257) (lf 837765195719196718) (lf 7583965257) (lf 7583965257)) (node (lf 70926084202601) (lf 8707583855704349605900) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1270046982769180699) (lf 783712106397941788) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 97318457409704) (lf 6862945485923151052828) (lf 97318457409704) (lf 97318457409704)) (node (lf 16846119067) (lf 9372081002112122585152) (lf 16846119067) (lf 16846119067)) (node (lf 974951) (lf 8560009904213916385294) (lf 974951) (lf 974951))) (node (node (lf 105014166282383) (lf 1116985075893731368) (lf 105014166282383) (lf 105014166282383)) (node (lf 483355) (lf 8412616103305648078876) (lf 483355) (lf 483355)) (node (lf 141302345490653) (lf 806241099718197260) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106302) (lf 999880487445495828) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 9445804910420125663264) (lf 2483200005)) (node (lf 6912598055) (lf 1026927930309902400) (lf 6912598055) (lf 6912598055)) (node (lf 127007083520135) (lf 9298167911833444024360) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108608430249) (lf 130853897093200) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46732801187861) (lf 3441009) (lf 1062971565098647620) (lf 46732801187861)) (node (lf 1062946280693858444) (lf 1117019164512288870) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134705007206549) (lf 8265006135112823734324) (lf 134705007206549) (lf 134705007206549)) (node (lf 111225898279995991999184976) (lf 8707655913298387664908) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 18143888236557) (lf 1026906486276390940) (lf 18143888236557) (lf 18143888236557)) (node (lf 134702322458773) (lf 7379472334386467536924) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008927827197329564) (lf 1117002666804641864) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056315) (lf 78070694838286) (lf 2056315) (lf 2056315))) (node (node (lf 2214846493) (lf 1026927928967725100) (lf 2214846493) (lf 2214846493)) (node (lf 4362510381) (lf 1008892085954936860) (lf 4362510381) (lf 4362510381)) (node (lf 1876069) (lf 1112497969141694478) (lf 1876069) (lf 1876069)) (node (lf 70926889590881) (lf 7305631313796454940698) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13490266265) (lf 3522871) (lf 1044925280483409956) (lf 13490266265)) (node (lf 10920940896786378440740) (lf 109960491827272) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7047094345) (lf 9297969755648862617644) (lf 7047094345) (lf 7047094345)) (node (lf 62129722662957) (lf 8559928838321111941132) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 810733705035423890) (lf 3416479) (lf 999920069864292432) (lf 810733705035423890)) (node (lf 131404458745999) (lf 7822122132363240767512) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076798001593970114710) (lf 9298023806540972556346) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 1044912086343876620) (lf 2023635) (lf 2023635))) (node (node (lf 6241361941) (lf 837756401438113822) (lf 6241361941) (lf 6241361941)) (node (lf 1466519) (lf 8486285986010308657180) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 9150593984532266614870) (lf 123710025162911) (lf 123710025162911)) (node (lf 8658067549) (lf 8707854072781503954958) (lf 8658067549) (lf 8658067549))) (node (node (lf 106113677910173) (lf 1026916381881040942) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592287) (lf 9372062967922403770396) (lf 4362592287) (lf 4362592287)) (node (lf 1062977070778040484) (lf 806241101060374560) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304224751809) (lf 1062934181703090202) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 3154370575) (lf 3211591) (lf 8191246178216592326704) (lf 3154370575)) (node (lf 15637815465) (lf 1135023667417153620) (lf 15637815465) (lf 15637815465)) (node (lf 663565) (lf 9371909854331165917228) (lf 663565) (lf 663565)) (node (lf 69826438291503) (lf 6493947545257412608012) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429708439) (lf 963877532842246168) (lf 8781713149551467921500) (lf 14429708439)) (node (lf 35737416605737) (lf 8265105198911463276568) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120868889) (lf 9298276008120105762874) (lf 8120868889) (lf 8120868889)) (node (lf 7852564565) (lf 6493920524759159963662) (lf 7852564565) (lf 7852564565))) (node (node (lf 990879889489035404) (lf 1144021518340046878) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 3825541145) (lf 7379535384781250838556) (lf 3825541145) (lf 3825541145)) (node (lf 8657838175) (lf 1117018059967430756) (lf 8657838175) (lf 8657838175)) (node (lf 2089087) (lf 7305631310497920057364) (lf 2089087) (lf 2089087))) (node (node (lf 319523) (lf 1026919680415924276) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 9150593953745941037086) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394278) (lf 1112497971423395888) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211535) (lf 8707601881097975398432) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1044923081460154400) (lf 1204359)) (node (lf 99517413531813) (lf 1116994971498381370) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 8265006128515753967656) (lf 1630403) (lf 1630403)) (node (lf 57731139051561) (lf 135805524607044) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1204243) (lf 3408231) (lf 1044943972181000260) (lf 1204243)) (node (lf 3288703013) (lf 1144037463741677664) (lf 3288703013) (lf 3288703013)) (node (lf 14698586323) (lf 8265096203806836424750) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202545) (lf 738667309266403340) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 120407194837147) (lf 837755301926486044) (lf 120407194837147) (lf 120407194837147)) (node (lf 434227) (lf 7895963154052764991516) (lf 434227) (lf 434227)) (node (lf 53332555767837) (lf 8265105225299742343240) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023655) (lf 738668408778031118) (lf 2023655) (lf 2023655))) (node (node (lf 122606218076311) (lf 878297596391964716) (lf 122606218076311) (lf 122606218076311)) (node (lf 1126004372998078618) (lf 9298059818845317169180) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589668572) (lf 1112497969007476748) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105473) (lf 891794095449096212) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 8560081973902582349860) (lf 4764852231)) (node (lf 15503532199) (lf 1116998270033264704) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 9150611973642008690728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835670185) (lf 1112516666208354398) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840614172431630340) (lf 3359091) (lf 1153049056546455620) (lf 83418980840614172431630340)) (node (lf 1433647) (lf 136352529055856) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 9298059832039456702516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111225898279994892218925104) (lf 990868890010025996) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 51129237069845) (lf 107212853608476) (lf 51129237069845) (lf 51129237069845)) (node (lf 9002839869819446395028) (lf 8412490002516081475612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 9150548947436481200212) (lf 1826911) (lf 1826911)) (node (lf 17114833147) (lf 1071934784022282254) (lf 17114833147) (lf 17114833147))) (node (node (lf 4362346527) (lf 1116999921515298860) (lf 4362346527) (lf 4362346527)) (node (lf 8389140525) (lf 8486529180390187106332) (lf 8389140525) (lf 8389140525)) (node (lf 59930162274341) (lf 1062947927880466446) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889394241) (lf 8560009910810986151962) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 109962438312070) (lf 3309885) (lf 8707908128071660404772) (lf 109962438312070)) (node (lf 11342766245) (lf 1135017070347386952) (lf 11342766245) (lf 11342766245)) (node (lf 1794255) (lf 9297996777246626889772) (lf 1794255) (lf 1794255)) (node (lf 130307900350637) (lf 5682263784414951669772) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 954862087519273109) (lf 3473791) (lf 1153042459476590672) (lf 954862087519273109)) (node (lf 1071961176731410574) (lf 7896017195049270280216) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839167513) (lf 9298113878533520130106) (lf 5839167513) (lf 5839167513)) (node (lf 2056371) (lf 8191345237617185357836) (lf 2056371) (lf 2056371))) (node (node (lf 121506840682651) (lf 900827138461597726) (lf 121506840682651) (lf 121506840682651)) (node (lf 1368215) (lf 9371729701549977747484) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194702) (lf 1144031961552912470) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224768221) (lf 8781650056275731136526) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123708011454623) (lf 1116999921649516590) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 7895981169550786134046) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 98417028759584) (lf 1892455) (lf 1892455)) (node (lf 1157564759124410560) (lf 999883785980477466) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 783713206178758790) (lf 3342663) (lf 999895880608383024) (lf 783713206178758790)) (node (lf 1342104577880981538) (lf 1026938375871692886) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 893021) (lf 9371954890327439704108) (lf 893021) (lf 893021)) (node (lf 1648386740300070958) (lf 8191048000041778364428) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 2214797333) (lf 1026927927625547800) (lf 2214797333) (lf 2214797333)) (node (lf 7583703085) (lf 6420178592157042720796) (lf 7583703085) (lf 7583703085)) (node (lf 8120770585) (lf 9298113881832055013440) (lf 8120770585) (lf 8120770585)) (node (lf 16712114405) (lf 8559955861018387841038) (lf 16712114405) (lf 16712114405))) (node (node (lf 52229017165847) (lf 878304193193394216) (lf 52229017165847) (lf 52229017165847)) (node (lf 12416622761) (lf 837755300114546716) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329633) (lf 1135043453861691504) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634616894) (lf 8560009907512451268628) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1351717) (lf 107214464221236) (lf 1351717) (lf 1351717)) (node (lf 8657575969) (lf 1144001175227334686) (lf 8657575969) (lf 8657575969)) (node (lf 1908841) (lf 1112516663121346608) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 8117360113933724549152) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 8191345248612301635616) (lf 1335435)) (node (lf 810742502202319010) (lf 1144021520219095098) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 11953940565910847266820) (lf 900812291967615016) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 66527500509225) (lf 108863664291910) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161191059) (lf 3309929) (lf 127550328799300) (lf 14161191059)) (node (lf 7315234853) (lf 125357412712548) (lf 7315234853) (lf 7315234853)) (node (lf 14698569875) (lf 9150611976940543574062) (lf 14698569875) (lf 14698569875)) (node (lf 62129722695729) (lf 8707601870102859120652) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 120409073901723) (lf 900805696709787676) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532083) (lf 756690506821730332) (lf 1532083) (lf 1532083)) (node (lf 139103322218715) (lf 8486511190180933402696) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445950943288) (lf 792711604306575374) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122608365592719) (lf 878304193461829676) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362559517) (lf 954848890426392604) (lf 4362559517) (lf 4362559517)) (node (lf 140752589652128) (lf 1112516660705427468) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023841345) (lf 1071938082557263892) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1630343) (lf 3211569) (lf 990882084149559332) (lf 1630343)) (node (lf 15503581351) (lf 1144019867797536832) (lf 15503581351) (lf 15503581351)) (node (lf 4899528773) (lf 1144006672785473576) (lf 4899528773) (lf 4899528773)) (node (lf 1117020815994978472) (lf 5903597691702104670220) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 99516071190675) (lf 3408249) (lf 999907975236288582) (lf 99516071190675)) (node (lf 7449468943) (lf 139651063988336) (lf 7449468943) (lf 7449468943)) (node (lf 6376054855) (lf 1008905280094470196) (lf 6376054855) (lf 6376054855)) (node (lf 111830139851395718072385586) (lf 1071933684510654476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888187405) (lf 1135014318951071772) (lf 18143888187405) (lf 18143888187405)) (node (lf 93696104730989123072213014) (lf 9371720694350722990108) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 1026937270790029396) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816747) (lf 9445624756539425865742) (lf 17114816747) (lf 17114816747))) (node (node (lf 4362346525) (lf 878300895061114926) (lf 4362346525) (lf 4362346525)) (node (lf 8389042205) (lf 9371972895929856196636) (lf 8389042205) (lf 8389042205)) (node (lf 130307766132963) (lf 98416223354900) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926084087873) (lf 792718201376342042) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1269899) (lf 3522881) (lf 990888681219326000) (lf 1269899)) (node (lf 15637749927) (lf 1008922877850550356) (lf 15637749927) (lf 15637749927)) (node (lf 1925315) (lf 9298023798844391161900) (lf 1925315) (lf 1925315)) (node (lf 130307833233580) (lf 666609715228344332) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5838725143) (lf 711652313336627224) (lf 1062977062656868432) (lf 5838725143)) (node (lf 26941189365801) (lf 7822284261949826400280) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120885321) (lf 8486529196882861523002) (lf 8120885321) (lf 8120885321)) (node (lf 2007157) (lf 9445723834631716569100) (lf 2007157) (lf 2007157))) (node (node (lf 88521223348365) (lf 1008913529518686238) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515577) (lf 7822230220953321111580) (lf 1515577) (lf 1515577)) (node (lf 9371954918370892693662) (lf 9298194964217533874272) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224653533) (lf 9445795893325266255886) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123708011454617) (lf 878304193998700596) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575599) (lf 7084360459103108497438) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777123) (lf 1062947929088426016) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162371) (lf 8191345245313766752282) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7600842271574514024582) (lf 3162463) (lf 1153018270220681264) (lf 7600842271574514024582)) (node (lf 163831125229602) (lf 1135024766928781398) (lf 163831125229602) (lf 163831125229602)) (node (lf 16040714439) (lf 9150620983040286703660) (lf 16040714439) (lf 16040714439)) (node (lf 1076488969238724782) (lf 9445426597056309575692) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10805780629) (lf 1135014318682636312) (lf 10805780629) (lf 10805780629)) (node (lf 7583834161) (lf 7895918118056491204636) (lf 7583834161) (lf 7583834161)) (node (lf 14967087323) (lf 9298167925027583557696) (lf 14967087323) (lf 14967087323)) (node (lf 16980549845) (lf 693632413309550606) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882915343) (lf 954870334661230632) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526425) (lf 7822284264148849655836) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313297) (lf 806222408020246540) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358985919) (lf 792714902841458708) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 55528894341157) (lf 864793392365174842) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744817) (lf 9150359772062875484200) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273498665) (lf 135802974158916) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293461) (lf 8781442900588476366880) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597603) (lf 3457321) (lf 8781650066171335786528) (lf 1597603)) (node (lf 1026919682631073957) (lf 963877535526600768) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1468220762355195910) (lf 9150539916047970631720) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 128108608659657) (lf 127555362160720) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1220629) (lf 3285391) (lf 999920069864292420) (lf 1220629)) (node (lf 130304007577741) (lf 1135032463510175844) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241820693) (lf 7379535397975390371892) (lf 6241820693) (lf 6241820693)) (node (lf 70926084153425) (lf 792710505600253964) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 8043618171440365453450) (lf 963856091493089308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825639445) (lf 6420241642551826022428) (lf 3825639445) (lf 3825639445)) (node (lf 123709890928797) (lf 1026930673720262728) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445854497302812360888) (lf 8191147080333092323342) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8191210140627843104910) (lf 954870334929666092) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389091381) (lf 8265105201110486532124) (lf 8389091381) (lf 8389091381)) (node (lf 15772475619) (lf 806232303759261710) (lf 15772475619) (lf 15772475619)) (node (lf 70927023743073) (lf 9445723839029763080212) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13355901063) (lf 3522869) (lf 891802891542118436) (lf 13355901063)) (node (lf 57727649128485) (lf 1026930675532202056) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047028807) (lf 6862999537914772619308) (lf 7047028807) (lf 7047028807)) (node (lf 16040943843) (lf 7305550241306580729868) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516339658901) (lf 3539321) (lf 1153030364848586822) (lf 99516339658901)) (node (lf 105015240155279) (lf 1144050657881211000) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108007568553951430) (lf 1116991671688364084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007251) (lf 8560181039900245147660) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521677) (lf 878296495940796446) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515671) (lf 7822203199355556839452) (lf 1515671) (lf 1515671)) (node (lf 12913288357932668993566) (lf 1144030862041284692) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 16846119099) (lf 1062927584633421838) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293657) (lf 900827139535339566) (lf 53330676293657) (lf 53330676293657)) (node (lf 11658900736126092673052) (lf 1116978477548830748) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 130307766132901) (lf 806241100657721370) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304358969569) (lf 8781442897289941483546) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10470137994) (lf 3227973) (lf 1071953475719954480) (lf 10470137994)) (node (lf 12416524453) (lf 116561319690324) (lf 12416524453) (lf 12416524453)) (node (lf 1053962173398139018) (lf 900814490990870572) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1957999) (lf 8707529812508821061644) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 878300893584719896) (lf 1153051255569743952) (lf 14429659287)) (node (lf 62125695688745) (lf 9150485864056349065240) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967253) (lf 9150620990736868098106) (lf 8120967253) (lf 8120967253)) (node (lf 8121131061) (lf 9445777877827245113356) (lf 8121131061) (lf 8121131061))) (node (node (lf 720662262378037388) (lf 107212987826206) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8120639541) (lf 9150395794262824747036) (lf 8120639541) (lf 8120639541)) (node (lf 53332690051153) (lf 9298276029010826690656) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153060609606975708) (lf 693635711844433940) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1008911880453079192) (lf 954870335466537012) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 8486403080700132130846) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526599) (lf 135800692539428) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 738678304382681120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 3288604687) (lf 3318163) (lf 8781641067768174051376) (lf 3288604687)) (node (lf 3288702989) (lf 1035951072684589152) (lf 3288702989) (lf 3288702989)) (node (lf 16040714383) (lf 7379508373079091216430) (lf 16040714383) (lf 16040714383)) (node (lf 62129856946281) (lf 720652911562194956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 756690508633669660) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 9150296715071022415900) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070931) (lf 1135012667536048192) (lf 14967070931) (lf 14967070931)) (node (lf 16443416757) (lf 6493974567954688507918) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014166282395) (lf 1026913083346157608) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622809) (lf 9150449837458353291292) (lf 16711622809) (lf 16711622809)) (node (lf 6510223393) (lf 806232303625043980) (lf 6510223393) (lf 6510223393)) (node (lf 140204578824383) (lf 8560081965106489327636) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88255274414894044026257412) (lf 954870335869190202) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197695649) (lf 783718701655769128) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755017) (lf 16576544836) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244315) (lf 999887084515262496) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p39862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x227c40052118ef21552907c3f907fe0d52906c31b06320082905c5710afe405a904d209241615942b890e2a4174824867855d21a948262b3857d0ae6431a903c26901f2013a902c04d00960dec07e52038306061c1aa4557844a43ba2a9c557089e154a900c0e30981465638683e123291e263868788a3ff1cd43ae51e38e521c143c986650ed9468618a80bf06e20cb255cc05707170c5c1c54a33946628bc55c87ad155945ee8f191a122f62a128fec33f0676068a8fdc5890a510e2e1ef838a8e431c2c39051f980aa47228aac70b22a947de1ed84048e4b1c2c39251f180ae014c02a838723e147d68fa890f0746240a8fac3a5077226528f9c8fb00ce241a8f8cef31cce01f47dd512d859208dc3394ab1a3d2015477f80531cf601f47f64a21801a0ddc4aac375009123a622d84530aaa06cc2a748c995622322470c70b225906fe1bf912c8367015c02a83d901ce06620d6c1ad1442255447441ad835a06cc47041ad837e06b2572c019002e003422980df15c947be02b805523db0cfc19d819892cb0f0c1e48947107e25928f5c8cb119147a6029805523ca479e71d80871e35479603c80811d3d478e8d08a2ea3c305dc08251df83aa10228eec09102092176461885ca2ab18bc8aa48d7891a130a0d9c1b311ad25560d581bf12a9476e1f182c89dcf3b9c7bd807d1ca9476678091d780fa3fea099c1331eb5475602b916ea3a741c4834843520b5474611785e8a3930f5c8e451cf9eca395c0938f5aa39b16dc36a51cb814a3e228c8c70b06fa46428e4c22b05fe0b228e3c70b0c561c7a8d7c70b23212af65568abd0f3e2a128c4c6cd0ebd2a061f28676946f28dc5408aad0f6a28aa51bd189146e1ec45104a378f661ed454044b1946e12c255ad1af0f621e6c55a51c58186149a8d6c1b100ce3c1288fc337223e206251bd1ad146d2a360a38e6c907f0f8454647e18fc220fa8e1c70d0e5e1e128e0c9130f6624b28dfc05700a607540af51bd8a4207548dc51bb862a0db437c832ca373015c0298162a36f184c30b8a469563232c45a4a3394661ea43d28a2a94672ac43d98a32a36b469c124481f9156207a886c05700aa15240cd4a8d80ae0c5c8864a37946e1ed454651b390aa22e645d88b8a3631bd43af51af95021e64546483180ce20c24a5c21b055506b60d6894a86630c5419851ad8f361e7451051ab80ae466e18b919aa3531cbc3ae51a7903e22ac45e51a5862a0db419651a387660e6c48751a1a3422a243d48a20a3431e9c3da8a32833f036c1ec81988337066c1a5819ea30b0f9c8c24fad870e3eb28cfc6f90ebd215e3f08856a33b166c2e2519b87aa0e2a8c2c05700aa039c8c251998e161bbc8cb833d0e3d22be38586f306e61c7a3f1c7e3115e1ada8cbc59b0bd120ee463883aa32b1cec3c448418fc6210419b519390aa207645d881c911b232c44651918dda1c7a454c8ab1151463e3678354a31b1cbc36a518b8e5e1d7a8c4ca2f0f6e2a128c3c0eb06a946162a681a2a3070c5c386873b0da926464c881f303e2279a4c8c9a503ea2642195c31506550cbe18a832ea2ff014c8bf9181850a0a1c753517f80a645f6818828d1d1945ee3d78ab8a2f322344658818859f1cbc3c342cd859a0d24167517782b207828bac1e9047545ce43087f5913e1fd28b8c4fd02351d9618b838d0d860d52194c31506511d863b286bb0ec145be18b8735072145b638880df091a13028b5c70b0dde452a4c3c317071525ee37b876292eb25ec4c384df12e930763858c1c8b9b1c3c11985a10bcd171e2e386bd0b99103624e84a11dd91026206833b081145a63ab87d50a4a0df43788722a2cf33e46ae87b31ac135be67e8d6f0f2e35c28b2c7c307b61e228b1c15722c3014c02f489787fa0fdc1aa47df8fbe225a8afc0530542018242fc8b310bd45761a48404a2b7057402f515986f21c92418c2b9066e20c445d8842885b103c21651578e1645561be872489632af454287a3145d12ae25586bf0961454e35d86cd0951454614d8060a29f0c6c0709110a29b08bc2f5514b86fa1c8a572c0db01b2154422d802095c72b8c5728ae909922baa8a4c0c30959308e1bf8724983b0dfc3914c1b9836308c2668c1c9837134c26f8c1a95c72b8457384cd15c52b8626984df15c1451e02a8072a28b08dc2cd85e6a2871bbc38e514180aa01c4039804d0096039c1f1837b2221208e4608822a27f0db4203513d8dea1b52415c7df105544ee31c845ea27303dc063513790c6205e43f8816a26b13fc36a513387c60d52412c8c310491f9e3f38824a263140c22f512f856609c2896c6ed0e4144ae015823f0b5a07f2894c011224f099c026512586f609aa891c377081521964608864a2430044026511f9196210288ec3d705a5446e12d804ca2330984026511387ce1cbc88947e591821f9288bc0f506a91fee46087faa22b1ff43f3c8c30fcd204e4598812a2271c342a487bb0f1102d605a8020a2231c3c1178354a21f0f84886c73b071d442e33287a10ee1442623f8076a20f081c010510586ee074407e51038e1a19c4880c2370bd943fe87e8d6d0c1230ca87ec5f10bee30d287dc5f10bea349a87cc22f0bcd43de2f885990b6143d606f84c0a1e7099412a83549a9b1c1c3848d4ca1e300fc21850ef8b32174a876c20300412b461ac836315a1) (ReplayFast.packedGroup 6 0x1fda989c47f2431226e23c9146800f19a444c889b104a2114897800708414c4601881c5030e060c987d14100914c363ab8654a56b0a7495a530b8faa1f4c397878ca6130f8439d878ca39b16f48e653078b36179a982c7b90ebd4c0e2288656a60301c401c8354a5ff18e432b52b584b60c1c94e830d057a4ad488bc0fb222d4bf625e80eaa5f716fc32b52f98a7621ae43e886aa5ef1bdc3af52f585360172979c26100914b66248809c95c32b843bc92d8a5e31de42a752ef8e7e0e3a976c35525d703840728020a5d305fc08f838d10b21b3435d92e7895a14aa972c0690fce09c2971c00f00954b860f28270a26311ec89852dfa22a01a296ec03700414b6e94d8048a5b31164339524183d6490296bc14b25754b56219804ca5a7099c18552d1856e09c2967c1e900414b360a59210a59703d48a052c981220422963c5d108414b1621086692587228443652c1806e4af295fc25b06194af612d8048a577025408d529f87ea4a7a95cc0f700914ade1619146a567450495952b5a53e0122959c355057a0c2a938c477085549062dc85d70b4948e6161923188fe01d2910c2b31879487623c803d00ed484604a80c8a2a3176c11d5149856209ca2ecc5d908594506129826306a9442e23c803d00e13eae18b8faaa1fb00c48a050fb8792442a877c47f24e12b8623d9210919711fc92048c788f648e22abc7070aad231613d918091871bfc8a448c180a6454245dc4ed15c122ce38390ee8bab1c1c2ea45d38e0e174a38bc7030e2d1dbe382876e8ee31c143b8476b8e0a1daa3b6c7050ed922ae2f990fc911317cc87d4323861e0c8a443c14b2439216618b923090a311ec910483390b220ca410c85910411fb642c87ec8fb322ec3ec482d90a220b2402c85110091fe642887f88fd321443f4400b9186002a408c8c3102121fe45588888fd722ac3f546b7918e1ada43bc8c7118921ce4638886905f232c417484f90fe213a3edc8b30fb521a64598872908b22cc43447d791821f5a421c8c110ed0cde42283368fb3210c19b400b8fb2002a3eec7dd00151f6e3ed800a8faf1f5c00552b180ae01540cd5201829a45820dfc70b037d478e1e891e2a3a31c3c8e851c7892a4802167c70d059d46661be91c6a32f18748cc51718e1e465a8b2c70d22c945ae02b9170a2871c2c8a151598e1645628a5c70b229545163879144a29b1c3c8a6411d80ae047208cc0570231047e02b811e8243015c0904431881e10c2037c05500dd442602a910880ef015403b50f1881e43c23c2c70d0f092b461b28ad087230c5c1c8478d8e1a1e323c3c70d0f0d046e02b811a8933104424c405d80a60172391c70b0e451c7e385871e8e3b1c2c38e478b8e1a1e2a04ec31b01390cb618a832c8bd31c3c2f451018e1e44022f6c70f0bd9179638785e4a1f31c3c87c45e78e1e179a2f5c70f0bd510be207842e8857103c21545a5882616920f6c31903d901c602a807080c3014c03050f58e2243d225fc711097d131e38884c689831c4426044c58e221312039c47f00e525961e389649a9b18ac8b5489f8e06353244ec66b0a7a227443ec89f10f94abe2f1823aa55b11dc22f528b89f64a2a955c0fb04c60122950c0f724e6098c12992032542076290ec05524394aa62278526a54f0aec1aa48a190fe2282952c7690cd54a8e1618676a543480c02a83f505fe0d5401c806ea53303dc94c529f87f64a6e019929aa53b0fd4160830aa53700d41aa52998192003c0245179a2f2090a02fc05300bd4a5e133805080e7015401d82c500e54a5630f8672a5271bd43b1529188064a3e1b68377018d4a360c68354a51713e436a528986ee0db4065528784d20d5292fd287027a497a943ce7f02623ea2942c273250720ac40148839106211e19b8859108d48ce3e892330fa51ff646187fca5030dd4201527f8c6e18d42cd85eca4fb1ec47ea527b8822117a93cd279026a051c77152799dda04b477c510f862e443a7ebca2314721e6c5184e6f9fae3b3c09a8e6e9faf04c40a48fd6a43b05f490e52778e721e2293ac0cb02c949ce0188048a4e31dec16386789f5748c4294438f862e0f7c1c74e639cc604f409481411cd9398e7d58149026a398a7d5ce8102623eaa611c70b184549be18b838e871b0c5c1c644c38e22130a448c8bb112149b60ee81db06ee1012935c48d0da949a61bb8048a4cf097c07c804891631c6c3e746b791621ada932c0db07c606627eac3871fa9498e0088218a4c3004410b515b80a6456a92fc1291cd549763fd8848a4b704a409c8f5ea4b3021476552579c8249560428f02a4a7036c90247f191861fc2928c34b08051c0638086d4a49f08ac165524d8fa21f341bc8402a49702c43f9c8b30fe54926566839f15a5491e0189146a3f713dc8fd52458062013246bc71111ad490e320863f0da949060c4921080eb015403a523f84360c941aa523d812202a291dcebb00f63cca908c58b242148e63c18554a46f03ec12f8050a46b1de433c52338dda1d8a918c735071948be20986d4a45b0ddc201522b86ea1012914c0f906a9489e1c38106a44b03dc025484d913e2132911c4f70aa9488627b87790b0e155290cc0532431487e02b921d812a45c290dc055243300c4038521780aa017e0ad805ea42b1c443868558a4271c44386854ea0a316a42d690509003)) (q (ReplayFast.packedGroup 6 0x5186411826ea8bf047c08d83df07195176065945b8036086aa2cd3710091515e28e86f70eb50dae2a483e70f15034e381836b01a61f62a2ac4c11175514e1d683b307423272a28c28b1c9131266248d2f16420e4c5924d2f98920e5c1ce8c40983334bc60c85f91829513e14e940498c3317c62e860518c1449623584611d91376623684671bf531265918c3f0752312262bcdb506423762627d1251d39311ea278c57188e0e4c627544fa89e31241cf8c40a89f0e641d58c3e95d7030c575544d81ba03640104d79a89a35e40418d92a89b01ec0448daaa893511ca24544b847e0c8410054499bd2368403e8d86a88f511c03d80891b51511e6c880831aed3a5675680831c79351e40987fe9a3716dc9454d1581c60082687c5df08612bae37f832e95d32ba47538e4901063b22574cae920e601f47914ae9811201ec79f4ae781c2008256fce950b5e3b6a56ec4ef15b73b1c2308eb289df11b4233909689d71d5437d852c89b3136427584ef15ba134c56f44ef89b6135468d44eb89b2343c56d84ed1a29136626c84eb15ce13a457444eb89de13ac6a344d989a2135c26c8aeaa88b00bc0344cc9876e0e74664544380f63c9aa20d09502ee3c9aa03cb5b16d60e7c5d54c13a80e304aa1fc64516694ece36f93b2a87b22e4453543b8c022ee2697c6130bfa3492619c5fb0c2218546194d2d8e1e1c343394ae38c461c8a45dcae3117634b426a84cf1a6534b669784e11a8d22ee27388bb09b634b2a1cc61f22e14f3606780c9062a4f32a03d407287218543038c2ea873501c61a860f1acd501e30886170c1630b2609cc13280e347c3068d26a80f18243098d209827305c60c86051825449625b8ea2884300bc21040e581ca036c025504f8e6a501a823c04b009a08ac8924fe59fca411a81cc11f27fa046a817c7690a793f9681c8fe5010e3a54045902f274e11948275039a072411aa1bc14f22d550d625b841f805e107a826c5030302154281cd03908ce3a5281cc05f209a11a481c543382f64c3aa18c0f707ea0fec99f929b01264c3a974d2e9023550be2258050a85b012c02680db2281506e1b0941aa85711fc923542980624adaa13c78b0f0a0ceca12c6bb0e41508e317914aa8431cbc8b2c54522c9507e281811ca83b0084906823106a9506e1249193a3260fca899c6cf0d8608dc89947318e621ccc22f541987a21db2a0bc5f311655056163818700e9504e15982728bb3112401b85d8a8231f4c3e886ed2295503e1ea926ea81b0754203489b807a226aa05c7290ed9502637c91a0a80f04341c754058c721962a01c72f0f111f7e27b847b08bd18662e886190fbe21b2a00c3e70f194ffe0aa805c907b207c41e53aba7564aea9fac24327ea16c29fec3df10b14fee22c8656a7f3053c9fbc4fd0a4d4fd6439881aa7e7116429352f18b0e4bc29f8c15d00b94fbe1c68120a6b7056c9ad53ed89fa047a978c47b25e14fae0a5818125754fa63858630a683197432b873126814f9e12e93e5853a0c329f1c47d031201c29f0c7570b1a14a49efc4590ca94f76200830ca7b71d5c29253d990b204829ebc1e503f94f562c38528a7a717741aa53d18a0606829e7c6390cf14f0e37e93c2a79b024c1aa53cba54e4f260ca8070a78f11f403853c582a245829e1c21506554f0690c83e3248d4efe23e819724314ef625e9204a77705848b053b984c2086a87ec479006e43f29dbc00904e14ed60aa9160a7670d7c38b53b1812200a49b387ef0ff604129d7c09126f54eb639d83e10f0d4eae1ef811ea75311f40c99218a74f0a7c03044f58c1a13d29d2c2b725c9494e929804aa74721143ff539f80624a9c8a0939ea7430d549cfc0f924e54e7607384c4a50f095c943538d80624e349c850fd885643f4216539b824e05b429d887910f61ff44228105000a107a953c071254e451a9ccc44b27154e5e1b8832ca72b0b141638354a72712949a1539180624af29c7c195032e0d529c6c071228e03e407992a787c64a9a9c5c03122354e2624a84c2a70f05a4038538582a6025408f538388be047c39e838ca70312e424c537f841a00829bec33b03394dee0b68104a6f311fc038528d83224a329bbc095257614ac08f819110b145e611291790aad4dd61f0873b07194dce07c929aa6e3004410d536f90822064124535d881e4d729b3c4a126cd48460a99210a6db03cc1aa536b80820d529b4c09101554d9e07780aaa6cb1d64253852aa6c718e4898c05722614d8699486d48bb311dc2ec535f854201729aec63925594d6e14f805ca6b31fcc3ff532b8de64caa9abc4b7268d4d5625b85d11a213eae7d5811ea6a701349a8c01126714d3e06386ff01914d360c4847d24354d2e23f80732406486a9a4c58d0a514ade23f92b6a68f174420e53458ca60c329a1c63d268318ec36a533f818e032437f832aa67b1bf4198533b812204ac8f05339842e08642e1832ca66f1d5c32c5335863a02ba999c4b7083d4cc614292d183ca4b42997d28b0daa18f422f532580aa11fc31c85bf26494cb62f386d109814cae1b98720a653025c24c532780360862992d24126394c8e0be8076a643141436a5239a4720b0c03981870306480c87983fb06154c7e44788730b614c7632a927b8eb21d44945927b0da94c6e1ee8858a63304ac8ee53178c720a7432b53159056) (q (ReplayFast.packedGroup 6 0xa9ca7882eb134925960f7805312ca25fa536c05700aa4ac48c283e7221a29b40cc8a7b15ca13544764a3f835e06ec0e081b712b223b453d8927256247bc06d854701fa011c53680c1147e132c52c4a919c923a1c0408ec892ff0aac4d24965850a0eb40cf827912962894a2881af0376256447692650611252e02a91c9138e014c8d58a0512960c0415441a980aa06a451291c92356271c50294d5129709b44d2483f817e03f20d4d4d503522692120c0bf02bd06a61d78395153a4754502419f875a067c0d48a25129625644b28ab9033e06a45128a91153a06bc4bf836105e2014c15581ef0732281441f926f1542271c3cb822307e6215440e82409523475450294d728122a4255cc3ad1c71252e02983ad033e005c0d48a251572252a71cc053033e005c4a54ab9a3de2ae450294d701b603f405f8a91872e249a0d4c97f00ae014c00b8055152207bc10d91ab0552281416a82fd0622271c11183cb035225640d983d9033229b406880db0e1223b41b3911f28fd06a68d58a0500ce2bac0d481b1034e45fc4764aeb80ae01544c8c3871de1067e4bf8057002e015410c94d71e2a26440cf89589323269402b805300aa26445758e791c7205ac7324991934a264414294510362069c8bfca7b124e02fc8df4f15934a539c00b821922fe535c51283031e2a49944ac81af050a514602982871d0d499602b805524c93c564d280170432014c02a8aeb1cf238e4040950095d701545108079051a3c52510c28d1fcd0eb60298a2105520eb453d8017001a2bac12d92bd043603ec07b832d0dfe5412575ca9114430eb453d945129fe26945108a2529e6535c07d80f72a062bac197950594b21bcc26f8a98aa07540c4d254f394f62894131826729e6540e1d389e6aa03014c74882871d9153ce00694f3147e012c26e8aeb14b153fe00b94ed84b60862a28c9a529ce014c00b805522fe2ba410e821904c20a3474f94f3090a28fa510c05300aa2884a2889a529da0a2c57454ed934a0eb453d805708022a548d58489140a0e8c7ea8a9d0f62238454c5451875a0034a288959039653faa28ca7b00ae003402a94ed05fa0c0454a89c7009246ac244806703a2281477b8101124d0eb600683ad28a2075ca7fd4ff009153f62908760a8a35144a7e83aca9ff014c154825b055553f651294d513ce0e4ca7dca0523aa0eac54e54f98cca1e843969418a8a30eb400694ed0616012451281d3124e49bc1cb8a04a4df015ca694a9180a60aaa1d6c017134a539c1d6821929ae45fc0eb830c875b26940298055075a256454881d5239251444934a91934a539c54a926f15220c22937c05300aa2ba414694f89523289454a89a529ce069402a822b29fa2a84a7f8a9129f60b4c32f926f06b20d941b189e7153223b431286f3183953fe22e845300aa173c33982d329f70f74a7d54fd934a289441f94fb872a28121d6c9a5039e07241d68a24a4df015c1e487a107e6214c8f5876d0e4e1cb49378a04a9f3014c02a917f15d23a7c13086951d4953de1f2878a875b0eb449354f58e521dbaa28c9c700b6019ca2854f3a9e62a64379914aa9e713b402388eca9e3014c8bf82a7134947e617282f705ea47e2a77c3dd0cf153b602982a8a9d7005ca74d32b22ae086aa73c2db05d60ba48fcc9c7144a47e44bf54e58dda462aa71d4e313ed25060bb8940a9c727541d58a1284e7208c13948b791a2215c1f9487790ee22da55ec05700aa066c22d845303661f243de854e956b2ad455e54dd8de65372a3ec7d928f953861ec8406835b069495881aca3270d848c98242a9bf0dcc19654dd86e61c8aa6dc3730de60caaa6cc45d053a19628e0d1c11261535e0068048a9ab1174029836f041e0aac19586fd0df2195252aca651512144c52a54d387ba261aa67c05700a6057c0e994cea9a3074c29254cf82ca02fc22d8371065a502437f8524a99b1be41964a65a99a143c2888a64a99b246c2868934a997103c2089464a9930de43e091f6a98f0f8c025804d01ca494c07c822b06a9531602680e5250d530e3788c1ca22b05dc8f09115288953061c381092506504aa5fc34f059552f61bd8354a97745546118048a94f022404594a71d6952e60f2912ea96f00f401054b583ca09d233ec4570cf90ef61f683bca96711e401e910b085605a4259853aa9630dc419454af8116400aa56c03700993f1e85393a91f8d4b1e01792c6a9570204a53d4a7200552a623190a2a94f118c02f90a2a94b00c48b081c500dd528e08181ab0775528622b8020a93f0b0c44d549d87be0d5296bc2891d69141604a92d70a0a45aca4dd34f09520322a4cc0110b9a10b2451c669105b20b44515497806e10b2a4ac59b0bc9524e018826304a6480c03743bd8e8e0ef2a48c803291f20ac13a4109870e04d4084548d813205ec08d548b86de0ca2a44c24f03d2085aa43c09301e6032aa42c5c30b761b5244ec071228e05a4157889ca9070724885548186be0c8aa3fc3670481211e18883cd108d17562cc85d4a8fb23343b7547b8b7e0a8497f547987ae0b2aa3bc0e7098151d62df865ca8e7096418653db89ee161c9ed536b807e4daaa38c321195151be46385eca8db006c065546b87b6519aa34c83d06454ab620792ac95870c845614b7b96ea2ddc20a8b7aa8cf0ddc203546581be130aa31c873116d) (ReplayFast.packedGroup 6 0x51faac3c3d7080956160498020ab070fb480a537b8ffa4dea53dc4a114f556061ed878aaaff0abc33a557d8e7a0e42abdc16d0a7955e62f18430a9e704a41c394f2aaef02540ce557583d61692ab9c71b0c614f5627b93d4a63f166498f85d28d6f1adc4478556aae3054407e556f896e287aab6c46b20e555ae17a8a2caad3103c225556588d65592aa7c0f92a9d55962308ec920225594868956322b64ed47ca8fd12acf05b493e556588fa4ea490c8fd102d249f47ca915b2ac711a486555618656521aa5fc34b297d557e1ec8402a50b4a14081409981320082aaed1a70e2d556e18a8319043555662d48a96aaaf083ca4555558fe602a2aa9c2a500c1551e07980930191499e12f824f06a906560ca92672a8d2fee25b952c85b30b9c16c8bfaaaa3036c1aa554f864a031aaa6c0f3012603aaaa5c6950d06421aaa4c6910d4643aaaa3d2fb03394f4e224920727a610b2aa1c3dd0595065601881952a85499e0189267251954c612f9530aa8b006c10b5543a4ce0d52aa0c2c72439543e23c950eaa7f10dc85d51dd824a4772a9ec0a90fe6212aa9dc1e9251945ae06d809922d554e616381972211520623e8031290154de04c8120aa6b0554a99c4fd0a55176e2ed9174aa630c9410b552f84fa04a41c39413250653caa96c16d0a7554ae27e811caa5311ac85d55279d8e10e475d552588d63b229c2c4fd2709548e02a80312419548615f80752a3f0f64184551d843e46ec186551b84b20c9410f5519827a0524805541582ce50540b153c980724f22a8bc4692085545622c8658aa2700ec9535511807a442c0c192a6aa1f1c3c388803d086154360be811ca04f0a742df825d26d2087c18a9026aa1705240a18f6aaa1312342545507857e061c03750f395ce0142813d303204e0aec15f930107f609941865027a28e01d41838039030e43ca810c49d094236ea80cc0f724e53dbe813856b203d157e2af85772041051680c81451edd5416573889b057e0aec8858479081e00c402a92fb24e6483407c939f275e540e387843095cf098c133889b057e0aec8858479081e50a40188055241a4ebc218870f0b9a2b9aa80c03129ff112c02654fb88fa00c49e554f382da041aa78c031224d53ae18d8317023d539e07080db018d535e2b6858321c5533e038818d254d530640c882f0571526e23e9481832601c2a3fc25f00914c862839320a8a700c4912418988fa062403a5451803e085aa25c58f03b9505604a8120a81b114432d53eb87aa21629f4c6fd06554ec635d86cb0b914c069019300a75f1c440738354a6d31c3c9f44ae7806201545739140a6cf1bd42e452fd8e1622ea97dc0f324e54bbe06d92a6a59f036c07e512d81c644b2282c14b0a094b36013944aa59709f4a604d2fa8a634ba958c02926cd2b8623d8ae0a4fb04949d851bd853a46f252ac12314a930ce8a194ea83531e940d44c1998663062937c36d281900fe01f92fca4cb0a7497d467b87b219ea459c5f11165490636f94809a1f11dc6874ae38de22b8a892c46d224948be23f94148aaf17dc2ab51c78f8a06fa46bc0df11ad18fe31f9240a3331c448e34db18dde4662189c3131b61487e2288658a37b099c2df821f262e08640f481eb0cba1d5c90f80112379487e22485ed265618c28ded1bd009d47e606d81a0a3ab13f40a78528a37f0734a1b51bd837e18da8dcc3d705a1461635f8720a25b037c25d949aa23f1bf42e24d9981ee4b32540ca810ce50c4e1898d989c6305fc1fa81dc9c4b16f436a4e118b36188487c4df18b12149a057c0ed015d0c4e18980609bc3054c90f4313a23e37c41898d999b3201f4712431384f20c44189830f274e0a6c7188de104ea44b4413881303fe00ac708517f82464582896c5af1c21447e0418e24a21b443402592cb0099443601a8033222e45040284db39c5636766ce807d1b6543ee2b484b70a753c5607b92bc9de316fc10c4e3986fe1c82575c187250d2b964098826957302dc0104ab18a2e117a550c4b309e52a7622f8a99882248ba54ac125275d29ee092936894db1bc438e4a598a064faa08bc11725dd28fe24684be8cf7072ca3346758cf6114433a4a25812a0462510c40f00824b3a502c05700a6398a4f3c6ff01864e5a4e3c0bf299d22ce1138663116523a622d845311d2072c2aa49a58db618344bfc3690e2d25961f182d29297197c3b6492788ba114c02a912d05991f763789422875b205c3ee41a98db2184c38b419f833e117432a81a900ae45bc5028a9523f247c20d4c19f08ba06a41d6865b002e08644d2805722de28144938a2512b20e6c4f3492780ae45bc502839513490eb60cf845d0caa067c14e91d5140a0eb451288b7153225644f3839d124e46f44a58757080246e24acc36d11d9252e54a805714f6122493e48ed8df20caa45bc7c706f223821d6c19f053a4754502839313ce1be4a6d8a9907260e5c4f389270662502406288ed09ce29620d4c19f08ba195c0cf845d00ae0c04512865529aa45bc4f383931409067e1d6819f1296289451f897f05aa25941d6819f0352279c4a58a2506b2288417d8a9d138e2a544ac83c5256229b42978aa10e0a1e8445b90fa9443014c00b821d144239e254ec2fb138e019c57594fa9443005c4d2821d144125fe1d68ab123f22a524b2c19f1296289402981ef12ca)))) (q (q (ReplayFast.packedGroup 6 0x4e2c9bb92a6a7175414236843329e2449a9bbc03100aa113490693a708da0aec15f9377265a4e829bbc44d241a096c131826705f65612996c4611b254a9e9d3846d265a4a9c43a532d806201bc0c99505274e11b4a14950108960394996935588c23b2a996c47d098a50a48a6846d25ff112c2308add1d8a4d5475d52a7806201bc23e844d03264e9c236805504ce46f497d9677033a55dc9bb93852c6a008424d83830b4e078c953841708c200ac74852a7a91e218a40ac7f51029449ea93843508863afa0c9c193086600c4893847d27924812893c193086600c4a149127248e01c415d94f12bba43ccae5842d01b64cb2893c193086600c423c91272bb9399619081fe9ca7127472d487588c211a47614193832613c6b23829d2716112cb20889a83274e9c23680311ca6118473f8e591d2213c49238071055e05a40c992e11d8a209c414885f10fa00a423084a10ad243ec20b8ebb0b5a52cc2248adc89e3118427847f98b5a00a425084b729ae105a278d3a708da11f476284791d763a4472c8e7f064204e401480ef094212dc2b480b309e21fe443a4a9da48e53c4224826725fe4da4018942900aa2a7495386550a4a18ec2ca91012ae5394e9d3846d0062559c03881692cfe39e4732927d1ca559fe018807102d2491c15793a708da11847358e7f1cb24774b3ed28325c159eea588050acf304a4742567780620afc03783d90615559e23693a708fa11847358e7f1cb2559c76256758a3e032a54ec7510eb2194454e56738062541c9c89611222d598eb319018a3131afc8c45671806201bc0e5830aacdf099c939566d880216340f04f61826205247b053a1a5f64e82b20c25b2cd259049c882bb0896543c88580db2c3956162269303243e1bd42e486c50b3a56141aa566ba7d223b432e5669853a58449c882bf0576540497d80f90b7e4da41aa5667a996153a036c44f00da0482b32c6290f9d598e133844aacc312ac45d565f806201bc0e58302acbb03cc0254d11896e3442a6bc85b10ca4d1a7d3cfd114f63e527b3c57929ad3d762bd90c6825704ac09b81271eb904ae7d3812b1ecd463e361918e96432c844c38c4896432c8408f8b2510b20eac59a565b806201bc18580db2cb30ddc07e565782420592a9fc4412a7d59565c58b890bf22e32b29c4a5012e032260bcc191a4e348c3008c16aca3019c0834fb1826204f47d853d1a7a2047aaf7c25b24c6087c95e831d2bdd093612c824d06a9593e1a7833d01f95936234900aac97208c970564980fa01e47b45647853a5902b22c0052665590ea0e823506a9590612e85bf2a3a51d2b1ec33d2c7957ce0b495f2ac7f01f403c900ea5ff197432b92ff061a0c1c31d88b7220218c2b1ec33b05a558ee376875ea6c34d94295875126c1551eaa380cd06360d52b1cc35105a537c627b81591be158de1c18274ac6b4e146f083df2c65063e0c78354ac670e3442c863d0ca958c63ab858d0fa158be22c852aabdb03dcaf69430ac5b0f54185562b9a5a5862b14c0950296031ab13c4490855575e07b80512bae0122b12c0f325b54a7e024929f0619588e3a686d4ac431b1c254502f82ee40ba614cc2518521e846075373809a4dcc028561f86fe03f2b0ed611060e0c341eb889728cd55fe2e7957eac374cac39086ef043558661aa960f0616585e1ed8678ac2b099ca56560f857a583aadec31b2b79584e387870b0c695406a829500ac230c5418c8216ac1f0b041aa52efa5de01c2b06c11f2c17026c36a5609971e19145c3560791c21c84378852aa47f556c0088039247d57266f0938527fa5722ad8c3152b61581615792e0ac0747ac3b745db8076176ab00c7c5265557fe57293d6abfb096ca7f55fb829204c47e655f98a12117a85bc441086e42da860c445086e4302afbc6fd272d57d601b842eabe70abca2255f1a6d612f421855ef81da02caaf6d29f257957ae0a48f9cabd316bc2d48fe4abcf006c06655e5828605247cf55e382b24a62af0c0f7252d577e1558306abbb110422284372171576e385870d0fa557669069116abaf00dc22555d583c2036c0ee55d3a6420482ae8c441086e3ccaae7c85926ea1f42a56c449295945de07b9176ab9b08d4a0e55cb807a10aa9bbc15309fa4ddaae4c1532a65558688581832b191236aa684bf0d7e1234ab0558d806256249a6840f2a1e548cac655c78ad22fea90bc46d242d490e22c8499248557161c38272a4471624911534b806256249a555c3829e54aaabbc0932aed54360a784fd2a195706342869721b156fe20981eb004156f618a80ca9bbb37746ef9286ab7718345d855b9846e17aaadbc6f50b9556d6464876cab67056406755b186da0d52ad7c1e903d617b2ad6c47f2acb05f490d521788d655948928461242e558aad5c097095156a62c484f7118d504e1c39412ab3302440968104aaab02440968321020a56643ff80ed2aa9569e018806eab4b19c431855a3864a033aad0d117250e0122acfd07b20ca174483f559d8e221c342a9559b841e033aaccc12d0122076c0f0816907d2041440187ff109e1fcc1df80b10e86126c296559788f210b488585dd030e060cacad287222e0142ac9d1bb04350b3e3de82ceab23279c19686f90a59563e5388a5f099a2abaac6c055081e11e444d910b030e480ca0e82372b174664218558981f6) (q (ReplayFast.packedGroup 6 0x22ac1908cbc99b301b40fe8d850b5619fc9d380310b8e210c7d3910b15ce0afc02492cf06e20ddc922949b0b5619fc4c38cbd19f60e4c66c524580622b9c024910b259e0dfc1bb8fa7057e4e9c2e380e52852492c9da85911aa233ec6b3930b248a1ed480352459aa2070467d4d85a74e039485580e508ca425a421c03108963e9ca63925283fb039442181fd1d1d228e38a8d58910310f46c241fd850607f2402c8051101210e07288a3206a039442148a3850a07f2434c04d229a348a30ac049067a4b3a279c43f26ad07f607281fd1d1e3f7c043903483fb0394012806d0062185492284791136119c72b8eb31cfa581434481e5104e228c40988690b9e10b42188433096615fc07784f30be618040fe52458c2a01b40728031248a3acc73e8eab0d1210f42e888a3228e01bc23e81691b0a3ac2451c2af11465812922c4670c29477645192e08c2b0394922806d006250a402a90991d5a3fec7c18615081e11e4885889b02d20abc15d92e11052200443e8471212647747e0949b09fa425422f863b0bce10c425985690a7518560728ffb00da491484c8025211618540728031228e11f484a806f02d2425c21f8d85896e43ec4359346908b114499b461581ca425c84585d11d5a00c415792e1104e20944098845113211c433490930d0e427430a9347096e4254a4d8d848c2b181c30a93d6850f0a1c1468e8ea48b039454ec465153948f64c981f5134d2a762398eac80db00c4133806d00922a74a8390f3a22e0aeca524a9d80da2a747e3c27900c12a76133803100da01240769245086652b49d380e5153a3e2c81d90912006596c0f282af04e2209c3f988451f8e360e01381391b053f1e002809126663f1a54ec06d04ce52b4922843308ca2a726c1c32101512b3e06f84c4953b03947fd90351f06422c09c8a9d212a15a4237887b21264ed47e04a9d81ca00c423e949b24322b3c7e08169105202441c38801020501b60368a9d01ca11947564acfac0a491a54ec47300d9210e0438fde81b316546ae406d81b201b23fcc4671d6914e60968387083b0794141841c81b3099c06c966e883b524496440d98062541c6c1911680db039403690992006021c75a406da1e600c4072841d1cae39f40778e8f004a099ca5680492cb60abc15d8acf04ce00c420e80492cb60394a568eab1d5a39f42bf9677004a53ec29c92cf01fa3ac42d3807101b258cc036887b1cd11076072802508ce11c481a909301ca3fec7c18137050a1fe4879841c8ff300c40728f831ff603bc0f282672cee0cfc19e83210ff20abc97088270fe6204c05480b303fe024424d85a71f8258cca4d84fd153a023c03647f9806203947c18ffb01de099c8a3889b08fa422c2629095096e210a20ec0e500623e0c7fd82672cee53ec3fc9095211615a425b939b1f82533c20e85a72c660124b2d80fd01b201b2567c33f02720c8414192e1159e209ca4d87f3247a39a2879c43329e12b3e0728eab1cae39f407782671d62131425b8843055e4b8441387f3108a59140544843acee596c18595b1159d00960128e57004e3a3a012c02500463dc229cc7f929f603942338eb11cae3a3c73e8eab0ada12dc20ec1e506420a0c0ff880f104621944218271083a199c29c47f9a216112496790f281cb11ac07287f922b64bfa43dc4b702da54b4094887910f61ff4422964502094e2ea4982fb00c14d5612d93911b070aecb3840e59b0603943fc8461118211ac824532da506040a6c1c46b0ff2360c02f92ff81ca1184ab14d8388d6360a953c47d2791360e6c187f901ca3e9c929816908c211a47ca9011219649f49da8fd0a4a700c4885844b00c20bec026524b9f4e0afc0189253033a112c06d8ae700913e9e018889b00de112c9294d8388d61fe40188267009203b401580e508c211a40309011219609e40f293b51fa23e9c1c38d828ff34494072c46d01ca1fe423093a71d22364c9c8825b053a59cc15d965e98bf169c98147f9806203943fc95052cc648923fcd3a708da50a49aa80e518be099c573934d274e11b4893846115ba1fe472c4c5f81ca317c90d817d248e0abc01593a708da118472c8e6b0506128404892e1064204b46bed24b104d35ee6be8d7b06a9317e9d3846d28524d5423c803101ca317c225805108da4e9c97f82bb00de597c0b4817d039a071495352ff88f2039462f934d0896014407a84c508da4e9c89394290bd64bfa62fc03101ca4e9c2368c5f057601bc969830702d205f40e781c7254f09e4015846110ea3964aaa8e6a98bf4e9c236932d01ca113c01593a708da317c2308e59050639ac0f284a1064204b41c380910162360e98a827498bf00c4a83817d2cde03ec07a9117231e0c6c9f7419385064b82072c193274e11b4953819318be039492393a708da4becb348d82a6ef104c22b865926ce195a29ec7fd10f214f26c2c75702be4f52072d3a708da317c6c2950101ca4a9e12d84611d21039662f8d8501ca09e40f7950104a6098c0188055089a4834ac282bf2a3e01ba6c2cc5f01ca09e41339377060d317e9d3846d032611842788e908ff33aec3fc8ec483270a0c072c193254e491c0188071274e4e2ca82846d291e540422582fb01ca317c2418d84a91f4e9c236826725f611846c2d247057e364c6c8939e9b07491c15f8d851b064e7a953d3a70326) (ReplayFast.packedGroup 6 0x42e31d85a48177038408580bb25b104fe3dc86728277451c1f18070826f04dc0a28e84826f04ec76881371f3904ee09d813f1cb949269b8804ea48b1d5ca025235892a038c04e4c118de21c825fccc1105ee0b945fc4c1197fe0b8460850d588da43526d2c4611b4943ce22691469bb700f423c842c9b8302440f287db0ffe04226dbc7fb2ca209ca6d2c6c9062e0c5470690f31bc602240418d8b1b4a014c8af92010062376c6e0920d1b6e0e1c4eb50f3a74e01b46c590d580fa36926dbd163064236da813c47b2469401614e825d0b7e087a18cc05506320c6c20794b69ff318e43ef4fa781ee12b2732c0f72b7937ce18c83150b7e4ee261fc387187d37b613580489baf14d43354dcb808600826e3c4f70a551b26364808b08c2372a6dfc317062a0bdc6d7c9ef1aff0e4c5064d778ca6172a364cdaf1aee02046e58daf1aee0204364807d1afe4e9c2358dd69b5f01b43644d9f902607e26bbc6c91b3e021c6bb93a71b5e11ac6d24db580a62b626d0c1e51b0f009c7324c57853a096cb084b81858611fc31c86768d93371c7fc8da10d920d0c1a38e131bc64c4c234819d276a37b256cc40f06320c6c96e46c98d9237b41a1833915b2100c6e391e91b0e0c5c7d3920d1bc612744ff839314392b663648ac58d821b4c25446c998ae371c1a18339062a0c6c2c3840b1be61b2407680ef1b6a59d406346c99b0e315c6e38339068e0c5c56280fd270a36fc1f781290d922b4c0ae8ff895a72e041cf8b648d930d141a183390d920c54290851d2a8d2b1618b831507de49245698ad9073a14845624d879b8e47a419c8319068e0c5c18a831b1b42021c6c380311c260084989916113ae557c4ed8387037636fcab888de98af371c62b8ff9810e361a62bcc5722b6118c6f64c5786860ce42018dc723d20c546d08031241a378c90b915f18ae27940e089da9f4f00c46d04e1380aa0d141a18319063600c4010844d0596491a6d0cda10102371a702c47108da424a700d3410eb219726fac5bd265d2a862e78601154210c26e6d3b7015536162cf85e69a371bf436a4563a19e158c86a4a9d88d62a7266cc5bd1a35317e227852a90eb11b443a4ae7871a047a426c1e5109922ae43287ee913b0dc4ac8488188fa4f2a434c7570cb914f60b6853d1529213604883870fb6209ca5a41fd850607f2278c32101220e1ca5a882710521fcc400884d2946360a14dc169278d07f61c394b481cb0da4121406da852039414d8e1500da0a6c07294291c262202036c1fd053601b40729429200a021c4608eb683fb07f414dc4f110d20a6ca87806d04b6039401894ff204e383a434c29b01ca37342788e0f274e21a46c644f1853603942328dfe853701b412d939101ca0a6c07a958d1102584414e8df51c1a01b49c8829b269a03d4ac68acf01ca2204a918e0509e212dc3418a70910301b49c880312a0e4d5488b44f181ca37ea14dc881113a13c4072806d04b60a6ca80938d08a223049328eb489e301b4460889d01ca01b444084f11d690a6eb08829b1b152276232888100da03944608eac9103119c440806d01ca422ca8284f108e64262440c47308e222042f78419273201b2440c06d01ca425c84c91bd212501b603680e51bfe220444e8d8d274e017c15f489d80da03942338dfe910301b40728dff1b9a22046c693a708ca383a440c06d01ca21a60438dfe83fb0394a14909a80db50a4072806d03fa3adc9d390b108ca426a344d67d263107f6a1480e500da119c84d406d80da03940fe8dd91b16456c9d38e0108de38320fec31501ca00c402a8ddb1b6e37ec6ec8d8b274e38349068683064227ba0c8c7690ace12dc29f406d81ca01b4a82819122b607f4846846321150afe23294a883fb01b40c893a722b607f4a8280e5006250a49e282bf11021a2443488aa9103424c246c46f2131064603681fd032254140728eab00da07f40c8806d03fa54140728ff92a0a0394043908a83fb07f4a8280312a0e4064950914104c64c4424641fd88fa4f24a7d833b273d0646072889d1cfa01b40c880e51d5a39f401881fd057e451c037847d02d23ac44408eb310d3099cb3b419180da0394018949b1d620254756805503fa451c037844d02d206440c680212282078c434846321f63abc43c9385104a58da434c279060d1a262f785d1087e1a242258868913b01b4072846708e23fec81a909303ca0a1444e8fc108ce039401881fd228e11f484a84b70ad24e6c219843f29e22b7244ec031293637849c2909502d20e0c13a882910fa43ea15fc03103fa451c23e806f2a0a50b40ce844b04ce4bea0fed50500620aec15f93a104ce4504225965c80db00c40fe950700da4e2c879804890874a0c964406d81ca01b47c184671cad01b6072806d206a119c747406d80da210c0fe8ae70d1211942338463269a03940188eb11d563ad475784790aca544444e83fb0ece1da4b188eb895cf03947568ae71136422a573c031004e0a142399507055e0aec9709117104e204c9878049067e08f457382fb26024f5c62f90ba997b0c8465d406d83fa01b420c844b0062541c886484380da2b720fec84303fa4e9c072903b108603942329034915742ac23790a09087336403681fd1b0a4e9c07280310b8e210c7d390991f16442c57382af0d120124967837106ee0dfc186827923ba))) (q (ReplayFast.packedGroup 6 0xf5408995a90655135e61590ff1ace30b46b242bb84722ae208bc0811d8d044e1ea8371062a0e34361929b057646ac1b883d5071a463c95d84032b822e8c4c381130d760cb451083150d86093439e86cb26ea216408b876513ce2ae411d844d0a5619e4ac28371080611341968315049a519c4f386790bca49944d090e70432187c26b806d0341135e3e6852f0a8e57e4b0894910db2588426684d7147552461dc89aea1cf1f342268315049a0dc410a94cf034214bc2a395f92c2252445318abf155e2a6c4e785130cca191487354918db25884266897714be29a4a4889c0ac4329e44e1897914e252461b494909343100c126862326e50aee1b883d5071a463c35d832d2576100c39e937510b257045d1811728ce1d948d589e705fa08d415d92f51572068422686590a56599c3e585472bf22684b08ca672c0b29dc2668aba934358144d083b9133d268626683b91341581653189af155e144c324805b1da557e6490891d099a24caae0d5a923414e0e14c87491669374e6e98d81028236526e9c149027a374a95dc1cb03a22e8eae083d517464aec4c34ba3889e11549c14b0187aa0e3257bcaf716022e7c29b8bac960314d42998ba295ef2be457b85311601572e39a940eab830dc41ea832d2b531aec1c654439d42020c7214e95ab523a540449442ab533a6c82a807d1e2d1a7634e905f0d06415234ec69d0d0a426aac8c03b00dd563611d91510bc653faac2c5ef0bc955de21284c2aae71d240a384a3173555c61b8832d0dfa53b23b2c1e90ec9559e9bf93e8845b0c548a04229845a08a2ab1c64108bd557e540940297f715a45fd55558e3a450c3768654a97b11fc01880730096013409d80dd2979553612d95d6aa97083c6b74229845200822cec59d0041552636d86050e2d5246332879907a21c5c4648770909707941c392fb07760b746cf884aa88b2e542718bb28e6f1cdc3c2537b84560b4289dc05508fe44ea100c3792c0d07ee0fd93430ea616f432e41fb8cae19642de85b72c45000e100800303f51f9e1c394f303ca5242137d4450fce09ba33fc2b70cfd2fee0b6843f17f643ec43c800526f554b61c38fc497bb2f7467b81af17d12f760e081b117b9549e65c839319ed541e2a3939ca35b1b443658508985f1aeca8345a3803e07b436886cb0b4657e2616c5fd185d2ffe6128c3717fe2f3429a91ac985730aca938c2d0be630c2a93c60d0c02358aa88c6052303460438b4c2b8c2617e43028c2a9fcf54447f385ad2005547e2f89500aa2316a42d58fdeaa0f1b2c2e555058c4a4742a80c661296553eea5994f18cbe4402214d199004210a407484c4a9af1994309918125b952e639694b78cca52ce3b686ad295322a446754a58cc61ab445388911172174c3598716a947261c1ee962c8b4308cc2d081eca927183c0fa8fe4a707261c1c680950a0e4e0aa47c17705624a0aa16c1850316499a712ce250ca941de1ec8404a0c341842309076a85310dca1a5109858e44229a0c491091e047a941c107250609ba999c891114d4606a1e86aca2fb088c16e82489adf0dbc4764c9d84564cca633c3d9039e0682632c20f29b52f4e1da83a319392f468c0917c979f2f3c6328bd10a6e31ba5e7cc67179e14c45e94c678a6614d46334ca5872a0ebc1d38ca49a07176c6b793411a01176e3b38d0284a309442ed53ef8d3a57029eac69d2a914f4e34e954a8af3071caaf455f8af2157a87ec31921f94f2e13d94b8821716ec08553ab812a4eaa1aec6eb06b90afe23082be9c0b119c70253c9831656a29dcc0332a994e2614e947483530da40d440e381c64e226e7c6c91b9d388e6d28e22a707015c9c15169abb645a2061c0952756030a93ec16b24f94ede0bb8565083d4e7e64d806717dd4e6e01b93d2a7330984a565391806e44626fad15f242d177e2db8df4821707ac2ef810aa71b1d5ca8a93369a870a8432b4d3f88a21952678cd3f271a33c43d68d42a71b1e4c3d08cee9a7f34f467687971a7d1a5e34b90ab21661a8482e46978d2e416c34990608d2f1a6c34b90ae8cff4b1c961867f0ba219a29c5c55d02ee107a206c4a1093a10347be4e539f6e41640bb8f16881b394c03d840ca6af003c0264d2f82760b2a562cd2f158a499a729c4a11ca54d561eb83e303bd4d269a08d6f1aeb4d046ba4d039a0635bc9a093489a071e643d087931a0535d63d68d74a6831ecc3ce9340a6931e643c88cfea6831ea46b9533387c64eba369c3470da61302639c2ff06ea561a638ceab005e38f256fcadf0b5216b474b4c5d98e231742ff8c72a1f74ccc43590faa66f1d5c9a45311a7621952985c037085a384402652ff830250da97dc38704e621241dd52f9846616842f4441f896e4be420f52418142490296ec61327654b6606f8425271217a4022823300414a861bc86ef24a71f2c390524b83ae519c20483d7060d0d761ae80a506451ade38385990d6d3b8e14882952051030e25580952a9e015c6978ac522a64a6c77180c301e60d5493381e90436008437d8a989dc712ac04a8ae7a2a64d3c254848f15cd34be35c96209893050c7714b6597862efc3cd8ba696b731246978b5b16a20e545a94b5b874e0e6c5b24145828a2d6a7cecf9d249633d43d08d60a4971e7c3db8d049f3b1ecc3d8879919f1037606d80dd00e105161cd83b316d5) (q (ReplayFast.packedGroup 6 0xdc54695dd15e301b459e8af308da30c2546cfc520023caca968af08d8b0dc41968c3523420cac4f3863519ba096c3628a8c9acb57d421584770b991b161b8832b04b60cb405b85c50d8a56fc18382352c3918d61b88d6b04b6359431a8d6d98ee0c1a6b5c721116e1f2c2964d6584b6584c18a821526e618dc1fb872099bb337461a4d259a4a59e47384d25826204f47d74d1d8e161c343e64cdd86e20cac14e806d04b60c1c88d83d7046a519c92282d2986b0dc41958c3528ce0f5c66e8d1d1a49358e20795dd123135462df86369a4b044c8d0946706e20cb419592f517fa4cac66e83db045235446928d37215e085431b4d258ec234926a8c76102264684a338371065a0cac97a8bfd265633741eb83db045235442cb8b649aa34cac97a8307042a18dc6a5c46d1dbd34de3b08d1f1a4b3484691c7470e8a428a690cbc1178a1e645e44d1f8ec2429485993831d712d965b28d1f0f561e4c5d64d1f978a1ec45d54d1d853a0c1a5c2d2430cf12e0e5c18b8f0a1a2e1266fcfaf1d0a30661c38c1899bb0dc412d832a99b710545cc8b3f172e2e745b484870f3252e261ac3710656096c1b891a1065608a461a96131baa01b497a8dad18eb01e46cb4c3586e20c541fb9373065930c60338e4698370e1c578c16b15e130661448b22965f4bd459742298bde53741144b2f9cc6047c5978c17889e544a593cb8f16ce0e8c5934c09986a305c60c85ff0c2e30c2603c5e30c7211dc3b2867897772eec6038b150bf22c5a603c61328752eee58c8bbf0bfa2eea5fbc3d91855284e07b8e62936347d44d88a13074224d25c4cb890bfe185c58a4bf5847200dc2f44b89961618045c44bb98a56165a4d0c4990e821b523b2c70d07b656c2307c371065a1ae418a867b112e07a4ab842298c1e26843b2822917720c1c10a837109ae08240cf8c1317ea08e46038ab917ee0cb2603c9810c262a5a5fbc229064e1afc30789a10eca2ee418382151826135c4f38ce103ae55dc60d86131a6e352c2648d5097632ec43098b1297eb1c3c11485ef06e256c41fa804501fa2fce05b95bf1572103c2f44bb98eca268408982fd18ee135c37e91a117e6184c3008cdd18ea0e845dc4bf397ea17e458a8bf30742301a5facb1718120e845fa476593421d9463b84d70dfa46845fb4c7787ae1c3c11b95b097ef1d9417e89a10bde044c1b8831519b6337c63b8bf70bfa31e266fcd1d1a3e17f45dd83a119bd347e5df83a119c5347658c83a11815336e387960f228930d660b8c191ada180c61a4765934230343b2830698572cbc0cc4bfd87b20fd45128e62960f2e3458c860317751d964d0860f0452082410a819f15362ecc60987650c1e044c66d91bb074a35aa41fc1d1107d268612d82288c1f08a412d860e911322246158d250c0a348a307cb070c1e08a45fe82090e7a26843b2c04515711cf62d387650e7926864d08ce186e203f266bcc971e02021c7934c9780f2475a630ce7d1d5a020471e4c2d9d9202047244bfd8452169c10c81e913422ff4a33834d2c39303605f9104980b39cc0948e8697fb169c18a88970e1e135a583c5a718252a36931911a950b2a145468e4f026a396a546c12d15192a160a18f6094e70dc418a832d0d72445c0f494ec934307440e583f50c1e169c114811306e2135c38795b103d208e44d0844d089e0aec010811d14c30cb435f809c934308a42d384d707ea1c3cad88237060e0a7411c81cb03d2304c4f381d125ea10040eb860f0bde0dc407b958d065a46ec44e86bf0d761af43c385e51442109404e904d13422bdc53090a921d2438cab98fa094c32d94343869f21a526864d08a5588da05240a18f84934325d476985a91d5d25d60a38e5908ca397a307c5a70452279c1b8800d002e014c22d89c7084e086414e82fd09ae1c3c307832d23761aec2958a0503ae0fd42008a552b6256343c38ab52bca3b5a307c70f138e117422d8453045217bc4f38371062a0c9c07b8a050a4e14ac3e494670eba0d2436596190bcd08a61b893e929b6183c26b860f045252c405f837127d2067c19586b929b60c54180966b22820f641fa80471859183e4f38959045252c405f845b0a560dc49f4819f08ba114c19586bd0d7e536c2f783150c1e0bfc888961721f1183e05f89e7084e28140eb89750c1a183c5428a6114961324abb8a72884f24c430688fe84530dc419586bd0d7252c405f895929b64fa42f78113045256c41ec83d707ea303413c89a1084e2c1c5fe8cd707422eba5fecc610c0230141368bfc98c3336c1368c9693430dc419586bd296202fca6d93e90bde2684b358047185a317662e8c611ac618446b24c618bfe17ec6b34c5d9a4234742fc8d1e985b3f9c4448c2b2caa069c5ef4c2b8c0e182c6b64c0d86e20cac35e94db27d252c42f78c0d0602011c63089a118ba22243058c769343010c2f4840f13413036a58837106561af4a6d93e90bde135c213c5e9081e304c21389a18b422ae2114d4b106e24fa4a6d80b7062a0cac35c86bd134208a415d84d697472eec2fb8b18960f2e8c1d183b9160e18345b84ba397460e8458d860d17892e8e67085f718192cbe9e8811894772ed45b683a3165d0aee11982ba93430d248a084d7003e004c20785ef046e56342f247658c1a18144c2473d93122abc3048a9a8a8f4584aef411386e2) (ReplayFast.packedGroup 6 0x169449a932b105e24e426f8c30973f279c02e80750b4a458449a867b265620bc5d083710c1e0c9c60b892317522e4c57c84cd173e1c441168b4300ce241a597c82f0b4a017449a932b175224c41b889e70c1e0c9c60b879f0f562f1c5e283db059e500c3979467165e4c5c6f8875a98632e5c3d885a500ba279c5cb8489180908b605b82fd07ae08b2602c0751fa92e864f3811300ba169449a932b105e2da61c3893996d22dc426f8b6a905f24d4995867b06e2279c02e85a50c1e0c9c60b81ef22c201d431a822905aa044c0eb804528ce011c1e083db07ae20bc6188ab8920f01b471a846d1de920be49888ff1272241c8f983690446092c40c882f05721994496493586e2279c02e85a50c1e0c9c60b81ef016e458403a863504520b540898401008e01145d08c050f9230c401088ff125a24d41b481a9234e092a618c209041a07a4b0e93690a0e31d466f4c058c1e2e841b889e700ba16941938c170c6a10040228113016e01b45fb804704520c545fe8ab92ace07a43b288970e22567457b8c0497fb246c26f8922974318d41b88047008a2ff44f3805d0b4a0c9c60b8c3117412ff618a870b29ba18a444b862303d22ff42dc4ba186e20c9c60b8315173224c45d48ab9099207a45d08711112d30c631a80450b4a017408987cb0f9224c45b88bc51572082460dc3a31665305e48e94cb12421334264893324a62492578caf11d0930169b48e2e97fb0bf411d4b2f86e218d430780b7008a559a539c8910ba5183e03a8371065a1afc04e86fd0de61ae431a85a5296201744f38315008e011407e83f514e6445c17e820922ea55dcafc8021123624c4266891e8b4b01d40e880bf02be2304a584075822601d405b80bf144a072c0368bf680eb0dc403a80fc822f04dcb1f81168a0f01b4723846d1e5504de783963f1d0901d61b8832d0de61aec35f91bb00ba044c0eb83f50396074420095c3283e1e2487a8af716ca438c23490a880bb08a40898371062a048c03a8507165e01742d294b1065a183c4e381370d721bf41fa824d0e5516965978123022628949c281cb0b49017603a812300b92cbe03a812300ba2cba116c3712b6208b4ae68306967b39c409a8ed0965f08a42838d2503ae2c2c07b8d249617048c44e8a8495e704f40988fa494ab392c0408e88938f0dc4579472b944a046499394b08b7307a410c450784ce048c31a811306e2141c37e93e9041a18a42df832d0b721b0c386872b138e1d8c3e6867b144a4bd4509ca1308da05247014a1386a20d346ca81351af5271e1b882670a0e4fa410686fd065a16e439580b7138e048c31a89e7140a01149bf4a0588aa149a395c34d138e048c31a89e703ae0114a3392f515721f246e984550a5516e61b882670a0e1bf419693e90b72083403a89c70246279c18a872b25160c1c1eb95b1046a2ae454c85270a561d3c92549759f623012395c37104ce141c37e832d27d202dc03a812302260dc418a830707ae56c407b8b2e8a0f01d418a93690a0e18c4a6d8219265607a444b45079ada01d6091850703ae1cac03a80f711391cae97a80f7296101d608982fd0a0e0fd40e584011616048cae1811d144a507c227845924ee52c403a91610cf20a7452a872b028e3b0c7218ed51d9e3b5c76986990ed24e7a395c9751cb5141e09189e70a0e1cac8b08e630a561154283872b0602271c09186350452279c1b883150a5a13dc02280fd22c22ae405b8d250412559c9b494db0b2a284c318472b8246279ca9985a586e203f4091811306e20c5405b916117fa374c39595b08a0f048c08983710df223b48dd829d016e16949c2811f0a0e1d8a2d2c12306e223b497a8209140a0a7410a91bb0df20c044e3822913ce0c546928e6326d2149c9f984550e664a2c3ae85a514270aec44b4a05a376271c31a80450f922ae433d9467089a1154a6583db0ab216524e3c1230c6a08a408989e706e2015400a845300a6015c22d89c729aa284c0eb8bf7140a349429586f911da471c3e48215053a519c2ca86310eba0f6c2ac86cd2aed284e02b805308b6279c09185271cc603dc02b80531509271e09181131362279c31a845b00ae014c8dd89c70f92011c92549c78246149c50946358c6a271c0068113223601344ac830113612c2e07b8a8495e3391c60d8e7090ef04c40a48fd88e57289408f81cb182e2fda31ac2290226279c18a86350d721b5c37c86f30dfa2cf4a5880b7017e30c49c2915b186a1cac5df8b8b09c62e5a395d15b0e560c0432e8b2714761d2c20a8487206a3ab484c8295287d1d2e5948b6907462e6a395d15b0a5a075c28586370e56121c57890968e572c2c5c68b67171e58240d487a50e5621dc3a54c358a5a075c69282670c6d30c631a8b3d296202fc35c8315286230c459e94b1017e02dc31a86fd0de61be435c82290226279c18a8cdb07ee30d266dd46719b60c0431b916128ce0f6c5fe8b6515e242ba66dc3d707b60f0416a865d00ba2ff469b8b2719b628ea618cb3d296218d435c831503ae30d41fb859695e301b45fb8a251a4a30d41eb8c3115e130d68a0937298630b541e083db19b6511259ed11b06e218d435c832701fa0fd401a95b095e722740eb80fc8c6b18d41b886c581ee0cb231ac371065a30d40899385016e4684195822913ce01b497a8bf70c6a349436282fd2236))))) (q (q (q (ReplayFast.packedGroup 6 0x18c20bac175243a4e645e64a658cca506251dcb6b18622eb24d8c1b109be2bd2114c05d00ea08a48dd48e983ae1f24204418992ea1cac606824100ea46ec02e8ba903121e3c114c0f7081106264ba89390e5630341208765178e044c5b8872d00d62d2c03a83c103122bfc5df4189831209f459941899696279caa582dd163205be26f8b0c80eb01d43b2816f00ba08a40c444dd973a2e6a0c4c0750e56303412089e702de14b44ba893907b201ac3b2805d06e203f41fc8188845303dc3e6840882eb14bc5678af680eb05bc1b8807527861cac606824112ea24e41ec834d0eca017408989e7062a1bcca6d832d0412083c390920f29ba52b41148acf15ee05d2114c3d9069a23a42a989a128ca0114368849328de18ca0bac52d02ea405c767808520f105d60ba89a1006201145c190b71d2905d6532892282df0dc403a93c30e563034120897512720f641e0806b0eca017408989e703ae10243c787cb045205bc59f8aef169e2d2c5a28b490dce26c4582897f116a47aca7a940b0a5e14dc32f866116822d1c87a8acf0da2109431b85e682df0dc44f383c1278608a40ba8b6d15f62edc5ca8bb318ba05bc5899445008e2e1a0bac37113ce0f049e182290dc213745df8b6f15fa2f0c0b789b1162d05be188870304460da44bf88b523d62104a7a940b02de05d41598fa289bb0dc44f383c1278608a437084dd178e26c458e822306d225fc16f91b49363083c15144dd8c8a19948f188cf11520b94354422996e62f245a68b9b176a2f045e2872d0dce19943b688cd117225fc2718b1b008e2e3a03ac72b181a09044ba806b0eca017408982290b4e2c7c26e807503ae102432e878f136228ec32582891d4d28ee59b8b310cca478c32294a90d5101d64f3874b163e14b403a89b10a1a3a8460c8fbc93632dcc1368b3489bb044c03589750e5630341208b1f05b6044c4ba872b181a09040358b1f05ca2cc2114c72b181a09044ba89390226279c51d874b09ba075c1fc80752656137c11444dd82260dc49f486fd065a08344f389750e563034120874b00ba10244d887cb00ea1374a6e8629164d26c64f3811312ea1cac60682410e9626c449c834d0eca2684114804509c62c9a58fcb39169a0e8c58f4c5d8dba1b8c5e2424183a20902606cc0d22c130d61b48223048d30c63968bad16862e4c5d48ba716221b7433295b51713184c4bf4aff8cca1224a59499196e22bfc60b81b1132106265c48189173b2f1426f8baa83134cac0c48bad16862ea43c8906105ca2e9a0c4c4df0a1a2bfc5e38c170f2a14d47a5818921c52e265c98b3f17362e743ca906105ca2e5a583cb89160d306e0338c04982f2bfc0338b4a907f02fc0b0472b92720f6408983710e56116441f811c979b2f3460b4c059e3a118c78d4bcd979a01fc041900e979b3cf40458f068e570dc441f872a979730145e682e51795305e7f98f21010241c2602c2dd05ea2f525d2d00d1fe2020c7824a8d97522e943068b108e57044c49c83d9023a0dc4512832d0dfa1bcc4f384fd237625d43b2805d0caa03f40eb83f916ca45841548a3b0e961cac68f8415008e2c9a4bac93907b2044c1b88123151a075c4ba8a2501f922264448c5c92eb0dc44f3805d0eca01ac54681d708121f248bf81231cc658bc62f867912ea4c345fbd3c30cb12a36091893907b201ac3b2805d0226279c546840917ee28948bf8e630a5a4fcc95487570cf225d615489750516305c60d8c051cce04f47d14c1b9cea04f47d94c17851604a40988e7b1d123016342922097fb159490549a1864e02dc18a8ab92b7e115422b94cb13412fde5468ce095e32bc45d0d4431d852a3649c83d900d6017408983f901ee048c8b08a8c96d32da45cf92791742020c7c84ba1a4f204b40418fcc973f3df40968fbc96d32cbc93c8083028e04d47ac4b2f828e04d47af4a8d824622744f38b0b02320474a0f800f089e4c8c5b48149151a2cbc0a38e32965f051c72b8e61093a15cc5974b6995e2396c7678ea11dae3abc72184a10ace2cbe1588c8e95e32bc403d81431ef92bc60a18eec951b051c72a4a619efa050c7504a13829204d4733493986e2017420195b10d721b12035c76500ba044c4f3837107ae31dc20195b103ae072c0e887110d721c2cace832d144a24e416482cb00d629845098af716d23712509d161142529869f9867292730dc402e83d70806072c49ac2c926f20b2a417c37129620cac55c86bd03d918d60e5860f87b206722d2c3d7046a56c22a3c371016e2982116cbfd126108a65b88c1b178901d65b58bab07462cb202ec371105e0cac35f86b90c1e279c9f4895929b602dc2d2916100ea017431a822902260c541168401112e01b4023804517ee24d4a56863128ca31dc11995f90a8e2ae422e8654926b01b4546846d15e1010602084772af108b633d8371105e0cac35f89e712b2536c2d2916100ba18d4114822d1272241c49a83f5008e2e7ca569465165e16546e38596973f352c8574935926a183a597caf70aa63b6423690a89273183c1ed893581ee519a483cd210f4a1e445e1422d86e220bc19586b929b6183c2d2805d126624c41168b4b00ba169441794db0cf62bfc033811316e2458403a8387120d20be49a8ba10b4a279c089805d265620bc5df8b2f173e1224602893897432e7c4f3811300ba) (q (ReplayFast.packedGroup 6 0x2c6e58d8dd913612c6e53093a71c462c6c2328dfa963729849d3846b1c4526c66c889b11b492c562368d90961736446da8e16960b203c0fc42a78c860a9a57fc5db2692341a57ec1cf00e12bee6d28e1e95eb369470b4af18db230d43c88aef904222fc4bf4a89862a0c6c89c4a619bd228ee2328da4938f36440428dce9343011c45d49919c4626444d089c721aa26c62358d8a934301b44d04991a88e264404489b0938f37646c849b1a42e37ea4d0d2171bc5264690b8d8a92eb0ac46d445478cee1e1a0b7c54702dd24e60408e3a924f249c72896491dc9249e4938e3301023962493d649010e3baa48cc7411531245e32c85ca91db3d0c72680871e15231e4638e9304f63a82463c27f050a40b2420c3db0f1104be7348eaf025e395a2a3c5471b9202246e8482f87b20f5cad34765811242623a5c1f31fc91cae90b8ae88d8b3fcc83880871d49175690b905c8b733a3478680791fb9017602e8ea11d02022c761405d80ba3fbc044900a8a8f02140438dea88bb1174a50451188da335a26ec0871e01109e1eb941c879b0a045e842bba24e3aca120c27f17a108a612785b88313498c026416f9b0236240458d9282273a0476180811c8501d672d8f9101123df202ec08500b901ae043808900fa3bfa02ec08720d9010e1b8805d00860d24201806b01ee093ca58406b86e201740218349080605bc1b8805d00860d24201818906e201740218349080607440eb89e70a5a044c03a824100d6335426f8ce680d701ac1b8805d00860d2420181d10396044c28982bb181608a417a8ce2857701ac1b8805d00860d2420181d702260aec26f8c028577144c1b8805d00860d2420181d10396075c08984df04520bd46684229845203fc07b8b9e848301ac1d2831100ea0dc402e8043069210143c784030396075c11082411abe309c5458be915121c0c36e8369079a109c15d8d570c0225fc45a88bd111a210440f80d71a92137419581ef048d137635f86fd0986354c20c85d4884f0da41b894b1065a07bc37e8d530c1a269445e881f048d090603a837100ba010c1a484030396090426f8bf0848301ac03a810100ba0dc40218349080603dc089805d06e2010c1a48403039607440eb89e70a5a143ca5882411616457c7e1921716d109062878119023a003c227807122c22bc2114cfbd144a4584530407580d60dc402e8043069210143c7840303a2072c0eb82210226279c03a8d351a82333c5f18c2102020da41d08c63278634e430689a5117a207c69e848905ea090c0f794b1144a3eea03ac37100ba010c1a4840303a2075c4f3852d00d6044c03a83a5199501d6035805d0226279c03a8511074a09046664075874a3002035c37100ba010c1a484050f1e100c0e881d70226279c035822900ea1d0c2138b9317322c3436c897f117a22a45cb82f509121abc3a5864527862e52213c37100ba010c1a4840303a2075c4f380750e8614b4114806b080a1e3c62e842704422ea45d38b1117120bd41b491b4884f143426f8bbf1632090624482f520d901d6114837100ba010c1a4840303a2075c4f38075172e2efc26f8ba680eb08a4035837100ba010c1a4840303a2075c202835113ce09042a384dd11da46ec3de81e900ea109c55c85a5167e2d0c26f8b4a89bb279c26e454786e201740218349080607444f38c770a8e2d32120c3710692100c0e881d713ce090426e854783a2075c8dd822d0576109e48e892509be24ca120c3710692100c202878f03a2075c110816f178a2c6c5d58bbd06d20b7424494a484530dc402e80430692100c0c4c6f30d8901d61a4800d124e45d2035c5ef29ba01ac1b8805d00860d2420181d10396075c4f3818918ee564403a816f81ee46ea03aca8d0a5a109c114816e80d70dc402e80430692100c37e86c4808701d42f794dd00ea1cac60682410a8e25d402e806b0bde0dc41358043008e084c102867d0da2182c499893100411b46494819f004119f648b8919004108a63068bb5168a2bec5ca850d00ce08a2213cb99178a2d2c60b8b190a1a08a616e8f1c831306245d18bb28313062458985f316290626300860d175d05d6226867c80d701d43958c0d048225d4035837103121bf40ba93e8831325d43958c0d048201d45dd85ef06e2304c213818906561af402285e9081e20ba0c4c9750e5630341208075084e304c5dd85ef12720f64035876506e2062419689c70d7a179c2f48477084a19e422c855901fa075c1fc9209151906260c480750bde1cac2a38939069a01ac3b2811313ce01141144427884e067a114c327062a2684adf801f25f2173496c84231709062603a872b181a09044ba806b00ba279c1b886f911da46ec474817504522a344f3805d12ea1cac606824100ea0dc447691bb11d201ac37c8175045208b40c442298bde08140218047111208b45f9418980d624e44ba872b0a8e303412080750df20dc447691bb00ba23a40ba8c13177617bc1ec876502260114adf806f17e603dc00f899125b22ec42a986050c1a2ffa0bac5ef04262eec8b8859b0bce301c8ce407586e201d437c81750f8e1c820bac05d00ea23a43958c0d048225d449c83d9069a01ac3b28113062a0624114920f0f1e0dc447686f913ce05d4ad383c1179a0984a568a3b13622e942a984c30d9a1b4424988c70a4e17b43b18acf8b7e) (ReplayFast.packedGroup 6 0x4dd48fa8383052a0eec1908e0517e2119c7c14bf19d0a4dd48fa845502b214a45f88201255346744975293889a0b5458d841308ae006493cd27b1c09494e7428393141a1e843d98a1729ca2842925c7a10f6627d4a7289f0a487479c55b879d155d48864f287a313e948764da89ad0f3226ba2bdc57b1445479e8f387a10f662afa905c79913a547d68fa87a10f5a2b028facab70f2e2aca8f9d1132829479e51c87991461475e8eb8a350f4a28c28ebc7b30f5a2aea8e7c7b3150d46ce1bc8406a33b46743d287ad12660754518519d926e2aec0ea87b3146944e6a8089a8a1ff4ddc39794849aa70dd46a950e988aa1134a658558a1bf17bc20990e9130618243098a9321be2a9a874c4130bf217f42f8898921be2602873c5f90bfa2622871c457089a19dc55382fb0c26260a86fc6ef15593d0e02480670cf6257a798c22f0bd93a167988e8511da3d0a7abc6f9043523b67ab88ed00da418404580891d153d5e03e80811d153d0e7988e851d9a4054042807920c201b44764f319e623d0c86f846b1ead3d0e7988e85202a3d5c009844d22c24e9c86a906107d601fc7a18071021a27e47ea93b51f6543569d38408a19f27e448a8f0b073a552c4ed4bf188aa007448a83b717e228d285bc6ff066140964ed839f13f1401e28f80c109553f9e54b89810c262a6a7abd09d1e633f9c83093a71fce41847428f311eae11ac8124f57810201b42358f569e63401c040806d1e6142ce857899b0736276a857c3950726264a854d0a9132e0ed450a50a987360e7c4d94fe79d0a022c23090069f6300240fc4e859d0a3f9c7d890611d0a01b4798807d21393a162308e849f8b113422b8d2d0826004c20794ff256a47447e250a585f619da800c3691aad3fce37f84ac9f8b19dc17d93769d0b3f142368ecc9097115435d8e8484e70e1c0f2884b05e20b840fc8273101d3f6603d8f429f633ec47ec8fe7a13a3ae402f846321493f662308ecd1f8b017c7d9c469219d3ec6236808921393ebe1c98a149f53295c7d18a629f4b004ca5d4fa38822103c27684d311ca51945294fa18dea17127cfd33b274650d27cdc4cd09ce239a7b0c0132556007407b8f15267d3d6624e891c9e9701ec8304f0b922a27e41d28a349e1311f402a85012ac53c1e079803e9dff08240104ee5806e00cc2614edf806e589a089cec31d02044c045806d1d413b6667982e119252dce34c868d21112d7e5af8b5d0f4a2d82569cad307260eac5b94ed380ae13f49ae4e5f9cbe4ec2753c58922ed3a16366875125cd39d618d945e9ce716fc56d487b8ad221ea738c0cf2b56031a72fc5bf15b90c6e18d809b2909395619e832d291105ee0bd95369ca33e7c2b58f9a9c9f1a7c8304133828604cc7c24d959b2a04f40a081391cb5390e62e91710ce531f63e38b6c98f312847c84c6b98f231f4637879918d538ce82f8e2f85623cba63ec79f0f6231f263ccc7918f61e6c6344e1f869217a45404e178b9a4c1c10d459d882616722cfc5e90bd6167c3c1847b0cf1380ea6d80ca955b172414e85c48c17067c30586070c0a292a305ca470c162ab26f4c0df2aed37568f694e098430dec6104dc78e5e1bb43dc875c9b8b0f4417294b69b6b148c97b4dad86be55226cad50b1ca2051c7404d8b8e6a1d8a146c28d202135ee4e887a9139d35b6a98801b2a9d35ae12f805122420dc410b4d57aaba092a04cc057006602621b3c61f2929091e1b38247107a0d726a9c3d705fe102a6a5c3790e4135260d880671e05350607e834b080d34e61ea8d149a6f194c9494d258a4625ea690c2e1078a0fca68fc3750602101268ac1d12459341e1ba83010805339e1b6840299c30f5c17e840299bb083c1954cdb86ca0fcc8d9954899af198c45993330d59333e112824899974dac2184c8f8de22db226cd15909b131d605380a311bd23664a9896109b62362631d1cf028639f40928e6898bf0db420240f181e2010a62ec673046e19e261fd3b128011ace97c85e90826008231ac6390ce516d606d86348b6716cc35985b4986b0ac482d4c31805657fc9e548c580562f1a1e6c3cd048309044628e96984f177c89d4c2184562d2a5d7cbaf2c5d30666ac8d5b0f5233ca60bd33719b24f82575c18315d5304e19f833b0341303606d83e72221302e326845e8bbf13e422d844f0bbd301e201922d12a9300e1b68375043530065f98f0297ff0eac4f74bf388c23c025f8d03922dd2f8e37b84a897a338e40274bc98e9a1d4c54c4b9384f62e4a576caed07162c8a5e3c5ad27ad152e2a59476978b02fca584bc187b206825dec0370892013a5ddc7c10f0d2ede8f38efe976b400c5da92171e112ed6041901097632ec45e387a317512ec63ce87b517592ebe22c936527252e8e09d819c973f592c4074b9d8ba22e4e15991dc970f3e942308fa8970b513407e4b83a98e01c25b8d21700d500e68a38039060e54841264b0996120bd41788b7c96132c5c17b8b0896db0de438f4b4f86f21f2c6084b4d87c64bb25a5c3e32aa12d263788e38968f1bcca6f410d821a0e2a197c6f306e60cba074c0e91a292d16180840896831ba40fa9469048d2cfe39b91c30cb12cde0b180c8966b2cd401a80332b292cd6025804d04ae445a599cda51bf52c9e32a829d0b912c7e28e84a8963b0c5c18a8283064230fa51dca3b1bf5))) (q (ReplayFast.packedGroup 6 0x5d474290df0702416c7048e0b07da11342098457003249ec8d7871f145a28c434791e70f6242b43978a231c3e1e2497b8545143a43ce2668a1e8e3f437c1c0905b1d0a115c22a844d003a561c202867707b20f5485681210d1e54b45064175986a437c1c0905b1d0a115c38f86590caa475c879834921fe05d2879c381080938be00990f282eb260c009844d07ae0f6c1ec896b131a05d403b86671c5d4d263d28988986b104c20791d10bd208dc4b590df0702004c2268c35228e3caa8aec33d22b94cee209840f145247444b853338826103c54991d113014c8e2a284bea1cf2a9c3028a92a1bf0e04742932321bd387e22b8413089a103c70f50df8bde439c1c08413081e2a948e885e9067a0d2438f873d21be101451650e79d0a0e0487393238d421a7c82a50ff842209aa873ce8521fe4c8c38a8aae9c0f439c7038aaea64717bc38f921506f228b42fe8970a1ff17bc22b955521fd4bd62f885f7130943fe86f85f30be22aba86fc3e907023a1486f90fea42b0df438f50ff8bde104455791d715361a848f386531bc6379487f50df8e2a3a127b8c70d1dc71cbc54c4e5f814a3dc26fbc0611af73b8c74d828f1d1d2c9e6bd89bc8c3b103c82f85d120a515de37785c887030b542bb83811636103c20985e51d0a115c00c844d1bee187432b931d0caa0a7c72f8b2721be2a5c2f985f7155e46444c250df8be2437c2fc91911535397e22b82d50aee0e0458d861d0cae19547428413081e17945528a931cbe42b434690969cbf437c3029191154d187622b8e850aee0e0490a865926ee37dc20894850c3a397a6fbc40f082617946fb8e0b1c2a17443438aa49cbf15dc7428381242a4ddc72f801f115e492e6d882169cbf115c74285770702485432c8735081e104c2f28455003a487472f91e72546492c55f8a170f6217e454790ad07420e6ca968663127627d409089d307c649ba925c7992496284417f826d139d4a8e55387991555492e3cc8661131217f48564e5f9d0a15dc1c09215243a115c32c8735081e104c2f28aaf154a2adc506879d145a09b44e682ff130a01843008e5ea42b103c20985e5155a194c37791d724a60c0496c861717e2437c5578aa51c0f18044c24bf1a15a0adc7954617939a273c3d289d0870315dc7428457089a103c69692150c2e38241c08bf11c8618748eb83db1c0d2fc62bb92150c2e382422684571a5a104c00c8657263a0a7c593d0a108e23aca1c0c577242a185c704844d08ae34b474284130032103c19e85e90cee19cc59392530c3a49ec37c8657262e0bf417d8fe507022fc4925832101f23e22929c4570cb20bf48eb4b2788ae104c54c872f164e196290ac4572aa91c7e22b91af0e3e1bbc32a4fc586721b0438f4617889a115c30b85cf0cee4a8c33993751f8a17f42fc898914220bec8e489af072a28c27e2c44d0c2e173c22b867326ea4a8c33b8aaf141a18044c282fb239226b41ca8a2c8c2f103c742857705aa2c6c30b869f089a115c6968fc5242a18747215215889a0b5458d841308ae34b400c927b0cae0a7c871ce051d593f16742857705aa2c6c30b84570826113420786590caa475c8718e430bd20f6c19e8e079f8a101a30bc413081e2abc55291d1130a185c3c0c44b1491187622b84130032113493d872f2361141e03e85068aef3a1422b8455089a15dc1a0834d0e161c346ff8d2d1c2a1a3455b8aaf0ed21e6c3ce8e07150628b490a81cf080d15de3c08577274e3ab22bbc78108ae499474280130c3a0a7c2bb865524a64bd417e830125b2273471e80670102257c73e81cb00914bd655991d7145a536c5ff52538026494c8eb86290c560132929c68d1d6e115c009844d05fa0c0433b91f38c3e01322bbc7811d0a187414f845724ca3a3c16a8b1b0826007c00c8013089a49ec3298eaf0aee2fc43468eb723e60bf418092d9279e454471e83db010239f488b8048a3e73a3c22b844d24f2492c1908e5723e619e498d82fb24a625c40fa8a26a3e7115400e872f26ea4bdc92980cb019a288c0e991f2a4f33a148cf94db0e5e479a925ce852496276a5f8ce85152e2fc45169279155e1e7455b872f26ea467c92989eea4f3536c37689ef15321cd49294bf1860225644c281f513dd187616a8b1b08ae499420886570cb2473439a861d135a28341ca839b145a25644f7461d88ae19642088657239a1cbc932844d0d1a2fc431a861d17a201841418e8e97e34e9c75b478188ae49943c0903508ae499403e806d1e1d1e0616a8b1b08ae104c00c844d24f21e025e8c4570822195c90e872f23991e065f882d51636115c20886550b7a47343c08e850026099c90391d70c522f42903c267002601241bb8d408f033a1422a8411002611342078267240e4a4c2ca91d700925194a33867b0f0215628d9cab313de0e7c1d58a0d145a0f548d951d7a3ae2acc55787a914594b66009844d05fa451a903c629240e1c82949d2bb150e2a2c3d28a8297e3016416a8b1b08ae3a1422a84110026007494986550b7a47345f892ab04ce012439080f7095a4b64973811f02664bb649b892f0f4a24ca973c455003a0714b2b52d988aa534442552bba5762acc3d88abaa5771eac3d38aae9ec328f452787ab14912fc65f881230292050c95d8f611f094aee7b0884a97e30e0c14a8bf11092208ca5a4bf19d0a) (q (ReplayFast.packedGroup 6 0x4ce39e8fe6825f04cc0974175837e05d411e8de286570cf42f442df83a20122125c013089a2bf20dfc1bf08ae0b7c32a85bd1a96115c16f86550b7a16fc0df824b07023a1420892931096222c195861723990cae742929308120cac0eb85b2911706fc0ba823d0702004c1a1939f0815185e22b844d069a0d446968e1505960acc30b484b837e0e041a0833906ee0db454c85b39d0a4a4c22a801d0812477c0e7811b018e45844258a8525510b7e0ba823d07023a1416f8d6f111616cc1a083391bee2f422d9c1bf049605d41c082f50b65222e16f817504960bd40df8379049605d41c085b3935a0b5cac389cc85bf06fc45b8381037e45740ba823d0ca64da486f86431d0a115c209801f00321134207863105be17b49e783d72b0e317c19c8357180649ec6f285b315462a5c3f0c799153516ce20881f50dd216cc81b888b0fc20c8c04f849f164e3bc637b84ae9bcb27bc4f8879913e92c9e5318a5f0f3229a216fc175047a194c9b481bf04960e0422b84130032113400e840f07b61cbc8818c5f080a2c9c19c837724f64bdc0658ef105be2a5c4f788f31bca297a778c01d019627244db88dd138237960fa8e5e9bc7004c20794fe9adf007c7784c358c52013a0dfc24b037e55ac0ba4333870e3f02125c4571ec230d432a424584960ccc1224c359ec20e046f28de3037e05d411e8e8508ae104c00f8019089a49ec61a8a27145a48f4814821b233e1cbc9958d6ea47b07bc0fa927913b5416e91e81f103e627a261ac3811bc63794204844d0826115c00c927b1ec23a1461a840507b60f5482d4c35803e0de41b68c03186a40a282dc45708aa004c226801d080a561c1ec867900ee04849b94f61870237946f190df20b63a142df90291ec2194c1418bd10c524f444ce4f61a7463d82a00ca351d0a104420791d7145a465c3d587931452288c51c841b2646287a9d1c38127a13d8674281bf21be0e0482d88db28024e8c7b054018702437c82d8e850c524e8c94953f3941a0e7c4f753a382ea08f41c0840900264e7e0eb804891b7286c31491d6837f437c1c08e8507d206fc46d905b273e4f449d191d70f5a18a452753d1a0aa103c21d9052a747475c3148a48a73f06fc22b8654a4873a143d483990f2e4dd450851f7a9b627ca38fc71f15761ed454548db85e205d20dfd0df07023a140df83ed20b506fe1c08e85037e236c18a86f923ee2a6439783e9248547de1f68de491b70e0474288db02ea08f459381bf07023a1422b84130032113470483ed1bca40a493d8c35a0ae10442b98c3517c6104400e840f01960334a3281d3150e3ea4771c4cd14d530d682b84ab186a3dda0dfc175047a0e0474284570826104400c844d003a1c2c37688e1265606fc19c8b2724f612a406583ed20ae3ddc8148c35893e0c844ef4b27803e16fc10d48db87da378a0bacc3502ea3b8c470932b06720df44b690b3072625ba0bacee3186a2c9c0ba8e8508ae104c208840f23ee236c88183e50cae18c4a01931b2a964d243da87b31506151453884cd26f32c7c52f534994220e4c4f848db9d0a3b8c46d9242a3ef3b8c46d8e85248630d40ba864308221c343978b3323993b8e46d8971186a3a145168ee3273e479a771c8db186a25c45168b271d0a0f94a018ee3273e28c2771c4110f62288c2a28a1f099a287458fc6f7163d30d646d81751d0a30d471991d68f2f2afc3cb8aba986b236c61a8e84964f236c7428b2712e23b8c4c587ad13093b8e742838111b62c9c4b891f70e1625ac37689850f420b8c4c68de31dc547de4b889890f662612859c70b08ae104c00c844d0e6a49ecb1d4d6fa3ce28b2593c8db02ea0e047428d6f26ca38cc5938e2f1b5d38ce22b862b0ca936be71982b705663c5a6b7ce85070205d446d9379216635bc18b937510b21cd48b7834d1532480437691e71c1228b26b7d3791d0a0e040ba88db21664d240308d6f07023a149d18e0907da40a48fb87b71b5d47de8b09163039247dc7bb53a3945a276c4de89f9219e0b94814838706423edc0a88f76a73f0df44705383937a0bdc4e653498026113403b801d08aa048422b938307da4d247db8625070e19dc50489bb141a198c71953838026113403b8a2d137a253417280671e2d4d261f68fb7070e28443d98a0ca1670a8c6bd92152692266c4d78d6f0f3a26d49ba90b3132d4de61308174a6e73c5c82f8fb7056e0e1c4dd4e0987da0fbc7f448db82ea0e0422b84550822236c1ba8e09080a0d341a183db07aa1d048e68654a6cb115c22686770c4219529a4c4570cb1382646d837502ea0e047048404a42b115c31586569c1309841a1834d1d0a0e041ed8409089a3824209840f08ae006493d834b08220a8c8b09163116e130c8ef81d12cc147de19089e49c13115c32b85bf0c5637dc90e48db9c12263446d8e85239726143cc8e0b916e2622704ce09070247da704c01324d1236e742898b08ae261432a87a50f562624950897c82eb3a140ba88db1c120fa41bc837526ca4d244c54e099d0a475c90a8c35930a25c43d6898a91b705d461a90df0702416c7048e0b1d0a115c2098019089a007493d83ed26ca1a3c85686730e5e467c97b88db12e2276c50e837b2396238a46dc01d06ea0ddc4b6897711b6472e06591caa6cb26141ba8a2c8f131e9c511471f8f521ebc5434175986a) (ReplayFast.packedGroup 6 0x5d474284130026475c6d886ef1c7230d42e242bd81e205d439e82bd0ec228d220dc6250c5e28b45148a1b0f561e4c20d8a231472192c50f4fe79d0a007c7f388db143618bc10d4fe7803e500420d821b0c4a28a239ec1751d0a348c39e464b8822103c99145b3969e26b454b94db0c9616cc4f7473d82ea1d8439e8e5e9f17104c0f881f313e62a7c7c4c6fd0b95397e74280f123ad20e606d854903411cf6125888b0e7a317ca6d8c5f13e60d6441c837d0e4238260ba8b4f153e00743788a671cbe23dc7048e03014a3e2c2d58f890c5e13945274e5f8de2299c208840f28ca455453b84cb149d20e64f98175169e2a7c3748e850822103c4c581f5207640dc72f837f1692299c392946514ee132c24f8a4f0646188c41c8ab315523ebe44686810aad397e2088e091c5f1bc42544e0991ee00745338e031cbd2d3e2098b4e98bf3a14209841118be085437789f323ea31ce8c18fae98bf007c995821b06fa317c5458c1122aa299c5278c7309ca23da639ce8503a6308c12e8e0898bf3a143db8ab28e7b222c0ba801f13661cf462f8a9f043a0864457825d15660bb4323905c98bf007c6d8932b042d2d3e37785ca8e7b222c4d981750e79222e0ba87608e7b018414345b3a07607dc4d6432b882617142e5862b28a1092e125832a857b05d46918e8484cb06bc0338c00849703c448a8e85049624cc3d9892e849703c448a824b02ea3a1413289250f46371c49d426581e2245412591c711aa147448e84550822103cb03833f0986133c490424b9d0a1154208801d126e14ac3d4893316924cac3788201818e12b2078ce8508aa099407881d5057a0f6c12585b30b120804a0192ec8b67092c13280f103aa0cae0ba8e850ec2348c49b424b84ca03c40e781d50496007422a811b057a443c44583db22c2075c742832b080a0db4063873d025e1624a01432b84ca03c40ea801d08aa073c08d82bd221e458412581d702ea0cac2d98013169e0c040244b4f932e24fc4c7810100ce3bd2195c26501e2075c009832a9117007422a811b22c224bc4af8a0d020239a477a83a100f6019c4d68fb705fa273215ec26501e207540eb81751d0a1154208840f057a1d842c4851d040212fc593888b18be23cc2678a709117115c009844d0cf20cae6398048857b099407881d5003a11540e7811b22c2075c0ba8e85057a348c559893715822a143cc80c9169e2aea15ec1d522c2092c22b8455089a14ac5a7825518be19e474a82fd0b66487212acaaf156e1e4455940f19d0a03c419582551c5e0af44458a83156e148c3ca8ab29c5f0cac12a81751d0a1d846918ab315161e7c560488b84ca03c40e38455089a0cac12a855503a205645a382bd1506257c4798a5f13de2adc05285351f0d0af6195826501e205645a3815b04aa05d474282bd18bd0cae13280f103a205d474292930ec2056429191bb11160cac54388eb09ce295a195c7b113e223d41958a6291172a0c55784df14bd095613281751b8e0de407881d11d0a115400e825529b6304429280cb1a462acc4f98a8b11ee299c195c489014a3e0a12ad4c9065609747a140f184ca05d47428457089a007412a8fe718be34b4445831506da03c4064934f153238bc3978c11252538be1958e8502ea11347f38c5f1ade222c1b68405003a095413280f1267e09748b18457003e103c33986791c5e465c17e821891173a140ba8fe718be09541329163003a031c066888b06ee2d2437b875d0e5e38ba7f3c25504ca05d4742801d1506437c06380cd11162d2437b875d0e5e3f9a86fc25504ca0cac009801d06da03c4979933e9fcf2adc7b0c79b155d38be0ba8e851ade38bc202425588aa09540ba87610a4e3d5e37b8411095938be22684570cf20bf42d98c6a857b113422b867918e619cc6b781751d0a007c2078379232e101410d82fd050e268c3cf89b484ab099419581751d0a115400f801325261c2c1bc8b4722c23d5c7178c5f29d652346b78355080a095415e91509eaf24bc55983b713dd1cf639e8e2f88aa14a409789370f562492445ce85003a031c06681d716924a4a132c26502ea222c13284091c5e3d5c4608f6129b646ca7b0cf5722c209947178ab31d0a4a4c5578791156e0f6c9ba926f27e53d5e20492d915f93d0e00f83792c3538be20492d915fa05d43b084090656456c9034617803e1bd47ab4287850e185a132ce8502ea317c6b784090656101ca3382651bef004c0244d6f88ae11346a5c3d72c2d318650887a51429317e62f86990d02426a62fd0990d1a42c25e8c645134d05460a88153080e53841ea941495fb1444630484b8a92465239ec24b1d29185e75a828520750cae0ba8e850c2e0caa34bd46700910cae5e8869715fa0bf44e692d90602104c207884b065617945f8873d15492f4634b8afd25b20bf418081751d0a2f4462f8ab30e8a3ad4796807d2131317e22b8413089a103c39e8aa50bca19e43978dc70eba1bd40994bd18d2e2bf417e89cd25b20c040098f431e552bf60ba888b80c216cc4d6469782ea1a5c204884b081e004c74a8e2f18e653fa3b2c7651d69212e0ba8e8500be1d846918ab28e7b4bd47038a970dde2db2195c457082611342078e1f0cee0cac20346178c2e1a4c34c90968c2f42ac34f90988b670a2c96b43819316293c54f949313e506fe54b864b1565)))) (q (q (ReplayFast.packedGroup 6 0xc8c3718793057a01dc8ac92a10bde106c5248247a2aa188c123432394ce1e4c52f424780ee3a141238a9f156627cc4c58aa906b607d43308557111e128441d8322848f1c143c9872913de2a5c4c28aa5061e07d42cc8225048e532c538848b0fc622143a285b0848f27bc12388f287030e043c9879515050e06559879f15150af606a82bd1d09035674280d50ece47d206ac3e91d0a03548eb42f38026013206ac52715823a142098411081e1b9c6d886ef232e262c8c18aa907022acc1b082f3044a285438385fd0c9638e418883c314ee23dc06a936e8dcf149c03b8e85153e0e0455984ad14ce1b9c20a8a4f1f4a45542f7862313164cac554836105e608944f9859903ea090c9fa8faf103112b6208801d16921bc460884ad06e6080238fca51154610545344527a4863a143d6932b17fd12b6208851f1c5d106e54b841514bd05d637f84ae814331d44ef80a111c903c652f80a713dd01de742817500ee47d403b817501e23a1451c82bd946a1e4c516424b8c4a1cf203bc88b00ee1bb415e870b0496048c22a801d2c0e458419c8a990e6a047c1c7c38f028604b4734438f9eb604c472b42bd857a01dc1258123003a0e3a0bac2bd00ee092c091801d02ea0e3e0668b49018d05d6078841b071e28d403b824b024605d474284ad1a45106e03b824b024605d422a86ed0e5e3dc43ad83392c0d0e3e20d838e895b1154208852b0de212b220dc3b104950e3e12582bd075227ca1c0c38115661edc54543818f5a1ebc54142bda65601de1258381057a382415e807708360e3c84883150df23dc220dc2bd1d0a1ea415e824b0702318a15ec24b02460e040788f0b01e228c403b81751d0a38347b886f905790e3e57982bc80ef0074125812308aa0e0408f80f11d0a0e3c5188a390f2228d4293841b00ee45e4097407781e20e3c20d89db14623a1451c8791146a18cc1258123003a1474066807688373a14078838f0a4e28c451c8791146a2bcc20d4527a2fe092a1c7ce8504960e047c3824b1c120e06125812301e205d4742801d0a4e18cc1c787970e6a0e04a2b80cd2122397a1c7ce8501e2149c319824b024605d400e8a3114721e4451a87350702515c4ed80cd071d18ce3198fd68a4f03c474284130822460c8d485270e3e28c43c48a348a4f092c091817508aa1bdc2938760a353092c091884b221d318e1cb8a149097115400e811f1096046a3cbc7970f521e74560441b81e23a1418a86f91ee228e43cd8a23003a092c091845502ea0e0408f8411081e04bc631841b0a3a16244718a1d097e133c50f4af382ea0e0412580f11d0a1d8418a86f91ee200740918455023e46a451c879b14461474064812322c203dc5798e7d025239a28d4c3150df23dc47c3c79d072e285a15ec24b024603c4742801d081e3e1c06680c711ae45e428e82bd143e134c51151798496048c00e80cd21bf1bdc20884a89f0f03c40ba909113b60e3e03b8760827b133447194cb143d01de742817501e2092c706812321be28e43cd8a230a3a2874053839d13f24c6c39a8077071e3d9409e91611cad0e3e00e84550236104420781cd291a130c7cd4077802611347ad838f0252253403b8f651dd216240bb8f869c1b3834516911f8d362c6a86fc72f0e1a048c22a801d15321bdc293911302360e7488789f8a1233a14208879d21221bdc256509182ea1d8412581231d0a1154293909107de0ea41cb8f6513ea275c2c49194a123048c22a801d1fce444c08d910f072e275c05389fe9fcf29a405389f49cbf0ea44f84e09872e284220dc6f9272d0e0637c91fe857b1ed43d98a8284970e0420d82bd049603c47428e0923ae1ecc3da8521150538261c0841b057a092c7428e090a421a4c5434e098702397a62fd1d71d092d3e209911e8703106c15e824b02ea3a141c085211b8e189631287b70f422a3a1c0c3810836092c742932b186a2d3c62f4c35803e492c10e43818702536c1c0841b057a092c0ba8e851cbe148437c91a90c650e060788e850702475c1c0841b057a092c74285210ebb1a4c367d1cf15051a4e3db87b5155d18ce3198a8f0f3a2a1a319c7b50f462afa312cab70f462a0a1c0c3810dda092c15e8521083605d474286250d9e1d72312c6ed0e162a646e3873524420e4c50187a3142d0e0631285a7083603c47428c3513e61a4c7048381081e262c0fa85a7082647d4559863305e6440c18590289c13106c7428413082247d47048c728d271a4c8aa898a8d27106c1ac81751d0a07d481d86931fca188c5598aa905e61a048bc46939d0a1a4c5594c3588363a145a7c7ad17fd236e1d5896c8c4b106c15e824b01e205d474288db23ae2d3c31248db8826148446d95b714fa1ed454d48db969e29f43d18dc71545189654f87ad152d138e00992d4883703c40ba8e850826189420d85cb0b8e2d3c37a86fb11b628c42718a1c883703c45138625057a092c07881751d0a103c5168c35146a475c32290912076106c4b881f529b6276a20dc0f11d0a106c8ab4c358a4230d45114625a1be03c43128a27146a05d4742840f145a475c3d587930c8a288c51c90910c96287c8d9932b1fcd46ce00f94e8a1bf0af412580f102ea3a142908a23145a30d63cf87b11472371c5184625857a092c07881751d0a189429086f50eba288c397873d94721e7c516462581e2) (q (ReplayFast.packedGroup 6 0xbf43e08a8b13a22b0424483cb87a252da1b5c1791576007c18894dd04350cde33190ad08da3b72188c1791576115c20986ef06222ab4191c6590b890c4618881791576004c3149118862305e455d86ef0826004c2e48629009905e64c582d506d205e4188878f064627441118ab306160c1c30983fd278627cc8da92dc86470c444c583690e260b54209840f1566184c19182fd0f9e440c5548225236a262c55986130f1e0da4009871727661b744f98a6707020122191c98b1566184c188878f02f20da416a8457082626cc32c8323066e245c36b8d56866f0c444c584570cb226cc1918ab30c261e3c1b482d528a20cdc53386dd1aad0cde009838125790c460bc87130826104474280d5048e28d456083db06220bf4949925313660cdca2886fd24de460c49b83a114290cde22b8413185e245c8b286fb14ee1334533432383de3e2a188c9d1048e2b0434b93ad142a0f2c18880d5146a0f6c3c5898b04463a141b487030e264a4c559836b0a8a184c4b18a7701ae0c8c19b417993160da4381871305aa2a7c306874b13a2088c5488e8501aa1a5c1238a3515820f6c3c593ad0a5e285418883cb25260dac2a2896314ee019c06b84db0fb20cdc26688f7100e207c533817901ca401c1c081a703ea2d7a548c98b0e9627441118a9f0c1a2a423a5c98b153e183438982d50826103c3a5878f134a22f44548a990442089455485ed2206197c55987cf0d520bf432389b295332a7c4c587130c1a1d2c548c78f134a22f440f836905aa09223a5ca9f1316104c00f840f01aa091c51a8ac105fa440c31889b304321d2a544ca892bd91e5e1a3879689170f6c245424b8ab6092a195c6ef065529ee26f8fa29233024c783488f8d4a2dca445c37b1819221613e9412909b00dc6b247e3875e2f4a3d7c7a11ae91cf6077873c8f531f24a7e4251858a09423a1c6ed18f9152e249854a859f0f6c16740a78e86029a0cad0190329180e3018aa08f4f0a0c42644f1824a13c2022c0452bb100ee01d923e8f2f0cfcaf8479584c237723c9d61324fd1e2662b8e128e7b00a453d46eb851e4b3234ccc5725691a5e053898b0026035451a8ab30cbe115c00f844d081e1a5c32186590caa0bf44e88677232e2aec1b486130d32121c527958d28711a6616a86ab114e20748be46978dd6029c39e89d101aa28d41238ac100ee1a6434b8013256e11b4720806712c6073c2a485948d2f029c06a8a35048e2b041ed80130d2d1a66053873d13a2004c95b86eb01aa28d41238ac100ee2acc1ed8e850d3211b43c48697a2c2075434b47899c9230b40338e870eb7073c4b1473d80264adc05386eb01aa28d41238ac100ee0b5458d8ab30e1a3a1417e80610e7a1a642368c2d1d0e075c94f473d80c2029c4d9807708da0a2c76446eb814e035451a8ab31d0a115c54592bb0dd60bfc17e865909121cf437782f30c522db239ec9b31316007c54f82190c8e07cc82446eb9d0a029c54592bb08ae113433b86f1081e465c32a86eb15651bc6209840f2a091bae0538489081e465c54f801313161824375862300991bae03b801f115e435c10d95e884ab07d455140a79d0a091c37586f104aa029c1ed84070e7a3a1412386eb0de21e9412a836d13de0e7c9ba8a0c8e7b3a143758255048e1bc41ed80a7080e4dd41b68a11073e27c2383c013089a0ddc977470588da2a42378cabf0f4a2ada375c25506f2029c123840707b60f5499589f5073e285a0fbd05b130225b40fb89688997088c11289ca84ab0354742825518be035437589db0dca3a1451684cb14363e948aa86290bde188c4b88a2714520d6c0fa82250c8a16649fa868f263d132e06a82471472192c50f84ad09962872375c24701aa28e4742841308224cac51887a714461bac37891831e151bc606a80a7265628c474287a714461bac22a86ff17711bae06a8247147205d450e8a310dcf192c87941758822031428f81748747105450e40a781aa3a141d180a704ab288c3d58a2c814f091c06a83a3147209543258a1f014e12b450e81d30dcd029e1d180d504aa12b450e807708aa007448a852b0a264cac4ed80cd22c2029c2368e5a8dcf133c47143a384aa091c22a83a3095a075429581d5003a075c064916108aa073c08d8a85168e24ec486910f073e24421d1c255048e0e8c1a183db07aa122c50b86f3073e27d21d1c3a304aa0de420243b988221bc425743a380260e8c030916106020b7a1d1ce85048e1b9c1fa825506f20e8ca128bba8747095422b844d081e0e8c17e8677232e195412a83a306023d0c15543a387720e8a373cab70f562a3a1dcc255265630d21d1c25506f2091c22a801d29b60ee49ba83a303a2071c0908c1108aa007437343a3848e0954a6d83b926ea0e8a373c0cb0a4a05921dcc9b5076a27d215eca851209095615e8c5f1d0a1e94949825503aa212c88792ed074a28321d1c3a3120a0e944cb43a387720e8c48846e38246007422a811b233517f60808067189238d215ec0d514623a1415e8247157e3a1449992931096443c1d28a10857b075494942479d0a1d9c12382bd04a916c61368a108a4f0324542448b88ae11541a683d512310e0620888c28647207c8be42bd8f321e4c55d424780ee3a1415e8381095a0c8c995848b13e61bac8ac92a10bde2a7c20a8247149d122e7428381095a) (ReplayFast.packedGroup 6 0x536c4f2835b076a09244d1822305fa2712089c113033106a606d8bc08333257c4a98967091214c46e29095128611b417e80611d89044e0d88c0100ce14440898489201a14d42998a78822729c44e6853305fa018474140d1855605e40538de301a21f3438682d516361c1ca65840107fa04bc2f78013022615dc5438489035206644e785871a92258496780db009a027c021861f13e22a6c1ad8b408b0f273c24482d51636100422b801f0026113433b8aa70476198c44b901301b606c44b0419982f2029c155840108ae0bf40308659033226ba0d4c12f044608940d489ce8aef0b540bc8de30bde029c09794cb01a21f3408982ab0e1a2c6c3838577044608940d489c509a6270a0d4c179014e0aac20084570826103c17e910300c219644d4819995fa19243824113950629c42698aae81a3532c155812f02f2029c6f185ef0f1e0b543e1806d01a22abc55b869706d21b644bf872901b622d445e8c6723d6207c2978249066a1dba068c1791bc604bc155806d014e10042f78013009a14443e183f707fa0b5422b801f01a24b3c06d819918ce4f142c38afd02261d2438286550cb2187c17e823b035103460bc8de3025e0aac05387c3299617bc3c782d501a20d3c11080430aee29d455f896113e21c2439480d707a614dc187835b28f903460bc8de3025e0aac03680a7080217bc009804d0a221f0c16a8457089a034457e81a905fa196438286810c921914341865b134d06a622b8413089a103c33c81a90bda132c35b857714aa273c3318aa681a3378c0bc812f0556029c20094cb08aa11343e185590b220b542f784570826103c460916100c205749da8bc5200e0bf488294a30cf203442f6889f09961c0c2bb89cf12c227c450891e306b6211c468457786d215da381cabf14f2133453446b7814e1e3c35686b713a61ba63318aaa8d6f029c3c787291b8a19844e541a9914e229445c91eb0352273c8f18abe8d2f029c3c78a71155e2adc4af86d912fe1ca41e985372c0622d2340c5ef014e1e3c3248645127e26d44d383d30e52187c89c451383de190c2e544b58e16298a1e5c3ab0732275a155c179014e378c185812f0bde1e3c16a8413081e0aac3e79103096a28b45578aa506c21b641e5897e896b0aac6f18179014e103c209830b0f9e440c09785ef05aa12d49ba83610732144c50885778492469c0d44513844a0e6450444b5946228a41b481a9079708948da42d3917220740d48249044a2a9a155c013009a0b540bc80a70f1e378c097830b07961efc3858b1b0826104438c86d508ae11543a082f307ba1c9c2f78013089a103c314862300da012432a867305a6532c1a78221055628a450f8a39144e1984370864506261adc25a90c485570c3405387bf05560f241e38967021a0ec449d42ab85aa029c3c7801f00260074a0d81a5036e1444b0f94a3278a30b415586450436468436842f38bde28b455b83c905e6188c5528225283606bc0db895f021a24ba1e5c41302f2029c6f1871908221f448c18513082605e40538de30e3210448c189f900263c2c1cf83cb13b5144e053871900260e641d583b113ae24441e5d4db23424af20e6d3750f9d04be6f1817908ae004c02483cb12e21a5c0979265039904be34b83cb12e205e46f185770026012409785130d011a5e0bc83cb12e20ec44804681814e004c02494cb12f2074c803868112ee1efc2668988825f0f2c4b881791bc615dc0098049009a04bc289c8c122c207365e288da825f532c4bc806d014e115400e869701ee16340e981cd0956240408d89770a2631e4097469792e2029c4c2840f0a2239fc75d8ec9035e12dc322893d1d8a26042a49664879715dc0098de3009201b40bc80a7130a17bc3c784010f961f0c4c4898d0e520f2c34b8afd0d021c146e2864912d60bf44b44697814e1e3c460916100c22f1417e896d12d64ecc46491e28d0301b4009804d0a22261422b844d15fa1c1432286831302196e94a8a54879705e42bb80a70f862634394806d1bc6004c2f7804d080214444c2878f05aa115c22693a70caa196430f82fd130619cc4b5866114aa0f2a2bbc0130092378c02694cb12f20b5458d8179130a115c4be84890aee196c32a86290d01196e4c28489299625e432d868189a6262232dc985014e115c22687c10c52188c4c68981130619cc330860d8c8a43722bbc985014e115c2098411081e1f54aed87d10e3218a436a865513021dd432290d1096e42ea1b5c96d075625c2188d487034107ce209857682f3262c1888a9f06d607cc0bc8fe50c122aca0bcc1f306222a7c0bc8abb131607d4a6e89f283e70dac1888a9f1316115c30689b300c2196c0f98ab30c8e40ec2368e968c1b0dac1888a9f02f22aec4c5860d03ea47da306c36b06222a7c0bc8abb13160bcc8fb82d50c1a206440d888d10e61ba420984110c462acc55488b321ee155c4e886810cc20bf47428ac1146a1c64639460d8bde09121b5c1791576007c188821b0de60dcc4c581ef0432556c196836b0e421e3c2f7870b0826104436a872711820b5422b845500261134559860d146a0c2c3818ac10e821a5ca518487299e293c3118aa90ce619840098f150a222952381c78f0826103c88193750f7e2aa450a8a8b044a0f0c0e091928d2f104c20783c92966540432f9101155118363c782d50f96))) (q (ReplayFast.packedGroup 6 0x6640528695137e121c383c43720a91a5628687bf0a8a273c4e184db008e2372286c40f0faa18bc225440b889a004c8a38411081e0ee47f884b7097e270a1dcc1bb035e23748fc894283334e0c17082e51459044e12380a7089a004c8a380a50822103c38383b90ab61efc2c584bf0a1a044c74a8435033201f47518c4f081506662368e3a822702942268013228e029c2c5858d22c201840a691630392443caab81990226019c729861d88d23c72286c40f082212fc78c906700fa3a748b0920103a607247dc817711b10ee6052844d0026451c12380a70e0e1c3422b840f0faa1bc433b850d1e32414c03e8e9d00be48048b19065221e0ee47bc84a313fe0e6450e450d814e1f5437882fb014a115c38c81f30caa143217dc2fb1549143628685d10c3a422434a95588a1b103c790807d1d4a421402f916327a6567c1dc8a5f0a1a2a0a38cca610c5e2cd2383c0a708ae113420790631e361c1c3ea86f10cee41d415b89cd13961744838862b1c66272432290728e0f4154053858d0dc711a4836440b9386019c20f4247889a004c8a380a515662744172840b01aa28d41e286e3048e03544e88ab305ca115c2268f1b00ce258c38c87d50de219dc3838aa88e33103c831858b2a0e1c648374247834a1e3c20784870912293c54587bf08962aec2f7862d048d1b8e51a8ab305ca0294207826512c61b8c7f58fed09122a2c325854914ee12dc7f84719896e29da371c1bb038223dc41c8a8a8817274455982e5089a004c8a380a506ea102c3e18a8b09123c6c03389630806029422a81c7126e45842948e9f029241b2205c37513a22acc172844d0026451c05284571d0a102c3718abb0de236c433b8aa90caa223c383c66320e91b8e74289d115660b94389929303aa073c8ce884b12c61b8c0338a1502023bca382ca23138a09944ab47039f521c0c27384e1150d1c0e4758a7b11e9181e38188e70c0e2392381c7030c0e135452b470394d6138452946118e06184453584ed14e91c0e47588f509a6239a372c4550822113420784bf0986039c2aa46d9845651e235bd0a913251a5e208840f01ce131a340c455003a04842bc811e8cb71b9436c89f08c23136c26a8a868c0f133c26488ea8bf72e0c8a345f580fe3c9a2d9c1cb02de30822a3cd1522c114463339418866f0cdc0dd81bd14450cde47181c111d50cbe69782cc8647451c09d924e855741542d79072848f0d941f9885511721c5c36c86db153d05e678b84351e35035606a80a71469034605382471581029606884570826103c0bc85ef23a20c8c052825b05562aa428890e6855717bc22b84130bf217c455d8a9b0b8e172432c86fd060227c40e6c3ab14610296068825b08ae03440bc85ef03e619541918337081e104c8e88013089a029403081a9039a0bfc8a3867708da3b8456f8e49056e27220e6c0d102f217bc0f983370646115c32a80a500c211b456f8a9f29b6151a052c5ef081e104c8e8823d0556073402387dd06020074701832f014a161e2a38a9e814b17c42d485ad11e229744f580a51ee9151e51383ab13d10c8e19b840f082603440bc85ef23a2115c2268aa50a8e2abc0f98655152e16a42d6825b208211b42e88e9720a2429403041f388ae104c0f986ef04220c8a2a3cab3081e104c06881790bde474455284570be62a5c12d8586866f103c20980d102f217bc8e8845704b60cdc5598aa50a8e2abc2f98a970b0f171c2e486590dfa0c042bbc9ef075628b22a3c40f082603440bc85ef23a20cdc5528ab304b600740f98a970bea292402387dd0a8e0c047018a2d065e2ffa2a3c4570caa16cc55945118b8e172432c86fd06020f4e4f583ab14510cde0688179081e104c2f791d104b608f4155956903990bee2448a7e855717bc2fd86110c0e2a9c0f99332839b17bc52285f90be229340f98a4082f303441338178837f121c8c04199814e26f41d58399136e26ec63281cc82f3115c0bc865501a208f42098013089a103c8e881bf04f20c0417d91470cee0aac85581991ea243ac4608fe500560adc0f292e113a226f441383ab1b3d0aae06881bf02f20aac5598a9705f62734207841323a2113422b86770026451c5f88301145a57a41078bfe8557113422b840f082603448e881bf05f619dc0099147060205e41558a9f1526289c4e486631ea6019c4ad833722c204341cc8a068557103c20980d123a2191455489d10cc642b419b88c12bd106fe0bc84570caa01840cc81a9835226cc5e889ac835306fc3248647153d066676d846d215505e606884570826113420781790f1e03540538247146a2b0418082ff07b619640cc91d10b8a19dc35d87868333115c226825d0c4230bc2a3417981a205e41338ab3082606641808aad145a1bf45ff41999566115c32c89ad169e04de1da89ee822f045c09b8f3d010e391a0bcc19901a2104c2078d4d055605e455686d70896103c20991d1035257742439096835329340d48a4482f3115c32c81788557099c06841a985aa0c0417d8a1b137e0d943318717287a1aa20ccc0d104ce190c0bcc25b0b8d04be32f940a822725241cf894481a337dc0bc80a7055610040978de30bde1e3c16a84550826104422694cb01a21c2c3e587c10e32153c58d87070daa1c9c0d48113151e29ac4ab83d30a6e53d4466881d014e1f2c16a824503de) (q (ReplayFast.packedGroup 6 0x4c2078433298a474a089c0d30826103c8808aa91566029408981f3157617e41dc90870c5a293c24390748773044c55980d30456029422a8013089a007417782f7136628d4aa1821106ea46e413580710c5a15e4527804b023e121c2da8e291c4e4e3a089cab301a608ac052811305ee51e451a4313841e27ca089c0d30826103c8808aa915662a7c2f884570caa029482f9089210e16bc130903281a7029422b844d022619e40bc80d10f1e034c0f98313156627445548a9f15820b9433285f119ae421c243862f149d0c4e22b80d303e6195422681130cf205e4052831303320ee455b8aab13a61d2c55143b98226113422b867902f2034c0f9831303321954068878f014a1ca41dc83d1154a2a5c11386670a22166482f9089119a16a453943d1814a113422b81130cf205e406981f30caa0c4c0cc83b90cca42243229075090e4f4c3178a40877327344e589c90cc21d6a189c4570caa034422686790026451c05287cb06260ee44e689c51396272433084890c190ee62268013228e029421a8aa50cce102a189c44d08ae19e455b8a8f0772274a069c11301a2113422b867902f2004c8a380a50f9e1f34069865507a20c4c55b8aab13a62a8c172874b8cc61d6a189c78f089a004c8a3874b139a272c4e483130cc219147aa908900fe408a3a5c7290e962a9454982e50cca1d6e32290888e97089c3338511119a22443a58aaf282e2a5a3a5c511119a224433382e511663c9454d80670bf2256c6e281cf09d302047fb43d181a21e3c22684570cf22acc4e88aa9153e2b0417286610be2335c792808100ce1d6c7fb40d3889a115c089867902f2004c8a380a50f9a034c55989d1155213a455d40d382261f343c7844d08ae19e40bc8013228e029406983430782122c1ea83d90dfa0f443a58ab7155613a455f474b82f21d2c552895d05ca19943bdc0671e491d2e33393f306ea1a0417284e91f7e0e1c50843d1939a274c4e789cb136e1984a0585f911924eca069c78f06ea034c4e9840306271154208801d081e162c2c681d5039e12fc8b089090236250c4e185371cdd034e22684570cf205e400991470e962a945578ab7044e1ca433383d10a220c4c466928103ae073c47980d312bd152679285491fed1d2e1ba817905ca1dec33184e91e4a019c3a589608ef70b9455586651e4a019c4ae874b839e100a2a4c0791d5113a617286630bf2421c792862d00ce41d42438081129e073c7fb41f38c5607ca089c11307b603543be877b07c2007422a83e7024211340099147014a13a42a489bd13a20e644dd454988c236ba274c199089a004c8a382479f7641d478d906f02ee15144a14113814a115c209844d081e091c05381130f861f042a48677045e17a4313862126ca1a5c3a5878705ca27144e784e9137d1e1e8398645148229f42748a9a8e972abc541822f0826103c2f4862709d2292234bc697150612145244697890e122451e4549848e029c08987c30f821c342a4878d26121aec34b874b139a12244e2474b82f211340099147014a10d4541840b05660adc2b28f1e8d2f05e42268013228e029434b84350a8a102a34bc9cd139e272c4dd85f90d2e0dd4177874b131d1dbe03f807b1cfd1d2e1cf8cdd136d15260bc80a5048e029c08987c30f821c342268013228e1dd42a489cd138a273c4e584890bf21dbc83a8f4105de01fc03d898f20261d2c765476f939a11340099147014a115c20984110f0e36a478d8f3d0daa1a143b78f3e8f0f27341ba844d0026451c05286970d0a0bbc03d898f0f0e1d2c201478788ae104c20894491d8e3894574476f8b7a19523a5d16122c60534aab940f136e0e7c4dd469786ea02948388403014a298422b8b3504c218b481586550556272234ace9f00f23fb22a4c17906ea11340099147014a10d420585490d2a020c033807d12be029422a84030af206048b0892f0a52284ca214695950602945528549090a29242268013228e115c20782b31e323c5c2e88f210c5a195454b8f230b5e09847864549889a004c8a38545856e0acc78d440b8a8a41d47a0807f00f6019c8098ecb0816257a2a2c5451e4a3cbc04580891802392c02f84691e911516041808100ce01f47fb895f08163aa221ac44d0026451c05282e5077229fc33190751e4a01f404080671d523fdc4ab840b838e45821dcc2e5091241d415b8f1a82f3104c2078f308227091c2268013228e0294207819902260ee421a817918023fac033894d08163fc434b956e881728b42a48fed0912288a0bcc0a514c2029c207840b0d2a05e450d850d8e1a004c00e840f0896143494380470a921514075440b881e102c208840f097e287c25b8f1f010241ba21ac3b90332044c2268013228e0294132844d0026451c20784350e96102c0bcc17901021c1a3a5c43503762984386844d0026451c22b876f1e361d2c33b82b720e91dbe530844d0026451c22b80810e9619dc792876f008e29243318a448edf23cc33188f08e97104c009840f0e9510d6530870d089a004c8a384570826103c6008feb1fd23fb421a82b71fee19dc3a5c22f0bd2189ca62894e8e4308bc38cc6270bd11a567f5840b9e32020483143b98332044c2268013228e029420789bd08163fac0d781c10e320ee2205c9bd0332044c12380a7014a1a542054719928615244e24695939a) (ReplayFast.packedGroup 6 0x29841e585ef052e034c009878f0bfe1704024848b048a208445f864913e64ecc55d46498cb640044f88933073e0eac5088d391461122e1b58901091634522ffc0a5205240ac90b8f0d00fa554c74641a981a6029422b801f0caa086c0d445f381a6262c17a8ab28be30bd4172896a8b73240417a892e8b670e748878c6086d70dac4c54265939e28c413289608aef381c4c18aa50c262a9a276c0d31bed0f2e0698de2857b3a1406a91df25250ab620985c922be171214bc0d3052e0aae3778013009a01243148c1c852f034c0528457003e195410d829703530aac15681a903ee40c2155c0a501a6007c10d84570caa554a14bc0d3003e086c22b8655014a0a94069801f0436115c32a8061035207dc82480891d2d04de22b80190026113400e840f18ba1acc3394113822626141788a2c82270bd417b897081a70294069822b02260aac276829707960f5c09b8211002615dc32289ef076e0e7c49782bd141915de00989e9076e0e7c2d98a07057b043449a41f3a3a20c4a09bc0d307960f5c1ba829709da0aac08980a7014a01840d481f30aee1f340538455003a04dc201864903aa075c0e7858d018e046c15e457783520f5c05384130822103c88187c30e92100c09b8649134626a44d786b7091217e48c1910f0b821bec9fc90c8826f04dc4d643cb89da0aac08983cb0aee19241d78a2c881717bc2ff878087970a5c15581130422102a197c013089a0cba14bc3cb09da0aac321811301a608ac05284570826004c22685f1055a06a448b81f30b8e18b435c826900963084038829707ae445c20142978826115c32182ad0352245c35c80a70f9e0a5c1f29116852f190c156857705260a5c2dc45f18556190c0529552879713b415586430226034c11580a508260c5c19c86c104d6172c0d482ad079645841a18339068e1044009840f0806151c0ea804b098618bc308450d80f63642276c2ab09da14322d9c01f002600743688645125d161e2098f888a1b115c20981a904261bf448b44ed862a0aac32180d3014a004c107955718ca0ab48b1915b278a458441f804b09da0f5c67344ed8226029c06987cf0faa0f9428685908557115c15586550cb213b41b793c289db115c1558113014e13b432a81f30b0d16662098411062a346a155c2ab09da044c053837d06de161e3e79375079515de4cd83ab13250aae15580d304560294152857687970f2c812457780c21442276c2ab0226029c069822b014a115c2098411002611341ba83d704d613b4711851122c201842a385790806012c038805f22c60754317862d237212acaab87cd1a5a1dcc38044ed81a608ac052837504d60f5c22b80130caa1964316804b0a8e0a8a155c0d30456029422b82ab0422018432c84ed06ea14462d98ae889db115c15582110cb2018408980a701a608ac052860d15d2097c2c342ab8226029c2cc860d0a22115c32a81ef01a608ac052844d0be617c410782ab0de20df4540858705910aae0538413081e1f3c8818577055613b2306c70b0e1a1f3a2f9c22b0be2083c1669217216242642bb8691086917c600f8061043a2ba41b785868b33115c32a80d3045602941ba8599237216ce90b8e0f0b0d16661ba84570caa034c11580a5089a34b48e485879c46004c2268071242e480c82e94af2131144622b865501a60294009844d0a220f5c2a3858700e22ba22c3c3d70a8e388c2d9451184c2113400984570caa388c06985110e163084038822b014a0b2470f82cc8a23115c32a8e230226029c069822b014a004c3e7870d07ca308449a44ed8b0e1b84053878f09da28a451889db21ee518c6d644ed95a213b41d589f089db1b84053878f0e2e0eac45e89eb10fe43da205c1a9041e15dc322858687a30aac1898aae87732a6c47784db14dd0c4e1558aa50be62a5a155d0e70be217e454d41139566034c18980a505560bdc51a811329922aec1ba804711ee0294ac387c309da2a2a089c0d315660aac17b8a3507ae113422b81131a5a08ac0528a4f090e0ee4009844d0096151c20594491b2201c404283d08817004c025840f297a445c3b795d0877311341eb84571a5a0ee2189c0d315660aac17b8a3507ae113422b81131a5a08ac0528413081e19cc2f4840b0c42293c32a848706260ee66fd8013009652f42a38e94862708ac90b82c88557044c55980d30456029422b84130026113420783130ce617a42058621149e195454f8487055644648154313814a2acc2078313149e121c38390628627103c20980d322062aa40528a61089a115c0898d2d0cbe2accab485ef0c5a18bc32a8a9f15761b6c1dc878f0a2228d43e18a8b091241cc1559181035240ac1af83128a230d94aa488b5111a505c19a8cdb037606bc47b8c2112c50ee61f28e852526192c1dc440b8826103c38c43b98456004c00e80d51aa60dd40eb81cf230d044e55980d3014a115c209840f22022aa4089866115820f949bd83b90caa102c21ad2170d3a4172205cab30d221a1490b90988773113400980a501a6104c207910115522acc089866115820f949bd80710e1a08ac1dc868f05de0bdc74289b3146a08441ba85790f8609ac49b8a8b0c5a06e4a62804b07a3072c6e743b9889a004c05280d30826103c8808aa91566044c3308ac107ca4dec038870d03e62aec2fc83b9149e18b422543b994c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd63a185b0864722dc05242f382f20294167837500261134ac38405228e0f6445b8aaf154e2afc4e789610cc20b943bd42a780264892124c9a7082a26720fdc10d03f625f405289850f62382a0fdc1fb131a0f6c086878f00260124123c1d728cd07ee08691cb014904360528e850f921f1c08681fb12fa137c4c441fb814a3a143e487bd08ae11341ba826703f61c3c11781790c4e35bc33c869708060dd424d8013089a0b2403893010396071cade8dfb140a40820fdc249014a3a143e387c90936004c22681fb00e2072c38141fb84c23a1412483f9014a1ef422684570ce6099c1ba85ef0f924dec153806110b21a040fd83cd135a268c4da898f132e12243968dc483f7512422b937b08aa104422681fb0cae0d4c9098d790c5a068c34b8246854f029413083f904ce1f1c3e4849b0546151c3814249814a3a143de844d08ae19cc13383750492098412b91b9054e341c1a68343055b2f2415242a7814a1f24030816f28922f241e68403135a268c4c783d90912352449f424980261134191410d814a3a143e487c70f7a104c009844d081e04dc2f2810d08020fdc1248d0705fe01848a3811704b60f449bb8fa08493103c20981370bca26144c6897d0aee260c330848921b104360528e850f921f1c3de8013081e04341ff83f929fe103c20981370bca3a1412483d1054e0ab4169ca8309be2aba156c2ad20e24fbc86b42ada7aa4f4c84242a7814a190c1538afb17910a9e1a88def1c4209ac044915f1b2d092605284130dea171415685c904922f2415382ab9af2368c6c4807d1bd50a9e009844d249e451a124c789289104362078413014a1ef409b85e50f8e1044086857707a20dd437a85c5055a17243a6816f290a0d0c201410d802611345e6813b080648b406ac3751bed034e17881c11fdd03461b482250c022bbc12440a7899a2872052c0d1014e034c05284110026012446180d5021a04be82e846120e5043606980130092029c1b8812e81ab034c00980d52996012206ac643021a035430680d1014e0c5406980a50826104400982ab0f9e0a9c37e8b4f0b320a5c8c187770eea1dcc030804d0092187c1b8958f0c86115400f8013003a10d4166823b222e0d542a480db0d06048412342ab814e53742f7810d01aa03440698013009a0aac31182d313162acc53b8a35153e299c55483610992089454582490f7e2064560888d0cc2155a169c0d30556029ca6e8013009a188c18a810d01aa183420984110de61b5439385ef0f1e034422b845505a626145388a5f09922a0c3df82f30e810b4e3c786451302289c5378a5b15260d84264822514fa09243df8819154647ac1e486610ed90a9e15382d3066a1914b024335955e0bee2668a7085a7299c3228a5e854f104454d8a6f077213344618a5a852f08542c341cd943a06dc48e41a991ca06ec50e410d814e034c08680a706da0294201834b008613b2097c45717ee1952086c013009203d402140e58e564172068c0a701a6029422b8013022617cc1b680e5130a0bbc2f8896907ae4f0c673865501a225bc1d2848b0b7103962f980a701a6044c1b680a508ae0ba417a82dd135a27349e183d7080619540688a0d01ca0e942dc40e581a6044c0528013091503464c392010551029e06980a508ae004c22680a7022617cc07283b7073e16e408682f505ba283406889cc821b034c05385f301ca0edc2dc839f0226029422b8013089a26144b785f101a30f5406840e592da0bd44f740d1a6ea0434038893518ba0b32053c0d3014a004c053898b12da03441db839f0b650346069836b014f0a5c0688abb13e2073414b80d1079606a42718a4d0c3e2a9c55d80a70f1e27c41ad8aaf0bde034c05284570026113420780e5157e19cc394866120d60b4c46680490ed6532c25b8a7481cb0a5c06880e513e207c44d783cb0352138c526861f06b62aec0538aaf03de17bc3e183db150e122405280a70f1e034c00982d3114e01243578547054d03461e585ef014a0a5c0d480d10b82196c4bf88bd103e0da4069801304920894097804d0c3e0f4a097c3cb0bde0da405282970352138c06885c10cb625fc45e881f0492088417d88b523d63a140698457089a1f0c097861f0ce60cbc265412f866a08842078a51025e1e4a17dc3cb014a0a5c0d480d10b82196c74280d300261f543e6870d07b601242f7897f117a207c1b480a514c2034c009844d06ee0924110835501ba47cc112822106d2132c17d8aa52302197c8dc45c1814a0a5c1e581a909c603441b485ef156627cc52792dd0c3e22f4554881f199d03463c791d72526029c06883db0c9629dc15e84db11ed0af60eb912281cb06a41e585ef052e034c05282bd13162acc4f98abb09c6293c30f8aa9044a039440d8821107622fc9d9878f23ae4a4c20481d7233a490447b42bd879617bc14b80d3014e196c3c785c101a6029400982bd076e0e7c1b585b3920225bc1ea848b9a2a012215ec0a70f1e0a5c32d82bd03520f2c2f784e320020d6c053878f0bde2abc526861f154e08941218821115a1aa41cf866114224dd455f42bd81a60a5c1e585ef09160af2271c0d309c5122e24585b30cb60edc2e0c96d200227c22d9c98b13e62aec36f90008917048c3c78745252603444258ab30b6627ca15ec297014a122c74282bd25d9122e32181a9014a) (ReplayFast.packedGroup 6 0xd9c0fd80d508121ef411188f9136a06f417784891fd9035616a8b1b051a03540fd8367048e034405287bd1792088c47c81bd0912374206ac0a5048e0c4c16a8b1b051a0dac1b380d5080d0dae22b845508260064226834d07aa0f6493d9414851b07ec05280d106d60a341fb83db0ec2148c534436b86ce0352146c1fb048e02940688411080e1ef41228a6883f702942088245014a034414681fb1d090a36068836711ca06f41ae899f0626091c0528a5f1b9e12246e88e7f17920a321b3c55b048e029406882d306d60d9c534855b08aa113400e867b28ce15544a883d5036214d40908fad13fd0dae3de946a86bb0c4c12380a501a20dac1db8377281233841ae878f0f7a1f1c1698a5f091217c41dc8a6885a7030416943b992ee277c4e094d714c50d761db80a5048e0c4c06884550cf6519c1ea83db282a148c5348a5f09120d721dbc0a5048e0c4c6fb836b968a0c046838369869a0d0c1a8cbc905510c4e052841106a2456c5f1831284472adc3de82228627156c05280d106250d763b3855b08aa11341ae43518ab6034405282d306270d4418983678f8e3ea21aec9510aaa06c429a900c862703441898e8486a3091c05280d114d21ef474290d504461ec46e38a62848f091c05243138f3e297a169c6f70219095652f895109121e7c29a8e851d8a3cec200807b20dd091e0e881d5082222dc38182458dee148c254422394be2adc3978db483f71e6c0a8c8b714c504362088523095d0346086823d002603440528151281201220a8c0a501a246ec24d801d019203c6079804281a3126c00e81fb019a0544502916101a20294009892f01e22a0c0dc850f0446396c7c880751ed636ec6de807d1ca20fec4408eec83f7054406880a50446043411e801303f60122111c7c705a507ee0e883770cf6101c1ed90e907b60f5c1a4844d002601c40a880d10826103c4e6895f1ade2adc54181b10bda0dac7b78d4882a3126c0528455003a1f240fd81d50a421ea409b90d502c64a240a841fb8936029400e81fb237609b4064834b008507ee086823d0936004c00e80cd009202943e4837703ae35020f8c9ef03e226b2068c0a5116e034209bc0a50f92075429087a921aa059a068c1370bde043417a80a501a21f2458d825503f60c4c4f8835b0446090c12388f484870d7441e82448447104c207834907820f5c6b783d907b6273c2f6896104460edc03394c104850c4e08680a501a208f424d801304da0d2c021804884db46ec3e4801d24de44fc0eb80c883f7029406887c91d0a1e643e481fb07b650841238f9a84ab1f24742841303de256413682550dea172c7b886531bca07c490e426d83de104c4f881f503e22a6c4d786f51aed04de08682f5014a03443e48b1b1d0a1d0c09b81ef12b209b437a825513e207d454d425583de25643e48e850f320954a10831303ea13345374313899a278212ac2551bc909b60f784131ee217246f281f50fc22a8a09bc0a5021a08f417a80d10f922c6c3a181331d0a09b409b4133882610442bb81330e1e0bcc37a918c826f02943e4874316363a147f286171ee22afc09b82f32546198484388c11dba02943e4846d00ed09b611e86130f323f9430b8f7103f7139c47c84cd299629e2068c10d05ea029458d832303f6184c1b486dd04da0c4c6ab80a5021a0bd458d832303f609b41a882f306261b7420981ef12b24d9c17a80d1152607d44f5435183f6137c08681fb0dba029417a8b1b064609b41898b89117a22a440f88b523d60da4309823d08262a3c1a883b907960d9c53f82250cc2090c28986a886cf104c208840f0e1e0d9c88086d50d2e27143938dc48797115c226865f0ce61ab430f86968773104c208840f26d218c436a87270e6a299450189c5079e252c8804351821a07ec36e80a505ea2c6c191826d06260da430986f50df229f44f2833583ea355a189c7990f622a3a136c613047a126c20887bd1ee23a1403b86f50df2185c3d88a7d13ca10540fa8a3d1fca18c438184cd1bd229aa0fdc323021a0bd458d823d014a004c543848903f61ef41678f710dea1be430b8133153627c40fa8fe52056569495b89cf1e22019c4b0867b1bed07ee1918a870912043417a8b1b047a02942098411157e1e7c74281fb0e1e0bcc2f7826d049244f431b42f38826103c09b85e484db043417a8b1b06462a1c55f879f1d0a029411e848903f61c3c20984110bde187c54d82490daa1d5437c861713e207d4821849d20690926209840f0e4e1cd46e28a11139e0f3ca7d41fb957e2c6c0528457082611343398577154e198483a8e2921b2426c5e486310dea11b42e588c11d95043622b8413089a103c086878f03f6092413682ff0cee099c8e8426d9ade48aa124c78f014a0b3c0bc8249066a1b6417983b709361e3c12483350e2609b48b091df08120744381426d889a004c15791470e2605e405282cf04da4874154865306260a8c13090871ea6020c86c426d85b63c94754854927d6019c02d826d1292071c48843358e260294167830105fe48749f582f304da28343cc8a1685e7482c4e64249814a0bcc180806104924fac17f8179059e0cd44e689cf13a6272c8c8866104ba0d4219ac179059e0cd41dbc36b0dd22ada1b5c6650cce2a92124c077135e4644317862b04910cd61a8825d06690d4614482831d31)) (q (ReplayFast.packedGroup 6 0x265c2448293870e3eea120c3950512280c50684891d3d06d6145805b034e3a14aed80a514c22f2408081a500ea007c85781b50dda0cac6c5821d0482265a0dac28b00b63a14aed80a514c242bc5e4801f0fa63dc437a821d036a09044d689a705260f1c66d4241874e09044f7864713d10a4e4cb904f127d0a3616980a284db1b744ef425587920f0c50b424b818a04320d3c05b034e034a0dac9f1074e26ba069c75d01a6288a0d3c78f00b60294376918b0371040608081a700b602940da8f710373092c3128a22836b29843648dcf1c360fc42bd41a780ea04040d38e850372016c05295db04da2f2412a827f036a0a2e17582f7135906d613680a5038206d47f68489135909fe02d8a2d13360bbc14580e484db298436489c684ab016c74295db06a20292111c65f0cc2072e8808a288373016c05284130822004c5118a870e162a0c17b8a610daa1cd45018393072a27944d194092a9601220d3c10101aa3a140d38dcf00b61c4c0528f710fa506d60da8dc91cf62f2414c8ff4836b09fc6c08bc905262ed206ac71300b603543d887b51459069e052807500b60cdc1698713014505461c98a02823f1c0c051cfa92996028a080c0a50df21bb437b8075003a059c0658fa92996028c064ca87099229d2051c4df1dc501d6052807501461bdc37687028147040402d8075066e07846e780a51ee2028c46a86e509aa2482051c0a300b601d419b81e11b9e02940b7841308220322080c0a300b601d419b81e11b9e02942098411124a374c064c1a70da9028e02d8075066e07846e780a51d0a028c51180c91ee21892064c92500b6078400e934f1b29028e742805b00ea078419b80a5003a028c11180c902021bb434941018f46373c05286931ee22d1c49d8a691fce0402051c05b00ea078419b80a521be238c48a801d0192287428780a31ed504062878f6a81ab016c3678a2281a728c43d88a2c81a31c2c386863280eb01d400e80a508aa40e2050ca1f0a6228e203ac0a500ea03dca6590df150a248448e84c9124901d603a804700b602947318915124a240417881c101a63fa486f8f5880eb016c00f8013089a007403a8e63122a249433e816f038212146e78fed05c21dbc4848b83180101d600f8013003a03dca658a85124a19f4268892080b7029422b84550826007c00c844d003a03548b0815100ea0d2c1a6834307aa0f6408f80a107f201dc02d82a30552194c93d80d103b6010c10d80f7008e09845428d6281a30064209845700ea0d341a1844d014a03548b083d502a2016c154927b003a115408f80d111d2040202dc07501420fe474280d5003a11541ea811f07b6004c0a8916101a2029402d88e9009601248aa81010a3a2c9a080d0df003a149c48e405b80ea02841ea83d90026113409d834b02a203548b080d1014a10440ed804300b61bdc7d340a181aa007422a807507aa047c1ed83d9089a0cec1a48343069a0d2c0a89161014a104420784090f920da45e485550a22131c1458997120a2f3c4d181b91f59016e00e8455023e24744a880cd13fe267c2fe810100b6270473391c905d225da03ac151014a004c03a87c9057a2554202407582a2004c603815101aa458406880a5002611340da8a57123a28141368a6914be122403a81cb21d201c412a4075803a03248dd80a100ea052472c426d81aa06d450280d1123a054405280130f7a500c202926d27c606041468b68836b06d413682a6851b0074947426d814a0354009801d081e03dc063804912b2098422541b59eae02920d3c455003a1cd43a7811f1cc5054605281510f920fdc20087bd01aa45840688013034e341c96c82fd009206d41468c0104da0c4e2368c9684db09b42448e7e851b03548b080a502a21ef43e48401034e4b6417e81b503720d72136c455089a103c52f8ab7125e235c0dc854f14e214c474141b5889a115c33c8a8f150627143328afd08da295476541a785aa02940a887c9163610043de80d522c2034422a844d003a103c136892514ae268c37b805b051a06d40d388eb0646255a146c413082236041d086d50e6a280a136c2d5014a05443e48b1b07ee100406a9161051a24bc482848906ba09b414c831286bb034406a891d02a202943e487bd08aa113400e840f037a06c446a88fd0647235c2a790390b690c4e6e88bc920210a3622a801d037209b402d89ad0912497c7d5951884db360473f8bc909123a1c14589ac82a30544742826d06460a343cf8799150d0a367b08a8284db054416a8b1b014a09b437b8f711d0a2a3c55b87b1116e2afa136c15105aa2c6c74280d1014a295c52f879f0f6229a453182478dda3dc20a8c0d501a202940a8824514d224741ed884b04da277cae5839d13fd091605281fb88222c7a0a8ce8503f61e640528151048a1d820a8c0d1014a14740a8424585aa2c6c06880a508ae104c00c844d048a147425a927a848b0b5458d80d522c203440528455003a088c531891d238e42cc064811f1509088e86f80a483f70344052813788224de206ac0a508220074123822305aa07ec58d80d50a421ea409b90d506d649bca338be30195035611182d503f62c6c06a8247014a03440098a570a460b4c3b090d506d6255420341fb81aa0294068841103f5088e06a8247014a0344208840903f71f241228a5681ab091c05280d106ba) (q (ReplayFast.packedGroup 6 0x447c71140a3814201d402d80a508ae104c00c844d0eae1d44742807701aa0344518927b1f8a0c5c58d81131b6218bc90a8a271436433c6da83a2814302841f68b1b048d028603a80a50826104474287550e9e028406986d50146148c38587110192032c1d489e109a627c2065c93309a62482064c9e507522492051ce8501961c2c38880a301923ea2065c0cb023e1c4497e411f814a01d43a787550826104436a80d39b7e2c6a065c0a100ea02943aa8411003a148c10040a1814a01d43a787550826104418a86d50e220d0438594cd0c221154a0491c480eb029403a916101420c5437c94091ee209fa050c0a500ea016c06580a114721c34086814d023e4e9c0698e8517921de41a28a61065e066208fc05b0196029403a9161014228e40868a310e5e047a0a6c411081e12fc02d80cb00ea02948b080a114721cbc0a8814d1445054602d80cb13b6029403a8061014228e40868a3106be1cbc69b8a271446190c516848901a63a143029549034e22f41a188a90f1a197c353410d8e5e1bb498240a180b6032c51180a508aa11343b3815103723a143a986e50a9e028408641518ece016c0658a2300ea458422a844d0dca153c050814d0d76043602d8a23014a01d48b08a2d0912054408682d322c60cdc806415180b6072c511414d814a016c69281ca8197032c0a689e4823f349408f414d82a206d4742814d014a016c39a824b246506d605280750f1e1d841238a83274e0bdc53040cb814a032c3c787a30f6a1edc55b94e5155d032e0e080a500ea4584742814d01961cbc3b181b504960e4c052807522c23a140a6872f1a4a1ee408f8a108497016c1f095ce836b02940da83c70786251482789d681970294065827e84830ba44f7422184560cba080c3931421032e742814d0202032a0a6c075274e09040d34101814a01d40e080590826103c393873504aa04041ac83930532283450b83f310a647ac532876d1376197c3309101141104060e089ef13ea0bdc24482bd119e1fac04640cb814a01d48b0805b002611343b186ed019627c41c98a11209e4c6c0388265029a45ba065c0a50dda01d4146916080eb01d416a805b014a115458d82471d0a069c06592330e6a04041108a2314060e4c4f28397124a5054a0481de8443029403a82d51636091c742805b034e032c919873500b6029437290df0c0e08840e583970726092c26489df28122472125c921281227820e5ca1f09922872080c0a500ea0b5458d82471d0a016c0d38413019648cc39a87270fa61bb4207824b020228b451c89f909120f3c15485ef1b8a52cca8089bd0cbe072a154ca39145a104c17985c51452547c513410180ea032c16a8b1b048e3a1402d81a7014a48cc39a824b0202088637290df140213244ff410180ea032c16a8b1b048e3a1402d81a7014a48cc39a824b0fa61bb41cb8393072a0884080892e844301d406582d51636091c742805b034e029491987270e6a092c0e082550912088448682a911be0d8c1f9885323d60ba64fa82bd8826103c532876d136e197c330910113d50aa60e282a79ff60a5e2368e7e844301d406582d51636091c742805b034e0294aed92330e6a092c0e082550fa60dcca6d81ef054e5024482954b052e24041858929169618241109192854f032c052827f8dca437c303424b814a0b5458d82471d0a016c3e986ed1446280c1c989e5072e2494a04824b0dca181a065c07505aa2c6c1238e8500b60294009844d0f723dc437a86f904fe032c5438a8313ca29f41b28dad116a22fc44688570726280c98d91470616271469088b3034a0cdc53f888b0e09032e13f80a500ea0b5458d8f710dea091c74281a70e5e25ec3dc81c101960a9c5318a5f14b6336c1e283c313824c6c4ff40cb84fe0704052807505aa2c6c7b886f9048e3a140d3872f12f61154226801d05520af42a882e902ce532c06542e988aa11342a8805b2996077a15ec27f03820aa403a82d51636091c74280a500b6576c0d3872f12f60af40ef80f726ea4b9a15ec0a505aa2c6c7b886f900b6115400e8167282a032ca4380f907c24acc98442a984fe029403a82d516363dc437c86f5048e3a1402d81a70e5e25ec3dc8455003a03340ee811b1b2a443c5c3892f126624a4488838519b50a9e052807505aa2c6c7b886f90dea1b5c1238e8500b6576c0d3872f12f61ee4009801d07ce0a9c3c6865f256e0aa406682bd1b2a249c49789331252243418f84892a210af600980a50e5e0f9c3c692b700b6115400e95d52072068a154c2d51636004c00e82a9038a032ca19816485530c440b342a784fe029403a82d516363dc437c82471d0a069c397897b0f7200742a682a7209e0aa40b380cb01464d22154c01d038a060493a42a7803a03341538d9503022a12153c933099a248213fc0a500ea0b5458d82471d0a016c0d3872f12f61ee45118a3109be2872123c05b014a06e412380d2834f016c05295db179101d602d80a5034e3a14aed8075144628b4244827f0c862f2458a8b3284ff01d4154827e8533016c052819905ee4c6c506407580b6069c74295db014a01d45e482419b7e29820dac0a50dea1bb437c89e913e227bc17b8cda820327bca04824b11e6138452f40758552016c0d38e852bb6040403a80a5051629845e481b50df23dc46c587d3168e052c12089ad1346) (ReplayFast.packedGroup 6 0x1db4330813681ab032405080a500b60352065c0c90142029c1b28075014a1eec3c78ab705ee032c08f88bf10ae0fcc0db81bb1276502447c411f814e007c03a80a50f762adc2fc80a106ca1e3c38b86dd03f629a2065c0a5014201d43dd83c504aa4c6c4e940c9814e007c0508075014a1eec3c780c9156e27d42fc82f70726285c06583c712ce413c1d4893a81974ecc45f88570726285c1b283f3075206bc49d904f12cd032605280750192016c08982d5089a115c3dd801f0b9e19cc1108198819302841e480a706ca007c052878f0192032c08f88cd11a222e442b93b307e617e409ec13d1419047e05083c9014e0d9400f80a50f1e103c08f8a0d027a0fcc42a88b908164eca09ec1b7035e24bc827895e823f029c36f80a107920d940528075089a115c3dd801f0b9e19cc3c786610bf246043b6877127661ad429788b5117e0ea458d888d10ae174c1f98225044e06940dd81af010e047c8b088d5120223f44848d9b1841047e03a80a50a421642065c0a1014e0d9400f8075014a1eec3c789ef13ae17e406582410d621c5c45f885707e606dc0d7890d209e2512065c365119a234445c88570e2e0fcc36e81b70376277c486900711bd032605083c9014e007c03a878f0e5a0e4c4f782bd06ca233446888b910ae0e4c1f989ef072e06ec2fc890d11be1c5c803826c814f028403a80a50f8a029c4f88101014201d405287c5014e27c41ac87bb157e0f2400f8aaf0cc20bdc2e7878f0826104418b87352636273c11380c90daa1bd41e88a9b19ae22cc449885710660fcc04082b8814f01d405287bb0f8a2afc00f8aaf0cc2028417b878f0826104418a86f9014e284439a86d501930d341c640a787921cb43b688d110ae032c1b089892a960e544d7401f814201d405287bb0f8a1e3c209840f003e2abc55f8aa705ee0f2417985ef01921c9c39a82491422121c1c98a4d13e2189c4c48361014e032e1f98397037624cca0488f4819301d405287c5003e2a9c3878413082203244f883150df21b52064c075014a1f1400f8aa70e1e028420984110726284418b86d52636007c03a80a50f8a1bd454d80a1155e0bdc55387bb157e016c22b844d0cf2273c0bc86650c2e0c2c4c481f52065029e42991eb29f21db4a7889ce803f028403a80a50f761e3c209840f003e2a9455b82f3079217bc05389ef276622d48f580c901960c5c1a28a0d0bda1cb44a540cb814a01d44f787bb0e1e028422b84130822113436a86f5074e26b41c98a0d05324c6c33c81790299032605080a50e6a35fa053c0a500ea1eec17985ef01422adc1e4870f06ca1e3c02d84130822103c18a86f90daa1c9c39a874f141a029c45a88bf23d6215c3b680a30cbe44040cc40a78e2e1b748a98a5e81470fcc1cb81bb125e5024479401f814201d405287bb0f1e028c06480a70196047c09e801f13ea25b41e4815113d2269466d88b5036e06bc8f5890d128a0904827872d13ad054600991f2803f1c3c09e811f01420d94052878f0826104436f8393003e1bd458d8bc90daa172c39a81ef1aae25ba00fc13d0196047c0508075014a016c00f821b02a20c340fb9029074e0ea423489050a4240b20a8c11f01421e3c1c986df06ca02940a6931b12de0cd4503414d803e086c38780a500b60c2c53082ac827b032c08f8075014a1eec22b844d02f2189c310865f0cf202841b2878f014a4c6c09e89e913ba1b6c0df413d86ca1b7c1c99181090e27f208fc2f70141032e05080a500b6032c06ac1132a960a2a065c075014a1eec050870f0df2104c20883150daa1cd412a83650f1e032c45a88bf23d6215c1f9870f0df2104c20883150daa1cd412a8727081e06dc0dd81af01aa502447c8a650eda53c446e40d58e4e24ec46a88fd14ca0dc406d91331211034e0ba838111a9034602d80a5039a50240d440cb814a1c3c37c841308220c5436a874f01420d943c780132a921c5c36e915314b6187c310804c814f028c050836500ea02943dd878f15560bdc1e480a713d6032c1f9885511721c5c36e81fb14b9032605180a106ca01d405287bb0f1e0bcc55582f70792029c4f586f9019222fc42b83f3019706dc0dd892b281223c2064c78f0826552438b8a930dba171452e875721bd029e1b293b3117e0ea41c98857125628241f9904f035e2572051c0a100ea02943dd84130bde181430982f32666260c37a85c50b92194c10989a9074e27aa050c05b0f1e029403a8a2d0f7628e405087c5146203242098411014e1b543a780a309ce04f2053c05b00ea02943dd8a390f8a28c4516878f0dea1be451389db1b5a22d444691eb014e27e40658a2911664c6c4de40cb8f1e016c03a80a50f8a28c451686f913b61bd4513835f0c0a1b5c0658113066a25c2065c0a500ea1eec02d878f145a28e43e28a310df2276c37a8a271b5a22d48f580a713f2115c2268179263619e2064c315062e276c4fc835f0dbe029c46688b917121c5c2f785f92675029e39683cf0826103c532876d044626f2050c05b00ea02943dd8a39145a115c226870f1a5a28a43308e15014238b402d80a5093a028e86f8a1c8143016c03a80a50e22287c3e28a310a3a029a03ac0a500ea0324742874f0eaa028c02d80a11446104c2088a2d2bb6122436a8dfb1636264490b805f1b5201fc6e740c98146028402d8a2d048e)))) (q (q (ReplayFast.packedGroup 6 0x122e230845f88c63aba15dc43d0575115e31d9574879f163498683cf08a2071490d40a381461aca22ac3e722111136048812d016110d63da8ca8885338f416a8b1b1b1a48e475b442782b22a2475344219e3e0a64792441f8546491220dca3f097e13e42924187830e569a209c6431b4a0802208c639204d103e27e92e887730ee47a3440b8f0619e21f9c5d51e45001e2e8800687c3174411d43d3a0fa457c81643d1805e1e9a1e7c7571a3a305a1e6c0f72b364a621e5d5a327990f0e23d83c285af0b5c64543c987ce4f3a1e3c38516f10f1600880330b4a085a1e1c5010c8209221dcd2172145080623f863902a234b410041078ffa041a1dbc639261904ce31c813308fe34b21d1c2b325f50e161f583ef20c10e0602993bf08fa456c01892470596493c19e823105f601221b9cf2127963d4a1b5c4f708fa09221b4c651175d0d9e4178d0686cb009c3d34363905a4a921b0c09906a90d7e787806d20510d7694393a086b33cb4036905c86a300246c3433788f609b419743358062411ca15432f88f634b489a8248847700bc11d432b811e1f5a009c0131dfd026600980988647004c784431f8026302a18bc01315610c4600992ea861f004c5a642fd8026590a074c01301d10bee0098b8485e7004c6e542f18026109a174c01328990b4e0098ab8857b004cab342b9802644ea156c01308510aa600993628533004c7fc404580260112146c01326fd0a2e009952284ff004c997427580264832136c0130e61099600987de84bb004ca0e4255802644c2125c013220d0926009845e816b004c05a4247802643b2010c013004109163bc859084874a6c8a842418abe407211dc2b7258908e69fd9038800f09f415980068467096c14e85bf200a546c07892da8453096c036829d0b7e4f9c1838229223908be1c38aec844f20ac112c28325a10886a45967a8403004c89d85df05464fea09bc1370402118411042238026099c31c8ff908f6003400b804901e603e4b0791512c55088673e806d23b1080609b84611cfa02247f441fb80d639ec0418e3683ef55fc210413788ca04dc9d38461200504de09b8bf3036b020c0da41f3a4ce4b6a09bc06d026d07c69968274839b0e1c0f292828397024494241bf80264ed423f93c100624c4c039805322be3fe40ce833f06a603740998dec8377004c989913b021e45820d4c73f072104de2328137035206d62308fe883534584091806104f206a40da915b276a2e1c2308f65036f009c0db41b9805606de1908272836b11842318ffc8353457c2308fde834f0c840ccc12d04e505e624b948482eb1fcc0004133802618e489d847f00a63fe409985df0bae1954986955f0c69054631c847f170234b42eb8132829b0a0c6d0410182024e2209ec4f725e104de90b90028267004c31c847f00aa309c98e411f8d7e1422089c3211d21040623f8639200a0b0c14e825d0cf20c1439787bd233d035e117862122e1035637f91a481a71bec93540d181023c7a059d059242e3c7a056c0ad20ae12847be40ad893a127c7bb40018166000405640cb80264eb47fc919481930dbc10993e8814f45748dc40a5814a029c044807b1ff6485c78140a7814a3fb45b88fe8814b01e404380851e36485c82a40a3802608cc11c8020814305dc2b3841e80ef00d411d407580f23c6a02dc07d1e31007e03e8f20803b0cfc928401986820d34202401380b6028451680a500ee01d40508aaf014617bc00f8e8500b60064009801d081e1e7455b8f7106720d1458d86b305aa044c14590ff07a1028e2f78413081e1b0437a81f30265028603a80770bde007c742805b014a104c20786a123ce2c6c7b881330dea47441e8407580ee17bc00f8075014a004c8e38fa5009501de050801f00ee01d402d80a5019603444ed8a27014612b48e38a1d11c6105450d91550226029c4b840a380b60344051801f1d0a01d48f38a3101921b9c50e40d18196028c050801f00ee3a1403a80a50f660bdc58d80d122263dc406486ed14c627c454d8961082a0c3c1ac83c7149a192c53a870901ae034c06a8aa7023e273c98d8100823f089c331883081ab104c207872081a7028c00f8e850f66029403a80a10196034488982f716363dc43768961153627c4226801300e2016c209840f0c2e26240fa8fe50c62440c4e7830b00ce3c32068c2f7003e3a143d0807700ea016c05291e7154627d425691c714d21c7c47c9155014e2632065c0a3003e3a1403a805b014a004c37a80cb16363dc48f391c71b620122065c0a50dea016c209811305ee0bbc4cd82111aed028e02d8a2d00ea007c74280a3155e1e7455b80c914be192c17d40c9848a01d2051c0a113de007c03b807500b6029425691c714be23cc0518a97083629248aa8113130a029e0fa82428147029403a91c711e6007c2568a5f0dda1c2c05089ef00b6104c2088db10226261458d82430daa07bc0f88653185d028600f8e8500ea016c05283150df23dc40508a2d156e1e74b008aae8143029437c83151ee2007c742807500b658048f3401f814a01d43e2801f01921be409b80d50142029c1b2878f01960f2408f83f3036e06ec06980d10dba028c33084832301028e1f980a3027904de2e784130bde381c1e882130b91047e42991eb10aa22e405083c9014e0d9400f80a500ea1e3c38b86b10dba) (q (ReplayFast.packedGroup 6 0x1d421d85491e4d10ee03a826f88da09966c882011c8101d603a85bf04c237cc9b4843b00ea09bc1324505829e13f42a7865484cb018c03a915f1d2a099404d88751be6053c298426580ea16fc1308df326d2099421dc29d2c8e4f9c18383d704650996132807504df457c2eb426580ea457c0318e9504c2026c21b85bf1be618fc31c826f257200349b8832704ca11b47358ba127160cbc76242658c720edc13280a084df01d48af80631d2a21d403a915f00c63a5413084370b7e18e41db865501421d641328243801a005c9799397043501d62ef93a70876177c03a8081026e01f42f88e8f1b1a079414185e501ee02540a58243151214149f692d302d20e0c13745e59b1a190c6d2848b04ce4a740a784fd081e5234007801b2556099c2f295a08877177c03a85f1010204dc03e802f1b1a39a421d93b71d6217cc213848a8be73a3c72b80250f4d09be157826e8be3118403a45e5ac1e45422efc075010204dc2ef92010106020409b9163005e118402f8f772052415c7db80271b8117867de87a707a5177e03a85d780c617262308e94898701ec748407580ea4e9c26180750baa17247fd807f20a9172601785c90dc601fcb2645c980c209e48b0812322b64ed42e485ca8bab40ac03f8fe08b9300ac19085c90ba701fc1398b868b973dec03f8f68898701d49d38075005e130c8b1920100be088e7c19035004e088a261c07500be545c03a806104f2458c02f806324022da401584c3064211a483682731f99130e03a806104f2458c031920116d2014c20c86391ef63e447af8387056207946db826f291e21240b48f93077a11ec7cc82490ef2162c57084ff0aa6168407484c28b931e9c7dd43138626023676184691d5901d604680751d59090e04a814b04ce03dc6cc929d15cd01d603a8e048447424c81a8f831b823f02046c87500eb023403a80cb992e3ab203ac08d00ea0b5458d802f048611b46c98e7f0446032a2dbc17121f5090e031808d005e18e42368e7f03ee0954065cec502e210dc87d408d80ea0b5458d8063011a05640658ead206a37fc14a8267044603dc544929d25724b6c18581d9001e0794157816923fa4fb41c1826e819701d4046846d1b263a4401580cb084e3b12065c2d516360564065846d1b26305ca1485c910ce5724b1a885d0936169c20b40cb88665782046c075011a3ab431c80cb04ca4f241548987001a4aac81a8f8306660ca419089d481970b5458d8419019640d484a8f8308660c840a184b71f3e3f0427e814f291a156c2628b58811b018c04682a908da07da046c07500c611b404641f78b8239aa046ce911cb20c8476281a505aa17bc20c86430cbe02342e087ed096e39ac45684fd029e1aac2ad948d098a32d2065c26722524a5c94e961301ea03ec88b960f0485026e3b7869480eb018c74a887500c6512404d876f1d3e01d47f6409b80c63a54a2482ab0c72032c04d815901ee305c21b80a100ae13f4908809507860924063836d22ee1474151921e8143028403d85d2814341bc7dd80a120c1032e0319449055618e423d8265279216241518b35248a195c30f86290412457451b8f4b1d99026e0318e9502a200a4a2482ab005e106431c85cb00ae13f40a79337291a10dc26282a30cae19642d386f50b6e1d4436a809b09324d04a1b849b019605a420b885b0fca21940fb80688b97054403185cb1d29174e2e48ec48b97172c2368ec48b9700a42368e911cd60c84048812d094250a445580b08b9339ac0508ecc82a3396403d8f7a8203054408045c5a22e4a5a2e0ce911cb239041e8c02707a116e672085b588da3c9a2d9ce6b1b22364c20c863904ca37c40ac93c91d5a129c25291fb130e10dc3a8838713f61b5431f844a8b6304d473545a58ee61f322d1cd911b264d2c7208ec528523ab21aec27506b916662348f268b0f10dc43d457b8c72092428087330e72195431086728aef1ec45bf455b86621bfc3ac852a837f017c029803104ea06fa2abc02b047e11fc0189147055e09ec5cf8bc68aab017ca798fec8a6313f40f786390c7e16fc32a85310a9f1d643a8960b207115360a181311ebd15263218b330401151e992820080eb37ac2a3902b264a01d22a3c05903de080403a45318e1e0d4c1a6870b1bbe1e5456743c3812a052c99f432f87860cba293c4a300524584091810f1e223bdc1908091021302c49ac8108821f043c15c45138c723bac72c805508fe043c12445119cd605dc762450f88da425a276d3b109d9140628485a3092e0082276d1ad0a121afc2e444e38e5e1eec3af44df82c60f2e02b80950041082633b8a81059104fe26f9276823f09b408f875e81730e14ac18fec807707ac02a803b2b7e086c16980b9017a0f2a009d0ef08fe34b402a803b027e0824192801305a602e404b8093017a0f2c36a93950bc245d209fc21b09c24be409f44e184364be426b4161962e2c4c3028b18821f11fc02a8031285648648b082c5021e05849a681830b46008424b809c89bf0d248b88a8089ab09f478d44d384f209f40308e9e89a303dca1744cd853a096c34c94ff06824d42265c1432bd5131e9a586c3098d13265d88b78898f4d2c23f82b9269a1b1cab28508896b129c9c944af8d4a3932256c29d0c721a6412d86b90d8634b49ee875f243d12a69ef83378ea60cda15dc4190575) (ReplayFast.packedGroup 6 0x3964720859906ae3a7c158807508320e0c7358387025a024488a8ec505324f24006898729fe26e412782c887070ef40f9814b22be39042cc83571d3e0ac403a8ec728920aac20c814f09fa4cdc76686a107da053c27e948d081e09f400794ff047a499c17c817f106e570c4128383229107ce0a5915f077a39042cc83571d3e0ac40179449055607cc73585b31d8a168c0bb886f0fd201a22ccc14b22be12b474a814b22be21d22abce6b08530e1c0dc42378b1608da1dec14b22be190c6d283bd2696119c2308d8c878711b474a41f382b203dc27e8095291a4eacaa781f2877b052c8af85c906af052c03a8419099a096c268423788f618e481387790c6a08dc9aa82c8837309f409a83bd2b8a21220dbcfc10d123e0a0a5c14b036e017c8b1810e836f052cad681b900ea10641e1854f0aae10a42a683570b3206dc2eb45579d5a3b1c2ab8e908a9f4154244c46d1d3d0f0e0dc814b2b5a01d420c83c30853112ca2943c384c602242e085df078611841c743c3811206dc2f0426388ce07fe2308e9a837301b40a5c0750c7206e49d381ff029603dc16a8b1b0832112c912805125c600cc11e8263061e16e499f812302b20f0c21f95dd212d0f0e70284291d85052e23381b9274e144c03a81b9274e07fc31c814a861f11ec6968253228211ec1608488857703dc54481d9061e0f24987414b857603dc16a8b1b0832112c912805125c600d40198263267e05640a583c308f634b48a0960f0913167c54043c39d6211a4767414ba76e50d443787e90296118c736414b81ee052cb1483c306da098c0ec95f30615120e14c858913c612244f643ada5560ca20ffc1ff03720cae9d385b908ce144a0ffc1b90a9e01d49d3832b03fe01f42e081470bbe01d403e802f0832009c19084611d5e0a0c0f2840f001e023ca7f87d7047a2c120ffc02f06ae051c0a18ec31d223b1c756840f004e0c8414181e50b5a023c1d681fe865701d419593a700fa177c9d38075065601f42e083210906122c0a784fd0ab62d72195d3a706563a442ebc46d20690cae14193a706ae143c013802f0bae3ab40f285ad1b4221d4407832b081d175e9d383570832143c21f83211c0a053c27e855b08962d52207c14f081d143e2878ec68a9f06e49d3854f274e01f42eb85e188c239a22ebd3a70bae01f41e885df88c23a3a2ebc07d0b83118472b454f86ae153c2ccce6b08da3f022a7c02f0b8211b41b2903486af3e0c2368e588373190c1ab920122c2458c030812304f206e2293d02b1ef60d947dd4223804e0c843758815016106e602f8223034e301423181b91e51088e01782230106118c7be85e10052415a111c4d508d2088a26ad04320da3e440db8fcc86af17241ab442981ee3b14214938b1b3239aa214c4191d8a28fc9c584b71cd6052cb1483c306de2c3a1abce9510ea01d431c84190546195c1ab80f702b2112c02892e30192031a1abce9508da170473584fd029e4cdc74a84190ab611b474f8e911d8e449c72c8ecd06421a842258cac84d309b48cf42338cba4fec9ec4199851e0c84013819884031e745e141b784f606da0d3cf111dd613540138f111e363bdc0d38eea80eb08042df82611be64da403a829d2c8e4f9c18382c1046501d610082610b7e4da46f9915f03de01d42f7826904ca11fc03993250062451c979807102762d2c0ca835706fe0ddc1b884ab1b2a059c58480ad17322d5c5bb8b97161a1b7c3d98d5684d3080413080751be616fc9b4934b22be3a5423684611c81080603a8201274e01b41348429026e021c289c4611c7910a61348201274e01d432f846108ce10a2134c20100da4e9c03a85b8840301d41008269037648049da8513026e022c6024513837608ba137c4691e7109a6100826f2b5a104c13481370116021c74d84691d4109a6100826f0826144c100826f2b5a149c134435d80620d72293c20104de21d4209c4fd057109be74a826f10e909ce25183211f6202c2137ce9508c201d41378e9484d33fec0428eac840318e4100805304e611fc0df9219021e01cc01893c11a5a09d49d08269271e15ea139c41300ea09cc09b808b09a7118478b42738402018413c9161024601d47888ef71e4e3c6c015827306423bac8ad822f8b323ce2100c41300ea08040b18e6304ca11fc018807102760a8c0b484d3026e022c0438e671d1a0a0c11744d38546398c0b184d30a2721d482a44d384fa2cc417b82f5164a2c0c134840284cb2edc25792568403104c132805508fe08040188347068601c414c819c84cb01d45db8265095f022c09b4265a4aa099221dc089095d104e21d80750826458c8b0805f021e0184091827908c23ba47878f17036e3bd20dcceed1e2606e477c4413887618e420984d30b91104e321843b1b4a18e42098165150a144c74a8d7b08fe486c69682a315d6153a289c413150a0594321843b1b4a01d431c851308fe486c69682a315d6153c23488c68a27187404484691741104e21d84130b9110ee21d807500b2458c02f810f0a263c9c2938f38887701d431c843b09a63c9c03a86390876134c298c46d1c81134e02a847f0062486c696827515d6406221dc0750876134c43a8f2689a72a140b2863908fe48bc90d8d2d0546060c298854f0512134a2a7c4ab16622c0c594854985ea02b2298d2870f2a370c58e8db88877))) (q (ReplayFast.packedGroup 6 0x7b69d7936b24e1073604a8057064e0c9499093ab20724dac146865c837f3d9c12041bb9ef604b47dd4183a6ea53bc1c641578c7243bc926410f8afa418205dd32126b901a6002806880cb0224834403f80ea00fc0368065030601640dd81bf22c2018458582b9021e09e415880bb208611a481a40bb88fe4f04a1582c500da0abc989816902ae048c02c8b0b006201540e6950f27420c3c2a58c2104d60df42a18d0f03da008405d88ba839b07347e5430f806201b423f8073061e069a132c06d20a9060e1ab8265007e019403a81831bb22c2a1abc87500ca438a132c06500ea3aec032807504c9060e02a950f006201b423f8182854f118c74941838306486a032c03f00ca118403681bf021e458c09b808b054d0ac6a1582c500da06fc087847f278206ec01880550c7234b49d0835d254e15ea153c06d037e04220d3cba300e1060e9ae854b05610196233846100ca00fc04582a680cb00fc02a8183269a0a640328e7c8307069c01f84610c8636942318e7d2a1e00c4036847f00aa486c0c18eaf26ba13e426082b18c72343c93d82a328090a9e0368e9a834f00fc03a846100da3aac0449052827b021c74d406588d23a0201fc03f083e04f49d384ff0562107c09e838300a60a6415380651da6176401f8357274e2f348ad85ad034e01fc2e5906f0aaa351c0a64357a74e3bdc03f8fba856304f420f93a709160a9a0d9cec70e2a3b3209ec483054e01941c18ed3083e176401f82b106ae11b414c8ec71c8239ac2d6816b033e4ec414c8391070e0a0c4ca89470ca647bc9e194e3036604f46ea42b1854e107c15884ed1d210ac6241841f0a62019420f8383054e3b4c03c8e6b1d8a0a0c3f342a780ca0e0c769841f0bb200fc8078f031fc22e1c15393a71fda08fc1478ffb005616b40f293d705620e1ca30880e8707107c1de84dd274e133c1c18f3889ff175478844ed80f23c42267c469099d137643a84cf877a107c24193a7091717d482a4483883e00fc065c0cb1e4d0ef620f803f07790a9e01f82a7083f118420f803f09064e9c780808b1e2d120e20f803f01024e9c0418fe8883f1184241841f007e1372241ce3d083f1184040841e887358941aa44218b4210c220fc03f00fa39f2208cc1329c10f1e190813916a506162c1856d218501960c2803f00ea0194799906300fe4022032c075007e04dc0c2806501163c621d6c4090b2a0f1a19ac07500b5094e22395dd211d06169d3803f00ea06147998ebb00f240220c2d3a7026e01940438e3e80cb020409b403f807e4584091916300be48049d3805300ca17640c282530372545c23490c91f9a3e4483685ad0122128411141b99e4e0ccc82a909d21263f0415881b88577118c81b425388c2042423180831e51061631c92ad0bb211dc01b818509fe162c2088779046e411c31a81c51bd2154a0c2c639255a11dc27686550e9a1404284849300810426231905680cb00fc8b0812322c6017c900807500ca40fc7e590b51f1e0c840488027093e0422032c03f00be4e9c03a80650106118c79a406588c6419201fc335057606142ec803f083e3a542368064836f01ec79e40659d223b1c74f8ecd005616b4222828f047e1c54350861b112a204442e86eb0006105c72c831d093603dcad9403f830a0cd415d8ed30bb20b5458d8253007e01942368e911d8e396401585ad088a12841418417226e3682032d0351e4e3ab47e08f83004a0a24a2081b700ca1e9a15dc1851c0a02320c2c4670a26172419a86431b4a0f147698253006e118415d403f88ee00dc31c82992792005400b83ad01ea061401f43ada55634b48a0962b2c1e563215dc07d1d1e395c19082bb1d620eb424142bb9cd215940bb842084a711dc31c8d2d006e03dc0ac92b92556094c99f80150036024c15d44219cd23a3c72b8025071e0c8404881050ffe1ff43f98879016202a4267853a850b0a141488f0c88331a8c72743c588ce122a19ac075062601d423384611d55052e0a58e1886273aec132c46d211507de8b8867480b7016c91d906280b7016c71f80831d39016e044805a8297363c03e8da6807334b401c407584ca457c0fb847f029601d420c806d051600c40b78312863711b482a426584ca10640fb807508960cd2189c44b0bf50c3e018813b067e037413592da84cb01b40fbc14b00ea10640fb915f04ca026c14e825b060e0c341178dd11b2601e46d5422f84b60f14afe41f7829608bc13281f701364ed48b0806122b6048c13c81a7005e17542e585270642009c2e941f784ca4e9c2dc814b04ca4e9c1178075022e032c21c846d03ee052c9d38e7f05aa2c6c03a84190c72112c1898ec505320034026804b01e60c3a189c02f0b6d07de0a593a704ca01d431c83570506032c08b84390b5a11b449381f71b4209544078ec510ca50d2132c22f029601d432f8137011602041898bcd23d2099421093b522c23bcc0918bfa8627052c09b808701024e9c289422f82960c6c189822f077a01fc2ccd06d08d241521ded00b08d23fea189c31b02964e9c189435786ae3a42189c3130b710e0e03f906c8137026c13243579e2201e47f0431b829604dc04580810636118c78e431b829604dc04393a7091507ce18d840e8297052c8af83bd03e60a2c9a58dff08da364a0f9c1f30296457c1ab83c283e70ef40a5915f03e6) (q (ReplayFast.packedGroup 6 0x18e4696809b057b030406282a990ea3a52119c23305de0bac16d8c8c846708cc61e82e118a908ce17b82e5187107ee5058605141d030618c934a813700fc01b807708ee18e4696816300ae02541e58ad914420b1404d80c0832b0654a938cd4832b06541d5839f198506566508399194d031e6428c95073e3202060c16300ae2b6404a84770c7234b408591530306031a04dc07702c6015c56c84770c7234b401f8095144200dc1e582c501820314024825f251a01ae04d81fb00d6022c49c4161829234b4ae983890305031e15e95d2817b0e6c662407380e64c0205bc3a7072a328a03bc4770c7234b401f810b018e0c54193807706962a040a49541032a025404b80bd016e1b543bf867907ae07640b041cd90ee2cf20b0c037064e0584025820f284610949fd85590b2251520cac03f018e0c5423b86391a5a00dc03b81492a820c9c08584dd01264ae40b0ce6329ba058208bc1db03b21f24271830e80ef031c18a803f08ee18e46968325012601dc9b592b88127083c32b4077818e00fc18a807729ba0c9423b86391a5a58941aa81170bc6135a03bc03f018e0c5419284770c7234b40ca801b01260d549ca92670bc601da0cac055007e031c192831508ee18e4696936b004228841c182050329031e23b8639018a031c19d8149075e031c31c8477029203140e680372212026a063c03f08ee18e469680c7049e097caa38ac5006e08ca063d55b0436006c0f480c72a9e4db20e6c4770c7203140e6833b02920aa41d7c0f703b20df61fc958707b64f3a187d5870cf10aa623b81cd007e00dc154830f0cba087400d95e7018e0ebc023884c861f11dc01f80c5039a00dc31c814922120aa410183cb1cc60c3c0239271072246641be8783229619e437683d707ba045c74a8ad308862d521c8c0210cfa121c496437d88ee18e400a91990f0619e41eb837d282223b4264848507910df62a0935c861f18e40678e71057b1bdc32a42a98c720524884803f04360124af394c322a6060c5128e6302c3058408b414987ce0f8c33c4135829204d476b4149829204c47ed426b95a62d4c5b0839916a1073601f86431b4a11dc31c8d2d039a00dc9338233812644b407994e701d507363218da508ee18e4696803f0436006c0f481cd2a9e0aa20e6d4e72a9e0d520c7c18f1d86051c72c418f8292050c7c84145abf616c476140c5807e12b423b86391a5a0b5458d803f053a042c135814502c6059c02b80951442073406280bf064e0c94990936b057a1974119818f275e4ca436a874d115e164c45d41cd807e05140b1805702ce0254510826b08ee18e469682d516360a741c8830f06f9051613581cd028909ae23b8240839b073401f829d077a09ac32e43bda99a46eca394145839a36540a284770c7234b416a8b1b007e0a7408583910b8600dc12d8e55042e120c2458355099e036c06f8431060e19c41de859115ee3b14276c46d21291376990811a899f4b0401f448b807e096c01b9268890700fc1dac25b27c90e4601f829d04b6087a0e6c477048200fc0a284770c7234b416a8b1b053a042c1da839109060734192925f130e4dac14694d9121e240c1ca8913227e1ef455e8c5d0551120e01f829d05aa2c6c23b86391a5a0ed40638d6d29124db20a2c03f095a051221cc017042d107e3bc858b0fa50f265c58b750f662e321d7c6f72a1106867ce91671ab21e746794135826a39da0b0c1a102c107b65d38ba90f322eb20d0c1a10c2656ea0d0cbbf0c122eca0a2c1a1293e0b5458d803f053a042c23b86391cc6058c120898703da0ebc2e1814504b60ef499c821723da2d1cafb91a503560cba1dec639002e0cba0a2c03f075e170c0f681a108ee09044c381631cc60a741de8e6302c6261c0a243bda34a2ff42c88b7916d60e5459641ab91a624c449688fb11fe244c30981ab19bd05165fe8591028a2cb21d7c1ed007e0a7432e825b2a3907b60d0803f08ee527c120898702c6398c31c8d2d05aa2c6c14e8391076a0ebc0f6803704b635b448c83830552583c00b92ae83db00fc14e82d5163611dc31c8d2d04820ed48f68c2b26d60d3c25e879701b6539c0f68b37051a2b8c498891f09b6234a1d7c19b075d0ed6007801b0126093410b832506aa583c95743af85aa2c6c6b6838317fa16444914391a62e00fa1c1ca210551090601f829d04810aa61aa912d2771068615481a086fb085c008835d858a030402442b18562311c3f18cab0736331a0c7c095053a546c0c78232834300fc25681a086af176c57f8d030f5e1e94682430f84b24dac12542c185820c3c65c83a719ed0c3e1da83af194d0b066218c6d0756314a0d0c03f0582059c0d0826b053a197411c94cd04b24c9a135c29d0b86084c8d2830c847308e432e41a18582059ca4f84770c7234b416a8b1b007e0a74085825b2912085c135821f0036170c990811b18264ebc0d084ab01b6164439188ba8583015c23b86391a5a0b5458d803f053a0254510825b04d60b041928438858311dc01f829d04b609ac01b83cb00ae025451086391a5a0b5458d830f058909ae160826a861f00fc12d810b05aa2c6c23b86391a5a0a7410f85c32642030c01b80c125790b16a36948724510ac61f48ca5188d030e04a80c3019909ae9e783db0609090616093cf07b60c220f6c4770c7234b40f682c10791) (ReplayFast.packedGroup 6 0xb9c61240c582921e0c2ac40c3837e158c80a40c18ade158480540bb8b06157c2b590168133026405d8bbf0f6a2df205dc7b70aed02665d48ba70f662de203bce7702863d8a022c03f22be11dc03b803f0b860454061803703f6031403a8639017646946a580cd2b12101404c81d101ea075c022811f24cd01162e18115006e01340228057150a05fa022c477006e07ec02281792911026601f8037019a11dc0fd80c10b86469403a80490422081c08f92670132059454281612356240c8d1890a82c312ac0748e95081a2b1c5cc84db172102ee03b803f0b86045406180c50176060a08acc1d006e353402440bb807e170c085820d03c203d401f803700ea02ec1088207008e047c0bd927105e612540be809c8177078401f85c3006e5624196847703f6042c03a86390176522408f9545222e058408a40bb8b86042c23b86390ca602ec28041e1807e00dc23b81fb0b86042c03a863900920844103811f03c2083605d816483c307640bd81490622499a0c1c0c3007e01dc0628d9502ce060c0f0825f0422081c0bd82fa83c312ac58480ad172e2e6458686130d89060e0b38037007e11dc03a86390092097c108811f02f6092c0be92350862133c177417d840e11dc01b81fb0b86042c31c932102f905e610586530b4a05e20bfc4ab045905e623b803703f62b64010817926b905ee2558057150a240c489891b125a0bb4056411f8c8603c66d28b0b08da2cca061c037007e01dc061811f01e2084c024411f818600fc03b80c508ee00dc2e186391a96033407b95891ce215e417040cd880648b4a3f40c3806e00fc03b80c50186084c106804925720b4c02a806a818700fc23b803703f6030c31c810b00ee170c0669489023e0af40b1411f88ee00dc0fd80570796025456c820702c20d72066c21104164ae426f40c3807e01dc23b80370b86047c73880f702f6030c8d8826d22a6005406640c3807e18e4a8a80c3022905ee31c820b0ca60f2c1de81219cc609aa08fc03f00ee170c08584770c7239c460e80f7022e194c05d8114822f1f5412287ce817711dc01b81fb00ae2b6405d40eb897603aa08ac3bd16b504463c88d5c8177015c05d40df824205ec0bf926681270c3c193407788ee00dc0fd803f01be01dc0628639022a059c0b280c12b12015c049865d27f6045c264409381be00fc01b8077022a059cac4872508ee07ec0608165018a044410794cd009201340e881d3023e0eac904904d084a135c0498434822300fc01b8165022200fc0b384ab02ca015c23b803703f6030431c804928b607440e281d307c6140c904811f0306303c675854919e5060e25583ed015a34c43d98d32823f0c3c1d34115806e01dc01f81150cba047c18a94cc823f045401f80c501be11dc31c81e1043a097c00d8239077a2d6c2458408822b00dc01f80770c72045418a94cd0ca9045601f803701be01dc06284770c72078412f818309fe045454283bd023e242c48783931225047e01f820308ee091c9ae8497023e027495380e105d207640354115807e080c23b803703f618e402b825501322b64123935d24ce04541e4944b00d505f612f809924ce05f40a4811c83c311dc01b81fb007e01dc06281e100910c5612f83710091060e204837d1a3d05f60c1873b071231748c741178c7205240c0817d280631748ed867881bf031423b803f0c7234b408b8037062a093c023927121fa037c284837b2892483a1bdc11708ee031403b831506f6011c01b92710a12037ca4b863909fe1d4c3a694cd183a107c0c1919909821b4c24991110292595c31c84770e9a00fc0c184ab21fa00dc0858443150a3a545bd848516b60bdc10183910a9d142687e806a862b00fc23b86391a5a031403b811703c30c540f04501950a0ef413541e19b2a059c0f08b0909970074b2c41e1895602b45cb8b95161a1824362411788ee18e46968077018a00fc27f87530e9a00dc024804b04be093c25584cb018208242128501022e07848ed87bd279d140612f94cd006e11dc31c8d2d0216059402b811115b24fec10e86d5003612620f0c7530c72045c0f091db0f764f3a265c63908ee13fc01f80370092097c69680c50a021ef426584028a0301ac127825f006e11dc038889b02760a2c9c79267193a16448788671282113fe31c865489c73314654839f19fd133e0a4914e89970f5c33c44c9a99a087400d83e28223015c31c8111048d122e1be8404890f132c72e81471da112165be8b6f07262d72221c47700ae2b6431c8d2d0ea61d3499081832c19044608892ac874b48d401043998732332464f83a5195d10d62b990c887c711dc510812126ea060c33c838905910f2623b81492a810ef69ba94ef130d0eae60c83ab1abe1ecc67b43af997e10d465b43ab8f5a1eac3d28cf4874f3ecc84e4399971e2d9c1cf8b54872b076c83b81e087072c445d58ba9175a2a345788b42864f3f5418c8b22864b48240ca431984fa418218ac0c105510c3e830808301123932177d10b00d507ee3889502833f067c0fd91f105de0bdc3028a2e85df28ac1c989ec80ef18e423b80770292031401b9109055106de83881b71d8d0bae1c38cc481370fb467940938afa15c48724077806e00fc03b8639013602fc049804885c311dc69680c1006e4ae4912824f041210949dc9267158a399204dc03f08ee))))) (q (q (q (ReplayFast.packedGroup 6 0x390c229813f007e0ff41fb829d0e9a5214022929b014619d201cc03f22be00e2020c40906ea011c1ca4039802a190c03a8af5008200fc01c80ea8083190c03a801515ea012c0b780eb0e8600fc0af8299002e010498b817a8083190c03a801515ea00fc225811501ae01020afc075002a00fc0af931700b5057e3218075002a2bd4025816f0ea203ac42081ad02be45748b882c90ce9057e3218075002a2bd4025816f0ea203ac420803f027e057c26884cc82df00fc3218075002a2bd4075816f007300e40bec47f0c7234b49a58408807311fc31c829d058600e20b7c075002a016c0b7847b01d6005401f8639053a352c696825b095a011489f867725f2085a06bc6390b76170c1978a4b148e46dc2fc897301ae290a0b7c075002a016c075803f0c720a7412d84ad02be4c0c10f8d4b227d057e01f825b053a03ac3218075002a2bd402581ad280644fc10b92f90cea052c022413f81ae0bfc33a40eb807e457c0758075002a00fc09f829900aa05f4619844b022a286452587b3148d04fe075813f0c8601d400a8af5009600fc0af81a300aa4d3401881852a7201940df92a702de499a0dfc47b04d213820d1c075002a057c02d41858dda0c8c3af415f827e01d400a803f053a096ca76821f25f222bc26b804081d700fc8af864300ea005457a804b01d6464409f803f0c72057c98b81a300aa11fc20982b9062e042c28d8d2d01324d2c115925f0342061409b415f8c8601d400a8af5009603ac8c8803f0c72057c085805b08fe34b49a5859308fe190c03a801515ea00fc31c8d2d269602ec11581a0834701d400a805b02bf03ac12d803e82570b6416b8c0e81d706fc09f864300ea005457a804b007e18e46a181f70346015423f8d2d0426042c1158c5d279e19cc2f482c70d7a1b2c01d875f08260c5c0af81a1013204ac075422ba8060f9c1f29230842711fc02a803f0c8601d400a8af5009622bc8d786ed26e20cfc136875f0826069a0d1c639007e04fc6a181a2841322bc8d7937106fe01220fbc64300ea005457a803f0c72068c23f8d2d2695068e0d181bfa7ca00fa09fc64300ea005457a803f0c7216ec2e1813f08f60cbc02a81bf01ae19dc115825b041106fe31c864300ea005457a803f0b76170c09f832f00aa07dc109805a827f00fc00a8075045a06fc31c847f057204fc721422d8c8601d400a8af5009600fc32992be84270054321807515ea4d14025420da6e25622090c1630241019685c80651d7d03c6078805a83ef18e4029832e83c304dc80441bfa2be016a0d6c34907b60f5c0fb40739a9634b41ff8072809b01346b5929a8147028c97c80972671037601880710276015419f835301ba0c4410192da835722bc225915718464922025c03f22be012c00a8075035606b46c78de7011238620d6c44b297906ae02581a3802a0cd20cfc3ed09c5060e13e82891d3905f685f8ec100fa3cda08ac2532bba422a085d0bf1d82022483040f1a2be00fa075cebd0ad63aea062c58f24120b02025c015007e18e414e921f0cba34b42dd825b061a011433b92f90bd22fd410b834f0896010c0254045807e0a7400a822e80833afc236908e802b176403a864301e201140758299007e04543ab84771da645bc3a8875900a6005402a84f7006e07ec08586d509724e04291851d094a154402091ed1baa53345ad829d00d5010631c847701d600dc0fd8045022a1d443ac803f02161b5425c84f7053200549c0851d018a15440209117285a012208ac04501d60a6402a803f289e014c0358045007e513c075829900aa00dc8fd9589022a08dc0e28850822b4f242c4803f289e0a640298055186610148bd819a81d70114769864301d604541a38343068a369458d828b15b238746e18da912ea068c1648940822b0454075803708ee00fc31c817d1a9603320bec11508ee00dc0fd803f008a042c0be83b7248a170c108928b05be4cda0bec03f08ee00dc08a80eb2b12122a0b0c54d0a22390208ac0eb02fa0154029806b08ee00dc0fd8045022a1d6401f810b0ea21b540be8ed322de1d5c22d8053002e005402a80eb0c72562461981610cae067c290851d079a1264a6684bb0436499c54084250c16060c0d5830f21b5067e029805522ee28dca66830f033e436a0b0c0450eae00fc6198ed322de005c01b865302fe084c0d68161146d06b6830831913560bdc4cc41aba3820fb44ec839d13ed060e02990611efe3a940a191c0822b05f4029805501d601ac0228183007e0edc2e1858d0229060e0be805300aa03ac0c1819ba0c20c3c7ec8ecc830700fc6198a3282ff562495c933882fb11dc01b81fb007e0114085863924f64ab4098c4fb09f2521432a407782fa01dc098812d1cc105f62be854d0ace3b120bcc5670afa41ba075c477006e07ec01f80451da6042c31c829d274e01b412d8c570d324c5ca27817904820ef492283050336170c3a8927b28061654aaa86d5002a005c258817d2c1e4ce407980ea82fb005c10b953106e2057c0d681ab170e04c4745417b980610249e4840482f311dc31c829d262e34b46a592450b86101c12c810b06720db4945843926b905862908b5a818722bc8ab821e81830b6c05640bb818602ec0608f5d201905265f58be90f222f9a07ac0f50086522488b41119ab204446ad4115822a1f5208fccf318d2) (q (ReplayFast.packedGroup 6 0x37c02481d103ae010c29685291c2e45b4227843081bf08441018d3f0caa11746c2958a819b4574009921f0cba545432c85bb260e18f404e80d3006e10c204ec52503aa14aa049c07307f6024c225829d04b64484268933881270a74039921f07ea00dc95e81fb01e901ce1da819b002a004c039835714661c343c593090e6e0f9c3c28b3f06961954ae186cd0d761b2c108820b04fe120401b802125720272039c093002601ca064c63d071a0f7cabe834d1bc207ca00ad15f002a0aa201dc03b177d031e1ba836d01334984ac440419d9601ec7a04015808200541fd83f50132031c7028ecc818f096ca7f8d9d2535026600a8041053a19742e18b6d0132143c2258013053a1974a4a825b1811026600a8041053a197400985c316da560404c80c90896031a064c5071ce5031e34f843d018b349c69587911a5102661fa83fb029600fe12d803e8083457c00a804101260a74009848103360d5c51987370f0a1ce41244093a28606aa03ac6870d4241d2023c6a508321a34843404180262cfc95f80c306ae418400982cd046500568af8013002a56048ac803700820a7416680472b1248242c7840506960f541ec8075041e031c049830f0a8a4382049c11102920b940338f2108323c6a03ac1ef00924ae40e880430706516c08c8b68808f0054020829d006e16ec2e18211042a48242c7958900924ae420281d10cf60d341ea940716d24c8408e4041806e004c00a9159243e1974a8a81fb0b864c2cac4858f00ea096c70880c9008e0104202843107aa4664a8480df24e901d632e85c30b76004cac0817f0092006c0e8867b01ea13741ea83f500ea04d4049407596ca051473781cd0ad61a7c0884015802a1c2c38683571b65005600a8037018a34fc04c8203041e097c127858f064a01d41ef81dd03be03dc0238165292e10ac02b82ac8133004c039829d059a0262062c013002a01cc14e82cd04220266904858f0756418476c82f517f101d61b0898680e7450c69f9157115e00dc10d85cd0e3a1c9421886bf067e130200ac0130cba170c00a807301920312039c71d2412163c1d59061023e0b340958c5305c630ea00ac65d0b76487c00994d9061a032400a82b107ba0c2201fc0f525b50056103825921f209340748cca8027190c31c803f002a004c03a863f15ea03c402a807101320cdc03a8015002600fc2df863f0c862bd4078807101320384080847f0ef218d431c902700e634b4a3a810b003a31dc68393710199042e3bc825111624a9c1aa40e180aa18e425488ca813301c400980f1002a190c03a8af50c7211fc69680e1007e040402a863f28f6042c0f08409070a165c086825502c6398c04c8b790afe42fa04cc63902c6398c04c86ed065d0436009803f002a190c03a8af501e2040408584090c7201c4039847f1a5a0384128947b254e0d540189481062a261c090410b81e24d34038407388fe0b1c2054071802603c400a864300ea2bd431c847f1a5a00fc080863f00e2352c085810d0ea61d343e487c70daa01cc91682b9091e124c45d410d802600fc00a864300ea2bd407881010b7e042c31c847f00e2352c69680e128ea01cc2018d0719ce0de49b88591022a055a039c63902160054321807515ea03c423f807300e1042e00980f100e200fc00a864300ea2bd4080817c80e3004c07880150c8601d457a863908fe34b4070803f0b7e042c018826100e2043408ad5a5228d01c600980f1002a190c03a8af50c7211fc69680e1007e045c03885910c6a04543e941178216004c07880150c8601d457a863908fe34b4070803f0202094402a947b0b7e098403880bb03c208ac9e782c704d209b410d92f7058a059c6ca83ac821700fc00980f108fe18e400a864300ea2bd469680e104a251d408590ef098e045c38d80dd06a9042e01f801328ea18e4078847f1a5a094400a864300ea2bd42df810b0062098402480dd08aa451c1aa837f2b49042e01f801301e20054321807515ea0404a3d813306ae042a099c0f1002611fc31a8639002a190c03a8af51a5a045631194bc81e3005403a8639002600fc932947b00b503ae041843a81c304cc2a3404b84f6012a061d1430185034e38880d281af00c497940a381061dba038c28b269501962dd845680971a2c5ce4045850613c201dc713120d00e60e98050802701d400a803b0072190c03a801515ea012c00987bd008a00fc31c847f21de34b4721867325f24d2c6018402807701140784013807218e4051847f1a5a00fc009864300ea005457a90ef2696499c01880550096035c6a1804503061d5c03880dd031a0c4407093fb1cc6058c1028b208027035c01d80a3007e00e431c864300ea005457a804b1a8601143a6875300ca00c426b84e125f208640099397009100ee06b864300ea005457a804b007200fc31c870b0f72028c23f90ef18ba19cc97c85e9043600ec5a340a380ea005431c803f01ae350c05140d7807e457c31c80150072190c03a8af50096194c01f85bb0e9a1d4c3ab80d700aa11fc87782b90062131c6968859264252140b18497051a2d6a06bc01500ea028e02d8045807e457c01f829d0c8601d400a8af5009600e431c84830f7a01149818673279e4be417f8218808b00e4241864300ea005457a804b0f7a18e4721847f029600e43218075002a2bd402587bd0c72) (ReplayFast.packedGroup 6 0x426c02f801300ef11a486640758072005403a876900ee1a3c0508545003300649e540a18f1e02846d4800d1e210286261850d001901de00a80390a9d01d601c80150026010483a40398072017c03a8039002a004c03b80a1016e3d1490082b308523bea05bc0830143005403a846120b101de84180831e9d01d601c805f00ea020c23084631e5101d600a84d300ea1a343c786431b4a003400a807701330adc1b1822480ef118c81640758072017c00a801300ea118c7a440758106417c039c46920fd00e601c80890106144a02dcd5d2b0233ca01cc263002b4e9c3c782d51636003400980930072016c7488ecb1d8a3ab46c98769002a01cc0d98ec7008e16b43438d69228635c200ac03900b63b140098ecb0ed23ab4720878f05aa2c6c0068e91012639641908099002a01dc2248313005e01d203bc4a10ace1e3c94b822101f601dc65d8cb31822075c1ab40999d2239641908ec500263b2c3b48ead0f1e3b1c02385ad0d0e35a499e8cc080ef159c2508cbb0a3a32ca03ace591d5a00ac0098ecb03ca0a0c1b292d11cd6209c207808f0fb5019e19494db06da3e7202dc0390026024c3c782d516360034033805a80e7099c03a406788c21e3c7588eb71b1a1a343b4806704ce0054039807581ee056454492b925a6076411a896480e7395c1908cc106620ca4a6d875906da0d5a033ceb11d6e1da43c78eb3008e1c546b894db22ae450c6608c3703ea35a202dc0390f1e0b5458d800d0bbd00e6236801308ce1e3c16a8b1b001a40d484a8f2721360a543b4805b0ace005401c843308920c4ca1a8867104a4b4201cc267206a4a5caf094b11f060c840a18cbb00722d8a02dd0950026426c3b4903500e600fa023c7370f0a470c988403f856e4cc400cc82d0cd50056ac094f725a50046023807501a641c2006d15f007e066c01f8015001a03dc00887510eb20564b2982ab0daa52140f58e01079a14748bb8c030729004601f82a8801b005404c80132386016c3ac8011001a09843189369295a1204075865100320c5c98e80e103d6564a00cc26104850036008801500b6026401f8013059a00349f580d5003246ec28e8521039e075ca95804300ce320c5ec85fd1945019e1ce8ce3199a139c56a404395922efc2738b968033004c8e18099237603549f58ab5003231ac32880670406347c1ec95c30086146c29181d10492120401b8021246a22ea033d37128b6012420781d1008703a403b809c8033006413e8178801b004400a805b013200fc00991c301c2145c06a8043299a0c541b7800d01bd010e07085210086147474a801300ce194405e80f119520284240839d016e031466240bd87da0ea477384a11961028667d841519d9019e070852101924ff4050401999a20e6c65b4011802a016c3a88099007e004c16691c30b7e194c05e80d500ce46ec00c80c703e610141ec80110182148407a8b31188a0e7462540f581ea0ecc1d08ca281eb2dbc1cd8b5c81831d44a4287590ca639542df80130b76179c3268ab524f6120401b824b246a12444d095f48023085c008804903a2075c074809d02f215f40b08bca80cf194c3a88013059a038415582331d2a14840f9804308c206ea02dc015013200fc00982cd2386030407a826104be48242c7805b231210141a583d9098204046ae8c9317ca351403385371e9e0acc78f4101808e01d486484711d8d03d604c8013238603d431894ad00b646ecad7821a81eb026400991c32412163c02d91bb26e2086c02485cd03a2135c24381ec8183005404c803f00260b348e185bf0ca60354904858f0956324c63580c11a61026604c80f504c22384995820c81eb464410440998b7e194c6d891af115e0262078c0e114560c5a075ce550cae18ec2f640e9974e33441ce8cb6818b0314211957481c33e740d080e10f6a1e8c6b840e183423e74680879b19f9037e009803724c61204328824881ab011c03a81b681a71a3c86c40c9a7f608745ad801b023645ba062d16f10b20d34282403f853a004c1da83f504b600fcb1c830681432d6c2908c6b1f3a028205ec75122de21640a784fd069a39d205bcce91a4e1e7469540a1875e02dc05e403f87ea0fec01f409d977e1e6c5e14073a12e1a1c84d405ba412163c0d04043977e08045be4015802600542df805b0caa1cdc31d845928ea0a8469f93890336098402180730c620d5c8ae85ec80e74cac9b8958900923044a68960680b70054a3a801327120b3415080732b02028402d819b04c248242c7809d018a03ac3478040818b324c16e8c24813b163c9048e950a9e027421b868d1a32324c6ae81110c46199c6aa40a18b7e34fc021409d88da3aa2039c01528ea0a849c485bf002601ca049ce0510ea0f147564073859a066c13092090b1e0eaca13932b18524dc4ac492b9182233c405682f51db1010e22480371dbe09840278d5101f6461487a4015802a010c0ad935e8087005400980732b02024c8ae80430902066c2f58019019a027464780c901a6195431e8b01089648dc444840507b2570c02d8e952bba031402380a11e79034e108864f29fe003412440c980e600540498019019a02748ae8013008617ac032865d0cb2170c31e80c92686034c252844b01aa3a54aee839903aa074426c40cd88b204c2021c0730126004c00a80cd22ba00dcac484050696))) (q (ReplayFast.packedGroup 6 0x13ca023c139158500ce01a8033241d010e021804700e6021c02f907908de4202043cea300fa02ca039c04300e6429c90b80831e9901ce2328042808f010c023807280eb0adc61e40739fe2034403180b280b70d446c140478086011c0458ba4808f485c021808b1ffd010e8378043212a485c79d805b00be011a02dd2171e76016c837406788fe4c4c03093c1276a03740ce40438086431a02dc07b1d89011e03f900c808711bc868403b8546197201cc78f0026005401c803b007e010c869900d20de1a3c1f8805b0812011c0aa8b7d22b604e47c940478026434c7e782b3070e011a02dd00d0176164c04e4043807600543c780430b06016c346807480b7010c01d80390026022c8414043807e00ec01c80150f1e004c80f8ff10d1a010c20483ed00b613f40aa935f1fc6456c7b6855b28e1016e7d682b3008f3314a698c8c808700ec00a80391fe21e3c05d85930812026a01fc03b0072005401f900d1d8a0214837403f807600e401f808701163a8a01fc015007600e474180891fe100ee9d38039007e00ec762807900da3cea01dc039007e00ec043803f802a00e4741900d00fa01b4782403b810201b47224039802a1e3c00980390076010c01f804708120e1402d84fd02aa4d7c9ff915b0ab6019c3b4807320560f1c7bd4067a0960f1c7cb405b8f1e0e142b7801300c20a8402d876900e63eec149812902da55ec083887880b741d47e9904b0332456c7cb4047807e00ec2b78039002a1e3c00980470ed210241c2805b00e63a7c03c806680e71e3c3478d010f164c2439b80c680cf1e3c1c284091e3602840098cf90f1653dc1f395a680b71e3c0098b3f18b2340434782891d3d011e00980b8807f4e9c0368013007200ec01f801500ce1da41f7878f00b617bc34380bd053a011c03981710a6102f60098b3f019201cc0b882891c81016e3c785950026019c3b4856f00b609e414e846d1c823b1c748817103ca089415b92e510522094016802f10fa226475d853f0cde112425985cf085d016e00980670ed20fbc2b7878f167e33e4236805b1c8100fe021803b0ade00e4009909b0ed200fc14f93f11f0614f49ff8fc0807f00e400a803e808700ec2b78039002a1e3c0098593008602dc04e8469219a1a3c83640b9a4b241d205bd3a70125016e0b8841117d5010e01d8039002a1e3c2c9856f0026426c02d8769007e0a7c02188c1050640d202dc56f0f1e415484d868f07e21da402d40679d9601e40368f40807f01b4065403b807200543c7801320261da401d8fed0d1e02e405b403b802a00e47fd801320261da43c7806700760a7c064828322be3f8201dc78f0026404c3b480670ace39fc009901300760a747f0803f00da3c0a033d64d052e159c3c7801320260a7c59f876900ce02863c7859480cf0a7c9f888c11ed23f840338cbc80872cfc6374039802a00e435282d50ad61e3c20483ed0b2a33ca01cc015008600e409b856b0f1e01d62ca809c807301b49d3804308ce00543c7801314aa1da401c85950ad61e3c03a40398026295471b8039053a026473c40398f1e15ac0098a550ed200e2039cbef08223402021c04308ce00543c780130d1a01cc7548ff7070a018413c82a12066456c7c093b502720c847df8a95070e0312039c06d274e004c3468a548087119c2b580150f1e004c2c98073008601b409b809d88120e1467940759aba016c3c583e7035e2f92021c56b0f1e010c3b480a08087010c04e4073802a119c009868d00ea01cc3468eb7274e417a03ac68d00ea02762748f2480eb1a34021d3a714a900ee0098039967e036200ac78f0026005401c80bd01a64254869807520de1a3c06a814f2402221ca868ec51f264eb41f6814316fa0f54202837906ee027401d80430a3a2e9a06ad06f1f9e11b4762916322be3e4c0cc904481a702f401c846708c2017c75840bd807202f484a8469218d02f601c846108c6427a01cc039017a1a3c3b4878f00260fb405b40c7a3860cec0cf93c30ca902de16a82b3016e53dc063401985660062063cd0122ba0b541599479193502f605e80c700ea034c02f8e9e818f031c05e801500da1b8a069c46d018f02f41328014817b118405e40c191424a9205ec0150f1e004c06380c101a60b5401c868d0ad61da400a878f1aba017c04483ed01aa340475580bd096e0cfc2628d4e81a700e400a878f0026034c0608075018e1a343b4805f03de0a8c1418c7a81ab520c44d910b1786073c68083b1072e35cc98d8ce481a7005403180d308c20d7a069c467002a457c03681fe81932cfc63d40c78f1653dc0c340c180721a342b587690f1e004c2c780a180b635741f491c3284e0eaa01cc0130072028484d83ed0182412c147846d1d9648048b18fd31f2e04b419083872592031692e83ba81830284009909b22be11b476540a18072004c050808908c23adc90091631f9206647c640a188c2028205ec82f0809028681e915f0141029e2318ed48143022475b4039802a004c01c806d20e900e600a8013007101d603680148073118401c407380da01ca01cc06d20bd005600a803900ea3cec837807b1d8a017c837801321a63cec86382b5085248047e740758072005405080750d1e1da42a2878f00260fb405b94f7014e340205bcc9b2b02323203ac0750072005482a805f0dc5028603a80390026) (q (ReplayFast.packedGroup 6 0x122490091630a4d0106021801300061e3c00a934d011a017c02086a50112020c04e8e4b07da38d416682b3070e0282020c043011a017c0018015269a3a5429880030f1e010c00a808d013a004c9a6805f00821a3c1f6807b056a39ac1c382cd0143321c8cd8c8c813b16240a781812b860774936838916010236021808d22be024a046c08d0106010c0018015269a0274900916308c63be478981991dd9027604680890006010c00a934d017102360218003002a4d34046915f1d2a02749a6804322be14c204ec0030086004c00a934d011a457c020868f1d2a01ec15a8ec3013a054425180a0813b010c8af8003002a29642ab408d8126010c0018015269a004c3c7920122c2458c0dc82cd024609bc26a808d0e8e128c04e82b50d1e326464891891de1026e611932b22ae450ca2c408b8e2a16ac6b340438086026c04580bd01c9022e05e804301161cac05ec4650087010c03bd56d20a9010e021805f00ee432c84c91631f2a128c001878f0ec20fb40a38747095615cc5cd8d3503aa33ba03bc04300be000c34d80c7212601dc25580d10179031e001869b0086017c03b84ab016602f63c787610e8a34f2059c0d118f101de8b18043953a1cac84c4003817a01dc059916322be48040018043269a118478b8ef51dd2066478740bd80ee017c021846101060422059c04300ee026e02f82be80ef000c9a68e9508c2010e021805f00ee41b404d920122be458c7dd8b2f018e40aa04dc0b320e501de021800301964584091915f22c64804009805f269a01dc04d90cc80ef12ac16680d1011a01dc06a8091259602f206ac02904fa3bdc7e98fb5056a4b84648882705ea1fcc409827280ef01dc84d40d3885652641d240cb8086017c06580cda19611ac84940cb88d21232021c54f0086000c0668ecd01a6048c06584f7266d034e00180cd1d9a010c049858b0eae475473584f7266e056472c80131d960e1c421888481a3127c24e8f82819b000c9a683c28087010c06440cb828a29640c740c9953a3b22037c58b03024bfc0a791d501c607743de85528087000c9a6847315d1000e037800300be010c038c4610211010e021806f0006017c8b1915f2402118c0388461057606647e1407188c23e12037c04300064584091805f22c6457c900807100de40ac7dd80c79ef60a4c20e40bd9f2e02767e98199209501be037809d0137424c7e68f912086026c01484a1279602446be409d811a11a403bc0771f8102362348f8280ef0244965406f80ee426a001c00300e601bc001804300e2190c0468da5017a118475c8eb71d6216343ab86910aca3a5404e8eab096e106c6a240bd8006023422f8461011902e62319442811b01bc001804300e236447668ec51d5a3b2c6c98093182e1d5c0918159029e39647358029094202440468e41013a3aec21b80b9017a3a4205cc02903de0c8401d80b10b4e1fd44308416811b024415a911523c23aec3ff84490fe64e4408980b080df000c037807383fe3a7a037c003008601c4039808d00de3ae47588eb30aca111c74a80930b1a1d5c0638d1923aa0e3c2258ba7221655840e3803b187e1f42046c46100e7000c02180711d8e3b347568ecb0d16111405c808d0b1a1d5c03991d51cb239ac2508091025a0324ab08e910b5a088a064cead1d8e1114762844b1d76343425b8a3f1a2502e676380711d961a2c7628e41056a024c2c6875723aa39ac0bb82cd070e2f541c58c8680e71d5c2c680711d961a2c6c98ec51b22056499b93e109d6113c22d80cd2516169c748859b047e01cc75d8037086246642ce40a189560282001c4670005027601884492a1e565a037c6910d4642b2001c31b09da010c05c806f01260274038864308da2ccc84e909b1bfe305c2c687570246053c7e080bd1f06024414880231bfe190c599903500760c842d385bd19b20cc4292849b01621fdc3f7881711421fec001931905ea0b746eb8cb6817b16fc1e780d6813b00c402a80f728a649cc0ac965304ea112431684bf27c238ac57581d9277220bc943406f89da010c05c80bd006201c4049846d212e4274345858d0eae031c8ea8f831f820274037910b2ac205a481a803b2632169c40188170dd501be84b844b2116174425b806f273a344a04ed097086610fc845889b2ac20272063c58d0eae3474018805501ee514c939815922ee09d4225933727c2076c1fc83ff08f2152c7088cca817b01c4236909a81730c6c03d85b4813b376c8a2803a80df01bc15795b91aaa2fb429a85330cda4b0c9a340438086027405c80bd1fea41cc04083f2817b017c83e846920b902e604e804301c902ce02f846f20d90276021846b08ca415200fc01f1d49010e04e80b900861d9484c805f295d022e0448eb48087119402140678116020c7804043817202740218dfb01663c9c05d8ffb018e02f49da80671f8254bc84d40c78172010c04e80bb1ff640d405e93b522b645847e08f830246009c54a80910ffe0c843f980ef015102f605c809d0176029475640bb80be2a72059c0b90166018c05c809d00be3a5205cc461242e11ac79f80b908d6027402f872a806716348bb80332571027604e80bb057e426205dc09d08d20ee404190ca817301fc808409d857e11ac04e40b380fe3fea050c2cd1921027623790928137410c1908f90810f20bc68a40738c32) (ReplayFast.packedGroup 6 0x39ac27e93371d9a06cc3b48567015a030420b85a70b5a3a4412d829d257a4c9c8df40c18d0e030443140ad89fa4cdc71893f70f1629b46b040ab802e00a404881772b321ffc3f9885f082e169c2d68e9104b60a7495e821f01da4cd2002c0170246053c0568e6b000a47843ff87f3089a02ac19080ed257a3a4204ec0171b263ab401b8ec71c82396432f847509ee162405d8e6b025a03c4748825b053a4af404e80bd013622740d991fb12620c7c10f40bd84b60a7495e81d1038a036488b830307ca488a056c0170246053c735809102ee4b7c8f04053802e0322025c053009602d416a915b015d014e00b80532016014c025801722c63b0a029c04b002e456c32f8e7f1d3e3b1c75d85d1002e112c8ad8ec71d7610fc0ac8d9309a2109c07b9225229a594c7628ee51a21012e0568053009602d600b82d50006402a025c0c3017a02d402f801722be012c7f040c385aa02ba05ec05f03c102d616a805f179902be00b80031cfd02b600b8053016a02f485a80bd2182190c05093a71e3a3df483d80ad07a64b1c01480ae817b005c05e80c320c64d6c0f040c3802e3aec05ec0bd274e01f205ec0171d3e005c76380b7802e17448938e411cb24b1c250802910ce217420b85a70b5a3a4414e88691d9a1a1c11d40b580a602d475793a720ad02d60298067002e4154043c01726b63fea029c01700a642d400b80532192021c029865f0ba202d2057c8670b5a02ba05ac01709564304865844b016616a468494951a15014e0298086815f217420b4053802e57748929529002e017c02940a1802e3b0a043c0870141029e00b90928143428c8508f29211a10fc33f4087802e3ab402f8ffa8107005c84e4081802e422a03ec01700063fb2033c0171d59014e78190110cfe403a012c0171d8e3b2433f8e40803f4e9c001401b85fa02d40719360802f0384230801b0212006c00f8017027a457c0744017802e0d7c09e915b276a02f200fc0df00371184036801701d24e9c2338e3c802f01f401280e922be03a400b801301ad005e040807d08c611840128053006e03a48af80831cfa3a6c7578f152b12096c14e80171d6215949ee8eb91cae03a4012829d04b64ce400d840f1cd20e3c00f401781d2009414e825b006e562478a915f27323acc03180130b1213dc23a9339013a02ec00b80c31d7239a4124857d0e2a0e1cabe8cd280a70094074915f00c6004c09b80dd04b60a7411495d7089648dc9a94025810201f4029813700ce009423080e90072000c9d3801301423ac2012c0e900064e9c012809280cf03a405b8002804b11840748003274e004c7478d8d1d6e109c34680251cae3ae419093db0176126c7348225262a1132029c05300ce06d4029806701d24e9c2308e7c80cf03a400193a7012603a400193a70026035c23080e900064e9c758856501d2000c9d38eb11d1e004c04c808680a703a400980af006e11d40338449085a029c02980eb018e118c80d40c781d24e9c07385cf08c62e4c7f74053815e019c0538475006e112476f84bd03f603a43218da509ee03d40298249018e481207ac0af08ea00dc0338449085a173c05380e9002639e474482b705064772053c475006e112421685dd0b9e07ec07486431b4a000c9d382670b8a0fd40c5830b061a0abc1f2827924460a9c8ee80a681d7118c7404067815e03ac031846101d239f49d3806681d703a400193a7012603a400193a7006e11d40fd84270176118407540f18b5a032a075c0e900263adc7478eb31cae00947348283056e47740f28321019657142fb8b04815f02bc09b40a781d2004c053400f81ee109c0ac92b90682003c99f40af88c2000c07493a700c63a3c638845f000603a49d38d8d084e395c05d83651cd1023e0a7858925fe060404780af03b503a623084650ff21194a53846529560d62073c0831fb9019e0338fe881cb4ed45c3406785aa000c03340e185aa000c25740df800604da06ec00300d5016e077805a81b307a4a7695f72911035e2308eb680df01bc97f818101124eb4071855281ab00c49e3847d032e451c92786150595032e065822481a307f4065cae50299031e0ae836927e100f601e84792216069c0738421062102f67db85391eed02ee0a785890302507c8fd93eb03b902c60488027064204b48f087ff0fe602c427280a881730c8456540a18aca021e75c8757010d027614e8757080221a43ea9169060a170cb1e8722811b163460b84012bb502260c095c2810f10042c687d10faa4c24a6d819480eb05d4413407180620d9c043804880873d0478885ad047e30c2020c47d006201549d493bf248e45849dd82cb249e49cc11880b4803f05dc048902f100a041200cc0bb1d9100563b48018802303dc5de4003808201c40218013000600549a6808900be16242a78011003e1a34230905e803f1e3c9cc809b0afa228c00f40118f1e0a8c03a80110d1a112482f8ea9051211042be8c5a80eb0a8c166808d1d1a3aa471d828300e90236151807d0afa0a1463440898086000c00a934d0082004c3c7809322c2458c16680ad0956166408780890d1a118c83f4089992234c40e48c1b17c101c60218003002a4d34038915f0b92010c038915f0082153a038c043000600549a6808900e2017c2e440718112010403840898086000c00a934d008241548318f1b005e)))) (q (q (ReplayFast.packedGroup 6 0xb6023815904ce03dc95c846d005a046c54480a103b1003e2858005015a01f4001850b000a012c0ac865f01ee59b404c808b001e00e40ac80f72cda11b4041400f82b203dcb3685891d4e109c00791fb059e0c040b1829518d5022e27785c708da020c0988687011502664578a6d019d01f604c807d0006028a04cc50b000a02ec02580990a16001405c80ad04ce02fc9ab846d081e027205fc65f089211b404e84fd029e4cdc04180390b1201ba04ec143013902860b48287030d0266050804b0a16001405c80ad01322b7205dc46d023902660a784fd266e11b404186870176026409640b98a16001423680b788e604c2050c04b0a16028400240ad88da0482050c18508da047404ec101052a05ec42192d08097142c002804788da0362022c155034a0114023813906420fac04e8b52808f05540228046802f004400b8024808b0cc437c86ff2a69005e00b804500a601fc025409da2d65962025c0cd22b6012c087405380fe052a022d3a72c2a456c9da804502b605340ab83d101d5011623580d9023a01140804017802e014c03bc11f08d6457c0194053918201fc0a5807726be05540ae8052812f456c9da8053821e49f4070401780a6025c32f80171fca3cac9da915b1dfa3bbc39e87f710560dca00bc65f003202ac08f828f002d025e02981a5179a01fc066814b0b5a1114043915b021d021e01580ef02720c84250841722e60002029d3a700a64ed48ad80ad006603d405a80ab0b56034203ac0ef017101965ed839f17ad014e8ad805300ca01a6235815e80cb11ac0ad80f10299014e095811d01b202740984025804a0282026c43f258d012e0778064804b00440d2806b0022012c01291bd00a5012e00880250096031c03496150096013406e802f03ca0a0c9d2404d82d205ac0264069818e044c077806700cb128409c832100ea0892012c1a5004a01aa026cde102dd0096043804b034a0094029803704b6019c4d880c1257a03b402680f301f20adc03281650b02025c1f78068812f0f2c6f0938503d25272034c1a502de05e40b583870386202c40487fd0fca01a40814065853a1d5c434884529b20c1c18685c30b7609fc04b82f0809b044c01484a1006e4af4076829d04b62b6c222865f02720adc00484170b4e53b4434821f2bde17340b2818301360c54a6689e70fe21604a068d3b183e21c4301400982721284431886110561fd49588001001209c41cd8276804b2b6c03389b10182197c06e844b004a02dc14e825b2236014489080350bd6019402681891ad6085c2e18723017e4a2c58393ab02f1009606e8adb00ce11140124087818e019c025802b15b616b422281a501e2089408988271052217c4008417093657240b7817902d6489a008c005002204140438002816311ac053401181420016002801102e206348ad818f180204440c89399026e032c05880e4832300dc2248475277a3b7a0c7d6150892300408382b50cbe00dc8ad9391295a481408880cb0442095c1a5832105a231fa0c6c171180207840178151276a456c8af818c82a305442358120831b04445c38365019500460088004830f07949d240438d1e4a9200bc017008502ce00b80b2830b005c2a64183802e06ca0bfc0170a8905f600b925a82f7005c1994179802e497a0bbc0171d9505d600b901282e3005c73f416f802e39aa0b2c0171d99058e00b8e2a82c3005c2c2415f802e435a0adc0172091055e00b90ba82a3005c808414d802e3e520a5c01720a9052600b9074828f005c8364145802e432a09fc017218d04f600b8ec4826f005c8064135802e37e2099c0171bf904c600b9098825b005c84a412b802e425a090c0171ff5047e00b8f26823b005c7c1411b802e37fa08cc0171f25045e00b8f96822b005c7c84113802e3962088c0171ed1043e00b8f7a821b005c84d410b802e434a084c0172199041e00b8fec820b005c8054101802e3f0207dc0171ebd03d600b8ef681d7005c7e840e9802e3f4a073c0171f69038e00b8fcc81c3005c7dd40df802e42f206ec0171d75036600b903481af005c82240cd802e40aa065c0171fc1032600b8f72818f005c74840c3802e412a060c0171b2502d600b8eea815f005c7a040ad802e3cf2055c0171e21023e00b8f388097005c7204033802e3cfa00cc0171e35004600b805f00063904133803308924e440088e9100323962019c0170006099c02f8d911b263aec025815901ee109c0198ead151207647628ecd02d250a443581908097005c02f80031cb23ab40258e912c8e5492025c01700be006675684a10032005c02f8ead0052000c6c88321011e012c226803f1cd63b340a7808c811f089c3fb404b802e0c84226808f1cd5001600b8005009602ac7619163201502ae00b915b015e39fc72080ab1d2200dc78a40ab802e456c7638ead088a02ac0ac80ad271a3b346c98427007102b62d6802b04f20adc0c988271026217c4628417047a126caf140ab802e456ca924005802e001416a80b5015e017c7b48ffb276a2e1c235901122be06647f040058096001400b906d1d86021e9d380170199001600b800500be3fb47b48f03201e23047f080ab202203c404340ab802e23047f0809d8b56032a03bc01700ed001600b80531c823b1c73f8e9f1cb22c6c32f80371d5a111401484a1056e027476280050156) (q (ReplayFast.packedGroup 6 0xacc033800302e2014400c827d00365724089840901de128456b8c892c9e52fc01a82ca803700340b7801700da000c0b881650b021a3c00c82b300ce00c400d8113004e1cf407787f70fe6228440692a5004a070a00dc00d02de005c036800302e2006403392170b7e0984060803100aa05e41d1952f063a04f4a43945d28b611f48a3813b01f2097200ac051002e0034033921702ee0acc060806d000605c44d8803100aa079413d93cb104e208c3f98813106a44ac56d8015027a11f427b93db049200640b2863b0d1e0be411e949b254e451c09d816f05961cf419e823102264e6c00d9272802b003413d80672796209c40987f3002e485c036800302e200540b28757005600eea97816e805707bc00b800d00ce485c036800302e25724089803b0b4e016a00ac68f002900360028053001a0114029802b0186005c03680cd0006032c9da805d01ce54bc06b402b802e01b4015805722b64ed4087853901c100ae0028053001a005c036800300a600ac0ba83eb22c2048c030827922b64ed402e811701d2042c1908387018a53ca015c01700b2014c036800303ca4f2c41387f31026015c8ad93b500ba00ac08880fb2a5e0462015c02b002e4584091806104f200c419081f9047a012407684a100010176036838080b3014c022801700da000c090814b01b204347e3805722c2456c9da8123023a040419083eb0745015e002800d00a7011400b806d0026554a022c01700da37d40a58003024200bc0868051007f456c9da80d5009500be00b806d1bea052c8af8131050250ac157931302d2000c090802f014e4ed48ad810102fa05ec0e5811c805f005c6fa915f005d00ce01f80cc804f009c0b781250225009e0a1812701f5006603983f102c9005e019800300d600140198003002e023c029802701ea00140558c010032456c05a80ef0089009e00280330006300400b808f00a60014094801901560a3c1f580ff070e015c05a80ef004e0c84048953d0775015e002815d27e20a9400980af059a05fc59d919b1671014e0028076802f001400b4033800a014c01980050655014e002846b023d0146002800c809f0014009800c809b593c16540418c76361487c964f009d005e234811e801b003408f8469011d00360368003001a010402e8105028e029c25592170166003c03091610b22005c03883eb19d5010602e814700820414084800f278a04fca9780e2801b000c006402d805a048201fc085018d00b60428066804b05a49e3813c801b003490b802e801b0034234814a801b11c4012857507d600b401f8061001e45840388591095633ac059800c807f0fac0a081670226127c07784ab158e132c5bb402d804a00fc007915f278a00b4026810b01d2037cae3880529e501369e28469009704b4a9781008083485c05340378fe220946e6400b802604c2002c037000a04340058037000a11a4084400b801600dc002810d08da05da01bc013008200dc0a284690261011eabe81a90491010601b846f016100de01b800b80be001400581750016004c0a8402380ae13f4124401188da05c2005c00b00464e9c020807f0021008e01180418026002e03f800a807b13f404a93ab2521005e2b48575027d004600281488017005c008800b012e052a00bd1e5001700440058017000a23048ad93b500c209e4061811709e203a2011c079000a05da005c0110016005c460915b276a11ac0a68023007a1764a9f403da4fa03ac07385af010d008e011844500d1008e93e80eb01ce57a40434017a24a002e008800b22b6004400588c122c24ed4030812304f2047406c810102f607940b5809103e10046011802f014d002e03c8066800b0014005801700c600f4008807b020d00f600b8005004b11a4090401780fe00f4020800b00c601e4012814722be005a01ec4690079010603f800b025e11ac01ec00b00a500d619d80fc8017002c03c800b000a02b2006c49f0239002e01a88c1001611a401a800b00c6005c9d3800c806b002c03184690049008e234800d88d60512005c00b001a018c46080248017002c006c03500cd002e0318017014d0016006847100060034285803d00160694031865f008212749d38005027a0a742ae825b04524f740c1809b0b1e34cc01184aa808300f49d38066801b0694031801108da0694031801100b2001401e800b1476000c14e825b27ba003201ec03700c6069402c801108d2018c0d2803700b200bc0084037a24a02dc033400b806e018c0d2800b00b211a40084037834a018c005800300b2004401ad3a7005f11bc098402d80aa00f2007d3a70081002e007807b001e0014005846d0cbe000c11480b68017003c238800f000a11b40054023aa9a000a005cb1b000604ac08d80a704b655340058475006e008c2398131053a02f49ee809b010647ec0bd871522de0a246264023811206049ba92228017000c053954d023a008c2c4825b023604cc09a812b0a5e197c225808129fe01bc8868051005e10fc2e8804d006a04040a183c1031603b4433886d0bd602443f8800b1142345c60a8bdf056e00b405481e70cde1e7c0b0835b02e6220a01fc50b012500b621f83e0800b003c2388005001e11b4053400f804a11a40334005801e0484285846d0009003e001800f00fa142c00282d516360564016808d08da046c0418427007d) (ReplayFast.packedGroup 5 0xb600981770566209c412885f1132105c2d3930d00860592012c019034a0014012846d018100960d2800d000a027c009800f0032005c1458031096a009c2368177027a54bc0b78025079602546f0954f2a75003e00c801700da01cc0d2800e8057485c002401d802e00c403680cd04fa00748ad93b50192039c0be8061070e0244152801301860acca9792850536035a00ec01700da00ca00dc1a5002e001402792168033005c0d28df50009002e144827d00e500060d2800b00a2005c0098000801707bc0d28017001a01b4005915b276a458428f852300c201c400c838100260a9200cc1ef001a42dc00b81a5003206540e081bd003600741908acd259e036c9be401d8ad2046200dc195036207040328bdc80330e2ca6995a68017005c02a803100da00340f781a50506002c25384a5000a09d490b801907d6006c0609343004e04f400e812302f2008c6f08479273a037425b803d0546314200ec017034a0034002921700da1294253803100aa09d40609343004e04f42b4802b08f2092401185190a2a05bc5bc816d003a183c57c402b802e06940068005242e1294253803100aa09d40609343004e04f4036809f01ba28fc25b8587004a0a8c595402780aa0daa00dc1a5000a021400cc01700da0062005c1ef001a42dc00b806d034a0a8c005800f88da0012000d2170001002e14181a5022601cc190807507d6132c62040058016014400080d9001e019c005810d02420014460803f0295003e002812100da02140a5400b80020364005802f00cd002e002806d00260292000c005000201b40a5400180020474016800b22b6029a005c02d0036142c090800508de002c098810d001e012a00dc001023a4f1401640018242003424d80ef064204e414783eb00021fdc415884f07760efc042806700361d2405393b502f5006e00593cb02190016002811e801b005c03680150026485c0a5800d00350096089815302dd006e001802c802b005c03680150296003400cc46d00e5005600a801700da000c0568085002b003400b8067242e05dc036800302e2014400a8adb0d16006c00c80252b92044c20484a119d9009600b800d00a2019c036800302e205dc90b801515b6006c0b2803908fa0064345805502de102402382ea80371a2c15993db027a00ec9ed813d0ad21d5c22284fd2b9214ac0898123005203bc250800904fa0fac01b8417106e21c427a82f8802b005c036800d002a031c0bb82b300ce485c001817100a200c42df801b0eae4f6ca3a930d2c5e04f469f8279024615a41f5952f02de5724089802901de128401b880b270e070a00dc01700da003400a80c702ee))) (q (ReplayFast.packedGroup 3 0x52005c0010222047402f8469022900269da804e800f01b400b40018002069400b801b0056007400c80170062069401280070866001400491190866004c00b80550062449c23c80d31bb601040114009803a021400740078012069400380048013006400b806d0015001e0128019001a126c2368113005204e40098177001e0fac00b81a50566001c22880ef006e002441b8899082e008456d803100da04ec8a3804d25e5008634586690bee0be2003c0250032003424d846d022600a40098177001e005c02a8031004e04f4a97816f004611e406e802d225e078c0108491005e2b6c3458006805f16fc1308ff30435) (q (ReplayFast.packedGroup 1 0x2e0018001000a001c009805122b60042003d217002d000e00380028013457c00480130002002c00f8005170e032c01481fd0642209c3f9844d0936) (ReplayFast.packedGroup 0 0x1c0058009000600042368004800f001c0024001800205c2002c0030009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39862 : (runProg 6 (evenMask 217) (s39862,get4 s39862 0) p39862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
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
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h38 h44 h66 h68 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39862 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,(R Z7449 u98 98),(R u1 Z5 1)⟩,⟨Z909,Z4484,Z909,Z909⟩,⟨Z1652,Z5354,Z1652,Z1652⟩,⟨Z2656,(R Z6546 u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u8 Z362 8),Z3757,Z7679,(R u8 Z362 8)⟩,⟨(R u21 Z1099 21),(R Z4658 u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2009 u104 104),Z5514,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2861,Z6940,Z2861,Z2861⟩⟩,⟨⟨Z621,Z4128,Z621,Z621⟩,⟨Z1238,Z5072,Z1238,Z1238⟩,⟨(R u101 Z2316 101),(R Z5749 u120 120),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2998,(R Z7072 u98 98),Z2998,Z2998⟩⟩,⟨⟨Z754,Z4292,Z754,Z754⟩,⟨Z1446,Z5146,Z1446,Z1446⟩,⟨(R u44 Z2454 44),Z6044,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3253,Z7236,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3515,Z7482,(R (R u65 Z34 65) u66 66)⟩,⟨Z936,Z4526,Z936,Z936⟩,⟨(R (R Z1788 u33 33) u39 39),Z5388,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2677,(R Z6616 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z471,Z3824,(R Z7755 u98 98),Z471⟩,⟨Z1140,Z4690,Z1140,Z1140⟩,⟨(R u44 Z2132 44),Z5591,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2877,Z6976,Z2877,Z2877⟩⟩,⟨⟨Z670,Z4160,Z670,Z670⟩,⟨(R u30 Z1324 30),Z5089,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2371,Z5776,Z2371,Z2371⟩,⟨(R Z3101 u108 108),Z7114,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z775,Z4340,Z775,Z775⟩,⟨(R u30 Z1508 30),Z5169,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u121 Z2529 121),Z6122,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3273,Z7286,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,Z7536,(R u65 Z130 65)⟩,⟨(R Z1010 u4 4),Z4568,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u44 Z1829 44),Z5432,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u101 Z2740 101),(R Z6893 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z498,Z3866,Z7783,Z498⟩,⟨Z1183,Z4732,Z1183,Z1183⟩,⟨(R Z2219 u108 108),(R Z5649 u120 120),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2934 121),Z7008,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4198,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1382 91),Z5107,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2409,Z5814,Z2409,Z2409⟩,⟨Z3155,(R Z7150 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u8 Z797 8),Z4388,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1553,(R Z5188 u120 120),Z1553,Z1553⟩,⟨Z2582,(R Z6254 u98 98),Z2582,Z2582⟩,⟨Z3297,(R (R Z7354 u98 98) u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),Z3637,(R Z7651 u98 98),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨(R u68 Z1031 68),Z4610,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u38 (R u37 Z1906 37) 38),Z5470,(R u38 (R u37 Z1906 37) 38),(R u38 (R u37 Z1906 37) 38)⟩,⟨Z2811,Z6916,Z2811,Z2811⟩⟩,⟨⟨(R u91 Z550 91),Z4078,(R Z7817 u104 104),(R u91 Z550 91)⟩,⟨(R u8 Z1209 8),Z5021,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 Z2236 44),Z5700,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2951 57),Z7034,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z720 u94 94),Z4244,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1399 27),Z5125,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2438,Z5851,Z2438,Z2438⟩,⟨(R Z3208 u94 94),Z7182,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z829 u72 72),Z4440,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1592 91),(R Z5281 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2633,Z6393,Z2633,Z2633⟩,⟨Z3339,(R Z7403 u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R Z7453 u104 104),(R u1 Z15 1)⟩,⟨Z914,Z4496,Z914,Z914⟩,⟨(R Z1656 u94 94),(R Z5359 u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2660,(R Z6554 u98 98),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z369 8),Z3780,Z7685,(R u8 Z369 8)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z4666,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u8 Z2031 8),Z5533,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2865,Z6944,Z2865,Z2865⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4136,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5077,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2325,Z5755,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7079,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z759,Z4304,Z759,Z759⟩,⟨Z1489,Z5152,Z1489,Z1489⟩,⟨Z2465,Z6056,Z2465,Z2465⟩,⟨Z3260,(R Z7253 u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3522,(R Z7502 u98 98),(R u1 Z44 1)⟩,⟨(R u91 Z964 91),Z4536,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1811,Z5402,Z1811,Z1811⟩,⟨Z2687,(R Z6624 u104 104),Z2687,Z2687⟩⟩,⟨⟨Z480,Z3829,(R Z7762 u98 98),Z480⟩,⟨(R (R Z1145 u85 85) u94 94),Z4704,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5604 u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2881,Z6980,Z2881,Z2881⟩⟩,⟨⟨(R u30 Z674 30),Z4168,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R Z1354 u94 94),Z5093,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2379 u102 102),(R Z5784 u120 120),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z3106 57),(R Z7131 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u8 Z782 8),Z4352,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 Z1512 30),Z5175,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2553,(R Z6138 u104 104),Z2553,Z2553⟩,⟨Z3277,(R Z7299 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3598,(R Z7543 u104 104),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R Z1014 u4 4),(R Z4576 u120 120),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u68 Z1854 68),Z5443,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2768,Z6898,Z2768,Z2768⟩⟩,⟨⟨(R Z507 u66 66),Z3880,(R Z7804 u104 104),(R Z507 u66 66)⟩,⟨(R Z1195 u85 85),(R Z4917 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2224 44),Z5670,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2938 121),(R Z7013 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4208,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1387 91),(R Z5111 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z5821,Z2418,Z2418⟩,⟨(R u30 Z3178 30),Z7161,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z807,Z4400,Z807,Z807⟩,⟨(R u27 Z1560 27),Z5192,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2591 u98 98),Z6304,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3306,(R Z7360 u98 98),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3645,Z7656,(R (R Z326 u5 5) u39 39)⟩,⟨(R u68 Z1035 68),Z4620,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u38 (R u37 Z1910 37) 38),(R Z5490 u120 120),(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6922 u98 98),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u91 Z558 91),Z4094,Z7847,(R u91 Z558 91)⟩,⟨(R u8 Z1213 8),Z5033,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 Z2240 44),(R Z5713 u120 120),(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u57 Z2955 57),(R Z7043 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z724,Z4256,Z724,Z724⟩,⟨(R u27 Z1403 27),Z5129,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2442 44),(R Z5859 u120 120),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3219,(R Z7194 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z859 65),Z4448,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨Z2644,(R Z6462 u104 104),Z2644,Z2644⟩,⟨Z3390,(R Z7424 u98 98),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R Z7465 u104 104),(R u65 Z26 65)⟩,⟨Z922,Z4504,Z922,Z922⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5369 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2664,(R Z6561 u98 98),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z411 1),Z3787,(R Z7738 u98 98),(R u1 Z411 1)⟩,⟨(R u30 Z1109 30),Z4674,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u121 Z2100 121),(R Z5555 u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2869,(R Z6951 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z651,Z4144,Z651,Z651⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5081,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,Z5763,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7087 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z764,Z4318,Z764,Z764⟩,⟨(R (R Z1498 u85 85) u94 94),Z5157,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6070 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3265,(R Z7266 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3539,Z7509,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z973 91),Z4544,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1817,(R Z5408 u120 120),Z1817,Z1817⟩,⟨(R Z2695 u120 120),Z6701,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z484,Z3835,(R Z7766 u98 98),Z484⟩,⟨(R u21 Z1151 21),(R Z4714 u120 120),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5621 u120 120),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2915 57),(R Z6996 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u30 Z679 30),Z4178,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1358 u94 94),(R Z5098 u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2388,(R Z5798 u120 120),Z2388,Z2388⟩,⟨(R u121 Z3136 121),(R Z7136 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4362,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1516 30),(R Z5179 u120 120),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2563,Z6161,Z2563,Z2563⟩,⟨Z3281,Z7304,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3613,Z7564,(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1019,Z4588,Z1019,Z1019⟩,⟨(R u101 Z1896 101),Z5456,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2788,Z6902,Z2788,Z2788⟩⟩,⟨⟨Z512,Z3886,(R Z7809 u104 104),Z512⟩,⟨Z1199,Z4988,Z1199,Z1199⟩,⟨(R u44 Z2228 44),(R Z5689 u120 120),(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u121 Z2942 121),Z7023,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z702,Z4220,Z702,Z702⟩,⟨(R u91 Z1391 91),Z5115,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2430,(R Z5839 u120 120),Z2430,Z2430⟩,⟨Z3192,Z7167,Z3192,Z3192⟩⟩,⟨⟨Z815,Z4416,Z815,Z815⟩,⟨(R u27 Z1571 27),Z5215,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2600,(R Z6320 u104 104),Z2600,Z2600⟩,⟨(R Z3314 u120 120),(R Z7374 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3726,(R Z7663 u104 104),(R Z348 u72 72)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),(R Z4636 u120 120),(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5494,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2850,Z6928,Z2850,Z2850⟩⟩,⟨⟨Z592,Z4104,Z592,Z592⟩,⟨(R u8 Z1218 8),Z5061,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 Z2245 44),Z5724,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z2975 121),Z7053,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z733,Z4272,Z733,Z733⟩,⟨(R u91 Z1423 91),Z5135,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2446 44),(R Z5870 u120 120),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3236,(R Z7205 u98 98),Z3236,Z3236⟩⟩,⟨⟨Z894,Z4460,Z894,Z894⟩,⟨Z1626,Z5310,Z1626,Z1626⟩,⟨Z2648,Z6485,Z2648,Z2648⟩,⟨Z3413,Z7429,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3508,Z7475,(R u65 Z30 65)⟩,⟨(R Z932 u66 66),Z4514,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1765,Z5379,Z1765,Z1765⟩,⟨Z2670,(R Z6572 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z443 65),Z3820,(R (R Z7745 u98 98) u104 104),(R u65 Z443 65)⟩,⟨(R u30 Z1115 30),Z4682,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2112,(R Z5582 u120 120),Z2112,Z2112⟩,⟨Z2873,Z6957,Z2873,Z2873⟩⟩,⟨⟨Z665,Z4152,Z665,Z665⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5085,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2362,(R Z5770 u120 120),Z2362,Z2362⟩,⟨Z3089,Z7109,Z3089,Z3089⟩⟩,⟨⟨Z771,Z4326,Z771,Z771⟩,⟨(R u30 Z1504 30),Z5162,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u57 Z2490 57),Z6093,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3269,(R Z7271 u104 104),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,(R Z7527 u98 98),(R u65 Z125 65)⟩,⟨(R u91 Z982 91),Z4552,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1821,Z5420,Z1821,Z1821⟩,⟨(R u101 Z2729 101),Z6887,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z491,Z3860,(R Z7772 u104 104),Z491⟩,⟨Z1173,Z4722,Z1173,Z1173⟩,⟨Z2207,Z5636,Z2207,Z2207⟩,⟨(R u121 Z2930 121),(R Z7000 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u30 Z683 30),Z4186,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1378 91),Z5103,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z5805,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u121 Z3143 121),(R Z7146 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4374,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u30 Z1520 30),(R Z5183 u120 120),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2571,(R Z6202 u104 104),Z2571,Z2571⟩,⟨Z3291,Z7334,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z247,Z3620,(R Z7647 u98 98),Z247⟩,⟨Z1026,Z4598,Z1026,Z1026⟩,⟨(R u101 Z1901 101),Z5463,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6909 u104 104),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4056,(R Z7813 u104 104),(R u91 Z541 91)⟩,⟨Z1203,Z5010,Z1203,Z1203⟩,⟨(R u44 Z2232 44),(R Z5694 u120 120),(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u57 Z2947 57),Z7030,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z710,Z4230,Z710,Z710⟩,⟨(R u27 Z1395 27),Z5119,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2434,(R Z5847 u120 120),Z2434,Z2434⟩,⟨Z3201,Z7176,Z3201,Z3201⟩⟩,⟨⟨(R Z824 u72 72),Z4426,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1585 91),(R Z5243 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2626,Z6354,Z2626,Z2626⟩,⟨Z3319,Z7384,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3752,Z7673,(R u8 Z355 8)⟩,⟨Z1095,Z4648,Z1095,Z1095⟩,⟨(R u101 Z1997 101),(R Z5503 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2856 u120 120),Z6932,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u68 Z605 68),Z4120,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1223,Z5066,Z1223,Z1223⟩,⟨(R u101 Z2307 101),Z5737,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2979 121),Z7062,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z749,Z4284,Z749,Z749⟩,⟨(R u91 Z1427 91),Z5141,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2450,Z6032,Z2450,Z2450⟩,⟨Z3245,Z7229,Z3245,Z3245⟩⟩,⟨⟨Z904,Z4472,Z904,Z904⟩,⟨Z1642,Z5329,Z1642,Z1642⟩,⟨Z2652,(R (R Z6537 u98 98) u104 104),Z2652,Z2652⟩,⟨Z3420,(R Z7444 u98 98),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3447,(R Z7450 u98 98),(R u1 Z6 1)⟩,⟨Z910,Z4488,Z910,Z910⟩,⟨(R Z1653 u94 94),Z5356,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2657,(R Z6548 u98 98),Z2657,Z2657⟩⟩,⟨⟨(R u8 Z363 8),Z3764,Z7680,(R u8 Z363 8)⟩,⟨(R u30 (R u21 Z1100 21) 30),(R Z4660 u120 120),(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u38 (R u8 Z2027 8) 38),(R Z5517 u120 120),(R u38 (R u8 Z2027 8) 38),(R u38 (R u8 Z2027 8) 38)⟩,⟨Z2862,Z6941,Z2862,Z2862⟩⟩,⟨⟨(R Z639 u5 5),Z4130,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1248 u72 72),Z5073,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2317 101),Z5750,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7074 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z755,Z4296,Z755,Z755⟩,⟨Z1447,Z5148,Z1447,Z1447⟩,⟨Z2455,Z6046,Z2455,Z2455⟩,⟨Z3257,(R (R Z7249 u98 98) u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,Z7486,(R u1 Z40 1)⟩,⟨(R u27 Z941 27),Z4528,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1797,Z5390,Z1797,Z1797⟩,⟨Z2681,(R Z6618 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z472,Z3825,(R Z7756 u98 98),Z472⟩,⟨(R (R Z1142 u85 85) u94 94),Z4692,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2135,(R Z5594 u120 120),Z2135,Z2135⟩,⟨Z2878,Z6977,Z2878,Z2878⟩⟩,⟨⟨Z671,Z4162,Z671,Z671⟩,⟨Z1331,Z5090,Z1331,Z1331⟩,⟨Z2374,(R Z5779 u120 120),Z2374,Z2374⟩,⟨(R Z3102 u108 108),Z7115,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z776,Z4344,Z776,Z776⟩,⟨(R u30 Z1509 30),Z5171,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u121 Z2532 121),Z6124,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3274,Z7295,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3575,(R Z7540 u104 104),(R u68 Z175 68)⟩,⟨Z1011,Z4570,Z1011,Z1011⟩,⟨Z1830,Z5436,Z1830,Z1830⟩,⟨Z2753,Z6895,Z2753,Z2753⟩⟩,⟨⟨Z501,Z3868,Z7790,Z501⟩,⟨Z1184,Z4908,Z1184,Z1184⟩,⟨(R Z2220 u108 108),Z5656,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2935 121),(R Z7010 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u30 Z688 30),Z4200,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1383 91),Z5108,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2412,Z5816,Z2412,Z2412⟩,⟨Z3158,(R Z7151 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z800,Z4392,Z800,Z800⟩,⟨(R u27 Z1554 27),(R Z5189 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,(R Z6262 u104 104),Z2585,Z2585⟩,⟨Z3300,(R Z7356 u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z300,Z3639,(R Z7652 u104 104),Z300⟩,⟨(R u68 Z1032 68),Z4612,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5479,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2813,Z6917,Z2813,Z2813⟩⟩,⟨⟨(R u91 Z554 91),Z4080,Z7836,(R u91 Z554 91)⟩,⟨Z1210,Z5022,Z1210,Z1210⟩,⟨(R u44 Z2237 44),(R Z5702 u120 120),(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u57 Z2952 57),Z7037,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z721 u94 94),Z4248,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1400 27),Z5126,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2439,(R Z5853 u120 120),Z2439,Z2439⟩,⟨(R Z3209 u94 94),Z7187,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z830,Z4442,Z830,Z830⟩,⟨(R u91 Z1596 91),Z5283,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2639,(R Z6454 u98 98),Z2639,Z2639⟩,⟨Z3341,Z7406,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3470,(R Z7462 u104 104),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z916,(R Z4498 u120 120),Z916,Z916⟩,⟨Z1657,Z5360,Z1657,Z1657⟩,⟨Z2661,(R Z6556 u98 98),Z2661,Z2661⟩⟩,⟨⟨(R u8 Z373 8),Z3783,(R (R Z7733 u98 98) u104 104),(R u8 Z373 8)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4668,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u57 Z2067 57),Z5535,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2866,Z6945,Z2866,Z2866⟩⟩,⟨⟨Z645,Z4138,Z645,Z645⟩,⟨(R (R Z1252 u72 72) u120 120),Z5078,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2329,Z5756,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7081,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z760,Z4308,Z760,Z760⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5153 u120 120),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2471,(R Z6062 u98 98),Z2471,Z2471⟩,⟨Z3262,(R Z7254 u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R Z7504 u104 104),(R u1 Z45 1)⟩,⟨(R u91 Z967 91),(R Z4538 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1813,Z5403,Z1813,Z1813⟩,⟨Z2688,(R Z6628 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z481,Z3830,(R Z7763 u98 98),Z481⟩,⟨(R (R Z1146 u85 85) u94 94),Z4708,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5606,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2882,(R Z6992 u98 98),Z2882,Z2882⟩⟩,⟨⟨Z676,Z4172,Z676,Z676⟩,⟨(R Z1355 u94 94),Z5094,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2380 u102 102),(R Z5785 u120 120),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z3112 57),(R Z7133 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z783,(R Z4354 u120 120),Z783,Z783⟩,⟨(R u30 Z1513 30),Z5176,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2554,(R Z6140 u104 104),Z2554,Z2554⟩,⟨Z3278,Z7301,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3601,(R Z7544 u104 104),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R Z1015 u4 4),Z4578,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5450 u120 120),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2771,Z6899,Z2771,Z2771⟩⟩,⟨⟨(R Z509 u66 66),Z3881,(R Z7805 u104 104),(R Z509 u66 66)⟩,⟨(R Z1196 u85 85),Z4953,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2225 44),Z5673,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u121 Z2939 121),(R Z7014 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z698,Z4210,Z698,Z698⟩,⟨(R u91 Z1388 91),Z5112,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,(R Z5824 u120 120),Z2421,Z2421⟩,⟨Z3179,Z7162,Z3179,Z3179⟩⟩,⟨⟨Z809,Z4404,Z809,Z809⟩,⟨(R u27 Z1564 27),Z5194,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2592 u98 98),(R Z6310 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3309,(R Z7362 u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z345,Z3647,Z7658,Z345⟩,⟨Z1037,Z4624,Z1037,Z1037⟩,⟨(R u38 (R u37 Z1911 37) 38),Z5491,(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6924 u104 104),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z560,Z4096,Z7849,Z560⟩,⟨(R u8 Z1215 8),Z5039,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2241 44),Z5718,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u57 Z2956 57),(R Z7045 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z726,Z4260,Z726,Z726⟩,⟨(R u27 Z1404 27),Z5131,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2443,Z5860,Z2443,Z2443⟩,⟨Z3232,Z7196,Z3232,Z3232⟩⟩,⟨⟨(R u65 Z866 65),Z4452,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u30 Z1620 30),Z5297,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2645,(R Z6464 u104 104),Z2645,Z2645⟩,⟨Z3395,Z7425,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7466 u104 104),(R u65 Z27 65)⟩,⟨Z924,Z4506,Z924,Z924⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5376,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2665,(R Z6562 u98 98),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z434 65),Z3792,(R (R Z7742 u98 98) u104 104),(R u65 Z434 65)⟩,⟨(R u30 Z1110 30),Z4676,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u121 Z2102 121),(R Z5568 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2870,Z6953,Z2870,Z2870⟩⟩,⟨⟨Z656,Z4146,Z656,Z656⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5082,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2348,(R Z5764 u120 120),Z2348,Z2348⟩,⟨Z3052,Z7089,Z3052,Z3052⟩⟩,⟨⟨Z765,Z4320,Z765,Z765⟩,⟨(R u30 Z1501 30),Z5158,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2485 u104 104),(R Z6072 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3266,(R Z7267 u104 104),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3543,Z7510,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z977 91),Z4546,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1818,Z5409,Z1818,Z1818⟩,⟨(R Z2696 u120 120),Z6884,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z485,Z3854,(R Z7767 u98 98),Z485⟩,⟨(R u21 Z1152 21),(R Z4716 u120 120),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2170,Z5624,Z2170,Z2170⟩,⟨(R u57 Z2916 57),(R Z6997 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z680,Z4180,Z680,Z680⟩,⟨(R u27 Z1364 27),Z5099,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2389,Z5799,Z2389,Z2389⟩,⟨(R u121 Z3137 121),(R Z7137 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z787,Z4364,Z787,Z787⟩,⟨(R u30 Z1517 30),Z5180,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2564,Z6168,Z2564,Z2564⟩,⟨Z3282,Z7305,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3614,(R Z7643 u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u68 Z1021 68),Z4592,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1897 101),Z5457,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2797,Z6903,Z2797,Z2797⟩⟩,⟨⟨(R u27 Z518 27),Z4050,(R Z7810 u104 104),(R u27 Z518 27)⟩,⟨(R Z1200 u85 85),Z4991,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2229 44),Z5690,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2944 121),Z7024,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z704,Z4224,Z704,Z704⟩,⟨(R u91 Z1392 91),Z5116,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2431,Z5841,Z2431,Z2431⟩,⟨Z3195,Z7168,Z3195,Z3195⟩⟩,⟨⟨Z816,Z4420,Z816,Z816⟩,⟨(R u27 Z1572 27),Z5221,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2616,Z6328,Z2616,Z2616⟩,⟨(R Z3315 u120 120),(R Z7375 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3727,(R Z7664 u104 104),(R Z349 u72 72)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z4638,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u38 (R u37 Z1915 37) 38),Z5496,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R Z2853 u120 120),Z6929,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u68 Z593 68),(R Z4108 u120 120),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1219,Z5063,Z1219,Z1219⟩,⟨(R u44 Z2248 44),(R Z5734 u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u121 Z2976 121),Z7056,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z735,Z4274,Z735,Z735⟩,⟨(R u91 Z1424 91),Z5136,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2447 44),(R Z5871 u120 120),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3239,(R Z7207 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z896,Z4464,Z896,Z896⟩,⟨Z1631,Z5322,Z1631,Z1631⟩,⟨Z2649,Z6490,Z2649,Z2649⟩,⟨Z3415,Z7430,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3509,Z7477,(R u65 Z31 65)⟩,⟨(R Z933 u66 66),Z4516,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1773,Z5382,Z1773,Z1773⟩,⟨Z2673,(R Z6606 u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z450 65),Z3821,(R (R Z7746 u98 98) u104 104),(R u65 Z450 65)⟩,⟨Z1133,Z4684,Z1133,Z1133⟩,⟨Z2117,(R Z5583 u120 120),Z2117,Z2117⟩,⟨Z2874,(R Z6972 u98 98),Z2874,Z2874⟩⟩,⟨⟨Z666,Z4154,Z666,Z666⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5086,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2365,Z5771,Z2365,Z2365⟩,⟨Z3096,(R Z7110 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z772,Z4328,Z772,Z772⟩,⟨(R u30 Z1505 30),Z5163,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u121 Z2516 121),Z6096,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3270,Z7278,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R Z7528 u98 98),(R u65 Z126 65)⟩,⟨Z985,Z4556,Z985,Z985⟩,⟨(R u44 Z1823 44),Z5424,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u101 Z2732 101),Z6889,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z492,Z3861,(R Z7773 u104 104),Z492⟩,⟨Z1180,Z4724,Z1180,Z1180⟩,⟨Z2211,Z5637,Z2211,Z2211⟩,⟨(R u121 Z2931 121),(R Z7001 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z684,Z4188,Z684,Z684⟩,⟨(R u91 Z1379 91),Z5104,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z5808,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R u121 Z3144 121),(R Z7147 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4376,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1521 30),Z5184,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2574,Z6210,Z2574,Z2574⟩,⟨Z3293,(R Z7335 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3632,(R Z7648 u98 98),(R u8 Z261 8)⟩,⟨(R u68 Z1027 68),Z4600,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1902 101),Z5466,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2804 u102 102),Z6911,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u91 Z544 91),Z4060,(R Z7814 u104 104),(R u91 Z544 91)⟩,⟨(R u8 Z1204 8),Z5013,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2233 44),Z5695,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2948 57),Z7031,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z712,Z4232,Z712,Z712⟩,⟨(R u27 Z1396 27),Z5120,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2435,(R Z5848 u120 120),Z2435,Z2435⟩,⟨Z3205,(R Z7178 u98 98),Z3205,Z3205⟩⟩,⟨⟨(R Z825 u72 72),Z4428,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1586 91),Z5247,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2627,(R Z6362 u98 98),Z2627,Z2627⟩,⟨Z3321,Z7387,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3753,Z7674,(R u8 Z356 8)⟩,⟨(R u21 Z1096 21),Z4650,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1998 101),(R Z5505 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2857 u120 120),Z6934,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z608 68),Z4122,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1228,Z5067,Z1228,Z1228⟩,⟨(R u101 Z2310 101),(R Z5739 u120 120),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2980 121),Z7063,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z751,Z4286,Z751,Z751⟩,⟨(R u91 Z1428 91),Z5142,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2451,Z6038,Z2451,Z2451⟩,⟨Z3246,(R Z7230 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z905,Z4474,Z905,Z905⟩,⟨Z1649,Z5333,Z1649,Z1649⟩,⟨Z2653,(R (R Z6538 u98 98) u104 104),Z2653,Z2653⟩,⟨Z3441,(R (R Z7445 u98 98) u104 104),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3449,(R Z7451 u98 98),(R u1 Z9 1)⟩,⟨Z911,Z4490,Z911,Z911⟩,⟨(R Z1654 u94 94),Z5357,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2658,(R Z6550 u98 98),Z2658,Z2658⟩⟩,⟨⟨(R u8 Z367 8),Z3775,Z7682,(R u8 Z367 8)⟩,⟨(R u21 Z1101 21),Z4662,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u8 Z2029 8),Z5525,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2863,Z6942,Z2863,Z2863⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4132,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1249 u120 120),Z5074,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2320 101),Z5751,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7077,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z757,(R Z4300 u120 120),Z757,Z757⟩,⟨(R u30 Z1450 30),Z5150,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2459,Z6048,Z2459,Z2459⟩,⟨Z3258,(R Z7251 u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,Z7487,(R u1 Z41 1)⟩,⟨(R u27 Z945 27),Z4530,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,(R Z5399 u120 120),Z1799,Z1799⟩,⟨Z2682,(R Z6621 u104 104),Z2682,Z2682⟩⟩,⟨⟨Z475,Z3826,(R Z7758 u98 98),Z475⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z4696 u120 120),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2150,Z5596,Z2150,Z2150⟩,⟨Z2879,Z6978,Z2879,Z2879⟩⟩,⟨⟨Z672,Z4164,Z672,Z672⟩,⟨Z1347,Z5091,Z1347,Z1347⟩,⟨(R Z2376 u102 102),Z5780,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3103 u108 108),Z7116,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z777,Z4346,Z777,Z777⟩,⟨(R u30 Z1510 30),Z5172,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2537,(R Z6130 u98 98),Z2537,Z2537⟩,⟨Z3275,(R Z7297 u98 98),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3577,(R Z7541 u104 104),(R u68 Z176 68)⟩,⟨(R Z1012 u4 4),Z4572,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u44 Z1832 44),(R Z5439 u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2764,Z6896,Z2764,Z2764⟩⟩,⟨⟨Z504,Z3874,Z7794,Z504⟩,⟨Z1193,Z4910,Z1193,Z1193⟩,⟨(R Z2221 u108 108),(R Z5659 u120 120),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2936 121),(R Z7011 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z689,Z4204,Z689,Z689⟩,⟨(R u91 Z1384 91),Z5109,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,(R Z5819 u120 120),Z2414,Z2414⟩,⟨(R u30 Z3173 30),Z7158,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z804,Z4396,Z804,Z804⟩,⟨(R u27 Z1558 27),Z5190,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2588 u98 98),Z6276,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3302,(R Z7358 u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3642,Z7654,(R u8 Z306 8)⟩,⟨Z1033,Z4614,Z1033,Z1033⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5481,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2815,Z6918,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z555 91),Z4088,Z7839,(R u91 Z555 91)⟩,⟨(R u8 Z1211 8),Z5026,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u44 Z2238 44),(R Z5704 u120 120),(R u44 Z2238 44),(R u44 Z2238 44)⟩,⟨(R u57 Z2953 57),Z7038,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z722 u94 94),Z4250,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u27 Z1401 27),Z5127,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2440 44),Z5854,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3210 u94 94),(R Z7192 u98 98),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4444,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1597 91),(R Z5294 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2641,(R Z6456 u98 98),Z2641,Z2641⟩,⟨Z3382,Z7407,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3471,(R Z7463 u104 104),(R u65 Z24 65)⟩,⟨Z918,(R Z4500 u120 120),Z918,Z918⟩,⟨(R Z1658 u94 94),Z5361,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2662,(R Z6558 u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z3784,(R Z7735 u98 98),(R u8 (R Z379 u4 4) 8)⟩,⟨(R u21 Z1105 21),Z4670,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2093 121),(R Z5538 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2867,Z6947,Z2867,Z2867⟩⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,⟨(R (R Z1253 u72 72) u120 120),Z5079,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2341,(R Z5757 u120 120),Z2341,Z2341⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7083,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z761,Z4312,Z761,Z761⟩,⟨(R (R Z1495 u85 85) u94 94),Z5154,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2477,(R Z6064 u98 98),Z2477,Z2477⟩,⟨Z3263,(R Z7255 u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z7506,Z88⟩,⟨(R u91 Z970 91),(R Z4540 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1814,(R Z5404 u120 120),Z1814,Z1814⟩,⟨Z2689,Z6668,Z2689,Z2689⟩⟩,⟨⟨Z482,Z3832,(R Z7764 u98 98),Z482⟩,⟨(R Z1147 u94 94),(R Z4710 u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5613 u120 120),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2884,(R (R Z6993 u98 98) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u30 Z677 30),(R Z4174 u120 120),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R Z1356 u94 94),Z5095,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2381 u102 102),Z5789,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z3118 57),(R Z7134 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z784,(R Z4356 u120 120),Z784,Z784⟩,⟨(R u30 Z1514 30),Z5177,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2557,Z6156,Z2557,Z2557⟩,⟨Z3279,Z7302,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3602,Z7553,(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1016,Z4580,Z1016,Z1016⟩,⟨(R u101 Z1894 101),Z5451,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2784,Z6900,Z2784,Z2784⟩⟩,⟨⟨(R Z510 u66 66),Z3883,(R Z7806 u104 104),(R Z510 u66 66)⟩,⟨(R Z1197 u85 85),Z4980,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2226 44),(R Z5676 u120 120),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2940 121),(R Z7015 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z699,Z4212,Z699,Z699⟩,⟨(R u91 Z1389 91),Z5113,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,Z5829,Z2427,Z2427⟩,⟨Z3186,Z7164,Z3186,Z3186⟩⟩,⟨⟨Z810,(R Z4408 u120 120),Z810,Z810⟩,⟨(R u27 Z1565 27),(R Z5204 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2593 u98 98),(R Z6312 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R Z3311 u120 120),(R Z7371 u104 104),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨Z346,Z3649,(R Z7661 u104 104),Z346⟩,⟨(R u21 Z1044 21),Z4626,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u38 (R u37 Z1912 37) 38),Z5492,(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩,⟨(R Z2831 u39 39),Z6926,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z565,Z4098,Z565,Z565⟩,⟨Z1216,Z5058,Z1216,Z1216⟩,⟨(R u44 Z2242 44),(R Z5721 u120 120),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2973 121),Z7047,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z728,Z4264,Z728,Z728⟩,⟨(R u91 Z1421 91),Z5132,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2444,(R Z5863 u120 120),Z2444,Z2444⟩,⟨Z3233,Z7197,Z3233,Z3233⟩⟩,⟨⟨(R Z878 u85 85),(R Z4454 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u30 Z1621 30),(R Z5303 u120 120),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2646,Z6470,Z2646,Z2646⟩,⟨Z3399,(R Z7426 u104 104),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R Z7467 u104 104),(R u65 Z28 65)⟩,⟨Z927,Z4508,Z927,Z927⟩,⟨Z1726,Z5377,Z1726,Z1726⟩,⟨Z2666,(R Z6564 u98 98),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z437 65),Z3794,(R (R Z7743 u98 98) u104 104),(R u65 Z437 65)⟩,⟨(R u30 Z1112 30),(R Z4678 u120 120),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u121 Z2106 121),Z5570,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2871,Z6955,Z2871,Z2871⟩⟩,⟨⟨Z657,Z4148,Z657,Z657⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5083,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2356,Z5765,Z2356,Z2356⟩,⟨(R u44 Z3069 44),Z7092,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z768,Z4322,Z768,Z768⟩,⟨(R u30 Z1502 30),Z5159,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6080,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3267,(R Z7269 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3545,(R (R Z7523 u98 98) u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z979 91),Z4548,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1819,(R Z5412 u120 120),Z1819,Z1819⟩,⟨(R Z2698 u120 120),Z6885,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z486,Z3858,(R Z7770 u104 104),Z486⟩,⟨Z1158,(R Z4718 u120 120),Z1158,Z1158⟩,⟨(R u44 Z2172 44),(R Z5628 u120 120),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2923 57),(R Z6998 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u30 Z681 30),Z4182,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1371 27),Z5100,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2392,Z5800,Z2392,Z2392⟩,⟨(R u121 Z3138 121),Z7139,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4368,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1518 30),Z5181,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2567,Z6186,Z2567,Z2567⟩,⟨Z3283,(R Z7312 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3616,(R (R Z7644 u98 98) u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1022,Z4594,Z1022,Z1022⟩,⟨(R u101 Z1898 101),(R Z5460 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6905,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z4052,(R Z7811 u104 104),(R u27 Z522 27)⟩,⟨Z1201,(R Z4998 u120 120),Z1201,Z1201⟩,⟨(R u44 Z2230 44),Z5691,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2945 121),Z7025,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z706,Z4226,Z706,Z706⟩,⟨(R u91 Z1393 91),Z5117,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2432,(R Z5843 u120 120),Z2432,Z2432⟩,⟨Z3196,Z7170,Z3196,Z3196⟩⟩,⟨⟨Z819,Z4422,Z819,Z819⟩,⟨(R u91 Z1580 91),(R Z5231 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2618,Z6336,Z2618,Z2618⟩,⟨(R Z3316 u120 120),(R Z7376 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3732,(R Z7665 u104 104),(R Z350 u72 72)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z4640,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R u101 Z1995 101),(R Z5499 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2854 u120 120),Z6930,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u68 Z596 68),Z4112,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u8 Z1220 8),Z5064,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u44 Z2249 44),Z5735,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 Z2977 121),(R Z7058 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z737,Z4278,Z737,Z737⟩,⟨(R u91 Z1425 91),Z5138,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2448 44),Z5872,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3240,Z7212,Z3240,Z3240⟩⟩,⟨⟨Z898,Z4468,Z898,Z898⟩,⟨Z1640,(R Z5323 u120 120),Z1640,Z1640⟩,⟨Z2650,(R Z6534 u98 98),Z2650,Z2650⟩,⟨Z3417,Z7431,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3510,Z7478,(R u65 Z32 65)⟩,⟨(R Z934 u66 66),Z4520,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5383,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2675,(R Z6610 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z455,Z3822,(R (R Z7747 u98 98) u104 104),Z455⟩,⟨Z1134,Z4686,Z1134,Z1134⟩,⟨(R u44 Z2128 44),Z5587,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2875,Z6973,Z2875,Z2875⟩⟩,⟨⟨Z668,Z4156,Z668,Z668⟩,⟨Z1307,Z5087,Z1307,Z1307⟩,⟨Z2367,Z5774,Z2367,Z2367⟩,⟨(R Z3099 u108 108),Z7112,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z773,Z4332,Z773,Z773⟩,⟨(R u30 Z1506 30),Z5164,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u121 Z2523 121),Z6100,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3271,Z7279,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3568,(R Z7529 u98 98),(R u65 Z127 65)⟩,⟨Z989,Z4564,Z989,Z989⟩,⟨Z1824,(R Z5427 u120 120),Z1824,Z1824⟩,⟨(R u101 Z2734 101),(R Z6891 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z495,Z3862,(R Z7774 u104 104),Z495⟩,⟨Z1181,Z4726,Z1181,Z1181⟩,⟨Z2214,(R Z5639 u120 120),Z2214,Z2214⟩,⟨(R u121 Z2932 121),Z7004,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u30 Z685 30),Z4192,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1380 91),Z5105,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z5812 u120 120),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R u121 Z3149 121),(R Z7148 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4380,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u30 Z1524 30),Z5185,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2578,Z6212,Z2578,Z2578⟩,⟨Z3294,Z7337,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3633,(R Z7649 u98 98),(R (R Z294 u66 66) u72 72)⟩,⟨Z1028,Z4604,Z1028,Z1028⟩,⟨(R u101 Z1903 101),Z5467,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6913,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4068,(R Z7815 u104 104),(R u91 Z546 91)⟩,⟨(R u8 Z1207 8),Z5014,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2234 44),(R Z5698 u120 120),(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u57 Z2949 57),Z7032,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z715,Z4236,Z715,Z715⟩,⟨(R u27 Z1397 27),(R Z5123 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2436 44),(R Z5849 u120 120),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3206 u94 94),Z7179,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z827 u72 72),Z4432,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1590 91),Z5266,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2630,(R Z6370 u104 104),Z2630,Z2630⟩,⟨Z3325,Z7399,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3754,Z7675,(R u8 Z357 8)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4652,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u101 Z1999 101),Z5507,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2858,(R Z6936 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R Z614 u108 108),Z4124,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1229,(R Z5069 u120 120),Z1229,Z1229⟩,⟨(R u101 Z2311 101),(R Z5747 u120 120),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2981 121),Z7064,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z752,Z4288,Z752,Z752⟩,⟨(R u91 Z1429 91),(R Z5144 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2452 44),Z6040,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3247,Z7232,Z3247,Z3247⟩⟩,⟨⟨Z906,Z4476,Z906,Z906⟩,⟨Z1650,Z5334,Z1650,Z1650⟩,⟨Z2654,(R (R Z6539 u98 98) u104 104),Z2654,Z2654⟩,⟨Z3443,(R Z7447 u98 98),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3463,(R Z7452 u98 98),(R u1 Z10 1)⟩,⟨Z913,Z4492,Z913,Z913⟩,⟨(R Z1655 u94 94),Z5358,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2659,(R Z6552 u98 98),Z2659,Z2659⟩⟩,⟨⟨(R u8 Z368 8),Z3776,Z7683,(R u8 Z368 8)⟩,⟨(R u21 Z1102 21),Z4664,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u8 Z2030 8),(R Z5528 u120 120),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2864,Z6943,Z2864,Z2864⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4134,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5076,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z2322 101),Z5752,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7078,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z758,Z4302,Z758,Z758⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5151,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2464,Z6054,Z2464,Z2464⟩,⟨Z3259,(R Z7252 u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,Z7488,(R u1 Z43 1)⟩,⟨(R u27 Z954 27),Z4532,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1801,Z5401,Z1801,Z1801⟩,⟨Z2683,(R Z6622 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z478,Z3828,(R Z7760 u98 98),Z478⟩,⟨(R Z1144 u85 85),Z4700,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2162,Z5601,Z2162,Z2162⟩,⟨Z2880,Z6979,Z2880,Z2880⟩⟩,⟨⟨Z673,Z4166,Z673,Z673⟩,⟨Z1353,Z5092,Z1353,Z1353⟩,⟨(R Z2377 u102 102),(R Z5783 u120 120),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3105,(R (R Z7129 u98 98) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u8 Z779 8),Z4348,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1511 30),(R Z5174 u120 120),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2541,Z6136,Z2541,Z2541⟩,⟨Z3276,Z7298,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3579,(R Z7542 u104 104),(R u68 Z187 68)⟩,⟨(R Z1013 u4 4),(R Z4574 u120 120),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u44 Z1835 44),Z5441,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2766,Z6897,Z2766,Z2766⟩⟩,⟨⟨(R Z506 u66 66),Z3875,(R Z7803 u104 104),(R Z506 u66 66)⟩,⟨Z1194,Z4912,Z1194,Z1194⟩,⟨Z2222,Z5661,Z2222,Z2222⟩,⟨(R u121 Z2937 121),(R Z7012 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u30 Z690 30),Z4206,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1385 91),Z5110,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,Z5820,Z2415,Z2415⟩,⟨(R u30 Z3174 30),Z7160,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z806,Z4398,Z806,Z806⟩,⟨(R u27 Z1559 27),Z5191,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2590 u98 98),Z6302,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3303,(R Z7359 u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3644,Z7655,(R u8 Z308 8)⟩,⟨(R u68 Z1034 68),Z4616,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5487,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2824,Z6920,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z557 91),Z4092,Z7840,(R u91 Z557 91)⟩,⟨Z1212,Z5029,Z1212,Z1212⟩,⟨(R u44 Z2239 44),Z5705,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2954 57),Z7041,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z723 u94 94),Z4252,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1402 27),Z5128,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2441 44),(R Z5857 u120 120),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3211,Z7193,Z3211,Z3211⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4446,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1598 91),Z5295,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2642,Z6460,Z2642,Z2642⟩,⟨Z3384,Z7408,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R Z7464 u104 104),(R u65 Z25 65)⟩,⟨Z920,Z4502,Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5366,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2663,(R Z6560 u98 98),Z2663,Z2663⟩⟩,⟨⟨Z406,Z3786,(R Z7737 u98 98),Z406⟩,⟨(R u30 Z1106 30),Z4672,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u121 Z2096 121),Z5552,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2868,(R Z6949 u98 98),Z2868,Z2868⟩⟩,⟨⟨Z648,Z4142,Z648,Z648⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5080,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2342,Z5761,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7085 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z763,Z4316,Z763,Z763⟩,⟨(R Z1496 u94 94),Z5155,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6068,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3264,(R Z7257 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,Z7508,(R u1 Z101 1)⟩,⟨(R u91 Z971 91),Z4542,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1815,Z5405,Z1815,Z1815⟩,⟨Z2693,Z6676,Z2693,Z2693⟩⟩,⟨⟨Z483,Z3833,(R Z7765 u98 98),Z483⟩,⟨Z1148,(R Z4712 u120 120),Z1148,Z1148⟩,⟨(R Z2168 u98 98),Z5615,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2885,(R Z6995 u98 98),Z2885,Z2885⟩⟩,⟨⟨Z678,(R Z4176 u120 120),Z678,Z678⟩,⟨Z1357,Z5096,Z1357,Z1357⟩,⟨Z2382,Z5793,Z2382,Z2382⟩,⟨(R u121 Z3132 121),(R Z7135 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4360,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1515 30),Z5178,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2560,Z6158,Z2560,Z2560⟩,⟨Z3280,Z7303,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3603,Z7561,(R u68 (R Z191 u66 66) 68)⟩,⟨(R u68 Z1018 68),Z4584,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1895 101),Z5452,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2786,Z6901,Z2786,Z2786⟩⟩,⟨⟨(R Z511 u66 66),Z3884,(R Z7807 u104 104),(R Z511 u66 66)⟩,⟨(R Z1198 u85 85),Z4983,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2227 44),Z5678,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2941 121),Z7022,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z701,Z4216,Z701,Z701⟩,⟨(R u91 Z1390 91),Z5114,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,(R Z5834 u120 120),Z2429,Z2429⟩,⟨Z3187,Z7165,Z3187,Z3187⟩⟩,⟨⟨Z813,Z4412,Z813,Z813⟩,⟨(R u27 Z1566 27),Z5214,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,(R Z6318 u104 104),Z2594,Z2594⟩,⟨(R Z3312 u120 120),(R Z7372 u104 104),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3651,(R Z7662 u104 104),(R Z347 u72 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4628,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5493,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R (R Z2832 u39 39) u53 53),Z6927,(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨(R u44 Z578 44),Z4100,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u8 Z1217 8),Z5059,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u44 Z2243 44),Z5723,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z2974 121),Z7049,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z731,Z4268,Z731,Z731⟩,⟨(R u91 Z1422 91),(R Z5134 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2445,(R Z5869 u120 120),Z2445,Z2445⟩,⟨Z3234,Z7198,Z3234,Z3234⟩⟩,⟨⟨Z883,(R Z4456 u120 120),Z883,Z883⟩,⟨(R u30 Z1622 30),(R Z5309 u120 120),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2647,Z6480,Z2647,Z2647⟩,⟨Z3412,Z7428,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,Z7474,(R u65 Z29 65)⟩,⟨(R Z930 u66 66),Z4512,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1736 u33 33),(R Z5378 u120 120),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2667,(R Z6570 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z441 65),Z3799,(R (R Z7744 u98 98) u104 104),(R u65 Z441 65)⟩,⟨(R u30 Z1113 30),(R Z4680 u120 120),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u121 Z2109 121),Z5574,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2872,Z6956,Z2872,Z2872⟩⟩,⟨⟨Z660,Z4150,Z660,Z660⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5084 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2358,Z5769,Z2358,Z2358⟩,⟨Z3074,(R Z7108 u98 98),Z3074,Z3074⟩⟩,⟨⟨Z770,Z4324,Z770,Z770⟩,⟨(R u30 Z1503 30),(R Z5161 u120 120),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6088,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3268,(R Z7270 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3546,(R Z7525 u98 98),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z980 91),Z4550,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z1820 44),(R Z5414 u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2699 u120 120),Z6886,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z488,Z3859,(R Z7771 u104 104),Z488⟩,⟨(R u21 Z1164 21),(R Z4720 u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2175 44),(R Z5634 u120 120),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2929 57),(R Z6999 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z682,Z4184,Z682,Z682⟩,⟨(R u27 Z1377 27),Z5101,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,(R Z5803 u120 120),Z2401,Z2401⟩,⟨(R u121 Z3142 121),Z7144,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4372,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1519 30),Z5182,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2568,(R Z6194 u98 98),Z2568,Z2568⟩,⟨Z3284,(R Z7333 u98 98),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3619,(R Z7646 u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u68 Z1025 68),Z4596,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1899 101),Z5462,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6907 u98 98),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4054,(R Z7812 u104 104),(R u27 Z531 27)⟩,⟨Z1202,Z5003,Z1202,Z1202⟩,⟨(R u44 Z2231 44),Z5693,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨Z2946,Z7026,Z2946,Z2946⟩⟩,⟨⟨Z708,Z4228,Z708,Z708⟩,⟨Z1394,Z5118,Z1394,Z1394⟩,⟨Z2433,Z5845,Z2433,Z2433⟩,⟨Z3198,Z7171,Z3198,Z3198⟩⟩,⟨⟨Z822,Z4424,Z822,Z822⟩,⟨(R u91 Z1584 91),Z5236,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2621,Z6338,Z2621,Z2621⟩,⟨Z3317,Z7383,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z352,Z3750,(R Z7666 u104 104),Z352⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z4644,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u101 Z1996 101),Z5500,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2855 u120 120),Z6931,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u68 Z602 68),Z4116,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u8 Z1221 8),Z5065,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z2304 101),Z5736,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2978 121),(R Z7060 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z739,Z4280,Z739,Z739⟩,⟨(R u91 Z1426 91),Z5139,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2449,Z6030,Z2449,Z2449⟩,⟨Z3241,(R Z7228 u98 98),Z3241,Z3241⟩⟩,⟨⟨Z901,Z4470,Z901,Z901⟩,⟨Z1641,Z5324,Z1641,Z1641⟩,⟨Z2651,(R Z6536 u98 98),Z2651,Z2651⟩,⟨Z3418,Z7432,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3512,Z7481,(R u65 Z33 65)⟩,⟨(R Z935 u66 66),Z4524,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5387,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2676,(R Z6614 u104 104),Z2676,Z2676⟩⟩,⟨⟨Z459,Z3823,(R Z7754 u98 98),Z459⟩,⟨Z1137,Z4688,Z1137,Z1137⟩,⟨(R u44 Z2130 44),Z5588,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2876,(R Z6974 u104 104),Z2876,Z2876⟩⟩,⟨⟨Z669,Z4158,Z669,Z669⟩,⟨(R u30 Z1319 30),Z5088,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2368,(R Z5775 u120 120),Z2368,Z2368⟩,⟨Z3100,Z7113,Z3100,Z3100⟩⟩,⟨⟨Z774,Z4336,Z774,Z774⟩,⟨(R u30 Z1507 30),Z5165,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u121 Z2525 121),Z6110,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3272,Z7282,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,(R Z7531 u104 104),(R u65 Z129 65)⟩,⟨Z1002,Z4566,Z1002,Z1002⟩,⟨(R u44 Z1826 44),Z5431,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u101 Z2738 101),Z6892,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z497,Z3864,(R Z7775 u104 104),Z497⟩,⟨Z1182,Z4728,Z1182,Z1182⟩,⟨(R Z2217 u108 108),(R Z5647 u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2933 121),Z7005,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z686,Z4196,Z686,Z686⟩,⟨(R u91 Z1381 91),Z5106,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2407 u39 39),(R Z5813 u120 120),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u121 Z3150 121),(R Z7149 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z796,Z4384,Z796,Z796⟩,⟨(R u30 Z1526 30),(R Z5187 u120 120),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2580,Z6246,Z2580,Z2580⟩,⟨Z3296,Z7341,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z3635,(R Z7650 u98 98),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨(R u68 Z1029 68),(R Z4608 u120 120),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5469 u120 120),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2806,Z6914,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z548 91),Z4072,(R Z7816 u104 104),(R u91 Z548 91)⟩,⟨Z1208,Z5018,Z1208,Z1208⟩,⟨(R u44 Z2235 44),Z5699,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2950 57),Z7033,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4240 u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1398 27),Z5124,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2437,Z5850,Z2437,Z2437⟩,⟨(R Z3207 u94 94),(R Z7180 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z828 u72 72),Z4436,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1591 91),Z5272,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2632,(R Z6372 u104 104),Z2632,Z2632⟩,⟨Z3326,(R Z7401 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3756,Z7676,(R u8 Z361 8)⟩,⟨(R u21 Z1098 21),Z4656,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z2000 101),Z5511,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2860,(R Z6938 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,⟨Z1232,Z5070,Z1232,Z1232⟩,⟨(R u101 Z2313 101),(R Z5748 u120 120),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2982 121),Z7070,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z753,Z4290,Z753,Z753⟩,⟨(R u91 Z1430 91),Z5145,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2453 44),Z6042,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3252,Z7234,Z3252,Z3252⟩⟩,⟨⟨Z908,Z4480,Z908,Z908⟩,⟨Z1651,(R Z5336 u120 120),Z1651,Z1651⟩,⟨Z2655,(R (R Z6540 u98 98) u104 104),Z2655,Z2655⟩,⟨Z3445,(R Z7448 u98 98),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39862 ok39862)
