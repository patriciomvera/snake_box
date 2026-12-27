import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s41315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 693632415322816526) (lf 57349)) (node (lf 1335331) (lf 1135030264486920288) (lf 120953661915228) (lf 1335331)) (node (lf 12819325087) (lf 9150611975841031946284) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918533) (lf 107760126033968) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 9740061028098481635332) (lf 3539301) (lf 738675004505620506) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 1116987275252531244) (lf 101716168319113) (lf 101716168319113)) (node (lf 876635) (lf 9150593972437638709312) (lf 876635) (lf 876635)) (node (lf 2007267) (lf 122053173428275) (lf 2007267) (lf 2007267))) (node (node (lf 10537345157) (lf 123158389719136) (lf 107759387836448) (lf 10537345157)) (node (lf 93091568025198314593337380) (lf 9150395792063801491480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1745093) (lf 135798813720584) (lf 1745093) (lf 1745093)) (node (lf 16980598971) (lf 7231862342004387381256) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477275) (lf 878307492130979886) (lf 990900775847247920) (lf 33537319477275)) (node (lf 16845856923) (lf 7896071241543333707806) (lf 16845856923) (lf 16845856923)) (node (lf 12839492374438441861204) (lf 98416625713178) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3383707) (lf 693631315811188748) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597573) (lf 3408193) (lf 8191093037137563779086) (lf 1597573)) (node (lf 55528894308389) (lf 702645114417414168) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288241696) (lf 1008901980485648430) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 56631493189671) (lf 882808885621522483) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 122891) (lf 3285391) (lf 846761399589240858) (lf 122891)) (node (lf 128655344107682) (lf 102264245649466) (lf 128655344107682) (lf 128655344107682)) (node (lf 1679501) (lf 1135030259721961544) (lf 1679501) (lf 1679501)) (node (lf 8121131109) (lf 8590909550) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838725143) (lf 1026927927625547800) (lf 8590819360) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 6346436651858344083484) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430036119) (lf 76973800292364) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658419772) (lf 7305757404690416893960) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730843) (lf 1135014320561684532) (lf 8117450201319434911804) (lf 121508719730843)) (node (lf 68723839311917) (lf 6641611585233067819048) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298154428528259072156) (lf 16576282656) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3293455) (lf 8117306059743079727116) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122437) (lf 3457353) (lf 846754802653691918) (lf 1122437)) (node (lf 6641602578041397330052) (lf 954848892573876252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 9150593965840568942644) (lf 1630403) (lf 1630403)) (node (lf 2039977) (lf 891820490371940420) (lf 2039977) (lf 2039977))) (node (node (lf 9961448981879698046982) (lf 3506553) (lf 999883787054333978) (lf 9961448981879698046982)) (node (lf 103915460010125) (lf 139647641436232) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695889) (lf 9372081019704308629600) (lf 1695889) (lf 1695889)) (node (lf 16443547861) (lf 6051171642093026263048) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261038684137005078) (lf 1144021518205829148) (lf 8117450188125295378468) (lf 1261038684137005078)) (node (lf 1515577) (lf 7822257242551085383708) (lf 1515577) (lf 1515577)) (node (lf 136353804877976) (lf 135799082172428) (lf 136353804877976) (lf 136353804877976)) (node (lf 69826438225983) (lf 891787501600555016) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 52228882915343) (lf 1035935129564659776) (lf 999902479959965756) (lf 52228882915343)) (node (lf 139100906021037) (lf 9371810772940340330536) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025162911) (lf 7382392864) (lf 123710025162911) (lf 123710025162911)) (node (lf 3440927) (lf 846753703007846412) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3539287) (lf 999877189850349582) (lf 4764852231)) (node (lf 11745419427) (lf 783718703803252776) (lf 11745419427) (lf 11745419427)) (node (lf 56629748359175) (lf 9372062984415078187066) (lf 56629748359175) (lf 56629748359175)) (node (lf 13429788191944845590572) (lf 135802840416324) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731940489) (lf 3277185) (lf 108856349163552) (lf 9731940489)) (node (lf 11215908654132681343016) (lf 1144039659342381156) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327672045637) (lf 135798813229064) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693423836756623416) (lf 8191047997842755108872) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 85231410240267290920763402) (lf 1008913530189774888) (lf 90167336337444) (lf 85231410240267290920763402)) (node (lf 12953526425) (lf 8265105201110486532124) (lf 12953526425) (lf 12953526425)) (node (lf 14832853147) (lf 846775145766289422) (lf 14832853147) (lf 14832853147)) (node (lf 70926889590849) (lf 7231763265011608305676) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 999903581552427150) (lf 963886881576763476) (lf 107759522381892) (lf 999903581552427150)) (node (lf 9298010295745849426076) (lf 8412553061706957799468) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010313249) (lf 990890335318802468) (lf 70925010313249) (lf 70925010313249)) (node (lf 3375401) (lf 990868891218182156) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 155655) (lf 3473719) (lf 846754799298019342) (lf 155655)) (node (lf 1351843) (lf 1035953271707844708) (lf 122054381502558) (lf 1351843)) (node (lf 17114325151) (lf 6862999539014284247086) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418382426148) (lf 120958292295728) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 9740205152083657170948) (lf 3457383) (lf 738675009874329626) (lf 9740205152083657170948)) (node (lf 828755251310133384) (lf 837765197866680366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679555) (lf 9298185939426093072448) (lf 1679555) (lf 1679555)) (node (lf 2023651) (lf 122054381387827) (lf 2023651) (lf 2023651))) (node (node (lf 14295670937) (lf 138548129792067) (lf 999907975236206624) (lf 14295670937)) (node (lf 12685090997) (lf 1143997876692123672) (lf 12685090997) (lf 12685090997)) (node (lf 16443482325) (lf 98415418540040) (lf 16443482325) (lf 16443482325)) (node (lf 16846119099) (lf 738665112927502344) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569883) (lf 1116999921649516590) (lf 108860241657904) (lf 51131384569883)) (node (lf 35738222026797) (lf 9298023791147809767454) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441811996) (lf 98416625844250) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3260681) (lf 846753699786391564) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3178821) (lf 846754799298150414) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 810731505474502680) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115624304824) (lf 9371954891426951331886) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400242012120989734) (lf 999902483382517820) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1206988890263601156) (lf 3359091) (lf 8117450182627737239578) (lf 1206988890263601156)) (node (lf 26941055082509) (lf 105562780532800) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1135043453861691464) (lf 6375989319) (lf 6375989319)) (node (lf 8389566549) (lf 6051162634893771505672) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429659287) (lf 878288799225069596) (lf 891802890870849572) (lf 14429659287)) (node (lf 1515671) (lf 8412471988117571960860) (lf 1515671) (lf 1515671)) (node (lf 16711868629) (lf 891811141905858572) (lf 16711868629) (lf 16711868629)) (node (lf 114852675792886373586534460) (lf 846751504118808584) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730829) (lf 954870335869190202) (lf 882808889648119868) (lf 121508719730829)) (node (lf 95509714830349899919687708) (lf 9297942731852075089960) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 53332690001951) (lf 107764152565792) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408153) (lf 738667313292935180) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 8191237152325639897102) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1134992877669023772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 9298276004821570879540) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315742819) (lf 999906877402497092) (lf 7315742819) (lf 7315742819))) (node (node (lf 81605370723245044522893318) (lf 3375485) (lf 84670986174490) (lf 81605370723245044522893318)) (node (lf 61026184060967) (lf 1135023663994601556) (lf 61026184060967) (lf 61026184060967)) (node (lf 1843345) (lf 16576790579) (lf 1843345) (lf 1843345)) (node (lf 991351) (lf 8117206978352254140424) (lf 991351) (lf 991351))) (node (node (lf 10268893321) (lf 954870333990141982) (lf 882795695508586532) (lf 10268893321)) (node (lf 8120639541) (lf 8412580074508629049372) (lf 8120639541) (lf 8120639541)) (node (lf 6376104027) (lf 806229005224329230) (lf 6376104027) (lf 6376104027)) (node (lf 140204578693311) (lf 990866693402886152) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 86441664369572064459407374) (lf 1144021520621748288) (lf 8117459212916736180292) (lf 86441664369572064459407374)) (node (lf 139101174472885) (lf 8265096200508301541416) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699612319) (lf 8590352416) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293473) (lf 8117450174931155845132) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13355786375) (lf 3293533) (lf 78073916391438) (lf 13355786375)) (node (lf 15503515783) (lf 1008898685172187176) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 1116998268757803072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438291503) (lf 108863664537670) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5570224147) (lf 125357412614155) (lf 7382368288) (lf 5570224147)) (node (lf 1369129474381414440) (lf 1144052853481914492) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1531287650685304900) (lf 882780301741817864) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056315) (lf 738665108095631368) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957989897410068490) (lf 1144021519011135528) (lf 891816085010481200) (lf 85232590957989897410068490)) (node (lf 16711622809) (lf 9298167905236374257692) (lf 16711622809) (lf 16711622809)) (node (lf 14698569883) (lf 891811142040076302) (lf 14698569883) (lf 14698569883)) (node (lf 14167680482238421270592) (lf 639588120148426764) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 35736342749209) (lf 1135023667417153620) (lf 990900776921169990) (lf 35736342749209)) (node (lf 4362592287) (lf 8412580083304722071596) (lf 4362592287) (lf 4362592287)) (node (lf 1843421) (lf 1112511164757819428) (lf 1843421) (lf 1843421)) (node (lf 3522857) (lf 999876091680899084) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 999877188910317582) (lf 286731)) (node (lf 1351717) (lf 1117019164512288870) (lf 1351717) (lf 1351717)) (node (lf 35738356260897) (lf 7084387489496965791790) (lf 35738356260897) (lf 35738356260897)) (node (lf 125909316706469) (lf 16576774192) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 92918464454789) (lf 3195245) (lf 990876586591256602) (lf 92918464454789)) (node (lf 12550774947) (lf 1026916382216585262) (lf 12550774947) (lf 12550774947)) (node (lf 1794255) (lf 9371981922920320254016) (lf 1794255) (lf 1794255)) (node (lf 2056403) (lf 7382859827) (lf 2056403) (lf 2056403))) (node (node (lf 954862087519273106) (lf 878294296514854936) (lf 999920069864292384) (lf 954862087519273106)) (node (lf 134702859460773) (lf 9298275989428408090648) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248672326) (lf 806229005090111500) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 70926889607261) (lf 882780298319101960) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 51131384569869) (lf 878307492533633076) (lf 120954869743664) (lf 51131384569869)) (node (lf 33539064504349) (lf 9150593953745941037086) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218709) (lf 98416626335770) (lf 139103322218709) (lf 139103322218709)) (node (lf 3244301) (lf 999876089398689804) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3293509) (lf 999877188910448654) (lf 1089541)) (node (lf 95119098552483) (lf 1134990678645768216) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953567416) (lf 9372062977818008420398) (lf 12953567416) (lf 12953567416)) (node (lf 1892581) (lf 103362079850556) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 3506547) (lf 882790197950447642) (lf 95118293082253)) (node (lf 59926672416781) (lf 1026926277821235264) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989263) (lf 9298167936022699835476) (lf 6375989263) (lf 6375989263)) (node (lf 7852433461) (lf 7305541231908302716936) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429708439) (lf 878307490923020316) (lf 90167335845924) (lf 14429708439)) (node (lf 1466519) (lf 8264916049926136627228) (lf 1466519) (lf 1466519)) (node (lf 16711868569) (lf 999897532962947084) (lf 16711868569) (lf 16711868569)) (node (lf 139105000128700) (lf 8191237149027105013768) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 18144022454287) (lf 1116999922454822970) (lf 891816087694917692) (lf 18144022454287)) (node (lf 106115557187765) (lf 9297969753449839362088) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364418591) (lf 120952453488672) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162395) (lf 990868890009862156) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 8191246159524894654478) (lf 13221798021)) (node (lf 6912548903) (lf 783713206245113886) (lf 6912548903) (lf 6912548903)) (node (lf 1026937276964839618) (lf 9150449853951027707962) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925347) (lf 107760126361668) (lf 1925347) (lf 1925347))) (node (node (lf 96217938911367) (lf 3539325) (lf 891802890870751264) (lf 96217938911367)) (node (lf 61026049777679) (lf 1144031962760986710) (lf 61026049777679) (lf 61026049777679)) (node (lf 102157552558725185994768402) (lf 806229004821676040) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2040055) (lf 639585922467348488) (lf 2040055) (lf 2040055))) (node (node (lf 1515673) (lf 1116999920575774750) (lf 891802894763343908) (lf 1515673)) (node (lf 3825541145) (lf 954848888547246108) (lf 3825541145) (lf 3825541145)) (node (lf 6376087635) (lf 135799215751182) (lf 6376087635) (lf 6376087635)) (node (lf 140204243140798) (lf 74774173548552) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 122606218076303) (lf 123158389325896) (lf 891820486949388356) (lf 122606218076303)) (node (lf 103915996946589) (lf 9298167911833444024360) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194654) (lf 98417296932900) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3522851) (lf 882782501369053196) (lf 3522851) (lf 3522851)))) (node (node (node (lf 13355901063) (lf 3277151) (lf 846761396367786010) (lf 13355901063)) (node (lf 26940786647049) (lf 1144006673993547816) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035941177349128326) (lf 9150539929242110165056) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503584176538449985582) (lf 135804450865244) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1269907) (lf 107213927612460) (lf 990895278289027104) (lf 1269907)) (node (lf 417827) (lf 8264852997332330070040) (lf 417827) (lf 417827)) (node (lf 1745107) (lf 990866690986631176) (lf 1745107) (lf 1745107)) (node (lf 8389615675) (lf 891787497707929608) (lf 8389615675) (lf 8389615675))) (node (node (lf 120409073901723) (lf 107213927022636) (lf 103361475477552) (lf 120409073901723)) (node (lf 94905178124558541550665754) (lf 9372062967922403770396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817045) (lf 78072573747214) (lf 53332555817045) (lf 53332555817045)) (node (lf 3195139) (lf 6051225687487578062860) (lf 3195139) (lf 3195139))) (node (node (lf 53328528777241) (lf 1026938375871692886) (lf 999907976310145094) (lf 53328528777241)) (node (lf 8523341883) (lf 1008900880974020652) (lf 8523341883) (lf 8523341883)) (node (lf 6778806307) (lf 98417297440804) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 693632410088325134) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 738668407435853838) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 1144050657881211000) (lf 55528894275619) (lf 55528894275619)) (node (lf 70922862567457) (lf 8265006131814288850990) (lf 70922862567457) (lf 70922862567457)) (node (lf 134705543946405) (lf 8590352432) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 756688309476966532) (lf 3342701) (lf 84670985666586) (lf 756688309476966532)) (node (lf 15772115107) (lf 98965710766132) (lf 15772115107) (lf 15772115107)) (node (lf 1925339) (lf 1144030862041055304) (lf 1925339) (lf 1925339)) (node (lf 1728691) (lf 12013535340) (lf 1728691) (lf 1728691))) (node (node (lf 2080579607) (lf 878307490654584856) (lf 122053039210528) (lf 2080579607)) (node (lf 516153) (lf 7895918118056491204636) (lf 516153) (lf 516153)) (node (lf 14967038163) (lf 806234502648332300) (lf 14967038163) (lf 14967038163)) (node (lf 70926889492541) (lf 74774038839304) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12684861595) (lf 1008913530995081268) (lf 7382859824) (lf 12684861595)) (node (lf 35738221977645) (lf 9298275992726942973982) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811344076) (lf 98416626499610) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3162383) (lf 738667307924226060) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 7231970431693979353102) (lf 2483134469)) (node (lf 125905692598437) (lf 774704907478728732) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 9298023803242437673012) (lf 581699) (lf 581699)) (node (lf 16711999657) (lf 103362683437107) (lf 16711999657) (lf 16711999657))) (node (node (lf 918828891648401540) (lf 3408249) (lf 990876587665358874) (lf 918828891648401540)) (node (lf 59927477723149) (lf 1144019868133081152) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695887) (lf 9371954913417183887446) (lf 1695887) (lf 1695887)) (node (lf 16712114357) (lf 630578722004631560) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143619768329) (lf 1026927927893983260) (lf 8191201135623248773156) (lf 18143619768329)) (node (lf 1368215) (lf 9297933718055750565916) (lf 1368215) (lf 1368215)) (node (lf 16711950489) (lf 135799082156044) (lf 16711950489) (lf 16711950489)) (node (lf 2089087) (lf 8117459179931387346952) (lf 2089087) (lf 2089087))) (node (node (lf 52229017165847) (lf 954870336271843392) (lf 990895279497248828) (lf 52229017165847)) (node (lf 103916399665325) (lf 8265006128515753967656) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664121374) (lf 7248175136) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326235) (lf 76974404272140) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 8191345238716696985614) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 1008893187614048286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 9150593969139103825978) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792429613) (lf 135802840268868) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 927837191354310790) (lf 3441023) (lf 90167335747616) (lf 927837191354310790)) (node (lf 104465350049934) (lf 1144037460319125600) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430134419) (lf 74774776905736) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 6936669400828223897608) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 878307491728326696) (lf 990882086565675044) (lf 50031738724379)) (node (lf 12416622761) (lf 8265096193911231774748) (lf 12416622761) (lf 12416622761)) (node (lf 8255135771) (lf 1112479277443743758) (lf 8255135771) (lf 8255135771)) (node (lf 70927023808609) (lf 639588115048153100) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 855771350710796430) (lf 138546787188747) (lf 990899678751719492) (lf 855771350710796430)) (node (lf 7084401006900703232156) (lf 9298275998224501112872) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843297) (lf 882795694904606756) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 891789699415851020) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541666164743) (lf 3514795) (lf 999883785980084250) (lf 22541666164743)) (node (lf 10920724719606218145800) (lf 954857688666898476) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 180324806475844) (lf 9298122889031309770816) (lf 180324806475844) (lf 180324806475844)) (node (lf 811091) (lf 120954869743667) (lf 811091) (lf 811091))) (node (node (lf 10537345171) (lf 13087408200) (lf 103362683437088) (lf 10537345171)) (node (lf 1466531) (lf 8264925054926368129048) (lf 1466531) (lf 1466531)) (node (lf 14832804037) (lf 999873892053663752) (lf 14832804037) (lf 14832804037)) (node (lf 8255266875) (lf 74774172925960) (lf 8255266875) (lf 8255266875))) (node (node (lf 981886983818403986) (lf 1116999921515298860) (lf 999906875724562480) (lf 981886983818403986)) (node (lf 16845873339) (lf 8412490003615593103390) (lf 16845873339) (lf 16845873339)) (node (lf 68725987057749) (lf 98415821045774) (lf 68725987057749) (lf 68725987057749)) (node (lf 3416479) (lf 7305604284502109274124) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164884652056) (lf 1026943873429831776) (lf 108860241985606) (lf 10625756950164884652056)) (node (lf 12953575599) (lf 8412724198492798189612) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 103366105989168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391797) (lf 7231817309306648477710) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 693632416530776078) (lf 155653)) (node (lf 2617548835) (lf 1144037459110920203) (lf 120954869874780) (lf 2617548835)) (node (lf 17114325179) (lf 9298276000423524368428) (lf 17114325179) (lf 17114325179)) (node (lf 59930162274341) (lf 135802839924784) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9740205143286557491204) (lf 3359079) (lf 8117306067439661121562) (lf 9740205143286557491204)) (node (lf 12416524453) (lf 1135001673762045996) (lf 12416524453) (lf 12416524453)) (node (lf 745483) (lf 9298167925027583557696) (lf 745483) (lf 745483)) (node (lf 2007251) (lf 122057804071006) (lf 2007251) (lf 2007251))) (node (node (lf 12147990681) (lf 125357412974692) (lf 107759522054176) (lf 12147990681)) (node (lf 11363716799950966136882) (lf 8265006119719660945432) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 2007253) (lf 74774173081608) (lf 2007253) (lf 2007253)) (node (lf 17114816747) (lf 7305649318299359805448) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129505521691) (lf 107214061240366) (lf 999907975236206640) (lf 51129505521691)) (node (lf 9224227824150620029082) (lf 8265006123018195828766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839366271999406669852) (lf 135800021057562) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3178761) (lf 693631317019148300) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3440961) (lf 738668411462385678) (lf 1204359)) (node (lf 55528894341157) (lf 756688309945958424) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268288176160) (lf 1144009971320029230) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 61029808136231) (lf 882808893070671932) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 3309935) (lf 846761399723458586) (lf 221195)) (node (lf 128655344124066) (lf 954865385248292922) (lf 128655344124066) (lf 128655344124066)) (node (lf 14832738501) (lf 1144037459110920264) (lf 14832738501) (lf 14832738501)) (node (lf 8121131093) (lf 5239505895649074839560) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893331) (lf 1116999920173121560) (lf 8590835744) (lf 10268893331)) (node (lf 1515699) (lf 7084306414808068325404) (lf 1515699) (lf 1515699)) (node (lf 122609976533143) (lf 846775145632071692) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672658288700) (lf 8117414143935113560072) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684861581) (lf 1144021519816441908) (lf 8191237177614407335996) (lf 12684861581)) (node (lf 68723839311901) (lf 7084333443002902364200) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976408625308) (lf 103366105989152) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3326223) (lf 8191093036038052151308) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 846754803861651470) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 1008892088102420508) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 9298167918430513791028) (lf 1728707) (lf 1728707)) (node (lf 136354878750888) (lf 990899676335603763) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 9961593097067773902854) (lf 3539321) (lf 999883788262293530) (lf 9961593097067773902854)) (node (lf 103365704188044) (lf 1008922874427998292) (lf 103365704188044) (lf 103365704188044)) (node (lf 1843405) (lf 9372081021903331885156) (lf 1843405) (lf 1843405)) (node (lf 16443547829) (lf 639585917098639368) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261038683667218440) (lf 878300893987373086) (lf 8191237164420267802660) (lf 1261038683667218440)) (node (lf 4362543157) (lf 864776895194464284) (lf 4362543157) (lf 4362543157)) (node (lf 136354475983000) (lf 98415686975500) (lf 136354475983000) (lf 136354475983000)) (node (lf 115457138711704186634747966) (lf 8191345235418162102280) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52228882882575) (lf 1116999922857476160) (lf 103361475870780) (lf 52228882882575)) (node (lf 139100906021021) (lf 1008898681950765096) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862815) (lf 12013387808) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178785) (lf 846753703142064140) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9597689991) (lf 3178845) (lf 999877189984567310) (lf 9597689991)) (node (lf 15503515811) (lf 837761899331797032) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848834) (lf 954868679756546112) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1639378441399468076) (lf 108863664521286) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 79724123619464) (lf 3309953) (lf 120952453464096) (lf 79724123619464)) (node (lf 1369121227842879528) (lf 1135033559599251558) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12544308438262509879364) (lf 846775145363636232) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2040053) (lf 693629116653715464) (lf 2040053) (lf 2040053))) (node (node (lf 85232590831888008332066826) (lf 1026927928699289640) (lf 90168544296996) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 9371909845535072895004) (lf 16711688377) (lf 16711688377)) (node (lf 14967070931) (lf 846754803257671694) (lf 14967070931) (lf 14967070931)) (node (lf 70926889394241) (lf 7305550241306580729868) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 18144022470681) (lf 1008922877850550356) (lf 107760730341444) (lf 18144022470681)) (node (lf 1564735) (lf 864785691287486508) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 990882085961695268) (lf 15101321437) (lf 15101321437)) (node (lf 3408169) (lf 990868892426141708) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 286727) (lf 3506487) (lf 882783596853854222) (lf 286727)) (node (lf 15235063971) (lf 1117018065000661092) (lf 122054381518942) (lf 15235063971)) (node (lf 9371810785588751483038) (lf 7084360467899201519662) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604253569890156580) (lf 120954265763888) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 84122371432583) (lf 3506535) (lf 846761396367917082) (lf 84122371432583)) (node (lf 11745468579) (lf 864786795630952494) (lf 11745468579) (lf 11745468579)) (node (lf 1794253) (lf 9371972915721065496640) (lf 1794253) (lf 1794253)) (node (lf 2023635) (lf 122057804218462) (lf 2023635) (lf 2023635))) (node (node (lf 14295670941) (lf 138551552508028) (lf 108858899480608) (lf 14295670941)) (node (lf 12416622757) (lf 9150593950447406153752) (lf 12416622757) (lf 12416622757)) (node (lf 1761367) (lf 135798813884424) (lf 1761367) (lf 1761367)) (node (lf 9372081034554964132026) (lf 738665113061720072) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 33537319477261) (lf 1135014320159031342) (lf 999920069864292400) (lf 33537319477261)) (node (lf 35738222026781) (lf 9371810767442782191646) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 84670381686810) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326217) (lf 882782497342226444) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3195205) (lf 882783596853985294) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 864774701003046936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624304824) (lf 9150620984139798331438) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504007367) (lf 1112511166368432188) (lf 15504007367) (lf 15504007367))) (node (node (lf 1206988891270258698) (lf 3391859) (lf 8191237158922709663770) (lf 1206988891270258698)) (node (lf 59926672416805) (lf 954868683783176256) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 1144050653250650184) (lf 7449731143) (lf 7449731143)) (node (lf 8389566517) (lf 630578717843881992) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546515) (lf 878297595318222876) (lf 990882084149395492) (lf 10671546515)) (node (lf 2023609) (lf 9297915703657241051164) (lf 2023609) (lf 2023609)) (node (lf 14430150809) (lf 1112497969007476748) (lf 14430150809) (lf 14430150809)) (node (lf 139105067049149) (lf 846751505326768136) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 990895282651873420) (lf 1008913531397734458) (lf 8117459208518689669180) (lf 990895282651873420)) (node (lf 95509714830349899919622172) (lf 9371729708147047514152) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825498701903) (lf 107760126033952) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424537) (lf 846753699786522636) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 882783599538503694) (lf 13221601413)) (node (lf 8412526040113757855876) (lf 1144000076923781148) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953868501719538221060) (lf 9372062981116543303732) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8255283307) (lf 1112511166905303108) (lf 8255283307) (lf 8255283307))) (node (node (lf 87420906365063) (lf 3391869) (lf 90163174998048) (lf 87420906365063)) (node (lf 34637904994319) (lf 1144030863249358932) (lf 34637904994319) (lf 34637904994319)) (node (lf 123159128408208) (lf 806221308240166920) (lf 123159128408208) (lf 123159128408208)) (node (lf 1040503) (lf 8190993954647226564616) (lf 1040503) (lf 1040503))) (node (node (lf 1253527) (lf 963877533244899358) (lf 8117459195324550135844) (lf 1253527)) (node (lf 4362543145) (lf 9150449837458353291292) (lf 4362543145) (lf 4362543145)) (node (lf 6241869907) (lf 78068748386318) (lf 6241869907) (lf 6241869907)) (node (lf 140204511772894) (lf 999873891315466248) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 87421577519247) (lf 116561319460936) (lf 8191246189211708604484) (lf 87421577519247)) (node (lf 106115557073053) (lf 9298113868637915480104) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699579551) (lf 12013535264) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326241) (lf 8191237151226128269324) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10134610055) (lf 3342685) (lf 78073916407822) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 1026913083681701928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 1135012667535720512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538450182222) (lf 135802974486598) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5570256915) (lf 107212585435160) (lf 8590327840) (lf 5570256915)) (node (lf 1466419) (lf 5829873772398985314328) (lf 1466419) (lf 1466419)) (node (lf 1531287651155091524) (lf 1112496869227397128) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 8523849851) (lf 74770012176392) (lf 8523849851) (lf 8523849851))) (node (node (lf 87421711769747) (lf 878300894926897196) (lf 990895278289027120) (lf 87421711769747)) (node (lf 9150449853405299277976) (lf 9371954881531346681884) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846119067) (lf 990890333842407438) (lf 16846119067) (lf 16846119067)) (node (lf 14167680482238152835136) (lf 639588120282644492) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 53328528793625) (lf 1144030862041055243) (lf 990900777055387718) (lf 53328528793625)) (node (lf 8523358271) (lf 9150449846254446313516) (lf 8523358271) (lf 8523358271)) (node (lf 1859683) (lf 98417297424420) (lf 1859683) (lf 1859683)) (node (lf 3408175) (lf 76973196804108) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 78072573591566) (lf 286739)) (node (lf 24741763391523) (lf 1135033563021803622) (lf 24741763391523) (lf 24741763391523)) (node (lf 35738356162593) (lf 9150422825756193669166) (lf 35738356162593) (lf 35738356162593)) (node (lf 16443547845) (lf 7382392880) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 3244397) (lf 999883785980215322) (lf 92919001391241)) (node (lf 15772000419) (lf 1035923581471342638) (lf 15772000419) (lf 15772000419)) (node (lf 1925327) (lf 9298276011418640646208) (lf 1925327) (lf 1925327)) (node (lf 2056371) (lf 12013387884) (lf 2056371) (lf 2056371))) (node (node (lf 954862087250788484) (lf 878296495538143256) (lf 120953527566368) (lf 954862087250788484)) (node (lf 16443220149) (lf 9372062965723380514840) (lf 16443220149) (lf 16443220149)) (node (lf 12618104422856248672278) (lf 1112473779751305228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732019293) (lf 891787497708060680) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10478164998020239958042) (lf 107214463893556) (lf 122053039210544) (lf 10478164998020239958042)) (node (lf 68723570860085) (lf 9298167906335885885470) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890928797) (lf 135800021680154) (lf 123709890928797) (lf 123709890928797)) (node (lf 3260685) (lf 76973061963788) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3342661) (lf 78072573722638) (lf 872488965)) (node (lf 125906229436579) (lf 1143997877900525592) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953551032) (lf 8264979113515059462196) (lf 12953551032) (lf 12953551032)) (node (lf 15504023721) (lf 135802303381564) (lf 15504023721) (lf 15504023721))) (node (node (lf 95118293049477) (lf 3539315) (lf 891797395863027738) (lf 95118293049477)) (node (lf 33538124849165) (lf 1035933477075992640) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731087) (lf 9371954912317672259668) (lf 7449731087) (lf 7449731087)) (node (lf 16980582645) (lf 8117197971152999383048) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642887) (lf 107212853280796) (lf 90168543805476) (lf 14429642887)) (node (lf 1564839) (lf 8412490002516081475612) (lf 1564839) (lf 1564839)) (node (lf 16711950549) (lf 1112511163147206668) (lf 16711950549) (lf 16711950549)) (node (lf 139104999932092) (lf 882780301003620360) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 34636831121435) (lf 1135014320964337722) (lf 891816088902877244) (lf 34636831121435)) (node (lf 106115557187757) (lf 7084387486198430908456) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424664186958) (lf 120958292295712) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3195163) (lf 999876089398820876) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3473749) (lf 891790798793261070) (lf 1105927)) (node (lf 3154436131) (lf 864777999537930270) (lf 3154436131) (lf 3154436131)) (node (lf 954875284410613892) (lf 9371810782835944980538) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056427) (lf 135802840252484) (lf 2056427) (lf 2056427))) (node (node (lf 927828394321764486) (lf 3359103) (lf 990882084149297184) (lf 927828394321764486)) (node (lf 11142328850567662002214) (lf 1026943870007279712) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430150867) (lf 1112473779482869768) (lf 14430150867) (lf 14430150867)) (node (lf 2089207) (lf 693629111553441800) (lf 2089207) (lf 2089207))) (node (node (lf 12416393353) (lf 1135014319085289502) (lf 8191345250811324891172) (lf 12416393353)) (node (lf 8120639529) (lf 1008892084880998428) (lf 8120639529) (lf 8120639529)) (node (lf 8255168603) (lf 738668407637180430) (lf 8255168603) (lf 8255168603)) (node (lf 70927023841401) (lf 74775381508104) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122608365592731) (lf 125357412614216) (lf 8191345268403510935620) (lf 122608365592731)) (node (lf 139100905971885) (lf 9371954888128416448552) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161129118) (lf 846775147242684452) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178789) (lf 8117459182130410602508) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3293535) (lf 882790193923620890) (lf 13356032135)) (node (lf 31339370061833) (lf 837764098355052588) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035945575395639430) (lf 9298113881832055013440) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503584176538181550126) (lf 120953661784115) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1728659) (lf 95667175841838) (lf 999902477677985824) (lf 1728659)) (node (lf 417811) (lf 8264916047727113371672) (lf 417811) (lf 417811)) (node (lf 121510330785989) (lf 990890333439754248) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523833451) (lf 990866690986475528) (lf 8523833451) (lf 8523833451))) (node (node (lf 837756402579759250) (lf 954870334929666092) (lf 103362683437104) (lf 837756402579759250)) (node (lf 11585104751532957909018) (lf 9372080982320913285148) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725987057755) (lf 98415821029390) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227907) (lf 693631311650439180) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293661) (lf 1117010368419266646) (lf 999907977518104646) (lf 53330676293661)) (node (lf 4228243487) (lf 1144008871808401452) (lf 4228243487) (lf 4228243487)) (node (lf 7181492323) (lf 98417297588260) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 6051225688587089690638) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1106053) (lf 3309885) (lf 6936714440123032567822) (lf 1106053)) (node (lf 29140078370853) (lf 1144052852273938443) (lf 29140078370853) (lf 29140078370853)) (node (lf 35737953509409) (lf 8486367060699206123566) (lf 35737953509409) (lf 35737953509409)) (node (lf 1099004218327990436) (lf 12013535280) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 756688309946753158) (lf 3162479) (lf 7231970438291049119770) (lf 756688309946753158)) (node (lf 102266259734690) (lf 1026919680751468596) (lf 102266259734690) (lf 102266259734690)) (node (lf 1053962173398220994) (lf 1144031961552699464) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9224480056518695862450) (lf 8590909548) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838675991) (lf 107212584845336) (lf 122053173428256) (lf 5838675991)) (node (lf 466967) (lf 8264852999531353325596) (lf 466967) (lf 466967)) (node (lf 14430134471) (lf 1112479277309526028) (lf 14430134471) (lf 14430134471)) (node (lf 70926889361469) (lf 74774173057032) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14832345243) (lf 1026927929504596020) (lf 8590819376) (lf 14832345243)) (node (lf 35738221977629) (lf 9372062969021915398174) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265136760400524181660) (lf 135800021843994) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211535) (lf 6936714439023520940044) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 8117414147233648443406) (lf 4630618117)) (node (lf 125906229469349) (lf 837755302262030364) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 9371810779537410097204) (lf 680003) (lf 680003)) (node (lf 2040037) (lf 103366106546236) (lf 2040037) (lf 2040037))) (node (node (lf 918828892453732493) (lf 3424633) (lf 990876587799576602) (lf 918828892453732493)) (node (lf 12684992677) (lf 123154966773832) (lf 12684992677) (lf 12684992677)) (node (lf 14966972615) (lf 9298185957018279116896) (lf 14966972615) (lf 14966972615)) (node (lf 16980549861) (lf 630578723212591112) (lf 16980549861) (lf 16980549861))) (node (node (lf 31338296188937) (lf 1035935127148740636) (lf 846766897147379748) (lf 31338296188937)) (node (lf 2023591) (lf 9371720694350722990108) (lf 2023591) (lf 2023591)) (node (lf 136354475983060) (lf 76973196337164) (lf 136354475983060) (lf 136354475983060)) (node (lf 70927023726687) (lf 8191246156226359771144) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 34636831121423) (lf 963877535526600768) (lf 990895280705208380) (lf 34636831121423)) (node (lf 103916399665309) (lf 8486367057400671240232) (lf 103916399665309) (lf 103916399665309)) (node (lf 105785658228184424395685918) (lf 12013371424) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391773) (lf 7231970430594467725324) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 990869990595592206) (lf 4764803079)) (node (lf 11342766243) (lf 1026907586123563038) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 9298167921729048674362) (lf 1630279) (lf 1630279)) (node (lf 1639378441399517284) (lf 107760730013747) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 79724190736521) (lf 3539327) (lf 90168543707168) (lf 79724190736521)) (node (lf 26941189365801) (lf 1035953268285292644) (lf 26941189365801) (lf 26941189365801)) (node (lf 8043744303020015894674) (lf 135798813097992) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693423836756623476) (lf 7231817306008113594376) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 32437673615379) (lf 107213658587176) (lf 999889284478255140) (lf 32437673615379)) (node (lf 12416622745) (lf 8412670146501176623132) (lf 12416622745) (lf 12416622745)) (node (lf 14967087323) (lf 98415820537870) (lf 14967087323) (lf 14967087323)) (node (lf 70927023808577) (lf 6051171644292049518604) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 999886538786652302) (lf 138551552344136) (lf 999906876664299588) (lf 999886538786652302)) (node (lf 9298023808194401697964) (lf 9372062974519473537064) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329693) (lf 1112496871106445348) (lf 70925010329693) (lf 70925010329693)) (node (lf 3309861) (lf 891789700623810572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134925950983) (lf 3375461) (lf 84669643358234) (lf 40134925950983)) (node (lf 92919941079177) (lf 963864887921655852) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 9371909865326282195008) (lf 745551) (lf 745551)) (node (lf 111830139851395718072385586) (lf 120958292590684) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147957907) (lf 116561319952468) (lf 891820483057057824) (lf 12147957907)) (node (lf 1466515) (lf 9150368770466037219352) (lf 1466515) (lf 1466515)) (node (lf 16443482325) (lf 74774038863880) (lf 16443482325) (lf 16443482325)) (node (lf 17114833147) (lf 74775380885512) (lf 17114833147) (lf 17114833147))) (node (node (lf 981886983952621714) (lf 1135014320024813612) (lf 107759387836464) (lf 981886983952621714)) (node (lf 138001394393243) (lf 9297933719155262193694) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555767837) (lf 135799216390158) (lf 53332555767837) (lf 53332555767837)) (node (lf 3449251) (lf 8117261023746805940236) (lf 3449251) (lf 3449251))) (node (node (lf 10625756967207516225564) (lf 1035951072684589152) (lf 999920070803832924) (lf 10625756967207516225564)) (node (lf 12953575583) (lf 9150593961442522431532) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 135802302988336) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 8117261024846317568014) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 738668406630514702) (lf 286725)) (node (lf 10699552943005363372067) (lf 1144037459110920259) (lf 120954869891164) (lf 10699552943005363372067)) (node (lf 12819226783) (lf 9372062976718496792620) (lf 12819226783) (lf 12819226783)) (node (lf 64328208785445) (lf 108863664209968) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9740205152082650513412) (lf 3408231) (lf 738675008532152346) (lf 9740205152082650513412)) (node (lf 11342749833) (lf 1144008873016803372) (lf 11342749833) (lf 11342749833)) (node (lf 12175328519692063621130) (lf 9371954901322555981888) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2007219) (lf 122053777539166) (lf 2007219) (lf 2007219))) (node (node (lf 14295474329) (lf 126456924602470) (lf 107760730013728) (lf 14295474329)) (node (lf 11363716797751741530148) (lf 9298023787849274884120) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 134705007206597) (lf 98415418392584) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114816731) (lf 8117306057544056471560) (lf 17114816731) (lf 17114816731))) (node (node (lf 33537051025421) (lf 1008913530592428078) (lf 108858899480624) (lf 33537051025421)) (node (lf 1548349) (lf 8412580075608140677150) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861148) (lf 806234503587856410) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3211529) (lf 738667307118886924) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3522881) (lf 738668411596603406) (lf 1335431)) (node (lf 55528894275589) (lf 774702708455473176) (lf 55528894275589) (lf 55528894275589)) (node (lf 96718788228421268019740704) (lf 9150593962542034059310) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13208400242012121219110) (lf 882808889044140092) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155085) (lf 3342703) (lf 846761400931418138) (lf 1155085)) (node (lf 1417261) (lf 1026922979286351930) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 1144039658134208584) (lf 13758931085) (lf 13758931085)) (node (lf 8121131061) (lf 5682227753418909384712) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671562903) (lf 1135014318682636312) (lf 846766893926055972) (lf 10671562903)) (node (lf 1564857) (lf 7822176177757792567324) (lf 1564857) (lf 1564857)) (node (lf 9076798001593970114710) (lf 882803942651101196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 8191201120230085984264) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832345229) (lf 878307492936286266) (lf 882808888305942588) (lf 14832345229)) (node (lf 68723570810925) (lf 8264925063722461151272) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 135802302988320) (lf 1826911) (lf 1826911)) (node (lf 3490067) (lf 738667311950757900) (lf 3490067) (lf 3490067)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 7305793436785970806798) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 1026906486611935260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1859779) (lf 9371954894725486215220) (lf 1859779) (lf 1859779)) (node (lf 1925227) (lf 990899678147739716) (lf 1925227) (lf 1925227))) (node (node (lf 9961593105863866925062) (lf 3187075) (lf 84669778198554) (lf 9961593105863866925062)) (node (lf 1433647) (lf 1026937272937513044) (lf 1433647) (lf 1433647)) (node (lf 15101173905) (lf 9372081032898448162936) (lf 15101173905) (lf 15101173905)) (node (lf 16443416757) (lf 6936615357632695353352) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428900450345598984) (lf 878304192522305566) (lf 882795694166409252) (lf 10330428900450345598984)) (node (lf 3825639465) (lf 7822284264148849655836) (lf 3825639465) (lf 3825639465)) (node (lf 136354475966616) (lf 135799082319884) (lf 136354475966616) (lf 136354475966616)) (node (lf 115457138711704186634616894) (lf 990866692060708872) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52231030431759) (lf 1135012667535679552) (lf 103362683830332) (lf 52231030431759)) (node (lf 106115557138605) (lf 1026913080728682536) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699612375) (lf 7986855968) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211553) (lf 846753704350023692) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10134560903) (lf 3195229) (lf 999877191192526862) (lf 10134560903)) (node (lf 11745419399) (lf 864783497096069160) (lf 11745419399) (lf 11745419399)) (node (lf 98530627489893313900199942) (lf 1008911876090298432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438324327) (lf 108859637989446) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1204243) (lf 3342721) (lf 122052099309600) (lf 1204243)) (node (lf 1369129474381430828) (lf 1135043455203901560) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1531274456545771588) (lf 882780298319126536) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16712114361) (lf 693629116787933192) (lf 16712114361) (lf 16712114361))) (node (node (lf 85232590957989897477251082) (lf 1116999921246863400) (lf 90168544313380) (lf 85232590957989897477251082)) (node (lf 12416524441) (lf 8412724189696705167388) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 882783596854009870) (lf 16846151899) (lf 16846151899)) (node (lf 70926620958785) (lf 8117206980551277395980) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 35736342749213) (lf 1035944475614822484) (lf 107760730357828) (lf 35736342749213)) (node (lf 4362592315) (lf 7822284272944942678060) (lf 4362592315) (lf 4362592315)) (node (lf 15101321437) (lf 1112510065246175268) (lf 15101321437) (lf 15101321437)) (node (lf 3424553) (lf 999876090338721804) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 548871) (lf 3522871) (lf 891790796242812942) (lf 548871)) (node (lf 1368227) (lf 1135032463510175844) (lf 8590835820) (lf 1368227)) (node (lf 1581121) (lf 9150395804158429397038) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 135804450734128) (lf 15369789637) (lf 15369789637))) (node (node (lf 92918464454791) (lf 3539303) (lf 882790193923751962) (lf 92918464454791)) (node (lf 12550791341) (lf 95667175882798) (lf 12550791341) (lf 12550791341)) (node (lf 1925325) (lf 9150620994035402981440) (lf 1925325) (lf 1925325)) (node (lf 2023603) (lf 122054381592670) (lf 2023603) (lf 2023603))) (node (node (lf 810733705035399300) (lf 139651064135806) (lf 108859033698336) (lf 810733705035399300)) (node (lf 134702591025317) (lf 9298167903037351002136) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470535) (lf 806222408020246540) (lf 52232641470535) (lf 52232641470535)) (node (lf 2072701) (lf 738665114269679624) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521677) (lf 1144021519413788718) (lf 120953527566384) (lf 51129505521677)) (node (lf 68723839311931) (lf 1008893184392626206) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 846775146571595802) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178765) (lf 891789696731185164) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3227973) (lf 891790796242944014) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 1026904287588679704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624304824) (lf 9298194936729743179822) (lf 106115624304824) (lf 106115624304824)) (node (lf 15503777959) (lf 103361341259827) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997285959254020) (lf 3424627) (lf 882790196608270362) (lf 9887652997285959254020)) (node (lf 33538393350157) (lf 963875883037933632) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302181903) (lf 1144052852273938504) (lf 5302181903) (lf 5302181903)) (node (lf 7852564565) (lf 6936606350433440595976) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429642899) (lf 878300893853155356) (lf 999889283538354212) (lf 14429642899)) (node (lf 1564851) (lf 6862963500321660567580) (lf 1564851) (lf 1564851)) (node (lf 16711950551) (lf 990890333708189708) (lf 16711950551) (lf 16711950551)) (node (lf 139104664395965) (lf 7305793433487435923464) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1302559) (lf 1026927929907249210) (lf 8191246184813662093372) (lf 1302559)) (node (lf 95509714816837451367415836) (lf 6862999535715749363752) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825498701855) (lf 135802839924768) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473689) (lf 882782497342357516) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1351813) (lf 3342675) (lf 882783599672721422) (lf 1351813)) (node (lf 2751782947) (lf 756691608480841758) (lf 2751782947) (lf 2751782947)) (node (lf 11953940559313576148996) (lf 9372080995515052818484) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960547) (lf 107759387836467) (lf 7449960547) (lf 7449960547))) (node (node (lf 96217938927759) (lf 3416479) (lf 846766893925957664) (lf 96217938927759)) (node (lf 61027123601455) (lf 1008923973939626070) (lf 61027123601455) (lf 61027123601455)) (node (lf 5839167571) (lf 1112466082901360648) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 639585921125171208) (lf 974951) (lf 974951))) (node (node (lf 12416393353) (lf 1008913529518686238) (lf 891802893421166628) (lf 12416393353)) (node (lf 4362543129) (lf 9298023790048298139676) (lf 4362543129) (lf 4362543129)) (node (lf 8255152219) (lf 98415820406798) (lf 8255152219) (lf 8255152219)) (node (lf 140204511772862) (lf 999873891449683976) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 122606218076311) (lf 117660831105096) (lf 891820485607211076) (lf 122606218076311)) (node (lf 139101174472877) (lf 8412724196293774934056) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161194702) (lf 8590909472) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3391779) (lf 882782500026875916) (lf 3391779) (lf 3391779)))) (node (node (node (lf 11208351879) (lf 3162463) (lf 738675003700281370) (lf 11208351879)) (node (lf 1384489) (lf 1116985076229275688) (lf 1384489) (lf 1384489)) (node (lf 1035945575865442498) (lf 1144019866924679232) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13503584176538450182190) (lf 108863664685126) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10109185075051814371347) (lf 107212853870620) (lf 882808885621522464) (lf 10109185075051814371347)) (node (lf 434227) (lf 7084252369413516525592) (lf 434227) (lf 434227)) (node (lf 14832804051) (lf 891787497708085256) (lf 14832804051) (lf 14832804051)) (node (lf 8389615723) (lf 846751500763136008) (lf 8389615723) (lf 8389615723))) (node (node (lf 102815008792731) (lf 878304193461829676) (lf 999902477677985840) (lf 102815008792731)) (node (lf 1531963) (lf 9298185919634883772444) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1112510063769780238) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14167680481138641207360) (lf 639588121490604044) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 53330676293663) (lf 1144030866671910996) (lf 990900778263347270) (lf 53330676293663)) (node (lf 4228341807) (lf 9298023798844391161900) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 135800692768804) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 76974404763660) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 78072707809294) (lf 548883)) (node (lf 29139809902627) (lf 1144040762276560998) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221944865) (lf 9297996778346138517550) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443547813) (lf 12013387824) (lf 16443547813) (lf 16443547813))) (node (node (lf 684626317392527492) (lf 3260781) (lf 84669643489306) (lf 684626317392527492)) (node (lf 15772115117) (lf 1144009972528431150) (lf 15772115117) (lf 15772115117)) (node (lf 1794243) (lf 9372062987713613070400) (lf 1794243) (lf 1794243)) (node (lf 1859795) (lf 16576790636) (lf 1859795) (lf 1859795))) (node (node (lf 954862087519223940) (lf 878297595049787416) (lf 120953661784096) (lf 954862087519223940)) (node (lf 16443154597) (lf 9372080980121890029592) (lf 16443154597) (lf 16443154597)) (node (lf 12618104419007622332438) (lf 98415686189068) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926889558125) (lf 990866690986606600) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10478164998020239958028) (lf 954870335466537012) (lf 122053173428272) (lf 10478164998020239958028)) (node (lf 68723570860077) (lf 9371954882630858309662) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218653) (lf 84669777731610) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293453) (lf 76973196181516) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 78072707940366) (lf 2483101701)) (node (lf 99517413531813) (lf 711654512695427100) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 8265006135112823734324) (lf 1597507) (lf 1597507)) (node (lf 2040039) (lf 103361475477555) (lf 2040039) (lf 2040039))) (node (node (lf 774704907479523460) (lf 3252619) (lf 891797395997245466) (lf 774704907479523460)) (node (lf 59927477723173) (lf 1116998270368809024) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695943) (lf 9298185950421209350228) (lf 1695943) (lf 1695943)) (node (lf 16712114405) (lf 8190984947447971807240) (lf 16712114405) (lf 16712114405))) (node (node (lf 7895918115861830975622) (lf 963877533110681628) (lf 7231970443788607258660) (lf 7895918115861830975622)) (node (lf 1564823) (lf 8486276978811053899804) (lf 1564823) (lf 1564823)) (node (lf 15101239449) (lf 76973062119436) (lf 15101239449) (lf 15101239449)) (node (lf 1139548161054572732) (lf 882780301137838088) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 52229017165851) (lf 1144021520219095098) (lf 8191345264005464424508) (lf 52229017165851)) (node (lf 106115557187741) (lf 8412553059507934543912) (lf 106115557187741) (lf 106115557187741)) (node (lf 105784551419033653416149022) (lf 120954265763872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 76973062094860) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1006706695) (lf 3490133) (lf 891790798927478798) (lf 1006706695)) (node (lf 3154436103) (lf 86871082860574) (lf 3154436103) (lf 3154436103)) (node (lf 1026932878448541828) (lf 1008908577555415098) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68726792478821) (lf 107759522054195) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 927837190414786694) (lf 3383707) (lf 999889283538255904) (lf 927837190414786694)) (node (lf 11745419407) (lf 1117015862554853472) (lf 11745419407) (lf 11745419407)) (node (lf 14698586323) (lf 74770213502984) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 6051225685288554807304) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 1144021518340046878) (lf 990882085223497764) (lf 1269787)) (node (lf 8120639513) (lf 1134992876326420508) (lf 8120639513) (lf 8120639513)) (node (lf 6376087579) (lf 806234502782550030) (lf 6376087579) (lf 6376087579)) (node (lf 70927023841377) (lf 74775381524488) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122606218043535) (lf 126456924258376) (lf 990899677409542212) (lf 122606218043535)) (node (lf 139100905971869) (lf 9150611973642008690728) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918370892693662) (lf 882795691481915428) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195173) (lf 8191246158425383026700) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 891797393312579610) (lf 7305658333200028598407)) (node (lf 10920724719606218145828) (lf 864785696119324716) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466157489704943750) (lf 9371900858127027437632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1007733) (lf 120958292443228) (lf 1007733) (lf 1007733))) (node (node (lf 10403111059) (lf 107214464483380) (lf 103361341259808) (lf 10403111059)) (node (lf 1482931) (lf 9150359763266782461976) (lf 1482931) (lf 1482931)) (node (lf 14832804051) (lf 990866692798906376) (lf 14832804051) (lf 14832804051)) (node (lf 8523833435) (lf 999873890375434248) (lf 8523833435) (lf 8523833435))) (node (node (lf 981871590655615122) (lf 1008913530458210348) (lf 891820483057057840) (lf 981871590655615122)) (node (lf 12819341499) (lf 6346436652957855711262) (lf 12819341499) (lf 12819341499)) (node (lf 68725718605909) (lf 78073312411662) (lf 68725718605909) (lf 68725718605909)) (node (lf 3252619) (lf 6936669403027247153164) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293657) (lf 1135024766928781398) (lf 108859034009670) (lf 53330676293657)) (node (lf 8523341855) (lf 8265096202707324796972) (lf 8523341855) (lf 8523341855)) (node (lf 15772459235) (lf 90168544387108) (lf 15772459235) (lf 15772459235)) (node (lf 3326257) (lf 693632411162066958) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 7231862345302922264590) (lf 1204357)) (node (lf 55528357437477) (lf 1144052852273938499) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862469153) (lf 9298023799943902789678) (lf 70922862469153) (lf 70922862469153)) (node (lf 1892455) (lf 8590909488) (lf 1892455) (lf 1892455))) (node (node (lf 756688309946753156) (lf 3211631) (lf 8117414153830718210074) (lf 756688309946753156)) (node (lf 128654538801314) (lf 1135006071808557108) (lf 128654538801314) (lf 128654538801314)) (node (lf 1679557) (lf 1026943867054456904) (lf 1679557) (lf 1679557)) (node (lf 2007157) (lf 8590835763) (lf 2007157) (lf 2007157))) (node (node (lf 2080563219) (lf 954870333587488792) (lf 122054381387808) (lf 2080563219)) (node (lf 516119) (lf 8412426952121298173980) (lf 516119) (lf 516119)) (node (lf 14967038151) (lf 76969236889612) (lf 14967038151) (lf 14967038151)) (node (lf 68727329366109) (lf 74775381016584) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386186381) (lf 1035935128759353396) (lf 8590835760) (lf 103914386186381)) (node (lf 68723839311925) (lf 7084324435803647606824) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811344028) (lf 98417296834592) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3244303) (lf 7231862344203410636812) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 8191201123528620867598) (lf 4630814725)) (node (lf 125906229502117) (lf 864776900026302492) (lf 125906229502117) (lf 125906229502117)) (node (lf 811075) (lf 1008905279020531764) (lf 811075) (lf 811075)) (node (lf 1876137) (lf 103362683920444) (lf 1876137) (lf 1876137))) (node (node (lf 918828892453707908) (lf 3449251) (lf 990876589007536154) (lf 918828892453707908)) (node (lf 11611185293) (lf 136349106503752) (lf 11611185293) (lf 11611185293)) (node (lf 13893165199) (lf 9298276029010826690656) (lf 13893165199) (lf 13893165199)) (node (lf 16980549845) (lf 5682236760618164142088) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330428900450345598984) (lf 1116999920441557020) (lf 846766897281597476) (lf 10330428900450345598984)) (node (lf 2023575) (lf 7084333436405832597532) (lf 2023575) (lf 2023575)) (node (lf 123159665344664) (lf 98415686828044) (lf 123159665344664) (lf 123159665344664)) (node (lf 70927023726655) (lf 891787500258377736) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 52229017165839) (lf 1008913531800387648) (lf 999902478617788476) (lf 52229017165839)) (node (lf 139100906021045) (lf 9150449844055423057960) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658223678075989245982) (lf 7986839584) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490077) (lf 8117414146134136815628) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 990869990729809934) (lf 1543626759)) (node (lf 11745435815) (lf 1144001176435408926) (lf 11745435815) (lf 11745435815)) (node (lf 56630151028807) (lf 9298185936127558189114) (lf 56630151028807) (lf 56630151028807)) (node (lf 1639370194860933164) (lf 107764153057348) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9731956877) (lf 3178881) (lf 103358119936032) (lf 9731956877)) (node (lf 35737416622121) (lf 1117018061578109028) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 806234502379896840) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 7305604282303086018568) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 50029859659795) (lf 954870334661230632) (lf 999889284612472868) (lf 50029859659795)) (node (lf 16711622837) (lf 9150539909450900865052) (lf 16711622837) (lf 16711622837)) (node (lf 14832853203) (lf 135799215882254) (lf 14832853203) (lf 14832853203)) (node (lf 70927023611969) (lf 639588116121894924) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 999903581552459926) (lf 139646433034251) (lf 999906876798517316) (lf 999903581552459926)) (node (lf 9298023808194401697948) (lf 9372080988917983051816) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690051105) (lf 891811143516471332) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326245) (lf 8191345237617185357836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134925950981) (lf 3391845) (lf 84669777575962) (lf 40134925950981)) (node (lf 11342766245) (lf 1008900884195442732) (lf 11342766245) (lf 11342766245)) (node (lf 876623) (lf 8412724209487914467392) (lf 876623) (lf 876623)) (node (lf 2023669) (lf 135804451029084) (lf 2023669) (lf 2023669))) (node (node (lf 12147990675) (lf 117660831580246) (lf 990899676335603744) (lf 12147990675)) (node (lf 1482805) (lf 9371729699350954491928) (lf 1482805) (lf 1482805)) (node (lf 1810645) (lf 98415418376200) (lf 1810645) (lf 1810645)) (node (lf 16980599019) (lf 738665108900970504) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 1144021519279570988) (lf 107759522054192) (lf 1286173)) (node (lf 12819325083) (lf 864777994706092062) (lf 12819325083) (lf 12819325083)) (node (lf 68725987057693) (lf 98415821193230) (lf 68725987057693) (lf 68725987057693)) (node (lf 3514795) (lf 8191048000041778364428) (lf 3514795) (lf 3514795))) (node (node (lf 10625756967207516225560) (lf 1117015865977405536) (lf 999920070938050652) (lf 10625756967207516225560)) (node (lf 17114341567) (lf 9298167914032467279916) (lf 17114341567) (lf 17114341567)) (node (lf 59930162520133) (lf 107756703342640) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473717) (lf 8191048001141289992206) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 78068547059726) (lf 548869)) (node (lf 11208532131) (lf 1144037463741677664) (lf 122053173543006) (lf 11208532131)) (node (lf 17114325167) (lf 9372080991117006307372) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418382426180) (lf 120952453488688) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 9740205152083657170950) (lf 3424615) (lf 738675008666370074) (lf 9740205152083657170950)) (node (lf 12416524425) (lf 810743600102408238) (lf 12416524425) (lf 12416524425)) (node (lf 1695949) (lf 9150611986836148224064) (lf 1695949) (lf 1695949)) (node (lf 2056439) (lf 135804585099358) (lf 2056439) (lf 2056439))) (node (node (lf 12147957893) (lf 136352529252472) (lf 990900775847247904) (lf 12147957893)) (node (lf 103916265447589) (lf 9371810764144247308312) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804037) (lf 135798813736968) (lf 14832804037) (lf 14832804037)) (node (lf 17114816699) (lf 8191093033839028895752) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129237069837) (lf 1035935128356700206) (lf 108859033698352) (lf 51129237069837)) (node (lf 35738222026805) (lf 9150449838557864919070) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492372788973043740) (lf 84665818284058) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3227913) (lf 76969035431948) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3547567) (lf 738668412804562958) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 783709907710230552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228420168508112928) (lf 9298167915131978907694) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 13208400238163494748198) (lf 990895284127760444) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1206980094170578948) (lf 3482023) (lf 7305793443383040573466) (lf 1206980094170578948)) (node (lf 33538393350181) (lf 1135009370343440442) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832738445) (lf 1144040757645852744) (lf 14832738445) (lf 14832738445)) (node (lf 8389566565) (lf 630578716770140168) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893319) (lf 1144021517937393688) (lf 882795691481890852) (lf 10268893319)) (node (lf 1515687) (lf 8264898035527627112476) (lf 1515687) (lf 1515687)) (node (lf 15101255893) (lf 1112496869495832588) (lf 15101255893) (lf 15101255893)) (node (lf 114852565098911132447113276) (lf 846751503984590856) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832607389) (lf 107214866546746) (lf 882808888440160316) (lf 14832607389)) (node (lf 95507501207548606221221916) (lf 9150368779262130241576) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701911) (lf 107756703342624) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375385) (lf 738667312084975628) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1155205) (lf 3260747) (lf 8117450176030667472910) (lf 1155205)) (node (lf 8412526037914533249156) (lf 1116978479159509020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 9298185932829023305780) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 999906875724562483) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593105864873598986) (lf 3219847) (lf 84670986158106) (lf 9961593105864873598986)) (node (lf 26941189316623) (lf 1117009265485086804) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679505) (lf 12013461612) (lf 1679505) (lf 1679505)) (node (lf 9298276040562678857908) (lf 7231763262812585050120) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1261038684137005064) (lf 878307491057238046) (lf 882795694300626980) (lf 1261038684137005064)) (node (lf 3825639449) (lf 8265006121918684200988) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 693632411363393550) (lf 1794139) (lf 1794139)) (node (lf 115457101795695841518534718) (lf 990866692194926600) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572614550765582) (lf 1135014321366990912) (lf 103362683846716) (lf 86441664369572614550765582)) (node (lf 106115557138589) (lf 1144006672785145896) (lf 106115557138589) (lf 106115557138589)) (node (lf 122610245099679) (lf 16576790560) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277089) (lf 7305793435686459179020) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11208302727) (lf 3277149) (lf 78072708431886) (lf 11208302727)) (node (lf 15503581351) (lf 92368640999464) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 1035933474257174592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324271) (lf 108859033698355) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812127763) (lf 107215269134347) (lf 7248150560) (lf 1812127763)) (node (lf 1369129474381430824) (lf 1144050654458658936) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1531287651155091538) (lf 882803942382665736) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2039993) (lf 693629117995892744) (lf 2039993) (lf 2039993))) (node (node (lf 85232590957988797898440714) (lf 1135014319756378152) (lf 882808885621522480) (lf 85232590957988797898440714)) (node (lf 16711622825) (lf 9150593952646429409308) (lf 16711622825) (lf 16711622825)) (node (lf 14967070875) (lf 882803942785318926) (lf 14967070875) (lf 14967070875)) (node (lf 14167680482238421467232) (lf 8190993956846249820172) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 53328528793629) (lf 1117009268907638868) (lf 8191345269503022563398) (lf 53328528793629)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 999897534573559844) (lf 1843423) (lf 1843423)) (node (lf 3457321) (lf 999876090472939532) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 990869989521358862) (lf 155659)) (node (lf 1859747) (lf 1144039662764933220) (lf 1859747) (lf 1859747)) (node (lf 35738356260913) (lf 9297969756748374245422) (lf 35738356260913) (lf 35738356260913)) (node (lf 15369789605) (lf 12013371440) (lf 15369789605) (lf 15369789605))) (node (node (lf 84122371432581) (lf 3178861) (lf 891797393312710682) (lf 84122371432581)) (node (lf 15772016813) (lf 963865987433283630) (lf 15772016813) (lf 15772016813)) (node (lf 1695939) (lf 9298194946625347829824) (lf 1695939) (lf 1695939)) (node (lf 2056419) (lf 135804585246814) (lf 2056419) (lf 2056419))) (node (node (lf 954848893111255172) (lf 878287699444989976) (lf 108860241657888) (lf 954848893111255172)) (node (lf 12685058213) (lf 9371954879332323426328) (lf 12685058213) (lf 12685058213)) (node (lf 52232641372183) (lf 1112467182681440268) (lf 52232641372183) (lf 52232641372183)) (node (lf 70926889607277) (lf 846751500763267080) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 51131384602653) (lf 878304193998700596) (lf 120953661784112) (lf 51131384602653)) (node (lf 33539064504365) (lf 1144001175227007006) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766813) (lf 891811142845382682) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195149) (lf 990868890009731084) (lf 3195149) (lf 3195149)))) (node (node (node (lf 873787397950718084) (lf 3260741) (lf 990869989521489934) (lf 873787397950718084)) (node (lf 88255274414894044227608580) (lf 1116976280136253464) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953567420) (lf 9298276001523035996206) (lf 12953567420) (lf 12953567420)) (node (lf 1108012517094375590) (lf 103366106382396) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95117487743109) (lf 3473779) (lf 882790196742488090) (lf 95117487743109)) (node (lf 59927477755949) (lf 1008911879311720512) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449862223) (lf 8412724220483030745172) (lf 7449862223) (lf 7449862223)) (node (lf 7852564533) (lf 7231754255613330292744) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546503) (lf 878304192388087836) (lf 90167201628196) (lf 10671546503)) (node (lf 1466535) (lf 7822194192156302082076) (lf 1466535) (lf 1466535)) (node (lf 15101255833) (lf 1112510063635562508) (lf 15101255833) (lf 15101255833)) (node (lf 139105000128732) (lf 8117450172732132589576) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 18144022454295) (lf 1035935129162006586) (lf 891816087560699964) (lf 18144022454295)) (node (lf 95509714830349899516968988) (lf 7084360464600666636328) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825364451359) (lf 108863664209952) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490073) (lf 891789696731316236) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1613957) (lf 3375445) (lf 882783600880680974) (lf 1613957)) (node (lf 3154452519) (lf 774706006990356510) (lf 3154452519) (lf 3154452519)) (node (lf 11953940565910645915652) (lf 8265006138411358617658) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255299691) (lf 107764152893508) (lf 8255299691) (lf 8255299691))) (node (node (lf 113810124972175) (lf 3441021) (lf 882795691481792544) (lf 113810124972175)) (node (lf 61026184060943) (lf 1135024763506229334) (lf 61026184060943) (lf 61026184060943)) (node (lf 5704933395) (lf 806222407751811080) (lf 5704933395) (lf 5704933395)) (node (lf 974935) (lf 639585921259388936) (lf 974935) (lf 974935))) (node (node (lf 1253513) (lf 1026927928028200990) (lf 891802893555384356) (lf 1253513)) (node (lf 8120705081) (lf 9371810766343270563868) (lf 8120705081) (lf 8120705081)) (node (lf 6241869851) (lf 78073311789070) (lf 6241869851) (lf 6241869851)) (node (lf 1148555360443547838) (lf 999873892657643528) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 105014032031887) (lf 123151745351691) (lf 891820485741428804) (lf 105014032031887)) (node (lf 139101174472861) (lf 9150593959243499175976) (lf 139101174472861) (lf 139101174472861)) (node (lf 8265145767599913156766) (lf 16576938016) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3457315) (lf 882782500161093644) (lf 3457315) (lf 3457315)))) (node (node (node (lf 13355835527) (lf 3211615) (lf 84665616826394) (lf 13355835527)) (node (lf 26940786663433) (lf 1134999474738790440) (lf 26940786663433) (lf 26940786663433)) (node (lf 963883583311200390) (lf 8265096213702441074752) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13503516619794991923246) (lf 120958292426844) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237139) (lf 92368640958504) (lf 891816085010481184) (lf 1237139)) (node (lf 483379) (lf 8264843990133075312664) (lf 483379) (lf 483379)) (node (lf 14295916741) (lf 891787500996575240) (lf 14295916741) (lf 14295916741)) (node (lf 8389615707) (lf 882780298318970888) (lf 8389615707) (lf 8389615707))) (node (node (lf 102815008776339) (lf 878307491996762156) (lf 103361341259824) (lf 102815008776339)) (node (lf 11585104751533025091634) (lf 9298275991627431346204) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1810525) (lf 999897533097164814) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 693631310576697356) (lf 3162371) (lf 3162371))) (node (node (lf 35736342732825) (lf 1008923977362178134) (lf 999907976175927366) (lf 35736342732825)) (node (lf 4228341791) (lf 9371810775139363586092) (lf 4228341791) (lf 4228341791)) (node (lf 7181475939) (lf 90167335870500) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 76974404780044) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3522875) (lf 78073915768846) (lf 548899)) (node (lf 55528088969251) (lf 1135043458626453624) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862567473) (lf 864786790799114286) (lf 70922862567473) (lf 70922862567473)) (node (lf 15369543845) (lf 16576790576) (lf 15369543845) (lf 15369543845))) (node (node (lf 756683911430455428) (lf 3309933) (lf 84669777707034) (lf 756683911430455428)) (node (lf 15772115119) (lf 864790094165835828) (lf 15772115119) (lf 15772115119)) (node (lf 1925315) (lf 9372081002112122585152) (lf 1925315) (lf 1925315)) (node (lf 1859763) (lf 8590819379) (lf 1859763) (lf 1859763))) (node (node (lf 954862087519273092) (lf 878300893584719896) (lf 120954869743648) (lf 954862087519273092)) (node (lf 9002857885867424759972) (lf 7084261378811794538524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248573974) (lf 135799081533452) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889492573) (lf 999873890375565320) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537361549) (lf 963877534721294388) (lf 122054381387824) (lf 10537361549)) (node (lf 68723570860061) (lf 9298185920734395400222) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 98416626352154) (lf 139103053717661) (lf 139103053717661)) (node (lf 3326221) (lf 76974404141068) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 78073915899918) (lf 4630585349)) (node (lf 95119098552453) (lf 756690508969213980) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 9150449850652492824628) (lf 565315) (lf 565315)) (node (lf 1892521) (lf 103366106398780) (lf 1892521) (lf 1892521))) (node (node (lf 918820095555379332) (lf 3375481) (lf 891797397205205018) (lf 918820095555379332)) (node (lf 59926403915789) (lf 1135012668878323776) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827023) (lf 9372081013107238862932) (lf 1827023) (lf 1827023)) (node (lf 16712114389) (lf 630578721870413832) (lf 16712114389) (lf 16712114389))) (node (node (lf 1253401) (lf 1008913529384468508) (lf 8117414159328276348964) (lf 1253401)) (node (lf 2023615) (lf 9150359765465805717532) (lf 2023615) (lf 2023615)) (node (lf 16711852185) (lf 98415686811660) (lf 16711852185) (lf 16711852185)) (node (lf 139104597278908) (lf 882780302345797640) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 18144022421519) (lf 107215269199936) (lf 990895279363031100) (lf 18144022421519)) (node (lf 139101174472891) (lf 9297996775047603634216) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664186910) (lf 135804584968224) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3293467) (lf 76973196312588) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1543577607) (lf 3539285) (lf 891790800135438350) (lf 1543577607)) (node (lf 6912598055) (lf 963857191340261406) (lf 6912598055) (lf 6912598055)) (node (lf 1026937276495052932) (lf 1144016568389795898) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792478765) (lf 107764152909892) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 927837191354318991) (lf 3408255) (lf 90167201529888) (lf 927837191354318991)) (node (lf 12819226767) (lf 1135030261064368224) (lf 12819226767) (lf 12819226767)) (node (lf 14295916691) (lf 98415417753608) (lf 14295916691) (lf 14295916691)) (node (lf 2023639) (lf 693629112627183624) (lf 2023639) (lf 2023639))) (node (node (lf 32437673631771) (lf 878300894658461736) (lf 990882085357715492) (lf 32437673631771)) (node (lf 12953526453) (lf 1144000075715379228) (lf 12953526453) (lf 12953526453)) (node (lf 6107586587) (lf 738668412200583182) (lf 6107586587) (lf 6107586587)) (node (lf 70927023841345) (lf 5682236762817187397644) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122608365592719) (lf 136352529055816) (lf 990899677543759940) (lf 122608365592719)) (node (lf 139100905906333) (lf 9371972902526925963304) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371950412022486253726) (lf 882803944261713956) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227941) (lf 891789699281633292) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3342687) (lf 990876586591125530) (lf 1122313)) (node (lf 10920724715757726105608) (lf 94567664255020) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 40136939708425) (lf 8265105220901695832128) (lf 40136939708425) (lf 40136939708425)) (node (lf 958547) (lf 135804450881628) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 107215269789760) (lf 103361475477536) (lf 14161240211)) (node (lf 1532083) (lf 7084333434206809341976) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 999873890375589896) (lf 14295916741) (lf 14295916741)) (node (lf 8523833403) (lf 74774038708232) (lf 8523833403) (lf 8523833403))) (node (node (lf 981886983952629915) (lf 1026927928967725100) (lf 990899676335603760) (lf 981886983952629915)) (node (lf 12685107355) (lf 7084324430306089467934) (lf 12685107355) (lf 12685107355)) (node (lf 68725718605853) (lf 135799216373774) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326211) (lf 7231817308207136849932) (lf 3326211) (lf 3326211))) (node (node (lf 10625612834976808796184) (lf 1144031966183538774) (lf 108860241969222) (lf 10625612834976808796184)) (node (lf 12953575611) (lf 9298113870836938735660) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 103358119960624) (lf 15772475619) (lf 15772475619)) (node (lf 3375413) (lf 6936669404126758780942) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 8117306060842591354894) (lf 1335429)) (node (lf 29139809902597) (lf 1144052856904466556) (lf 29139809902597) (lf 29139809902597)) (node (lf 96716463925156082222497824) (lf 9371810776238875213870) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 61029808365639) (lf 16576938032) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 106507) (lf 3260783) (lf 8191201130125690634266) (lf 106507)) (node (lf 128655344124076) (lf 864793392700719162) (lf 128655344124076) (lf 128655344124076)) (node (lf 1810637) (lf 1117015860944044104) (lf 1810637) (lf 1810637)) (node (lf 8389599349) (lf 12013535342) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838659603) (lf 1008913529116033048) (lf 7382859808) (lf 5838659603)) (node (lf 319511) (lf 9371657643955939688476) (lf 319511) (lf 319511)) (node (lf 14967038103) (lf 98415686320140) (lf 14967038103) (lf 14967038103)) (node (lf 68726792364093) (lf 7231970428395444469768) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 1116999922052169780) (lf 7305793462074738245692) (lf 121506572230797)) (node (lf 35738221912093) (lf 8412490009113151242280) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976811278492) (lf 12012879904) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3260687) (lf 7305649320498383061004) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 846754802519474190) (lf 9463472261)) (node (lf 125906229436549) (lf 85771571232796) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 1144013269854912564) (lf 1614019) (lf 1614019)) (node (lf 16711983273) (lf 135802303545404) (lf 16711983273) (lf 16711983273))) (node (node (lf 1171471) (lf 3473785) (lf 999883786920116250) (lf 1171471)) (node (lf 12684992653) (lf 138548129792072) (lf 12684992653) (lf 12684992653)) (node (lf 14966972559) (lf 9372063005305799114848) (lf 14966972559) (lf 14966972559)) (node (lf 16980549813) (lf 639585916024897544) (lf 16980549813) (lf 16980549813))) (node (node (lf 1261025489527685128) (lf 1135014318951071772) (lf 846766898489557028) (lf 1261025489527685128)) (node (lf 9076653869361316282518) (lf 8264925057125391384604) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227672) (lf 76973800800268) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70927023595583) (lf 891787500392595464) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 52231030448159) (lf 1026927930309902400) (lf 999902478752006204) (lf 52231030448159)) (node (lf 103916399599773) (lf 9298023796645367906344) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862871) (lf 16576774176) (lf 140202833862871) (lf 140202833862871)) (node (lf 3359007) (lf 8191201122429109239820) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 990869991937769486) (lf 2617368583)) (node (lf 15503532199) (lf 774711504548495400) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 9298276008120105762874) (lf 56630687899719) (lf 56630687899719)) (node (lf 1639378441399517228) (lf 107760730431556) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9731956873) (lf 3211649) (lf 107756703318048) (lf 9731956873)) (node (lf 35737416605737) (lf 1135032460087623780) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995625029) (lf 98415417884680) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583224) (lf 8117261021547782684680) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 50031738740763) (lf 963877533915988008) (lf 999889285820432420) (lf 50031738740763)) (node (lf 12953526441) (lf 9298113862040845713436) (lf 12953526441) (lf 12953526441)) (node (lf 16846135515) (lf 846754799298174990) (lf 16846135515) (lf 16846135515)) (node (lf 70926889590881) (lf 6936615359831718608908) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 999903581552459918) (lf 139651063988296) (lf 999906878006476868) (lf 999903581552459918)) (node (lf 9298023808194401632412) (lf 7084360466799689891884) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329633) (lf 990882084149420068) (lf 70925010329633) (lf 70925010329633)) (node (lf 3309863) (lf 990868891083964428) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926082057) (lf 3457381) (lf 84670985535514) (lf 40134926082057)) (node (lf 11342766217) (lf 1026915282704957484) (lf 11342766217) (lf 11342766217)) (node (lf 876611) (lf 8486511185782886891584) (lf 876611) (lf 876611)) (node (lf 2056437) (lf 122057804054622) (lf 2056437) (lf 2056437))) (node (node (lf 14295474323) (lf 123154966773827) (lf 999906875724562464) (lf 14295474323)) (node (lf 11363464596172608782372) (lf 8264952076524132401176) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16443416773) (lf 74774777528328) (lf 16443416773) (lf 16443416773)) (node (lf 16980599003) (lf 6936714436824497684488) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888236557) (lf 878300895061114926) (lf 107760730013744) (lf 18143888236557)) (node (lf 16845889723) (lf 7822284265248361283614) (lf 16845889723) (lf 16845889723)) (node (lf 68725718556701) (lf 78073916481550) (lf 68725718556701) (lf 68725718556701)) (node (lf 3547567) (lf 693631315676971020) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516209176) (lf 1135030259721961539) (lf 999920072146010204) (lf 10625756967207516209176)) (node (lf 12819325103) (lf 9371954890327439704108) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520101) (lf 107764152565808) (lf 59930162520101) (lf 59930162520101)) (node (lf 3506485) (lf 693632415188598798) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p41315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e3c0c29076a75b037492e532b88fa11ec38f932aa7571c6c55b53a98e3e2ada9d3cab9155e1d6455a53a588f61c6c9d1c5e10b094e8617b8382a73f1784641539d8e321c7c82f539b8e321c7c88b539985fa044a9cbc41505c94e56329869aa727105c1d55391857a4e3e10482a08feb20743fa532d8bc64cb2995d32b0cbd22ae455867aa71b4c6c5a6538b808e065c0788114a713008c0bd5387804a09125f6c0b117d94e169bb869aa70717ec32e531d89922aa2044c1d12639021e0448001010d1e1e1748787116a1fc29c0c79326ff1f1c0ff537d81c2132a41fc8bd107d4dee06e84ca90bb22f442e45f58d3617dc2fa8642a6f308241235377888a194424d53738ca64dca9bac06301be034a9b9c6510d354dc6012829a8f9720743e5536f882a07ea9b6c36d05454dae21f804508a94da627e8598a51306b406c4851a51221429b3c1a526614d96015849aa6c704dc08753618ace05da9afc20f05454d761b6829ea6b71284998c04926614d66222869aa6af00a40865355857a49ba9a9c209053522464638890976f08241204bb1976e0e1c5d848919122197a9a8c36108514d3e2ed8584a69b0c2c089534b803a05e29a4c56126594d1e1388f9ea68b10fc9645343857a49929a0c04904124ca299fc0dd24c94cf62b3817aa6771374089533980c6037c9135337912a0eac40cc8a110311e5e40e8796a66b0bf409b810ca667009406a5331857a02f23e3c8a10f8d4c261519309053d4cbe4638864a65b13f42cd4887910e22f446c532b912a49442c25329857a0902993c6bd0e614c960c78584a64710fc252804b0c2e1152990c0f10e6d4c7e0199316a63b03c42b38174a6372fb40588ab6a63300cc054531788fa4bf22ebc6d70da6175a98ac6d70da61732989c1d7080e0362988d31126260ab48cc5313a3864c4615882b922e14c3e104802e8f63029c3c6878f118a231c3d8878502c60024042530d806602123dac8a10f694c2e27e81a70b394c2610482c2a60f14742e65305808a0262981c2bb2603082412252ff85624bf697880a8a5f7140408752f98e3e0ae40c8865f245a02aa97bc65f25eb225c43452f385f60be401752f1a45a197a977c271044d1fce43a87f2a58b00ec96252ed850e053404c52c9809e128c964423784a208da975d22d0cb9225e43a8896a5d3129405e45d580a2115a2e8c5d509221742973c4930932173a941c6d308064a0a3a7c6d30e9d4b960228456a5c713f42d047998f3223143c152e19f0e061c871484b9096121296fc8b50f0d4b763cd92db918e224296cc13103b14b5e3208542a5ab0634848437185de055c1b852d385de0dc2469c8d511a54b462aa81c102c54b3e19a8430a59b4b0c05452cb8f3620ae463882aa59313e422952c7a4621e32962c0a708964b0e3cb881d10654b0619c81d8a57f20e445a879ca57b1b3411b52bb829e02523fdc8bd0ff5203e46a880e8ef71fec1b7877b10251fe60c38ed28ef31de43fc8302a5734a6c18152b78da616fc3a783350a494ad628e85cea56713b434d52b18d761cba957c3fb08614a76364834925394ab635d8730a47709d4400c32124761f823bfc77f10010c0e1768302a5571b4c37d874aa553233442847e7914e1f9a45dc8bd11754a9e1cc929ea54b1bec39852a38fce229c45f52a18da60ff43a6529f86a61b2417686a504364a7636f830125374a1445c5299881207620efc4fd0229076e0ed833503bd4a5e0fc92958f1e4a4e46387c4a5231a3c39748258efe2092947c3fd08614a362f4859aa51717a42cc47ab917a1eaa444c8a711114a2646687a891531e9c0a047818f0222a433d52878f524a1646687f8a5071c1c3a748038f02200c19047e5917a1f92441c8d511054a06190923b0f4d49fe3f388a70f591ebe37d869a8efb1df43d7527d85ee1b4c383869a862f0bd418b527ba2f61c5c8bb5279829e026293bc6f106df0bbc1b7527588be3cb2939c21d04e9216646a8858a4e31bec3a6526f84120a7239bc56102e91cce39b867f0e652c8e5918baf07222eca219c6bd0e6910be2198325085d49b65e08bb90eb22ef2935c0f102e949a602580b6a4cf0ff43a75265809248aa931c047016d498628e846ea4bf224c416c8b51059145e3678516a4bb129c02381a5016d4866025921888e31104238525b8096129405c525980720aa4054925785c649563c788c70fdd05ae25084b5088201bc06e846f005e132c05b922701a604ac0b584050b8317040ee477581521e443ba882d0899494e3c992519142219a927c4370c0600f4226524d8d761a6a925c8310fb721d43ed524980c2491e1679242a45300e491480a9813e02a2922c03d04e211dc02d8084a4870284062524186c210c291fc5130cf6216c91ec8cd115520d64628834a4772354401523980c2031291bc285012d487e20486fb243d48d63c69233918a1e62918c8c50f6148be3d988c70f3548b644b88750f2948ae25080b8a45308ac3c887d7916a1f5a913c4b901a94896246849309950c7618d831d0841488e1f282ef07120dba910c4cd0a25487e36985c30e9d487607c8101005d486e2018707070548662528454a42f0fa40f68424a42b1b4c909c2670c5d04a629281290a89484605882c2a41f0d0c176822307320c0211bc5ed0c4908c624b8231046e00ba36dc6c90db5) (q (ReplayFast.packedGroup 6 0x53c087548b8a32136aa44c061095a06c40bf9487818648d405354858c8e1972a41c4f509b5520602a8082a8ff518405352bf88ce4afc061547d853a0a8412e83ff05b151ee2ed8580a8f3011c05e5477853a007c05e54758c5a11caa39c2a9015151c632282a2a8df083c2fc546da8be48e2a35c10d0d8a043aa34c2a50535519e1fc842aa8cb13f4088546381525186961844ca8bf1e6c3c780a8a8bb201c437545b84da021297dc04f25f55166105862b0bf1045e07984da8223045c00e8110a8af157c2b093a0a8ab0aa4138931927964c32a29c5690d355146442886d0c11513e02682450052043aa26c2a9248a4f2c98c544b8aca1a6aa24c0410129511e3cd878f01555116304887f1011510e44487d0a8831404228540f8966503a27fc4ef09fe1a6aa1fc54f02cd50f62a48582a87720cca1cc797014d50de3c680a6a86b0874226543387fe4e82a18c045283950be3848382a85b0cfca15c12b025f04bc0175429a466030a3dac7b50f3e030aa13c7170cc550960118094a8470bf49c5542188aa114ca0fc4ef0d82183434d541d8a02114aa0dc069005d506638b865ea82f147423647778eee212aa0ac60304e208aa9ffd3ff0899504e41a8464a82311dc2255269894a49a2a07c055248d503643e8884a81715244255409897a01bc16280d8840f081c01754078a9e059246dc81711b5186624085848c23184430c869aa7eb228c33753a5a462153c0b180150fbd4ca630e87390cd54c3e01980a6a5db19ac23587390a16174222cc4a3009e1162968c05501854b161589318a53b01549215261897a48ee03780d8a44318d42a148e3850a0262470c2050fa123561679238919b070443c88cb8012030a463c647059e19c2462c4bd00de034a45ec0550f1a48cc92148b580d2110498748b3840a2022458c033247522be0249328915b027c962477580761dd2094c6d7025122ae352929c914f10dc9fa48a1831e4e9244dc04125d921e605192d0846f1b3411b482789764982313c6cd0c4d18a636686288c4b1b34312444b886e112a227c437089d113621b844c86e70bbc1b945118d9e1442289c6cf0a25207636792208dc31b2437046dd8d921b7236fc6c90dbd145636785148e8b1b2c3a247478d961d1a3a1c6cb0e8511ae21c846a82d3028c0b44161814605820b3c0a302cd0596051816488c710e42314469887211a2233c43908cd058e0518162818f028406342ff85da0bfa180c2ed06010c1617683048183028406040c981420322061c0a10185119621c8464814f027c05340ab813e02aa056c09f01591e9641387a4902f209c40b47e9904e1fa2405c8bd10151f3e45e87ce8eef20743bb47dd903a1f723dcc81d0f711e8e40e87a2900f231c4034019918e00623eac8c70fa903b643c80ec90bf21e442f485590f221523dec8790f790816453820490ff229c43f4841914e210243ec8cd11551dc6466877090eb2334465486d919a21f2408c8cd10211eee46687ba8f7f23543df425990ea0962426c87511c5206e43a881a909322844704773916a1dca41cc8b510711f7e46287de8edf23143b74847918a226a422c8c510d919ee459867a908722c433d480b915a19ea404c8af0cf5134642684d0890b211c2424807908a1212402c84909091f7e42184848643202c19047d190120c823e7c80706411f36402832084b31f7c12c42058f9e08123d2c7d104091dc63e6820481db1e9407640198ee200623bbc77700311dce3b980188edf1dbc00c5239895a028491c52e5887e4b92938c6d324e1175621f85d4a4cf1b4c9334475888211d2236c44108d91d2e369874a8e9b1b4c3a644db8886136a229c43f08a51d463698750a4271b54909462f8daa18ba907c6af241d11ce220847288df110423745f9888a17e2228c43f08a1115e21f845688ab10fc22a45258dae14929bac4b926e9486621f9218a80b13742cd54038ce216e444fc89f10e32284438540180520a440bc53ff90561e129ecc55f27b14b2622092c8a61f010c98752b589764ad29fec4870922166a451c87511454fee30686130d35116621f84f908b14fe639d8670a7ef013412240c580c2028421c87850f3620dc041808501860314232811b07e6093c91d53f580760adc3018774a7e71c0415053f180ca019c19f53ef8c8e19c291dd30d01060d4491d53eda4be19729f5c03f016d4fa626e809c8f1720743c5409d8a1604dc29e409b8136006c04e53e7887e128c27c805108a54f9638f8584a7c7016c986523d864219ec91e880484970a0c19f42438496007c12153e188524f7e1ab93dd86c204329edc1cb067d4f662ae869aa7af4bd433053d590ea0db440d83aaa7a70a1c19f480d8642209c40647b3918e1eca9afc65126bd4a4e19f806d05aa0362432d29310c94f463598730a79f10fc24e8452a5b3174c96c85cc9eeb4f347c48f7503063ef29e6d3cd02fe063484e53cda1e2061c83853cb8f0a1e3e463878ea79310749e3c717156d4f1621f805108a94f0e8d087172351486e17b921aa78326f44e487591385219e43388a1105d4c7e38c931ea77f008c06953bd8e0a1d3a9ddc71f0cbd1ec601987b0a7732f645e8875917b94ede147849aa76b495417253b38bf6091a9d8c2d7067d0e0e17b840107054ebe9d7818b0302063c7bd53afa75e06440c48f6ea75f) (ReplayFast.packedGroup 6 0x4e2c2cd8115218e156c0729209296206d491887c32c4707dc20a919aac43053cb08c6bf0d7a5842b0fc04d022658760148246ac370a94159824322c5583e35e86bf2c1e58463599610ac33142cb0bc4ad2b41584608885950a89583e39686bf0d7a1aec0a7960f2c2211648f15611a38a5844b0b8fed03164482b0bd613224158560e092d0ac2706049c590c6ac233d4c01b81372c221e143c780a71fda1e0c91980dd20d2466ca07920cac2300dc1368087010211dc02991f7096a18dc238560f8d7a1a0c3599606ac1b012415e80b8ac1728fc52084491489582655d8ac308922b4ab03c49f0bd214ec26584b7096a04a2b02c7650eb22f8c5f983fd0859580e0d38110ac031a8c36e55ff8b221af439755fd8b8657ee2048750abf3129c0d480bcabef0154aa0808483bf0bd417d81deabeb578c7da55f3824e048c01755f1806e020aaf7c03b015157b682591db215a2336918923309622332af5c6d70da214faaf4c05500c23ac2a3fc03b28fd04b6096802eabcf0be410793d8ab97572c7d555e585720adc89255e3abc645bc159912eabc70ab4154913aabc30a9c7d255df851600baaeec0550181576e27d93d8abb31dfc33d47a98b4e1ea2064c061095a03227cdc2b105560abc7cd54ef8d4a53ba468c77f11a1575e40788c8abab00ec966844aaba7015404255d18932122c05e95cf803e0a82ae6c1850155572e15a8f98ab9301c423855c7809a04323bac4370ee957161729529247121e69178878ab874fc404c55c1888253cc413806f01c550a602a94290f1956fe158865eab7b06b42e755bb9196058aadcc1870a9e058aadbd2530b0556d603084668b3b167424585a2ab67128406e80b6ab630b943f787ed0f1e48cc05480010181535616794d4ab5f05fc15880aaab5b12640b882a2ab571c041c155a98076550aad3c095012e0974a4b55a58972132aad1c73b0b714bc697880acab430184232559f90ce161aacec03300aa4a74061930d01060fcc08c82db049e22c20a6c14d2b370c2408655998f2a1e8405480010185565e246848b06ee05e4acac0290541564e02d8464ab23061cac7c03b014d0a5600d80230ac2067c24d8179052a02f2ac6c0f106ee05e2943c305250e050aac5c25104ed562635086da8f53046c1a381410f4e1ea442c92850a2619dc1814261805e4bcc130833e8dff1bf437f849aab0f006c0128248ab0b10fc251849aab071bec39755818d4a1b7aabfc3c7085955f603784bd01a955ee3758742aaf343f438b9100aaef01a4237852f012955d62039270aae70fa42105571893a4daaab7c11902810e0e0b68382aadb1bec3a7556b896a11442298631003611c29a7c549269d55a605081c10aaa547406155678072559615b80a8aac700040535561a81a1892aafc59b0b46151c386955d8fbe223c32f555b8926556697385cd08121d32a7ec05b0a9253f2aabc7e70ff9537ea6f926aaaab09d4aa78608aaa7156ca9955518ac2166aaa7c86d0fc5553624c859aaa97011c0d280bcaa93159caa3c19724d555160199543831a029aaa0d4290f0554fe0c3854f0b0554f6242953ba4a21602a9cc7730f2154de16280d6aa6b06c406147dd8fba2262a99c4bf0b9d54c6019865d2a5f48b4054552d8a9e201aa95c2e3018e54a691987ecaa4f12c40de80c6aa4b48cca81552380460262a90c56703c153d607894f4aa3f224c44c92df0fae1fd411582e9001607bc040551d8f46212a965c037095a11dc96892cb0899546e0a8810eaa33002c04253ff88ee00dc9ff55178e024e82a8ac2ab0c8e5424a65524ba49608aaa89c78b010954460ea80d2a7ff491430193feaa1f20ac226550d80120202a6bc56529ad542e02384a52839542644b8804aa0f159424d5505807a180c227550380c212b406155018a4211baa7fc037089653fc04154fd8a9a152c01b847708ca020c08d94fc8caf195c2c2535da4624d740b254ff89ba4d8aa5ac781296953f6225844d08ca119c27085ed247d4cb62ad81a5265953ee2da94f98a1611baa7bc2cf018d53d6a00802ea9e701a4a7252478966491aa78c7170bc21622a77c3490db9054e0a993b0a9db06b40b154eb908a218aa74c59f0b361af437e869aa9cf01bca72c441104d538e26e844aa9c31c1c201874ca9bf10040bc44ff8ca613faa6ec7cd0e3a21f2a4dc1bd0bba526aa6dd25109095366a1e94930f4621aaa6bc653093553560d884b3018e534e33788a30f4153460d892d0a99f185c12354cd8096129427c8452a997180ca4254c98bc61662a63c6470a8e1f7a9e9c1ad24d509fe13f93d2a92f054ca4b54c584120df415154c3895e1f7aa60d461015952fe22489bea97b156c2f1859aa7630b549d854bb83aa075c19f543d8bba50f2a5cc19b296f03c40bc5289858a4a240fb54b591921c82119c233005d205e40b867aa9670c940ee54b1836a52be2aa8162a69b05449a653db88ce11a425485128ab301ac036833e839f073c9ed45578aae156427394ad90aa210a429c87f10a5216e266851309ce4aa442d54ab8c8a126aa54c54f03621ed40b154a7829a4fc2a52c025048d528e40187e104f152861be83810e99527e0a8814b067d52760d680c2a937524c0fc94998f8e1e7a93cc04124f1525e0a4833ea92b01cc19f5493896206f4061549181e2523e020948d89fa))) (q (ReplayFast.packedGroup 6 0x4782b5cc0dd26855ace02482c101715ac6b5885e92d655ade20e91e2ad6b0b0405e5681882e5a02b59d6b101ba129cad256b181ba475402395b32202068c21793aaad5f12f403788c508de06b428585b4ad5b1284b1c47798f9a1abc3bc56aba2f60a94160939723490a1e06f8286ad5318749fa428780de12f47278e532afa2314202846f08e21484133833f292e0a1c04d56a78976505ab4dd69b24854eae2b791a523c61ccc20c93aaad4b1234150539186da4e42b51d32121595a8624b802ead3f053c04d5541aa82020ab4ec73b15815a1e25981bd0e765a1ca49538780364e1ab4dc7a1114619c2b4cc4b324855a5e25a969580d211c2b49c8770f46030ab48c4b509955a3e0148178ad1b153c0d88164ad17018c9135689807e48aab43c7a10f3e228c43885b90b761204285866b0c3a11b2b42c2cf2d07495c05556818e360eaab3fc1b103f61f143e187b32466031c060847b0012058ab3ec18f26dd59ee02082a505520ab48a291a504120a14b3cc30f048159deb3b82a5055249bc8a25677815202ac01c8191228a4694b3ac2bb24dd59ce0cc8088ace3061c0b1566f87b60f64386817d0b0a59b692980aaa807034c06a81ad058a500ab35c349060959a638f864725e1599e17783ef1019599612896638bda189ab30c3cd0e65597e0de95f6acbb0ddc14f53658ad60dec9b25647895a591ab2dc79125be1e3441a805b0956020c04e8464a78b12749e256598c8e193ca225657848a090c10583110d3558e62f393b6aaef00fc07084b52aee58e2b2ac54f0306058ab29c18f0bba15249f25651807e593e15f922aac9b062c0565537835a54dab25c03b0895592624e8450a81b17b4325940d257953ee2a4884524661774a4981bd00a653eab23c83524660184ad080c30a1656f2b22c20906ee0a82b21c4b52c8317a4265563f80b6119ab1ec5e5099558ee15880a8a80b05f4a02531785624c5a2c0c44b10ce1602b1cc4a126f958d60c694398b0a50e4435481da58e029a33bc18d09d756dc05544e589d619dc272431b824220720a3c5790d5213aa09fc147063604fab16c4a127d551d60399474a92b01c4a4a5625894a114ab08d62d2c4955460cf9550a6a312d425b8524990f07440bd4be58e7619aa5f1c8c30dbd2e762ad84bb0b992e1e0c288cc81f317a491d86bd0d761acc5c3935101f22e740d28f930bbe3f94b1381011fae3adc23b803700b6151429d81370a16020c3c1883508ca12ac7f54b9d834a11647e640f98d661cb435d86bd0d7e48ec2f48b8726a258e43408b9d17c6177c20c845923b6589c07c82b3826e151207cc1011e6600cc0be80f90f0a321c3c7804d015a0acc8a24101829e151207cc545085e03e40808be4990f1e143c7963501592f9679991cd00b600cc052808104da190c317963501c658bc036826312de00ba5f1c45922012e76b088b870d661cb435d86bd0d7e48ec2f493510e1a1a745ce4129825214ea5cec17d2b1e1e543f99639085e58b4b1d8be50126023c5f18b9c98e3016c23b808297cb0294b16817d2b1e1e4c3e3813703ee10bc3c892df0f2a206c3f9803b033604045f18b9d06ca58d41d583af05de0fbc5f282c3026e0844b1e8c8718e21124634563d8d920d2417483051e3242543fb8081035e581602c880297cb2fa45f28beb08925812b1ac2a52c692e76052962f0486578c5ce4be3814a09b4b1782432bc62fa45f2844917c558eeb1690e70202053c1568ef705d209b4138937921ad58e60be90f50bbe11640d291bd234a3f04ac7878d106a15140a78f270a76142c28e91c3235e016c23b9637895611929a8cb870bd248ec35f86bd0d761cb435993510a89588e014801f02254a8e13a92a30dbd4d46b119350ac6b578cb19c209049158be9bc82c2a6a304dc9a8817d034a116408091011f9a10640ff87c50f1e10bc8bd82ad17ce02b4161803326f2024c79956278a3a14eab11c13726a258b4b13535182fa43d422c81a5234a3f04ac787930f8e58940ff4b878bd248ec35f86bd0d761cb4088849f0b36156c2b0845926a22e1c87a91bd2142177c0da962302fe3f04023842f2c4a2e0cad981da970f1afc35e86bb2c5e2e1cb19962d085e30d2b19c39b2c4f10bc6378c7d089231925c3c6bf0d6658cc5c3842f186e07ccb134b8787360e442178c51285e4a0c5c38c9503ce16b488c56338d7a1aec3b28759085e4aac645cc7519161124636562fac461af435d86b32c5e1d942178b44ac6310bc5a1562f885e2d2cb16c4192c4d58ae26684e6ac471af435d8b6516b211245a95351a34a44048ed90ad2c4610642ef81b5168e2c6c1fd9350ac53555c1825627882e439ab12d0f5083a45bab11c18b03023f349c590acac4317b491e561b82fe563a5a4c06f097a11ba5a2cb43168a11245a456138dbe21b445c560f843a08841d75365a6ca05e291dc5e92475581e00d94a4a4771acc39686bb0d7a1afcb0796112c4248ec3419606a76f12dc265523b9ea604dc8e296131fda586c0199121031602b43c987c72476156c2b09209218e06d4b11523ba2423d4c24f80e31fda00cc8e2961b031602b43c987c70f224b7c3ca87f30972466c20a81f7035a48ec043808304e2014c02d916301b247dc1218441276d48ee22891e3272e11dc162923b23ed584e8908137238a584c2538047034a) (q (ReplayFast.packedGroup 6 0x478c20e96d7058a5b348e692390f421fcc17282a502ba3cccb44967b1f995b5eb6691cd095a44048bd91e3083a057479996d723c20b3c9248a8b0f4210bc3f9965105ca57e47e656d7ad9a473403084ad220206c48568567035a12dca55c4c70992174c39c917b23c25284167817b2d3600aca5556d589fa14f2b69c04125755b46174925501555b360ae94f31e650a1e0ae8f33096212a4143489f8ce6227c2d95693ad2616d2b5ec7a310ed5ade0e08b88ad570f2c21756a38082548ca465685818e5a06a9482e4850f412c14391ccacef105c38d8768acdf06340554307836205fc063879b0f1e1ecc053800302c10a06021830705020902b09c2e306960b92afcc15d1e6659ec8bd550da34a0ab47e654ed857e57e2a39c2a7272d4cd60d496b4a5db00e4a394e518e5a1a6a0aed17b23c64bb48f0917b02ba412c16796b705ce394417252e78ab612dcb5e4e51a2f65aac7e682ad234a0a94b094c6380fe07ac632460780fe07da0aed1e32d6e45ecb558fcd02ba451497688e082bb08248bd91e30c0e440420e8c63234a0aec0ae84b92d6e5aac7e680331ca20364162961305cd394615d81ad019a0a6c14e836d06ee125c856817f014e1e34918816101ca013401746078c0e393624f85e92b49318e0ae84b923c64784303856f2d6e45ecb558fcd1ca239341c282ad082e4c6417482e50f2609cc13782c5059a1f1c06c81ad220210bc0c581f7027201fc40684fd10ae1394631415da3c645ec00d802500d601b40ae91a525ce4bb620e9100a5cf5adcb558fcd22f6393c72988e1228a0aecb638c87867e4ec41ba829a91c309c415482e882bb12e48f18607093e5adc8bd96ab1f9a0e14156841726320ba41728793058a1f1c0ae91db11c25a8c06b84c9220210bc2ef81ff00fe3192470c027004a032c470849b05461584a1748e1a3c647848ed873b0ca61d2c2178ab882bb45ecb558fcd055a4c643c987c70f1a20d43ca88a32d6e478c20b91e105ca0b343c882e900de47342558439004e12e4303849f013e17942ad849b0c8a1f7c0ae80cb2449057601384b90c0e127c2ad849b0c8a535c2f2917b04de09c413991e100de4734255843900a6008cb558fcd0066027c7288e4d2d465af497392ed0e9a142c30f8403220211940bd807f215a07dc0ae81af11c21dca303d6b722f65aac7e6809f1c9e394c8ea8607234a0ab40c893190f2a1e343c9881b246649448f0940f2096478c20b871b2d020ba417283af269e0db41368271058a0bf48ed935f228a082402682470546185432284970932194c34d80f3005e01bc8e6843909561f7c2a78c8721592cd61bb81728c0f47548bd8607166a09c415d9144966b45ecb558fcd2d6e0a9417182e907ce0b1498c879324a21e4496f878d24621e543ed83850066027c7288e4d05764514a86933526ba42b40c3854f166a0a8c249864523c25a14164904b2cde0204029800929da0362b37c54f24620d34ac687cf10061f043fb9605044e004c00b81630fbe07a425781c6ac0b0c0c35886ab0b0d5636073811902c54d760cc958ca66b0e140198e511c9a00a4100801f2452089c17e83430d5e0c0c3fb935d010204dc99a810d0a9e0664856550d8576451415283850066394472684990a8e2cd415180290402007c914822705fa0d0c35783030fee4cd4040935d80ae581299ac137021a044c0be84dd220207d42754b3580660db41bb90ad030e05940b38009010207a48804607ad563f348ea917b0c0e125424c85472c262cd48e6805b26ba5aac7e696132d6e45ec01982c524de0a74b3b91450052080400f87950f220aa43ed92df05d2089c040950d26692cd6b558fcd0a8e126424a849122f659bc1628b35053e5974b3b904b06da42b43c6818724625a34880566fad563f34b09917b26bb4d7492c801b004a451418782410c7a561ab09d17b04da09c48a2830f009a2eda9aed6ab1f9a45ec0199259228a01341049645054200bc856836d01ca061c40e8166966b01bcb558fcd006603640d68b35030e029c9ae878c966b59748564607ad563f348ea96b722f65b348a2827105524964174950d2b1a42b40c38b210c7a18dc3208b33166a2cdc2f6834f0d42584c303550d806651cc3c892df0f1a48c4138817d033242b4880854f2cde0db40b2816703d25432b37c41b006651cc3c892df0f2a1f6c20683e7058a0aa413883851ca2393414d82010456089c8f086af05fa0c0c164966f0fee07d440196cf80ae0202b66c30f009a0824b6456cb80de00bab5bd6b72d563f34019917b0fde1e3c10480a9055a4694152830f009a5b26124863d04815a8e0be910102fe5a8ab63c30705060902b5ec5e50ba55ade3f7878f22f65aac7e6803328e64512b58c19724c55aae88096bd215a5ac4825917b09425adc8a2804923c2503c16787a10fe65aac0cb80bcad6f47848bd827122025ac4825940f059e1e843f996b705cd5b06a0782cf2d855af6b5e91a522f65b048ea91e30e661c6c20b9101085e17849d596c58992320ab0ac4b12c295b0602396bd234a45ecb58904b094e069405e82a5220206c420a81812d821e843cf87f30f8e0ba40fb807f2c615b06a0791e0ad7b5af4b6091d4ad8754a417156b580925ad2b60c1a9094e011cb5fc2bf01795af6880917b2d62412c0c191e30bc21074b3f96bb859e) (ReplayFast.packedGroup 6 0x3f1674880a1087201848e08fc5007639528e0c2f305e254e4b1d51bb80720bc417680a90f2a1f6c11685fb2ae239543018e90a36710541d351738556532a89fc55b299143e62b081a10b41410e06f94aa9f8b1274a184f2b893e590a00bd1c7002e3cac87c91c11f8a45cc95d9043029e010425982cf269202649bd91bb2dee1e349199239018e46cc0de913ea6f7005c79585e926b313f43208100a69347047e280171e5601040118053248e1e6c3c796f723765be40be948ca577010406f806325754cb60a796a2a51712d42375249894e4cb28e2c8bb1025470600b96891e5546a6016829ca27f53cc8e04e3d81c258b200bc01721f138ee9e580869c7303ec017482780aa524a309c26d0bf64fda2d1c5490b09005e8e380172352168c7e2809f006e10dc71c8e3d238a191c89f80a90f2a1e343cb8897114648cc32e865f22e618042fe940f208612e4309847723661104037882708e2470430e84af0cd6212c37a85490aa315443c088c90e45184e8e391c50b463f1400b91a9006e44fc054878d2466191c8b9940f20861e5444b865d0c02197c3c992512baa184c8dd849f2491184e00b91a90b463f1404f84371c7238f40c684df0aea15e471d84af0956184a924d1c50b463f1400b91a9006e44fc054878d238e191c04f84372492151c2ad87df095e4702924c5a31f8a005c8d491c5227e575426e91c7006e02a43238795112e197c386928aa27f168c7e282b122e5429622193588c1b179c29e45a38942183485291bb24ba069406e91732086015499684fd2382166c2d193490abe142c39886b30a754296023913f0f0648cc85291b302d6410c8b9940f238d429689f87832466183425091c7095645cc92490a5208544fe00b91a90c1a00dc89f904300aa4dec3cd879d105620e4a0b91b308ee12b4041844b27d25682a0bd37b0f42228c3cd860d227e410c0508017235210dc25a9173238a471c2598647059e201c33785490c3a505c8e0537b8c1a44fc821805529264704b8180c122e60b3c8e3513f8942429625c937a8c1b005c8d484370bd2179c8dd91c10a92183482180a100aa12c4a49879b100e471c32391c48c1b470400b91a9008e0374ad98197214a06d40b591b308ee295400b91a908ee01dc8e380dd11f2011cad98197094202e48b9842f155244fc036806b01a2077454683250c1a0b741448a66a27f489c20281dd01de577a0b5c4a101ba02e4abe828b02d538fe253954b034a011c07885612716043c2d086bf06b60af418b4e3b8b0a1f7c32a85ef0dda52d2309d1c129ce46ca00bc01722e5183616796b92085005eb7d804b238a5c3490c9625227e17ec309860d055609c48e3801709725b048214017a38a00d413880172df6129471f8e3b09fd1356040800b0455005e32382ab1c7e38ec2a384d50d3615942b59485238242944498897095e028c3eb8805002e08aa994c4bb0a3a505c99485d0adf745cc8e28fc500660ac4b1d8795112e12748e396fb290913fe21f849b26ee13fab86c61727895c2e293846cae1310e42a484a90fbd5c1e2fd8450ae0b12c4a7d5703835a06c4aa490a4aaa3129caa8542f82e250ba925d24b08994d26a49879d10721e844519693237612c49a494cd235256848d984b5088210dc24f84b1238a471c32382cf0cde55a430e90a5052a11c2ad0c4772b415a4e0de84b10bba1524b4957018c62505aa50c5d329425bfe078817aadfb12c40615513aa2620caa61c54929855bee2fd9440adef59bc15891c4a6933f142f4849f2dee524c3cd878f2df205f40bf934921495be67e2958f268a46a2b7bc5e900a6015479584fd029e01042a2864101315a26070803f029e026cb448094adeb0384b56568980a638ec71f803f01c252ac82191c72d120a9413691732d170b3cb619246a957018c9ba94ab2d151d0e1f886f706de236c3a1529badc24a6ca7756f381e205ca103c44100e6081ab78c51f0b9d5bbe3788722add71abc18153af8d4e5baa7bad3af1ee90c6e2d4831aaddb15ecb1546dd86a61b72b75c6590de20e5439056e9a45a02aab73c80f24ed1dee378877b060109e603f8278adcb093c13a56e38d560c0ab70c6a506015b7e35f8316adbb1bc496956db880e1d42a14c7570e8b1bac3a2530fa8524c3ab3fc1832cfd5b6643a88b8ad3712ccb4d5565807655949619504ace3101cab652c78a9e59c496380aaab4f569c0b156cd80ba017c3e7435d86ba1ae418b56bba502050aafcc3d30b4157b640c8792ab4f11ec06153ab91a61f82143d2df010105767278e5302ba3ccc143904b00c64dd406f968b275652ae20295a6a75705740208f32850f02fc8bd910123c61074a5591db037a177c9d58fcd050e42b40bf81fb2bda1f0a143c0bf295644048ed81bd27563f348f185df22f61074afc8287234a10bcb6682ad099229d2143d5f9017e52ac88091db037a4eac7e691e3050e45ec20e96bb2d0a0aa48a296452daf12649ae56cda2f644048f1841d234a10bc1568be6abf302fca55910123b606f49d58fcd23c645ec20e82a52d7656c29d5d17b2202478c20e815d1e6600fc07084a1016e594491596ab2756294c8ea819f03b552ae8bd910123c610740ae8f332956478425982cf2d0a0a94afc8fcd2cf70384b4454abad9a473403084ad220206c48568567035a12dca55917b2202)))) (q (q (ReplayFast.packedGroup 6 0x5174b89575b87a2091a471c04311c55d661fd83cb08515d5e1ce929aaeab00f430182ab26215d4e17a82f9048d5d2e160974aaea30bec17a8112ae9f000cb2a574d8c8a197aba5c1a301690526020814901de043aba4c30f01de571aba3c0e526755d160cc8178ae87049419f5397855e4e5ab9fc2092e7d5d06142927882df00bc07793b0826b05240778134825704ac0b7573f85763a72b9ec1b52e655cee0d3859aae73191c988540985ca06b4a04573780520902ac0c2bb2b015cd61879602ae6706049b74475897a11d29ddc2af27754efe25f81d1277e05eab94c54f2e515cc620e9597284d5cbe35d92910c355576323955ca66f0abc38c93370cbd51de25381a9057e51daafcc7db09ab4b7c26a4e3fa716065c2538561238257e471f572dab2e198ab95c4a726cd5ca60c18582aa2b10dca8a5727883a177c0fd5725ae125c8e4319652ae370824b8d424b84fa092a46dc8db28095c8626e81370a815c7e06d80632da55c7601e860322e61f74115571b86ee0aec14d571989fa5b82b8bc8970cc15c4e0da85550b69574615291c0ab2f5c4c17452f7aca61c7c97b534b857e0ddc0ce95972ba24d2c05e571585d2197cb89d2db0fdd5c460788197021d5c3e0d18114ae0703c40cc95c6ac87028cb2156ff8ace5bfab7dc6150d355be630182ab0cb905be200816f03b95bde20e82e8addb063c2ee965310ca4dbab70d5db0b361cb49ec55db8b3e576c2ce56a3831607eaa5cc56129715a362f09689883207ea11fc06300864bca119c23f0465516e029945b270d59e6b7f81aaacd300ec0c396692cd7494c056551180d65442b34c54f030e161223ac6d50dae01bc23a53cd82fa062c9e680892369597e87b819122294b0e05692c3089559462a785491dc159360c6943cac8b12acac956438aaa1f7ab19c555036a0592b16c2fb05ee05e2b13d0d3030e41b2af6c1a70b3d0e9e05695ed074d58962a38739035a57962f385d2abbf15849ae53d383324f4aae6c0f1033201341878114ab6b15aca2955a1854250cc14e559b83a21f4aac0c04d061e58caabfc04d049155ae010802d048155a636b8131067d4fe625793f8a49700f49254c6383d2318aaa5c2b92cd14a1e1a39286aa7312c4ab454a9830652a29d2c0a3274953d635896eca58f061c96354c98962597a14ac4a705294be604f92f8a38f00d48e351bb857246eaa5ac4ad2b414a6e1a4929aa957060cb46548d8d421b7aa45c5e72c4d51be019964ca87f0ae4ae65431856257920a6c041029950a624e956aa83b0d5cabf40ed85e603b23d2c2f10f49081617882048ee30bc43b844d188761342455c2ed1155505e1a496e0a80b0faca1453ed895a56d29bdc6a52cd54d2615d9644a66b0384b28532186925602989c56329154c469f6844ca45f12fc98951c1894e552a748c4a726693a0602596249ce71944a374169a45e05a2733cae715721d845744e558336524271ac12503c137be03492789b83177c39d85ba9b2b10741724d3b87f20b62681c357086133262a485b49137199c2dc44d78bb6568a1d6c187075911fe0a8959a875b0bcc177943e87530bcc178803b2a72563a0b0c3a91a760bcc17792ef1caa11fcac7878d24620eb46ca8161036237021d6d2ef1caa10dc1d48d3b0076028417982f108fe563c3c6876f00c2399c02a8d0300a6135c73980f10f2a206c1d6889b1d220bbc8e08b2d23764c8244dc1991c6a3a4498891ba89af066cb4b84b519920bac44d447f875234ec9778e55007610dc1d680a105e60bc40be847f0ede1dcc3c6879d015237bc6ca9349035a030c2588e811b8256a40c58e731c6a127c2f284d6a69337bc6ca80f1075234ec0be87372de639cc0c8932186ee38d26f7c3a91bde34ea23fc17d075234ec66482eb00a6018402a8e671a0612d4b4b847f1ce6226c6ca8def82fe370244dc46f0082110407885610e6e05e401781310802098c44d833e89af1584748859b19920bac15b8def2c8a19441bb94e909ae05e2982c04f28394bbe027849d28394ba60788b34a3830adc45a8dee9d3b0134b3c4e13ac965014ac748ad886e22b21d4c3ad008e0ea43dbc4a101790ea670982ef05da05f40d18197034a370471a8d951ce61054b4687b710360ea438d8e9c9f8b011c91547d980964ba21d6c3ad1c251f4e0cd932088ff06346e043ad854a3f1415f82bd1c6a3a446f791c11a0600fc977847f007a395425293451ce6114c26e83ad031e37021d6c71f05de0bb41d6881b103221a444a85870902198223fcfc51d220af46f782a5057e38d48e08d0325de00fc05082f305de0bc4176847f045a1f4c3ec876f1032014c0308e6708824c1438f8e731b8210541d3817d030236542b094f4a60b1f6440c82ef05da0eb40be8e3ca5df17ec3018e55094a4daa23fc2f105da10dc23f8e55094a4dac2fd822d0fae224c32e51c181420bcc1788055006a471c3e987d70ede224c21b847f1caa4e0c90c4fc5854a028469d8fc51a0601548e087952631470601982a50fb6206c8e38def057638d474891bb238239cc21b93e71ca9471e17882ed25dd3f167e28d3aa3770bbc17681910e3e0eb28d9c2f105da00e41134fc5854a46ec6f782bb1c6a3a447e28e67238e395401d963b0f2a206c6e082ef05da062c8d951c780d212d42378043279e55c411c852b2609) (q (ReplayFast.packedGroup 6 0x62629dfc567277d61c60319870b1471c6c63558a183426262ba8c041029e5d42c4fc0692da5627618c836eb1371fec18158998ac258b2c4bc2f705ea625cc4c8c5b070e310ac4cc2f705ea0e341ce8c32b12f0bdc17a8c35189e0e4c64154b182fe52c2c4ac17f2105624e39d8f82ae8b152479754b1a4625edc00a94b086f703c41bd9744b0e7063cc395891a9861e32c47c70d25f9623615c9822a907146ca41430d861a1854121588b834e1682c44c17f21514d5e019830f009a016c9f1808304da04dc9ab8e9cb10f113435685fd0aad6216356885aa90703dca4158838e32608c3b48849112962060e880d8aab3124c2f185192ab16196c328790aa67159c0e89532b0ff1e0443d860aacbb1e3caa2533386ee597414d849326654c4e89f93130e554dc69b880d8b0fb0744b7f587b81e25d12c3cc54f03064e8ac2dc71930b561de38b980cb0eb1ccc5aa58738e3e1622c38c43f008a4bcac37c045208561b64b5822112ed61ae3488730b0d31c647f155118e721732689c4bf2a2134466898d11067d619e24085b8b0cb20b42275847831a611ac31c18d2c4d61860bf90bab0bf3a4c74a833ea91f069ca47585d9b7636fc19f53cd831a4f32a4bc12503b93946a4b826d01351cae3958e50b097612c807818b20755d9618797648ff31fe40c6817f1dbd5d960269764a92305f4c2994912fb35f64850818b20f5616e20c83aab0b3159cc2494e503a65252c2bd52102f161561e881129c27127cc0385e50f1a20a4709565589665502465c1b111965952c29d853031606448895853a1ea06348db5765889a112c2fd84dd2ec94a3627e928ca51701a4945585184c2099419f54f9896a53e2126c37702f5085e10b824cb09f15342c2584da7e65682c03c4b70bca601a0a4c0410292045417d833eb09706340c89008acd700ec0c8966b2aab1c6c9a745f186ba1512126c24d0be25552c24c5e7256960f62a4983cb08f05fc85c5845a226061c83d584383625952c20c3bd022960fe2b3935cab3b079c0f89540aa1f543cace47f98ff23bcaad1c4b30aaa0704ad1583d8e7616caa53c097294e026ac1dc40103c160e60cc926ab06f0bd417c8240b06b12fc0e880d2b06710242e6583183160634791582f876210b2c16c4b508e15a3e1bb965d05361264b475829831660a2bddc2f52f7560ae1368242a5371d4c94d430bae7e0904185842cb0531c6420c83aeb04f1ce49d3875b0eba2b52c12c2f705f20a8a961c70d2585608e38c976aa5470d4c9515805b00a198ac10c4b10fbd60662579818b03f1c5cbb5552faa5e198ac0ec485303749442c3571b858a5c6ac0cc7170c8e027c21b85db0a9254f6a61953d111e605e224980cb02b1a4439758138c1e603a26dc72b0e5a4f6434d84ed0a364ff426d802308dd60461de82a0b01f18ac739580d8c8e196ac05c7190cc5550602a9540ab3b1e143cd959cb0130bd417b83d8b00f156cb2357398c065ce2a31c5fb28c50b4625980550f1a1e4491992df0186490c1688082b00b00eca975803a92a5392c00d5b502f55ffe2b5869aaffb014ca72554b8322552abfdc1ad25695fe62ba87de9163185435f824285a304641f982d111615fde3018660afeb1e3c4158e12afe71854bf8c60f0d355fbe0a885030a895fb62cc92b389f64acabf5c18d27455fa60bf81b52e4d4e8e38b93a2a58700ec2cc859f09ba05f496157e78d961b3433557e58ac206842cf57e38082410abf0c47500de110402092f320855c0e1879702a46f018c06f9236862b1b8c18a85030d8d5f7e24f85e926d14e56151935f27295f7624f913eaedf17ecbb75783861e5e0a71dc2711c764bb2336d665280a19b22d1c5dd0b455f6e0d3859cafb306140bf90f48aaf153c2ab577781de5dda459c2f111655f5e1dc810cafab11dc9f1534d809a4d32be9c4a92c855f46a4297cf91321e5cb1d57cd839e498240ec17f103a5f12be5c8990f2e4bb2be4c41d03fd5f1e2ef841d03f9193e32785530fbd5f160bf94b0af871aec30d57c18a16150292bd2572c755efe0a7977eaf43053cbd0514d85524532bdec65305395eee1ab833ea46f010c91b57b98dce150abdbc4af2c855ed6257955caf67140c18a8112af634bd433157af8a1606b466457ad9dae4d2c78757ab855e5e26051854f2f115ea636b86d30ba15e9e157871f0cc55e9638684dd0b394fd69fa8872af47201c44e57a189fa1512bcfc71f03121612bcec11b10b55e6e25e8470acb31934b2c57998da2150abcbc64729855e56386859caf2306d4bc85793835a1f4abc8c18103ed4e463229390af1f191c25587deaa33191c2558806a49700dc9278603055609c4419924b0f16546291fc4e109be48fabc6c85f0a255e2e15797898e3e5572bc3c26d2e7d5e161fe8750af07020c0429781826e09b4b0f577589e25dd2bbfc4fd2e695dce2f09772aefb146434d577b836a15542dc5779a9ca446abbbc0f103b95dd60799312aee7107438b876c90c3599c4305771891a4d52105c20b0bf15dbe26e961eae970124ba55337882e4cdabb6c41d0e761da2a56c4cd295a58aabb5c6470cbd5da6bb0865ca603012415e9300aecf091c0148114aecb04540148248a96f065ca5b54518bda51443125763889a5d862fd9580aebf21f44428236aebb0c3cb0f57558c8e5d52b89c0a30aaa) (ReplayFast.packedGroup 6 0x4b7c41680172c221784470913b2e1a4694a1a91af29ce2d2439b850b292312bcc1e54358956468a9f5cfc130a646dc87a903f1c6638bcbf18f272a8a1e4c3e392ef234a43d481f8017085e58442f081fb155206b423b94f6a07f4fac81f8487093e46dc87a84a11f8212748d298532b1e1e34a1a873722de524425991c2a92348cc2459491035a6124bff91aea9234b44a818f2729e646baa1ad233096206f4a7d9503235d4fae81f93eb1f8245bca48873721ea06f4bec9687286a1e4abecd85331ea5f62a48d63927d63f0481f916f2b82038c8d794912d0e1e3491997ff91aa470ab43d58f31b9558e2ef9686a86b1f1cab153eba07e5ffc8d799191e4e03849f5817d286a1cdcb5890f5214245bc0de88cd0f86558ac8cd4350e6e018425680a11c6238b497791a5006e11dc87a81bd29265324aa0879b0f3a1e8c09b882b25be20e4b0b84670a1609448b782712daa46dc8d1844b089a51462709450adab17a4b6a5435a86a637697791a4a86b58e40708f2708ee43d42f38017085e584463285e128695ffe81f95771e4e4bbc8d2916f2ffe1cdc2f394e50a3a5a9c00d80253186470cc6e813724416376a07879d25be179c28e803700aa12d4b8086350a8618dc0848081048e09c489d58c3ad4e613631a948aafff55dc793903f00aa12d4c2690f52ffe630c8db96930a1611b431a853ab18740fcbff84b5309a132c0d2859d01f2645abffd0f52aee3c9c97791a52ffe13f48db57ff89ba0154a49879b265e12c421b84b5088202847198e2f0a925a4c2ee88070b06142c322818308da140c278849b214218acbff584d896245bc25a85e9236e43d400b81bd29f61f0cb93817d0992498ac1dc4b52e015a06318979a850f09c401992ed24521e440058286ab7f5a0446a48b18d7e58bc4585563ae4e005aa7ed4fb2d261e34ab154f7918a46baa1ad249236d4fd625880a124661f7c0069492a37f191c257866ea37b55f416284bd00de11c4b57861d27e946d621c978e86fb061c25981b1274a1e34aa18001000652a20e9c1d306fa5bfa8b6c03725be20b4a1a95d2a1e7191ca8494848e6f1cdc3998017236a46f438b91bf22da43cc20e98dca37f005c8b68737236a1324879842f083a4e7a8d6c2bd2cf5468e21c803708ee112c226924529fa137c2709659109544e62938b48a13f107400b503d8c8e56fa7dfc2b70c8e630a39bc73721e53c9602793ce9c530824c264737893e1cdc92e81a501c23c948b68e2904e24cc489c4e298e6e497406e903d01c23c9407b909f036238a4968879d25be06949a291a3006e0154afb8477235a02042f484fd026e16742a286b3322d38a639b925d01ba38a481e4e2b896653da39bc7371f7d38a625991be8e6f1cdc9a291a28e6f45b407b909f02fe563c3ca88970f1a10dc051849f1c5638a42f484fd237e46f432382b12b7e45cc32e870d227217ec2cc83150a8e4f64bc7980f235903de2f4849f09fa63ca07ac56101ee03d40bc40f7896a127c22085610936008c07b84710bee17a4a7440f5896a03d424f84410ac2126cc1d873708e217dc2f4859b09a653a239bc02300de1cdac1dc0f5169211bc0118737b0761cda07ac07101ea11bc0988736b22f127c22084b5322b1bfc39859138e2e1c7c00b514d85624532a12c01d28494e3e15d938eb2231cbc1ee590f807202a2c86d6470f19642e1da82a0aeb75d6c12255e3880e1d32a18d4312bc5642615482b122a963eec7d815cb20f0ffc1505905880a0b62c81c4052ad164063a98759190563fe1af9466b1fb3f1c0308f60b0cb00ecc3280acb1f70adc1589126a87700eca1d844eb1f305747d682ab1f395b0eb619242b1ef11040cf85610bd2520c24d829529d217dc23858f589fa17a4c79c5610336166ac78c0df1c995366b26818d29b221ac00087d98f2e550a2b5c2bf0fb10dee2b5837aaccf599c87c58ef859e0b92c76d67926c163ae9199246b1d359bc916981eb1cf00ec21b809f0a9e639ab9dc5e52e75639e3ef878d31790b463c69233281e0b42c72c1a324c5638e25f81d1277e0a3406b58e18c8e4eeab1ec4b72c79637e0e885d2b1bb1cccc6dc42f156d6366158966f0f2a1e4c44b925128321204bf558d78bde19543769444b1ab1374b2d58d3806602b2c68c19d2d6961060d895028c3302ac3ca8793112e494430c8660accf069c0789841297105be104816e97c70464b338be2aeaf1d84bab58cf83d255cac66c3012aae09dabafc6cd0bda5d7ac65c04d061e0922093c125024e034ac64c753156d631ec138ad8b18b137c91e58c38e2e4bf2c60c0d5080a034aa52c043294a0262c5fc6f706dd62f60c380a6b177061415680acaf931784be456fd80aa5bf2c5cc3fd07ee1c2abcdc06f2f3562de17c82f5009a091ab65c2f905f61104b655899859e3a4a713c27127c53616c4c8d849b1b0bdc0c6817f1c4e52e46c658b5819a0a8ac59c41511ed62c620a896eb15f0af4c56c32f065a0be417b82d905352bb657681eb03c62d1a576cb0303ce2bb254bc2f705ea2a5c54f8393156d62ae68282711be154a6a949396b15329941108a96b14f10fc02592f2ac5b48d4ac7533d8332548273fc2f705f6364499e8e7ea83700fca0d5521865a0cc417b82fb02e65484b165525aa4a1e32a67c2f905ea533aa0dc2f905f61104a0d58a5833e))) (q (ReplayFast.packedGroup 6 0x13dc9a2910489ef497406e90172e56436c05081a5094213f42f4859b0a8e0faea8a9122837f06fc9249116837f4bbc882812f2dea3bec89096ad01ba405c02a80a1086e12dc6e68dc90bce448c25982cf281e191cb4d879b0f3a1e8c39c882b100e4b7c41c94350a8e4c1c887412f825e465c2f383eb09ee06fc0979197096e15ac78e804708ee52748c488290a3a5394b539701004a18dc31a919b0a8614ec08484dd048e5414899456b8ad606fa27bc4f707d517ae0cb93308ad71284097856b232d13de0df84a1025e465c27b8f1d0ad70384b1c44f7837e15ac06e84f7206d15ae09791970bce06fc25093b689ef04bc8cb84f7232206fc875856b032e42642f3919b0346005c38f842f0e6649cc8ce456ba33613dc8c881bf21d6011c09791971c3a386470d8e1f1c7a56cc78e9037006e0154bba917f0ad6151c2b38565213206c40c1919d026e04e409d810f28d6137434d844b0bd620a44178833246648c4928878b2b4e5774a5585872ba603ac12786f107da53728ced0eb036200dcb2a919c8ad706fc02395b3206e38f478e805522fe04bc8cb85e7006e12dc2b5810f026e52043c19647318646228bfc4f7232243ac0979197004603940789099295212b4a7291888ad704bc8cb81bf1c7a3c7402395b3206e179c01b84b709ba112c41488332c8e1e2c8c494810a3a04dc91096a68a1f068c2b544f7837e04bc9249196837f13dc8bf94a1231206fc8c8812f232e143cacd90990bca3ee487594b92c355286097919729ce143e0df9191025e465c287923d81c64282287c12f232e53a40df91912d0e3ee20dfc50f231204bc8cb94e7206e53cc78e80551f72179c91e878d2466595c27b917f233606fc259919c8a1f04bc8cb85e7294240dc7dc850f09ee45fc01d80a729731e444168fb909ee45fc01d92bb1e3a11dc22584dd2cb64672a50c12f232e12dc7dc84f722fe00ec91e878d2466179c87594892a06426494bc1ad24d7159ca50523d9f72143c27b958f22fd143e0c690ea89ef04bc8cb8e1b1c3e10fc02784b7093a4f3c22a84f729bd119e251855b08b2141c21f84b72e765f7435d9914825f04bc87541bf813e10dc3c684670fbd04be0df9189096a04bc8c88e1b1c3e143c78e80692fc655dc23790371f72142c2588623831a53f2287d2ef22fe10dc0df9189233604bc8c8850f206e05ac7dc809f2a8a541c3c6450fa5de45fc21b919b025e46442a480a1096206f4968879b100e119e323919c87d74bbc8bf412fa1d604bc8ce416b808e05aa0cdc17f07d504be0df9189259245fc21b819b1f72011c92e81a501ba038481b8f1d00aa209c3d1812e87d723343c6961a8337387c70d85a5037e462407a9099259245fc21b961b0f1a5edc323919a81eb066c07a4299836a05fc94b961a825f466c3239037014206fc8c484b5093e12bc22085a5109654e42a3909922de49ac24d80f12972078414c812e837f10e40df8fb9233a119c8c8925d01ba40dc030919b0c8e54e41f54467837e3ee4875919d095210e42a485dd0a1e037407090371e3a028403081bd104e1e6c3ce879f25de201c41c887122fe16e423b866508cd143e0df8fb921d612848ce96b131ca426400b80a32336139e2a491b52e450fae84c84fd1c7d06fe87584e723224bbc8bf803b013e12a470e8e19031a56a43c687910f2620d4422970925be1f1c92885a32c9a1aa437684df07d606b40de81bf037240dc9ba8f1d00b611dcb1f97d5010604ec2f9825124790fae37685dd0a9212a470e8e19199216e40fc81fb0a1e0fac1a697d31086202c43e877d11b21f340a1957b08ee188cb1f57d38c92466abd9c80f21e9139e977917f0076387470c856f09fa127c2f498f321321554b438f1d08ee43ac0bf961b036a2074456947f0f1a03ac35684e7246246bc42781650bde1be43c056878bd213f424f98f321324bbc8bf803b31e240dca4490eaacaf11ec2a3854901865fec8cb563d893a58e2126c1ad0499554e04197f50f095276423923308ee46242f394e729ca40dc029919d2336191c259949d2651541ebcb919ca9f70adcc3254f7887e541ca1054e9a9e64622a6fd4d727f549ce63581f519411ca612782db24e51c961ac96de8ceb0974c8144278e4a19d43944423846a0d7218cc4270632108aa67c3812729520e35292b929dd504e022940d80d20262a01c75b3201470e1a698ce8dcb1b94bf743158c2a0c528d7c4392fa5469602697b2852b009c14a48c78966231a8b7c0f129bd36360c58d8ca2770144a6750f587e262fa850c49f2c790c36141830c8ad315a4a41503fb0e261ba09ac0650269031625680c49f8312bca014f278c0250323d8c0a30f61227e257889e9c675d4cb2b4e2f893253a2716d16f207e44ec7168e4d01be3c9c7e0849f2fb212e42f490f52386005c217961127d61cdca73855b235e12ac02d8e2f0b9a142c97791a52826563a717c55b1c5e1becbef4e2fa07e539c8d7805b238612ac2ad85e9093e38cc717874d03ae48bc20195530046006c285817b284242848d2961b282711dca09878ca7d716942ef873b137a32143a5855f236f1c0c24d513ba38640fc25c84a101ba132cb1c8737002e10bc39d9611157238c6afe96db01ad38b68db90f5238640fc7188e2d1f82027c9f580df1e4e55143ca878d0f221e5c3f98835108a) (q (ReplayFast.packedGroup 6 0x1e3c99788070cae59ba032c60d0c4645a481481bd08461e7c06482c50a9221ac7878e3d02fa59ec01f85dd0b4a03d46fd8df92d625a7cb69814f2116008c012806514aa137428184f10b06218c91894ab1bef0db49ca4a5582260d6411a835d062e15043418524884721ac7878e3d02fa59ec01f860d205206f42ee84b101ea4944438943d19921374285969f2da6053c2a080230846044a435c60d205206f42d280f5104e1e6c3c795451f561284b5881db14aa4bbc311886b22cd183630687370a9237dc7d5818d224a3c3caa2879324a238b49d18016a24b37ec6fc97e29bef183439b80f522e212bc2ee85491bee45a48de86471c5937de07a860d0e6e15242ee917124e6459c7e280f52686449401e91711bf637e41528e2d0c06191c6fb9310a4e749a492d8e81243205f415284dd0bf638b4323858325ea1972435c47722d11f663ec886a8c1b49cc24e91671bf637e4a7391690c1a37de23b94348c1b49cc24e91671bee3eac6fd8df90c1a50d6bf18f0ea4e703d4b1c4df781ea5ab2286c27f294d03d628680f501c23eaa07ac50d01ea45a406f862321b903d628680f501be40a207acdf722ce00ec07a916b00c24374ad4818d29121e343c9908b24664944a819493035a1cdc71692730bce159c25b96f10ba614346fd8df909ba01040a796ff0202100c373930784fe570a6fbc50d01c243747d580f522d637dc814850d008a4f3c26e94d90e6e45c4716864706fa422c2b384b7093a37ec6fc84fea4e753c400b4df781be143628692728de7005c332c717269d143686e850d1f563c3c07a916b0c1a038c23b91692b822d2439b850b260e45c2286cf0f2a16459c06e90dd286a037481480550142437401b80f522d610dc6fb84ad08ee518439b854929261774b4994c9037a1e6c3ce879f0a1a4b2c4158807107221c4225963f0b72138433286f32ebd51862f38e2d002e1ccca2fc5e10e2e328207ac0f51f56038406e90dd1e1e53348b3881d08ee50d6311916881eb03d49a2943481eb49cc78780a5086e4374071860d08ee45a400b91711c5a191c07a94e70e6d03d68b884b900de11bc28590dd1bf637e42ef84af2e2603d48455435a2ce037c86e9305a05200ec311916929124c129c0d34522d54c1672a908aa54f1cec2ed8ca2a53311dcc034623a05212d494c916b0c46127425091671f5656a43c69705254e1cda94ccdfb1bf2127c795930525325702982c737260a3c3cabb93451f56459c8ce8e2ca60b40a425a8055002e558c8b84623a0524c1439b86230a164e02311c4b1096a4edc78795770c463eaa9c0c737096a11bc03493811e1d4c1698292a722cd4a6625a9298a60f15242ee84af286a3eacaa2878d108a4c1c2d95435a76e05ac81453b780aa5a4a9c0c5490bba2d2481491710962209c0de879f10e216e4983c73b002d4a9e25a84370ade539c2f3851d2d4e539481480531c5a45c432384b32442223c31b8635002e10bc399948b0a86178438b981f0212320c5e88cbd254e310a910c0a124661f7c06185472b79466e3d1882698c700eca2f9492903b18347d58037088e488439b881d22d245c463193ad2051318e2548827037a1e74aa08839026e59145c6c50b2da920763068fab088e488439b84a1006e110425a881d205212c40de9541026e17a427e81a50b3a151437f93d0903b0374795460d8c1a20748b440f5ab3603d2306c0370c1a45ac24f85e909fa63cc8b8908b2cb6586a306c42f002e466c8b4818d115a56a43c992510f224b7c3c6883524661374a3f85fb007617842b780a50c1a3c3c02d93e301062e3439b8549260d2e362f3960916a6318c07181ab03a22e32306cdfb1bf25f8c0a790292a06585c0de850b0c1a1cda8cdd5a90f1a37ec6fc84b5103a3c3ca7997e323361cda40ec0a5103a45ac0c688ad28fe13742fd8017270217842f395c12c114e06aa2879324a21cdc2a48017260f5fac716481d814a00dc03b849f0bd23cac27e95c101c663cc39b979b2116586c40e879100124b7c04192b5826e18d42a25221a2ce48848b484b7093e37ec6fc94e7253363dc5ce522188ee4884939d2ef22cd488602d85e50ab6127c01b92491f565fd4aa98837026e5b54285964522e1384e2ad8e12a33b10dc39b919d244245aa2b5c5610ad5488686e8737096a01a4237850b1bf637e48b88017095e191c2ef971301ea422a8cec03b013e10dc86e95430f1a5e5c8b8519bae0a40a28cbc03728c24c62610d545031a4e0260bcc1718421d7461140db807e036c05c5191837a38aa392c2350e4946261c896eaa2ff1c0c3a55133850a5a7a875c60329f5426601d8191298140de12e82d8973b178c2ad851d29ca4ad45ce807125313c76246954c845f16541e78732845300d40404005845e001411447098e12568270fd0bf037a3ffa70ec1b514b5386e9eb85849c33310c1c38c829b9b606c44a4dc98cfe1a3c30d4909824a170c0ee456b888212d424d44f787ca0f9c54443eb86660c9414441bf837e4474250812f224213dc88b83eb21b65ae480b82bd2662068c0cb80170e6641fc0ed82af0e3e07045bd43eb825e448415581bf223a13dc88b8549008e0fac80b95b301ba068c0cb80170e6641fc38f80a312125ed489143eb825e44840df911d09ee445c2a480a109624bbc1f5910489ef497406e90170962) (ReplayFast.packedGroup 6 0x1c5c56f45d583062db458e81b51fca1c5c7f442619f26345c7cb81cf0e2e422c7b78b9716da055c62e4147820e10bc07d80a719760f141e383b106b60bd42ea8679016a3e3c05a8d2f028e073eb79987b1bf6073c24884951039051e05a8d2f08ae3f247bd8147211637eca5d9639096e01b42448260828f051cb0485e71c3a3f7233cc14f0baa10bc18780a719760f141ad867901ba195c7d08eb31f6245c41388b9e8cf3038c2178107078a0f1c3db45d5820e115c217830f014e32ec1e283c70f6e05ce7ef8fc90c063e820a3ca5b03ce2912053c173014e051c65d842f078a0f1c1d883c9070a0d6c18786570baa19e236dd847308919e694784c90c1a10c488983fb165e05fc33c465781263eaa2eac10708ae10bc1878173014e051c65d83c5078e0ec41e4838506b6175432b928f099210c41fd96f316ca1b6c30198952c4d1b6e5f08c0117f22d8c5bc81572179195e264860c8bab2cdc5998b2d16421a841a986df251e22dcbd98b3a82e7029c0a3842f02e61754083830f08ae0f1c1d883c931f613241f78b5108922b122eac0a5197610bc1879171231a029415b88ce82e7029465d842f02e61b6c15b872682e732ec21783c5078e0ec407d830f14725bccc3d8dfb0932033414f40a7997610bc1e283c707620f24206835b026e05cc2ec85d50cae041c07d830f08ae029c0c68a392de60fec52b82b1056e432a52bcb2530b9029e5248a452c16029c32c80392289029e5248a452c16029c32c879326fe440251cc18d30c60adcc224657950628e42bf8a788bab051c052842f078a0f1c1d883c9070a0d6c32b85d5148a1b6c15b8cbb085e1c9e18788ce8db732ec21783c70762444c53d817f07f619e6b7990b88bab0d6c217838507920ec41e281470cae32ec2ea8abd158e2b9422486590cf117561ad842f070a0f241d883c5028e195c65d85d50d421b6cac445d586b610bc1c283c907620f140a38657014a32ec39382b1056e196456f88cf0baa45da393c35b085e0e141e483b1078a051c32b8727197619e456f844914f61d4c1fe8aca8e4f10bc1e48abf0cb21d4c53d83fd15811b6e45c887514ae1b6c55f87271541295e5518ac90e4f1bc432c87268db7112433c82b7072d195e5408a7f15061b6c3a9928f150905ce0a3842f078a0f1c1d883c9070a05cc3068a8114fe2a0c53e875f14ae44920b9c42f078e0f2432b8172958b2d7c5a08b5d16b24ebc52bd6d92b11233e8b8912a82e732ec0b9810708ae295a33cd1d508ae114400f96a4872f22fc45c887f2552182c33c84e282e7051c65d842f078e0ec41e483852c12582c56f817307f629ec32c8add158a2a943af869f0de20e5c46788c91176203cc4e960094f732ec21783c5076239c4bdd8107179505ce1e283c707620e1453d865917ea05dc0b984992b292fd685c817f222529ee56e8aa514b61d7c34f86f106e2575c1cb4a57a3aa0ac48bb4147885e0f241e3853917ea195c29886d119760f141d88107061e115c52b8a7714f629fc5418a7314f229f436784cd0d4e0bbc3788449028e45048ea884f0bfe1e0252bc42f061e03ec08380a519760f141d89171164a330cbdd83fb0ba2295c8c54bf5885e053c05283c50762038c25c8bf507f60fe49b84bf586b610c25e5c0fb16491b6e5418a81224a1a9c46788bb0db52cae25080ba87df2b341f74b25a2d20834132829a8c1b18345928bf717f92c962bf857d17e929765958a5d0afa15e45924b2b97962f442bd8b2aa2e364247ef82ab1f4145aec3d837b28a545a610696a10541297652e8b2697ef15ec5fb5125950629cc540869f2ddd2b7e5648adf08922afa86ec2ef0cd25d7a65dc5e919753eae1f58430997710bc1e383c9021216725b2d88921f9207603682608caf195c40e426186660cec13080d496b70ccc21843ef96da2d6c2bc8b6486e30fbc1b84397872e5bba499c933005d2d665ac875f16b932d65248a4b0ea6291a597cb39165e2cec5968b3716421aa43a997b3116e1b72657c353049e09da5e4c75f0eaa2dc2568c5610b312b36566857b0afa32d2566ccaf0afe32ea52acfab0179195e0be8a550cad29765e4857f17a1121e243848b0ba5295e5668ad114ba169c52b4ad18b5216b4568508b87f607725b9c75916e540a65b38b690ea62daa7d5c48d053d3c3e0c5818520e538e6106829a959b2b6456685b114b12d565aa93c31c592d5638d871923a92d465a88b550af22d4a6fdc3fb16c121ae2e8886b0e6d330e36983fd2f752d8e3ac875f19852d8658f81d896631d4c5e94b1fb0ae05ca58cc497005a0a8a561d8311ddd29562bf857d1585290615c871f0c3121ae4358a4116c216c45b54a418b5a16a45b1486b96362c642d38b1e903b195c52185791481195e5248ac90af62b5a311d50d055e0ac47dd460d96622ce42bc8b2e81eb041c71c40c9a1ba0196311916700ca45ac07a8e4d01923c3c30693051f551836032916b01ea4972064c62322ce18348b484770191188e03293808c1b03d40328f2b22d50326032881d22d5019603280c90e6d108e71e967b02fa0a94bd88588819338b42b780f50bce005c39985e10e2e2b5a032c60d205216940de886b1e1e019424e84a122ce38b47d5803b233a550ca92916880cb17742a4860d205212c4050862322d210e40308e2d00ca3eac0c694930f36))))) (q (q (q (ReplayFast.packedGroup 6 0x23e02a832d0d261d34197832306621fbc3f692db2466503caee924330be3a7c0d6847d0962506474192e71ce9022e19683230862022c25a8471003608546bc832f065a0b64349868505f20bdcc5682a3091a48940478d5505762a6a047d8ad199e00d40474215999e35f419686930e9a023426498ad042a3554138821f057e038a10fc2f705ea0b0c6b080b1082e2c8a10ad753057618ec56d411f982e047c03f8afd15ee1d7457c411f97562e8c3ae8ba481170cb419782d9066201d40459824815f01fc513408b9af20be417d848d2d4262b4018808b244a023e6b986930d0a023c68682bf1535023e3238d7d05ee0bd497e80a90e1a1c5c3ca8a571ad6225c15d83dd167252142c99706811702bc0714019811a0cbc19682d90d260be417b969704621b743a698ad054600646bc8d731afa35546b4808b01360384686990f0f2a225c59c8ac72909022e24682f905f6047c912808b011e5a8208fc6970d261a1426485390c86186c02284530a5657fc556860d0eae399a00cc499091a0cb4349874d065e0b6458e82cf01425a5c03b86970d0a0bac17b82f516822a2c04d8a8715262a2454a8a6111e60d2c27b83870d9a094487a88130fca5b343e78277248e088410f82150f362a4400c861b023e0114229852b151d2d0616782f705f603845a08e2b11aa06b46d7817b0362363a5a0c79b0f421e3c3f982e5168210746f9990f1a852d066ce990f1a292c762469697065e0cb419183311be239a4c2f8e9f1b86107455680e11a7a0b0c01c948931b2365cc508e74955b1a5c34282f5013662a45598aa91562117c30d8aad008a14ac22946dd865a0c8c218423180ee023459b82310db92956543838715111b76108832f065a0b64349868506460bdc17a863b08561cc436e8a551746302c6088c1b183a0d143558b1c94ab0bdc17a8b4106962d446078c15185e30b41c386a514a92d461a582f705ea2d446158c13181a09441c686ab31992d4617b82f50ec25d5c00b838d18112d065d08ba72eae2ea236ec6dd05ba2b8c71b82cf1ac11b7619686930e9a0bdc17a86dd192a30ec64b8c5319222f041a9869f163b0e4c52ac25131991b7652a86dd156e323c64984c90cd2500c74f46dd849e0bdc17a86dd186e31441a286ab0726633236ec69f195e1d4c3f488c30db9295617b82f5175e2ecc5de8bbf07264a6a118c08d00860aecc1b408d8c6e1a4c342832f065a0c8c198863d0c821d34046823130be385474f8add08561cc471b8a55082e1c642648c972806324a56ec2bb31592a9620b8719183908c631b863d0c820234142970d05ea08c425a84712b0e2a946ff8cdf006e0aec7078647025e37e438c92fd315e347a552c6370c7a190404682f5046212d4238958700a60cb4349874d04da0c8cb458aa509920aec2158adb9afa35cc34986850e62358420b8719312e325c3ac8c92954b5a2c19686930d0a0c8c15d842b15371cc452b42318c6e18f4320808d050a0cbc19682d9066201d417c82f705f662b411882a2903b1d4c3aa8c248123350c98c8d08811b0cb419782d906460be417d8289103a024404696a130492076197832305125a5cab8832d0d261d3413682d906620bdc17a8adb163a617c74f8df11cae180c5528a9b15ba2b8454e83490d4a207487a4b1d95222d045a886031aaa2c746ee4b519ace2c747204b419ae62c747314adb9c2a37446ff8e0f0c062a4656d8a910cd22b8259dd3cb2fa92ce66aa91731acd2cde02197529667105c1724b2f9ba609c46714b2d9ba2180c6ff4b218bf629e245dc82311761b8258ec061095a0b3cb614ae385ee0bd45d882f705ea0e341ce8bac95bf105c20e8da294b704bc3498685065a0c8c17b82f508561cc46fc871914b62a5a567cd0914aa338a565c90d15931d6c4834ac78bf655c2562d63b321e00ec6eb4aa7b1321074ad881ad036206f473f4aa397aa2f345eb87590e852a763498685065a0c8c17b82f5070a1c6421587311912311c1c38c5c94f71c6420b8bbe94f30124ba94a5d9ace44ec6aa4a5b953a0e1c5534a579afa358452ac417152d233e3ca8679112e1374bca866287e7172c20481310e9e1a44292410787e6046440140a786b610bc053810701f60c3c4678a39866e10c2467c6c3078a0ec417a8b252f760fe49af829f0c3612343299420903b471436f472787624e3a33cc03b259a113a32bc70b2149183655f8ae308be2b3a2eac75314e1115e1fc843087df0d4c36f426196ca3f220e7c7b701c5029e08480a6828f3ee438b8fb4814f10bc1e383c506b6041c05383b108620fe452a40a7839e051c21783c70792029c26483ee814f0d6c08381cf085e0c3c32b814708ae029c1e283c7079217541308f9c8bab029c217830f020e115c0e785d5028e19e42648603078a0f1c1e4860d0cb23ea42f08ca1089232c233cc42f061e029c1ad81cf0cae051c1e283c707923e94130c4c90c1a087452e41cf820e10bc1e283c7016a115c18780a704c2073c2eacf931f16180c7c241cf86b610bc1e483b1078e0f14053830f020e115c0a380b504c2175417a80fb039e19e47ce8f771f9a3f447d6818305561c5c59c4679ac16060c7bf86031ee1175669c8d1b0c06349a130c107085e0f141e380b5028e115c07d80a707620f241ad82f507de179c13092af2de617547bf8f771f06) (q (ReplayFast.packedGroup 6 0x13468c44239a2a332c6a18d3d065a1a4c3a68697065e116c31784230cd2319c63f84770bc21d646928d2d191a18ec22c44239a2a332c6a18c8518da17842ef84771a5a34c42338d2485f70cbc196832306620bdc17d817b0ba63444698828f836a08c639d85df1729085669e8d43065a1a4c3a68697065e0c8cabe862f0862345420e8ab901b719a455940d1811a03446a1832d064610c468a841d1515034669e86471a860cb4349874d011a0c8c26484311a2a10746ca8c1f18321fbc3aa8890815f006406e84a131ca006406e8fc50032037425080af24c502ce1188d08815f0064046832301ba4d0c25084b9065a036c01380b301ae0a3c24d842b042a0cbc00c808d015e0c8c14480dd01a2108c5978a648847006406e8a9681a308541978019011a02bc191828901ba034420b8ae3159e08c61388df2842b1a4c342858f0e690346211808c8167006404680dd2686036c197869701665b2c31780af06460a243498685065a0344bac874d0e6208541188ae308472b7c00b423185ee0bd416e8a55165d085610a8a97165d085617b82f517462ecc5dd8baf17822efc33483931c6d036e059832f015e0c8c14480dd09721a5c34298a701a64bcc30d97591206036c118860319fa38b410a8e98846339746738e23042b105c138895881b71a1434987311bd6374c6f984170e32271a057c0dd094212e434b86930d0a0cb4191937530e2018c06d803f1c7a5d6497982bd057e186c4818215012a1d346f98731099614e405742158d261a1419680950e9a1cc42658539015e3a643018e5c815f2b7c4e189c70ea62722046c0190d2e1a14057808d1a3e128410a987101b637fc15e82bf1c1e374430d8df90c062a740974215803202bc0468d1f042a337c70796b91ba200d41188dff262211dc0b58e0484630064057808d1a3e383c06e84a11c2a12e4934817d025e3a0426584dd0bb2164c7048717303e4bd42c4421581ba17ec70792191bfe180c9a18dd0815f38543238e0e811b006404680af042a19747074215b0e237fc01d832f065a0c8c34682f5112622644168797089e052605684dd02fa0522057c08d19be54c4707408d9c1e00640469871246e2cb2046c5fb011a62dc6e886031bfe024624e9440811b337c00c832f064609b431b82892f364f147028dff011700cc59d80a880330cbc19682f905ee0bec16c808d003238546ad84b30116337c02a8091015e347c98c878d2466030c0d682a3093205ec6c494d11b3d047e3a685d2815f17ec7078a791ba2180c90c8dfe812300646ad8e0f1c2a191c0458cdf2a62347c25998ad057e37e409787190cc6223c9198a5b1ab60cb419882f705f602c46cf8b1f29a23622045c2f705f20cbc19682d90546123400c8e151c1e0234097808b1bfe55c4022913b08a617ec6e884dd268a382438b981f1132367c3cb85e12ace108c68f408b9c1e022c7078e150c8e0be417a865d11321e5c0488dd1115e57bc68f40919c1e1974449882d2a0a1374ba8408b8bf6180c59b8dd08033022c00c408fa63248b4a42408b811a0cbc19686970d2618bc31a86310e9a022c6bc8d7d1ae6023c66784f71af2191c17c82f51a1a00cc98c92fd0f2a1e3438b87190fe635ac6b098a11a9202446aa8a5d048e10dc00d97b729ca35ba048c27111c21d5c3b08bda811f506c59b95711a1a3554be58b3881170cbc34b862f0c621874046832d05b20c8c198808b28362cdcab8808f1d3234dc553985c811f0be417b808f1a7a37c472b8ac50c061e5444b94710cb9023e16784b30c8e19bc44e878f25b62b1468c91731a49022e318861d011a0cbc19682d9011634146848cfd059e12cc32380af0cde047c44e8ccb25b629e490c8cdd22e6339a045c32d011a0cbc19183310116617c74f808f1a7a0cbc19682d905f20bdcc5682a30c8a085410f408f9d3e0cb4198832f0646617c349874d0c6218d417b8a79243262ac6f88e570c0629ac54e8bb509922a8a045c055059e5a2c04782e504e2024200cc019011a022c1188d791afa333c6b986470c1a343401980a925fa1e5438687170e32225c6b58d610cba17ec32185370a725f6a306cccf09ef35cc6be86930d0a0cb419198ad315e0afc6aa842b0e6235841388a7a84630cb43498019011a0cbc16c868506460be419882f709ee0b3cc5682a330be3a7c3228215043e34f4c57823089ef0064197832d05b213dc6828d0919fa02bc08f8ccb0d261a14196832305ee0bd417d8431008e068c08a84fd3221047e3238add023d13de046808f05ca0b8c1388091042a3a7a048d40f0f361e843c792db11464c640488df3083a3672048c0910c8e231c27b8d43270629e227bc7572ed5024674c8d37082e012471682c1306d022e00c832d0d26023419782d90d0a0c8c17c82f705ea022cc5682a30c8a024416798991d3e085410f8d3d115e08c615f98ab08561cc471b8719177d087e682803325fa02a438c87951c6e1fcc15d98ab05d1085620e8dc281230bdc17c832f065a0b641518645315a02340488d051a1233f405782bf0576332c08fccdd00724bf4c8787950fe6228c1728757118d02be67e8d090d261a14196832319c610ac3988aa481230cb4349874d011e0b94171840d04e20854a07879b0f1e4b6c05784c9023e3a646f9948516420242057c0af1519085674f8d951b85) (ReplayFast.packedGroup 6 0x2a43c69233246e23547f840fb94ae41b452d8043050a01a483e80992e1a55dc8398f6f007602a43ca8209116a225c83d80fb2766521252dca5b14ae41b45318a79ad723fc2531d07b14c33b4c83e805520de191ca0782cf2d361e6c3d092db0fe6197c172875720fd296e7b78ed320f641bc962879511462984a73979b20fa41e430e8647095e296c3354a619ede3b4c83d906f258a1e349198a611fe1297631b930094af295c83d4a5b8e7641fa3ccc0552ba61e649234a57a0de295c7b78a5d1da609c452d907314c641e490c85fb1d021374a66907720fe299e2a494270e2e176ca9d889494c74864252804b087e360c6c084b7299a50842f394f720ee1bfc381863d0c7641fc38b93b894b741bc52e8ed304e2295c7b784a114c658e452d907894c741bc06e8ff12d8241f252dca5b14ba3b4c23b9075086e41bc1388f2b20fa41dc32391732e3a12bc2a488970022201252eca571ede00fc8378d831b0255dc82190751fe241f416788d50f424cd43f9907105ca105c83f4a5b94b641cc301924f1062225ca42907c94b7296c83a8a5d1da641bc1388a571ede012c5138a630c7a299a531c05b20de09c401a80dd010a3fc43c1923314c3503c83e4a5da0fa295c7b7804b1b06360452e90431fe1297652b8f6f094a4dac2fd8a5b20ea41bc16788d50f361e8496d87f3266a0384b3d866305ca41c4546828d071a2a8252dca571ede296cabb8ed294b7295c7b7921920de09c483e96812d823fc252bd07d20de295c76993190f1a1e543f9889704e2027c8b9903d290a238483985fb246641bca078ff11b06360424e84b908a2296c83a91b50a8e13fa52dcb492f36149c31b863520fe1d8c3b08bce94af41f401c8a5720e601148378a270bf65f4252bc03920de5f3c8b94a55850a5cfa513c49d08a923ce38f943891df0284c1048db809202da0b7c04d02dd22f60f29572915f0c3c026976690971a8c266887c8e6b1014a164697880a5d0a346c6ab073a0c02306d3f706b904f608d8144826701fc09e412d826604b227bc11b0285116635782212c5209da1edc3c32a2d0c8e0878113061e06aa17dc4ab31cd0be623b963e85d7191c259884a843f48d4b7e40db81ba639200cc019054a036c707821f1ba20adc15a8d1f0192128417598ac843f006415282f905ea55fc00c82a505f20bd431e804d0481036e10f80db00320a9417c82f705f60aac1578d191ba662b4150848d05d7006415286930d0a0cb419182f705ea0baa17dc21f01b6006415286930d0a0cb419182f705ea37ac69b84a1054e38b4c5682eb81ba02ec0d4872f08620f6a10fc0db00320ac41548dea81b7006406d82b1055a38b40a4d73f0c7a560206dc019054a0be417a80db0c7a55fa06dc0db00320a9417c82f705ea0904121913b006201242fd863b0c62349469b8ccb315a0a6c1508d3d2f360b143228d291a8612ac23b844d1062225c45198770cb64fbc9fc8d2d0ea61d5469885e5193d036e00c82a500860a14c1b40d180664bf2059c8bd263102be65184c91581023620e926c803302cc74980d11cc612ac04680af1a6e0cb4198832f0646617404f8cc7003212e41758e9908621074977815d007602a43ca878d0f221e5c3f9883525be20b417282c5267233f4c12805b234611dc24680831cde4c74aea9637089a04e49f5988481a3023405780b31a6e0cb4198832f0646617400c96cb00623a64bcd841d0c6218dc05487950fe60b94162933919fa2384c5b8dea8167023400c8693065a0c8c3a680d108620bec26480db1d3e372c05987952cde1832059c647112e02ccc3892371cba5be46f940b3912e40f438687f30c8e027c197832305ee0bd46848033258a1e342f48e7b2a96005c1ed82bb01660a244778a6314e20ba4a6188db21e9036e191832d08621a4c3a68697065e052420e98d9157229d430687950fe636541629339304a55f4322862f01b6087a0a4c32d065e0c8c34682f51b8611643ca88312632335cc3892371b52367401d81492a090bee191832d08620344349808d00321a5c34282fb09ee370c22c879510624c6466b923701be61c46ce8da90c36569401c86032a0a127c05684dd0e5e2b346d944598c8e0c8c196843105ee0bd444b981f207a6234a428db30e1a368c2fd83db05763674b7c84591b5113de17c82f705ea1074c6c860d0f2a225c3f98d9505d20b141369339304a0a6c322848d0932087c32f865d09ee623438685fb11c21cd4448c04d26f11cd66f095ed165d1836ad7990f015605f46c69809057636146f044f7b1b2225c3f9903d311a365438682c5267260946798ce3091a1264af642fb811a006474f864705f63424c3892371cba37cc562922d2df10bee0468e9f0c8e006401992c525fa1e543c688a3108a0bec736979b16921874285806f0e1a372c25c94e71d1612bc8df82c5304a036424c81ad08465f7c73d44238bba332217dc21525de397210ac03308ee6354aea40d1815e0cb4349874d1a86034410a808d00320c8c2188d151c9a350c20e86930d0a34b439793c6842b0b1469e8647011a006425c84c9019a34546ca82fb0fde1fb496d884728324fe4696855b1a6103460578d431a7a0cb4349874d011a006425c83232672609466584970932034410a84c90862345420e82fb01964bcc2118d292f3618d431b926d04e2))) (q (ReplayFast.packedGroup 6 0x20c444b917320292a9e15f80b881271884802843f2016110480684771d7e401c3d680930c06404a3d6c2a5024659ec7ac40938882403421f900b08ee3afc3109005007a0084015882f154e3d643d6826d0126240a553c441201a10fc80584771d7e03844814a9b8c7a025a417c63d0f59024e04980a90cf21e5426e87db02260bf400247ad804e49e2310c43f201611048068027154e188415e8f59158e10fc805803b1535188655385fb087e402c55986211eb200ec3d6844d10661e5c803812301511eb621f8acd2015188621f900b0882403431084770f59188631087adacf63afa310c443088a35346a880210c2a1a6c374843f2016404c2fd821108824034016803700b61134419878b010a09b41a58241087e402c01b8441201a016c0108489089a20cc3c58083010a20bc9288829106a48c44188897017a05f46a58d4f034647040cb9009201e03ec38f854f0b0e563427084df02821e9c3d688590f021f9c9ed86490c42198456e8274954f2acc5538f5915be0af421f900b088240340168021048a0a1475f8ae388ee25c256fcaa71eb212240168021054a02f41249013200e2b761528497005a0abc8048acf87760a82553caa70246401a553c02d00422b74567824706221afc5534add888a110c6a88d4d0d362a348049007082e405a567c43f20161104571900c95672b3c7ac8ab3070a404c21f900b088a2b740d3900f15be401430182b7137e25bc30d83d107ae1ad44c889c713861c5c57bc34929052b7e5598acf1eb20c3c56f843f20161104806802d00422bda56ecacf1eb22acc21f900b08824034016802115ba0c3c56f8af78492091c1528ae384da0a140458ebe95bf2acc22284431aa2353430a8a8d0d352b76809843f20161114010802b200a180c4df8adb8c361b043618114959f2acc809843f20161114010802b159e401430189bf0c361b04361970e959f2acc562c48914c52ace4db843f20162b148048ab305862b36220900d004e2b1e23b97411d7d2b1621f900b08824034244848f136e11dc75f80e12c821ccc5534ab3a02625bc1579006955b11244db4aa7a012405c553871920252a9e80b9009200e10bc20b89c6954b152438b947a954709c401a879895431bfc9934a9d8bbe568a54dc2a528c52a5e12b866925792a561fd81e09177093c16e8274884b1b242128803116e1b82212c26f11761092549c6a70dda17bc33d4295973a539425d829491df15244774a918e2e5ec43324a8f89ba5c1a466c2b1290a223c44c92330f2e491c000963a90f30aac0644617855609c4b60450f8de20dc21ecc25d051109ee25b84c7093505a60e096150aaa05a2125c8792c2905be30b958081b7048c1528f9301b638b415390d72382444c0b787331c5a10bc8909611314505be0248e2d2cf649943db8ef701ba5c348808477221612d421791212c2247040cb91130e661c6c0b780fb202644640ed96b682df5c04a7296a70c6e4e1a06dc1231f2605bc86b934b01f6036c809850f2202092c77b827b08ee442c25a912107b24464b0a81c10aaa1e843cf88a310e2447c258873b14ae16f430e84ef8a1611b21ecc05504e2179cb53851d223e18d4a0785430f3a04dc96f822884f7048c7c9816f21ae036c809850f2202092c77b916d0f3a503c88f424b854a048cb3d8f9281b7128406d416f82463e4c15282090092092cb63816e8497012499f81a32e7e5d2c13d81ce82df012412583d9091205ba1ecc37530ba082402495f303465d22125c20900920a84246816f834602f2091c2b1055a38b415490d72b020ac415490d702465c34880416789de4f3a091ca8f05620ab471682a921ae2a346dd8dbf02461b04bf84123854a0ac41568e2d0552435c54781232b9a03ea091c16702fa08246dd8dbf02aa1b6c026973f061e5cd408a812304960dd414d83f907b1059e01d84370bf62a34052809f2b1e1e343c89231105a113c26e804d2e7e573407d816f2226153c466938f24de0db41ba825d02ce03949a6832302966172466cdbb1b7e191432887df223e1a6c25584af0d6a442ca45911882df573407d830f2e7e01349188dbb1b7e127c0d39735297a04541b29119004600ac07288cd295e404c0d684b902de0362547c2b10552435c1568e2d14aa00ec2fd82a90562435c1568e2d1dee2a3c549844d28fe20cc3c58a9102fa0a949ab4a9388ee2a46885851b16912a3e1588ef70bf60aa486b82ad1c5a36e46de9013151e442c25a851b08da18ccb9f4a8f807612b423b950e951b194c1bc938e951703cc02681a7061e13d408a4a89896e158c24d4a87a7b25f7a53dc3770542083c8b54a7994f22d2c5a78759168d29e653c8b710eba2d9a53cc75b0eca2daa530c6a731ad03ee83780fb14c241b4155907a94c329842508a6120de03ec83d82af20e2298e0d1933094c303ec8378f6f056241ea52bc4b1059e1cec33948b5b182077207dca5720da298c83d88b51da600dc5308f6f01f641d423b80a90f2220b422685fb25be575426e805b14ae41b453c978320e129e653088b51da603ec83a847714f241dc5308f6f116a3b4c01b80a901f641d42f4821520f929e61c28f6f0ade1c7c0c881ab30e9298652b906d14f241ec53088b594ae41b48d68a5720da3dbc45a8a63ae1a41ca52dc573207922d683e803b01f641d452b906d20de) (q (ReplayFast.packedGroup 6 0x479242ac441087e474488298410f361ecc0978497005a068c0d28017085e476420a94ab11ee0db405882a0871321541c4838d12f521564b78395138d0e3e42a896f071e264242ac389070e25aa3bec4970ef92146428896d074a26ca428c38f072625ea412c48900425afa3ffc445087e110c72e8e610e551b86009800b246248cc37047e786524b3a3f1c55b087e14142798b5e8f771a0cc35477d805a0a82394c02b02ea0efc0bd4725a9324dba370c1b12b4d145e2a485168b0315242ed85808ceb153ca1c45178bb650e227bc6d10a7513a600b82ad025d11667f18f8303063e5a213c11308520d72212ce81243213742fd97b10b0d0956158968b059e000492b425384aa094c3b9440f86ca2b321f3c6fb27a10f661af928e8503082415d8280863f262c3b08988860b159c25f98de82670d1c3578221060a11643ff831f0efa04ca1cfc3fb07f2035a1ccc11907d2200a1acc4cd09ee2144274419586c6065422b8c22832b0d640ca8b0906c619045e383510c7618d46528ca7085e10c4b5583b3078a0fec5ab8c57187e2e3c177918916f21fda1acc64106c60c6c2178bf3032a2c245e383510c76115c31a8ca51846329c10e872906b217b43f18cad10da1a9c32c8608863b1aac10d831d06010d661a883c9187e086c17f831daaae2eaa18dc385085d0c660ab8516832b065461f814b014d06560ca8641178e0d1429c8ca306c614dc216853119320e1464d86b106061ffc42a94f52c562d5c2bc83cf195906563208bc7068a14e465183f907f60fdc6118b8f18ae093c29b8531032a326464d831b0d9e2182146d45d0b71065608c8121161214c464d4145995631b41cc8c3f0dc222fc3f38145032a2fcc18c831d195a0e8c146431d86b60e141a781030e4a5b7c5ab8bc704220e2c5d64319832a2fcc1cc8c3f195631b4651876506320f4c00b4319832a2fcc6558399187e1b8445c887518da328c3b28cad0d3e005c1dc83d118ae2d5c2be96ee832b05146558399187e1b844618825117221d43dd88b7101e31b46518765069e0c741ac8cad002e06545ab83bb18ae0f9493b419583e615f418c8427056206521acc31d06b60bd40818b5703e622f42108319171e0f9c1f282df1846315c5e38acd077a369218ec39f051b040c5ab414599561b84461882518da328c3b2834f063a2f1c1ac814517e60b7c5dd9217171d05161ac831d178e328c6368b0903ea32ac1cc8c3f0dc223043be88bf0fce1d940978385069e103c5da8c2315820a3462b82ef07162d5c05882c304220f64212814487b30c7c08c8277171e01dc06680e286b30c745e38ca318da2c240fa8cab0dc2230c4128765069e108418c83e707ca0b7c5d78c22863b328c6368b0903ea32ac1cc8c3f0dc2230c41288c10efa0bd43b2834f06b20c7411a8bf307b210848e183e7171e308c33a854287b30d3c5dd956f171d0c761cc8c3f06b2328c6368b0903ea32ac37088c3104a23043be8765069e0c741c283170d8a151218ec421063a0f9c0a28c2300ee0f62370cc6d19461d941a786e0873332ac6518c6d0eca53bc6558c6d19460e64352834f25710e663b2838507320e6c5f98b5729de22e49428ac101620b0c108937a97770e846568389073e315c5ab83db82da10041ed472587a61c925dac2db05ba2fcc6368bb3878a10ba5d8c5950e652ebe62b828d17e52eb645d8c57051a308a5d5c2db2dc92ea60919123220a191c16784b3007651b4b1d910f0f2a5aa4b4a4ba58ab6167a28bcba52db90c86367832110be145a5d3d1b70e992e9640a87bd03252e8e1aa948c8ab3156406c4ba180fe2e5a3d5c7ab02812e761a396e2972f1abc11098cc96e30ff4920842f07962d943a68b710e061c1413d978496f31b3412b810696e300ac010810c96db5b8cb7387f696cb0d5c1e2842a96c71b54133833e96bf535c9c24b5dad7a16e25acc3e7049e0d2ca514b518d82190a5a7c5450a7a1b8cbbe4b41877e0a8a59dc49f25192ce6a0782cf0966534a59bc23924dd2cbe20a818b2da12cb697595668bf317e434d4b2386aa2f8a590c045279d2c7629293510ba52bf636b979895bf124424584ca95bb153c0c482b52f62161256ad4e717392b3612e8696958f00ecb1d47f982fa03ec3fc818b1db22b1c771976125de3b6c76b803b2c760ac43ca8897290a3b92563d2ef1db63b5456386031dc52b1e9778edb1dc60adc56384dd0cf12b1e15b803b0bd21674386952e9567157c37f85a092732b5c56a8761155d23a691986470fbe0034923482f8dae1b5423647adac7648d4923428785520a1a310ccbf19821d846424507833e03740ed4429b0aa043a0acc04f0946141cb334093887e402c0ac84290bf6401c0498f5902461dd2049c621057e18840498497091200b40108727b21602f2310c42f012510a6803843f2016404c0ac842915664012214c42905761882214c021005a024c3d6872708511eb61ab835f048d1c9e0498497005a0fdc1fc82a28c43024c24b802d00421c9c1244159a02610fc8058441201a009c23b8ebf02b2180cba0900482b3188480990070882403421f900b08ee3afc3d68093085e125421a802b11d225dcb5583b3202a24e40bc89ad0956191ca4280fb111e05643ef46218882403421f900b08ee20bc75f40938126404c3109005087e402c8038ab3a49e) (ReplayFast.packedGroup 6 0x17642658477086a110406f8f552f1e218214cc1b300760a94af7879125be1424010802b042a10a409b8c71092a1224222844305321ca46858f491a1216fa394c021005608540a784288533053c0d982a52bde1e4c3e380930706142401d879125be04dc63882990bb2123c24a817f0bba1ca498a878d2462125c0168027029605443ff80d9035a4db4a0347ff9a124ec214cc17f026e1254013848f03f20a640d680d90e52175c0a78d09029605449d84729829e3d3a2f9c1d1049916fe395988a87070e0c284c12f08820a940d995ef0f2a225c10a91f923ee45cc15d9150870704bc1c182a5036657bc3ca8897042a0aec834902722e641aa1c1c093054a06ccaf7878d246600ec10a94892a0623540d690c9049b12543944093854a06ccaf7878d049a11048879233012604ba126cdcb1b9e110488781b30042093423b90431df50936220910f054a06ccaf787912242085496f803b004200acaea88a709ba436c91b8efb00b6020c0f5c137085106ce10a8509087e06cc126904e836706cc222844124260a9410a850903d61e5444b878d092e00b4013848f01aa04bc5a08509087e02e47e8809f1cc211048e88e5d0912111421a83830bb25c648f291d923c6296cbc74383899224da0f5c43f017202ac7e841b3842a142421f91050882474424a8027091e0e0c126904f0ffe42c40d988ed104a17cc06c8929036a477c0f584c90ba507ae20385bf126e07ac0f6890f248224c22f9c93b087e110406683f31256250433491e4836710fc10a8509049a413c1c1844123a2122422183bf036617cc22f8b19019a23f409896390a4917ce0d98215077e10fc284824d209e125c01698b5120906ce10a83bf07960f441eb843f025e44141c281b3138226744d78a130826106c5b641b3887e0e0c09782150a12093482787ff2162069c8ec82a501723f448828027091e036416283d10882474472f8e5b070a117c2f9894b0366265a2f9c383088210fc8e8845d004e04bc10a8509049a413c24780d9058a0efc1e583d107ae1ffc85880b91fa2027c8828e5f1cb60e141528435034e4764b37854f0f1a1f7c2f98855036626440f481ed122e14bc4cc41b3acde1e543f982e5035e06ccb37879324a21e543f9854f083658143fb880304a20b8a42ac943128e25144a992c706861aacb7186f901d657623ffc43f042a142422087ff23a1209649d845f12691ffe24a844308820664c1c96731276072c22f85251269142621f80b91fa239848828e5d091206340bf882523b242c485287ff0a1243e2126c441087e474403084ad01723f448828215092a00ac15d914900725224a43824d21610e0e21f838323c9209621f80b91fa2441424b8489091e05f40bf936521610e0e21f91e3087e0e0c79b812f1cc2397401088252086413a412c43f01723f4422091d1042a0a9401080612d16233446a826d0bf61e6c981878f25da45221c1c43f01723f44097844123a2027c10a803300b60e0c3c6879125be389c0419149026e5c0cbbf90b123c647642a791b4870710fc05c8fd1054a4c62160c06118c5085609782c1002e0a9405c843f004210bc10a8fd11f2e350c6a28415136e11dc75d90431eda3fbc16795be842b10bc1608017054a10fc10a9105082a23dc4db8383209e20943f787ed0f1e48ccb3798412a064764bc990b0904b10fc17282cf23c90e0e21f910503161054013848f01be3cdca3787950f261fcc3e382e905ca01fc9444215803210bc1608017054a0084af7878d24660e0c4db84151b9e024c47c904309923bec10a91228127024c46a912287070064160843f0042123c23b83831b9e3bec8218093175244821c1c2a52bde1e543f98017082a0b94597826d03160b042178017082a23dc162893108ee006405c8027070649e407143838172125c222802d004e123c06f80d91a160a8c1c1816d2b5619fc54381aa8583005c15280b9087e009c24784411fb6443c8e8818b007602b43ca87930fe61f1c097842f082a2cbc47b82e5058a26dc8fc82cf20ae037c06c8f41035a181a0dfc3c3054102e624b8489005a008405c8855037e5ad41608acf048106fe05c8825025e23040df88c290ab02e4412812f118206fc42a88c3802e0abc15e896e90ab02e424b82c1267e4e3c9aa8375206d209624b8495091200b4010842f2d6a0b041e383b5079e55ac124835f08620cdc19683fd0e16185485240b9892e00b401080b9085e0afc15083b50f6d02e605c882510aa04bc46081bf0882230c8a88f0d08ee26da461c825088a10fc010802b0556180c4b789bf01622b6a05cc1bf0912008405c896d016d230646091630882209442a88611ea606fc2448021025e230c83480dd2b6602e44b6d6ab11ed230e551920c91832154220882510c206fc562842f136d06fe46081bf002d230601082bf03461eda0dfc12f082a06fa45ed15108ee3c32430d1f708ee3d4a42ac86110a921d6a5f89b890c338f4b3d96ab025e0384c5981be904b04bc21f88252cf638f407091052d5623dc20a8855a66a005a412c43f104a413c06e843f220a1224c72812f085e62cc00b4825887e3cdc21f844123a212b424a812f10aa065caa38b3b035a4764968879b25b610fc8f191e5104a191c9dd801690ab028421f91050882474424a8435216261043d18855167647642a791e305d6)))) (q (q (ReplayFast.packedGroup 6 0x84015899b08ae0d841ab896d1336115c1ab836106be25142df842f012610fc0168021135e5b1c4bc899d12f61d4c4be8a5babc63724321499d804200ac1e7810c87670ecc151499b8b7e10bc049899d2d560f141e6899b16e213244b845bf86c6115c24b802d0b7e10c24d7c43f092e00b40108973271e0ec4b64499d892e46a24cdc0210056241c4858753121a265e086897786c24a3a2e1c5c3250525d6010802b021a14d408a4973b1f663e24b8c97112e6281c3a98a0092e71d643af8a1e92e3285c50c875513f925b621783cb021925ae4a383f31375251622284412425250e0ab909a843761b410d821d133524eea3382a2926b117c29689ba817302e44ed49339256287c3ae8a0092571d8c3ab8a06921f1d8c3b28a168be717cc50b8765140124161e9981091fb14e408948f188be26ea461ca190eae285a460c40924e122f604985f30ec21d5cafe8a1890c3024c4e389c30ea61d7c4e495fd137921564129167083a43b2412c4170832437a3ffd2af01b11e261db8729879a0a82346c363251d17ce3b0876313f916fe1fb82a28ae7259c3ab89688a131b4c37d90a488b30d0c346442d93ae276c3a989de863f0c7c4c043ff860e259a14cc29914250c1e4ac876112c90a6650887611381085624b849506c662e421641eb93321d744d140b980fe2492049c43f060e478c183829903d6024c016844101723d4c8908861025e0854a26838522c6632c74e830f0c7e264c57b89d681730c1c05c8fec86f306f4a434307853207ac04980b9087e00b409783071fa23aec01b847700b64ffc7d483790bf61134419878b010a09b474e897107070abc00b437981720c1c14c812f03d63aec21f8fd127fe3ea46a28d43012600b4010824907060abc00b831106f10e0e04980b903d63aec21f8fd115c60a62183c12f053207ac0498495087e10d404f82b111e20c1c8828f37042a4b143ca878d112e13248f289752f1e40f42b9870d26164762183c1eb025e0ac414c803b01520c1c3ca8477112e3bec10a83830bf652147aa438383d60a6423b8d091a161104049802d004225dc3018449117a25cc12486c506f32a348524307825e0ac40498970853304bc22080b91fb60a6415891f6853311048fb844101723f6c21f91d1221e0854049802d053217ec30198cb22a10a6622080b91fb607ac7a093190f2a225ca4291f883d7024c05c8445087e11040f58fdb221e47440978215070a0a648a882a923ee180c4bb861b0d861ad44b58af712f10a6622081eb012602e47ed910f042a00b41428e9c83d707ac0498497087e00b414e82a1058a0db414c8379220a413c10a84ad06ee0c1c8584379892e00b4049829d058a04bc01d8379024651b480b4379892e00b4049829d05420ffc1b682c5025e1254247821506f20ddc1c1900302fe586c3c692312c6641942f395e325b10e0e01d948928da0ac48634299804e037cb6941eb817200846a28d4320863db47cb8093092e12542448445005a110c14e82a1058a0db491c81eb0f360de41bb87b31f0652ac7f1872b0bd25fb20f5c12f01723e5c00b81eb055e3fb210ac4e903d704bc0498017085e62c20d9c35f08ad024e2848215004200ac21481370172024c14c8fe303d614240d984411fb60854010802b08520e0c0a784591d7600dc23b8c710f0a20ac2258579005a0084013802b12660f5c4ed41eb8366024c05c84411fb607ac2df8fe90bce247c0a78ebb08ee27422dfc1eb0a12024c05c829908823f6c6a28d431f2e06cc10a80210b7e3db48218ebb006e31c43c487c707063e0c22c81b503f116fe04980b905323f8c2208fdb1f2e0854030949b070611620f5c509042a008401581ea8a1302e404985f31f06142475d8d451a863e5c01090431eda06c42df45f3812602e42848ebb042a09340d685bf829e024c05c85091d7613740d984411fb635146a18021004e410c7b6950311c61e6c7d4882b2a0a3fb2284c4dd0366024c05c84411fb600dc23b844b10661e2c2df8f830a12085424a8021005604dcc3d81992fad16fe04980b908823f6c14c8fe3036600dc26e8477089620a421a80a30a9e3fbcbc78fec8a13110405c80931fb6016c0d984772be10a6610a81a7042a111422180b9012635146a1872b092a12249714093842a0a6404984dd07071254010802b30f606641dc81148127142410a8383053217cc04982a5036657bc3c99251004216fc394964d1d163a3c82147299cf639f482145bf8532085424a8489005606840bc83c125c51426284821507060a642f98093054a06ccaf7879324a212242228d0b1a123d3c2df964d1e9206842f497188b7f08541c182990be614247a78d091a1609340d68093054a06ccaf787930f8e008401584dd0b7e3d240c685dd03d607e22dfc489088a110c39590f88a13085428482a5036657bc3c892df00760084015847718e2575409b84dd08510a66284838303660a9401082990b7e1ffcaea80df09ba1ca477347ff853214241c181b3004216fc47c47298a120a940d995ef0f224b7c01d8215004200ac0f58c708b7f366c6cc847720863b9a14cc5090706024c15281b32bde1e44416802702fe0a6426e964b08ee16fc39480df11da0414a24472989fa3d222dfc2a5036657bc3c8882d2c96024c0bf850907061e4c928878d013e1224247854f0b06) (q (ReplayFast.packedGroup 6 0x10fc0ae8719037e04fc393824d099223d2126c43f0442069c89a4225837e1a9c0ad80930ec604fc2b78727087e0574387864112ae258417685930a5a25744af86cf099a138c42788570f021dfc2ff8458837f056c09f8727012606fc222843f0b2a0894be189f90eca282a112c44508861b441ac89f90eba25f450741bf82b6024c0df8a0d0ec627e42648902837f04fc24a8489088a10fc30d83590d8216640df82198992241a0dfc09302b60d640afc76111d9056e09f85bf012612542448445087e056c0af861b06b21aec36186c1136e270c4e389910b321d4c31e8631264227244e088bf1612210423c415f82b604fc2b787270b7e024c2228443137e00640af89c70b2a165c4de89b90d5a06fc4ac864113861d644e486d30e5609344c89321072e088c4b7927125560b0cb7a83ea837f16fc4df815f138e10fc0ae801902b604fc3938445088606fc1eb82190e56086c6ed41bf8b7e1c9c09f815f138e165c4dc86ad0b2a26f40ad856f049a26441108225037e270a112c43f02b616fc0af89c70e4e04fc2ca89bd049a264411091350d661cc438089a5044a0e3a126c5bf01261afc1ae873113861bec11cc7591391057e21f815d02b604fc39385bf0126110435387190e1e19644b7815f13861b243a9875f139226f42c989b9047225644ce83531302093c0d391351c4217fc11089910206246436f88b71172041c425896a84731c9c24b802d04720efc26482a31282090620390368473056c39385bf044b484447b415f8b7e10fc0ae80930e32056c09f872702be19044ac415f834e10fc89a835d044226420adc72702b6057c1c285bf137e10fc0ae821913221abc1128acd138508661ea83d1138e19644b7415f8b7e056c4df8211027e15bc3938093087e057c4e386a702ba1c6432c896f0432270c3af89bd0b2626e4112823512b20e5c1f74225937e084401680211322091ca0b86370ffa270443f893e8433057c09f849509124da421f8441012616fc0af89c702ba1c648cf8635138224d44db415f82b604fc2b787270b7e16542cb89bd02be26e20dfc3972641057e2df89bf0d5a0844049815f13861d644e483970df64c8439886bf1321057e4df86ad042218d44e085ed0c16214c272415b827e1c9c2df809302b6057c2ca86bb0e6226f437d89c90eb218ec4e1415f8b7e271c0498445087e110c220815d0e321c548cf8e250c2a26dc31e863b0c6225644e189c10ea61d7c1a9825108be27244de89bb24fa0fcc2978ae31349056e10887270b7e0e140ad83d707a208e44e3899112b21aac1a28301250a22e456683ef1385056e39385bf092e056c0af83bb271d057e4e38093092e00b401082410c7e270c3a989c9135e2cda0adc49707864e3a09fc727027e125c2df815b037e271a0adc43f01262b3c5438b550b7e056c1ac89bf0c822564110821d1681056e21f8093159e2a1c4878b550b7e239c21a844113861d4c0ae89c90e2e0c1c31b863d138226dc4df845f08ba118432c8655137625bc1f983d1077e09344a38991134a42a4112821902b6057c3bb43078b7e024c4e1875f137a1d4c4e4843f02ba0c1c5ab89bf136e18c458489c096af19641108b4192de0f444c84b098b7e10fc22184410c3a117c32189bb1b924ada567c0930b7e2b3c57bc9c315b71d7c56d89bc95c7251c5f1891895b7132447b4acf887e024c5aa8acd805a008431d86412eb52b161e88ace827f04fc21f809324f6024c21f841d2af12a1e8a287172281243e21f8441239a1c5c8e447e580fe49d209fc497027e1c9c0dfc73307ae00b40df413f827e23b21c4c093142e1d6c50f834f892e00b452d41af92f608440498a170eb6287c369834f0d9216fc00c890f1402111401680210886259c122824105be1b0c852927d0c621ba44d9829905de0f941c4825104ea1f843f2880f1006208c969841f035e57f44a94a5b853a26be24b802d2bc61c1c150499d887e251452d4941804e123cafe80d291db024c412c90f1402132448546b587a2106635a841d00cb106403246b5887e2094876413f8e4e23b44a0813f0d6a0f441ae46b5827e19044d08359141a1abc21f89670442450435a8093087e14e450085e1219d1ad649286b50a5227d408d80b9250d1ad6010802b084d0d66222843f0d6904fe31d802d0042283409f8641048d04fe10882350206259c0858925069627a43568359140207d431a80b9142604fc93f958a86b3249429680b906b227d24a0c02d0042250431d896d8c8209124a0c727088a10fc4b689410d6b1ad430d496d892e00b4567835c928323b4506897b092e00b44d086af241e088c3fe887f053a2514509893f8bda182a476c727092e00b439986b30e5e1c041eb82a08e4f16fc04989310e4e23b449e896d0ec61d7449f894113371accac1496d91da24f449b89298a7200ac0108533021d23b62df893101261d9449b84c911d91c9e2df893101261254222843f0886009c247802b0e4e25b449e87650eb624dc4a086d32aea487c37d801901b205d4494872b214a486c35f892f125a0e1c84d9039036243b24b6c5bf12621c9c049844508861b444b689370eba25044bec0190e560f9a4b6c5bf12621c9c010802b0b2214e4087472781261254244859f127e16843b08533127916fe24b8489005a00842df842f0e4e16fc15f842e8b7f) (ReplayFast.packedGroup 6 0x27ec4fc89d103c6117c29b9663123e22343f48278843706fc0498763043626144a6864112c20b740498933088a110c31a89fb13a21b340f185370d6e247c93e811900fe26ac1778b58843706fc10d84c911f1086e299813f099223ec224863b120508664a78449129106fe0498761037e024a0e3c0930ec61d84010802b02fa0e8c11a85f3035e086c0e3810d124608e41a681ef1362086445e89508433046428787ab1025071e0be80930ec608d42f981af043610341d18761043225440f2824107d20424295899f044a27cc17683432dc626c436781210fee4a14383928310061efc41095e30b4a071c20f82c7063d09060f283a302fa0084015811513ce08e42bf89b107ca0c6211ac2350a6e14e40f189d0846b05f404984450042110c015946b021e14cc2948933123e4b5c4f7927d0c6a0d340f789610d9e046c4d589fb04a2050417783e5250108961d1817d004200ac4cf810d06865b8c3fb880f0a1e254410cc4091211078e09f89e30c76077e22489f8832724cc4e489c70eaa26f20abc9c9134a264448c89bb072207c43d4413f844a125c0168157046a04fc0adc2190e6504fe0ad813f02fa12542448021005613f408785390b35055e0c9809302ae077c0ad86410ae618d421f8021004e110450f89db14261d7450085390a5a026405c927513e9064e049815703be064c49541df82ae16fc04989c9138e1d540c989bc82af056c09f817d0b7e024c24a8489088a10fc221802b0882077c0f189c7044a1ae493e8179134a064c4de859f0afa243c85481570c6a251c4db89c107e623c2112c15b027e05f4010802b022a14dc08641df82b604fc0be80210d661bec28481df0e5d078e0ad813f02fa024c24a8489087e0084013802b0882064c2cf86410c6a089404c810f0a52078c49289f513b6259c3f28a12844b04fc0be84950912167c0ad8093087e110429b853103c627d44f489db1402284c22f857b2391078e3b1890f13de274422f89fa8327056c09f817d1251057e11293c082b704fc0be85bf0126125c016815b02be270c4e387530ebe27244de821b03261c1c90d95e3053a0ee44ba4193827e05f42df815f0126056c4e389c30ebe26f43a989c9043610fc0ae87170e1e1c640c98861128d064e4d2817d092a122421f815706e242a440a85a10f7a064c0f185351231057e09f817d0126056c2f98975027e05f4049815b0be606bc10d823902be0c3c18495fd04822674203825d05b24dd41444241835e08e458c415f827e05f4049815b0be606bc10d95fd087e09043b089b102be2542120c43f1366057c4a94239888a110c90d831324f9086e24a802b02f2170c0ba41af91861d843ad8a1e82b7056c11c8235027e16fc049821b035e1cca10dc2f50d7e1424015817d092a05e424b802d0042086c4e48759137a1644087821906b605f42448317266210fc1208f0f1f1606047bb4241887e426c7dd817f21d908e609f817d004200ac08a84fd047108f636986fb0032429211cc13f02fa008401581150d7a16fc049872f12ea1bec11282391379057e1c5894282b704fc0be85bf0126008401589c302be056c2c88115012616fc4e1821b046b1afc38083bd0e61086e21f8855035f125c016821882b7024c09f85bf1386057c0be8497005a1ccc0ad95ff0e0208644ba415b8e6604fc24b802d02b61c040d7821987a60a820d7c17d004200ac08a415b827e05f4010802b02b61cba0afc17d004200ac11286d30df6006485286bd02b71afc08a413f8b7e024c222843f08861c9c09f815b02be086c0d782190b2a089436980190e56215210cc211005a00842f98593046a0ffc12386310532094410c876113d2268435192a3082e22aa11ac63d0c6e0a6411a888110da1dfc45c823d133e116450b423d8ec24c844d04235846a1d844f48a0d0bda1a8c30542359416285c353893e835f10fc049815b02be08d40d7831110a908d621f809304361c9c09f815b048205740af823b046a0e243b08a0b0cb225e20d7c43f0126086c2df8727027e056c120815d02be0844222844307fe0d2c183823d0c6206bc14c87610e1e0944461897924fa0b7c4d882750fc2203c9114307805a0084bad84188437086c0ad84190125086e0af8acd0e4d057e09f872702be086c0d3835c8437057c0ad813f0e4e024c24b802d04361d843ad82410d6a296c50f4241812616541ea83068437057c0ad813f0e4e024c120821b0b2a0c1e35f92a50449090624b802d1589086e049815b037f08642f9415f82b604fc39385bf0126111421f8443037e17ec10d83070be605742c986c702be285c4cf88c30e3249f42648941034e44d411083ff092e00b4120415f84360c1c049815f02b5090612082a2860f056c10d8727027e165404982252aea125c016927108060a8a112c225140e1d6c4fe42258eca1d7450c421b82b604fc3938093044a165410d830707ce19044b0875d12d10c1e368813f088a110c126c0190e55086e11286b30e4e04fc2ca81bf0bf6056c049843f049a1a4c6eb873107ae086a126c6b30da2111421f84430e5642941f3870103d6088489a838713561d744da4225837e056c049822513420d0c357864112ce088431a8a1304a217b430588810efe1fa4180841704e908960df815b027e1c9c049843f0ec608940ae8719060e09344cc43078126))) (q (ReplayFast.packedGroup 6 0x16a44fb43599f1e1c7c7c442ed8aba0bb21a9c4992ab506be1fe81ae869f05fc3704349806e31c21a2c44315110d061a588ba863f0d1c18142578ab6095a18ec60f28b10c6e1eb8bb08633127ca5e4317808e5c420c9c70d0325031601980c485a300cc16843078c8e3c9a176c6912ab10a6621b83a884f312347174257893e5cea120c4af0c9d08e621c9518844b0aacb8e4221831e5a320cac90b0327064c049819504420d3c4b841938326024c0ca822112e20ff4010802b2d562d944cb4221832a064c05c813f003208941af83d90c6e115c2188a19142a26341fd83f7035e1b2434f825712aa26d431e82350d8a268c1a48be3044108960ca8193044a09044b2869f251e10bc1a0836106ae0e14488823912ad09064bb827912460d4424b802d251e10bc1208357070a26244cf831d076625e213cc69f06a609e4947842f06ae0a6436f88b9250a13241c28b9d11e90a661c28357122e0c744898b7111d509e61a9869f251e10bc1ab8385048225fc11c891484834a3c1938497005a578c3838d3b05422dc44a042398dbe22e49428b9c844b02e4264890c844314d44934195832602e409f8363032a14cc31d8220842b240c47c844911f5077e0ef89e2832b064c05c82150d1a065210ac19306c60854112863b00321b440c980b9027e125c24a823513461adc0f18656844b4a3c0c9421583260d8c31d80b9027e085429b8221a51e08d210cc345063908560c983630172086410a928f124d086631d80190da204fc222867f0d6e08d45a79266842b064c1b184570c76006436880b90c82429431a8215070a088410c928f141d0886947896884330d1c03f8b97049e09444c34193817204f409f8445088627240c98991044218ec31a8219137e270448c8347044a11244dc86b724fa19044d28959072609445d04225827a26da110c093027a2bda10dc1c101f5064e09e819313862b6c0494193827a086c09f863b0216064c4df421b827a26dc09e8931027e12542448021004e18ec10c8641137e24644ac8099089201fc4dc8533137a167c2be81f11de5086631d89bf027e14dc0c9caad137104ce03f8132820f578c14e40b9827a024c39c80b912e2064c3a989c30432041c1fb8021005610bc21883b527b9041e0498753133e1bac3658497092a00b401589b107e210bc3be83cb127a05e4083896506be115c15141078fce0e4c355834504422624127810708620fec4a883713136204a083c2ed064a0d8449196e30fee041c10d880284430d141c982ed07f2251422b8a1106c2094449196e30fee203c40183710437046c4a885c113e5086605c813d0126064c3a989c3092e00b41ab84570546078e1ab83f7305d064e0f189e9027a271c0c98357012602e439c8019027e10b42248a0d0d8606bc21841e38e72006409e89c703261b1468181af892e125419b83f70cad064e05c8a17027a271c4d083490d4a064c31b8a130c7a2834a4688b71172220c9428a97131663fc1c283028327259c05c89a1027a271c0c98967141a088450b86a50692523445c92850431064e0c989e90172285c4d086a506920bb4049873912e218c4509842d04a21b2c29a85270dbe24944fa88b70236117c44188030e7a18a20c9c9a1035e064c4b341af812602e439c813f0c7a2834224842c832702e450b86a507de22e49428349027a271c18d8302817318ec0c98a0d0e7204fc24a8021004e123c22089db089227a411286350c8214dc2948a011426259c04c80b913ea17342d3845f1e75064e31d801903261ce40498755035e27e429981e30a7214cc010802b022506be04987550e721b2c24a8021004e123c22081af043608944f185370a52247c32089ef0b9a18d44b08099023627ec03f835108be0944b328ced1e76223439f880c844b00640c987390a66078c29c8533132a08941108238844b14cc29689e10c76089411cc64112b9089648e802d0042009c220826d00fe091c04c8f0308be18d44f2421b93a214cc4e541af81261d5400c819306c61ce409f84dd0892274431a864113aa256c0f18993035e14b44e641af84420d1409f84490d4e1bac26681af0efe086618d830083c71b4424b8495004200ac29c86b9214a1c2c1fb941d021d06be2f686cb111a19ec54b82ed05de260c4c989a70762519a0c9c739027a04fc04981930a6626e431d8aad137d04f609f8093081a04f439c8757032606bc29981bf8c76276c4f48449141904f6049813d037e209209ec63b0279071e4418236827b06fc506813f027a28044ed84490a6627a209ec1bf143e18d45098a0d027e1114221864112ce276c22489e90a6e1adc492927d03ea26cc12886cd07ca0bbc29b8925069a01fc29489f502364a0409e41bf812611142208763038e06fc10d8219126e24cc90a95e30c7627ec38389f90c8226ac4b0838d069609444e881e30a6e247c03f8b970216266210cc21b037e04fc299863b128a08d429684072bc657f43a886e90e0e169429c8641044a08641f4824112ba279448e89e1047226a2120c44912c6282449089f1135a08e61a582510236117c1778320844b256c4e589d3123627344d389d506960944354811b0d9e133417783e52c41086e0df813f0436089429995fd0c7608d64ef8a0f089227b2112c0930ec61104499898507e627bc32089610696093c16e86350c76) (q (ReplayFast.packedGroup 6 0x38b22d6c48b0ac64fec9b545a9af1a222a05cc0b9055e3bfa2d0c2ab054e38b22cbd7712661165621780651551164e25f98808b2345bc19f457f832e40022bec68309f604a22bdc7d31ee515ce276854189f64dca297c42f18ca01962518065025d111619384448a5b156c25f84188a4f152411c450f8932045a284d34b1c5912969ce903a86971c7c02584a51d02115426e85fb27ae61ca1a0c34b10020d0227bc71f2649118e36686cf08c5139646a82cf2a51138e00e95228947105484f449ba93208821adc18f03063b6218bc31727160d6cb6f4497814654b224ac42b0ad900860108ab2891f00845af448980422e9a230c021154109ee010827a88bb008439a444580426142096c0210259110e01095f281eb008407a4233804208ca11fc021047d110601092f28857008437f441f8042535a20cc02109350ffe010921c805f008401743f9830e03ea1f9c37505ae0a7a1f8c2af0e3e10921f7c40525820b621e4c70905410ece3da94068737012ca104399806600dc7c5438b83224f921c3c6331d390de62a780fa85e7187439d850b113d0bc617882f30edd0cae0e084b1030e521a134c1232bdd08f65be8b8508922dfa0f2caed03da07a40f28aee846b4a2cb4b9571164218cc2959412844706948e0856103c1085638f8adc83c30084078804702ea45bc0f09401285507ae3ab875b15c9078e3238b3883bf018425694a9000652220dfc02104c609a401741af80424ef48db874e832b0d341cc88a88327128c25f87e282f307742ac415b82fe056a0afc021093e12dc2f2849b26ee4c5413c415ba88e61020abc15702fe4b520abd2e101f504fe2e493bc827b127c18c84b70fc504ce0718f2a820f0a8c1dc829c81730ad443c4099831a0de2016c6d709ed0086010813e80571c8c46896e28043008409e8193004200b450b802100561adc0af809386c610c2016c6d9020d00ae0108193037e041a013d34b03b500860838497088a00b422186d1046a00841b18019004e1cac49d4027804208d424b802d2cc20a82010c3b3012600ac11a86d1032a125c222802d0042110c01380190992190431d872b047a02e429b85290132055c50389c9141e249c4b481f50266056c0f54157892a123c2e686cb02ae26ac4de89ef123e258417783f100fe0d3408d81430f4e200c1278251130a25144fd415788821d744ac891913760fe403f8f3b0c6a117c4e040b9835e08f2015c73307ce08d40ca8495091217a4320863b03be085419580dd0172166c29b8529092a00ac0bc848f0b9a076c0f187370446055c49840b98b2e02e2195c02d0042125cb1782a0842b1ccc24a802d0c1a085459d41df847a18ec39984fd03bd08d617b87010da21acc8524223844624b41c5898e84470e6c1c3892e835f077c0d78874842b041c111863b0429088e1eb85970e65085608386b30032142418d80b98172024c11e823503be1d7443a83cf085d06be3ae823482bf0cb40d741078446041c05c86bb0c7a0ffc00c8093032a13240af83ef042a0cac19b842b079a0f221f7c7332cc20f261e4956a8447041c0ca8495088600ac220822301be024c05c814f0992057c2a1842f0fce0edc1e78dfb16390fa61678389807651b2124c32b1471088e1118107032a00b401080190992024c05c815f042a1b5419583370676190c2158289079a0f241244215820e024c0af80b9088a110c10a4223820e06542648021004e123c04980b902be1cccb3083cf0f6e0fcc07184570ffd0856395842e83c7078c503838912a9078e0f1894d0b4e252a0f1c5ad0b6227ba083c019042a064c0f183ef142e041c4d08357251d041e0ca801907de2dc424b802d04461c1c0834223832a2dc40c9897b10a20f6494f896683c708540c9819507fa49045b883e912f6249450b8a0d174622e494281e31342088c9bd41e3832a2dc424b802d03c60a821f4c195042a2dc424b802d2aea0a7210ac195099208521ead50524be5be210ac019042a0fbc09e4215842a08f400c89bf08920f544dc4215803208f410a83e9012617cc1f7c6bb0a110fa600c89f90892278c1eac3d50279085600c80930be61d9428486bd0d7608521d9c01907d108f600c83b3047a0fbc20c83e987d204f220cc23d076626dc4e8841913ad0fbe4db89d113be1d7404943b3847a0ecc1f783fd2482006428486bd0d6615121f7c3b3047a2744222844313be0064049875913ae1b44359869b0e02125c0168729085d0ece0c989da847b13240ca4215847a279a0cac3ef0766085447d8019032a1af4284841f1596024a1d9c533076508f64eb84491415085626e813f07de117429c823d042911761f7845d0a5a118411e84dd083e04fc0498903046a11243ad89d688c30fbc0ca844308821bec95b423d883e024c56481950d7608f222ec4dd0766150222cc3d30e6510fe29988fc88331d9404943ef87de024a1ffc445087e186a1f7c3ef083223dc1ff8900883306543598418886b0f5c399441988322402216c2af01b5107e1f788f688330fbc47b81950eba08f611e890c87ff1d9448343f99376169c4e443f3804200ac9ef43ef832a125c0168789085d0fa6359850887ab1af428443b3827e18ec10a43b19c5a50c4af095f487531bc41f2838d06dd0e5e12e9904871f09741f582d8827b04f40c989c68173064c05c8a1e8713) (ReplayFast.packedGroup 6 0x248c86f4985835a1f4c10d49839bb23754893892322890b8620a82a705c111c625a84712e16006c9e749818bca2e924bfc5e5063211845d2497d9dde440430b90ce92f7036cb6048c19182173a27ac647059e018446a969b0f3a1ce441c96190b99057e18c84f502bd230646085cc92f310548cf447588ea34aa4bbc1d304fd04d628f81cd026911cec3384728447088c8424933829a4c1a0cfc4a7033d16ee0648933025d067e2b0819e88e719ac23985ba88bb19ac39d8f968503010c10482d5050211724bacf5d055e3d7a4b8cf9b2b95167e21682ab2199067e0cf859e92df196cbd2844e92570ad44954387870e632a4b5c1d705ae49822d7d2330b5d25a615f8b9e92cf1c34ba647dd85561f724b2c07f1441258e02e92c492c3159c20c494d929a3c824afd23b0e61257613686428cf7014c33d4921ac3606c449046f582fe1fe2365d40903ed19ce3399659100e19c433786f50bda5112339c6cb0d9a19ca4a6d34b1db90d6e1ad8f231de6060476f435b929a0d6c77648af82fa22ba4add7610a0102d602381972d6202d424581e08adb15b41bb95ce92b35edc07d495782fa060c0448f788d73013435c494384122a3415d8943190d2556546958115165bea4a9c2b9263d0c36186833e92a3083c482494f84365bf24a6c18f031203ea4a5c681252125263c787b32e9e550a485c21b1215251e107829c87170ae41c544bd897a01bc290851d0e7925162a493f492870c3434d4941adae4d2249fd17325ba38aa484c909307124f6c7082cf11321fd49cb493b8e3e180ca82893b10621204b8b493bab3e5412392c18f0bba1c9249bc3f707f65bfa49ac56731d91c960de8725232112ee25d841e92671c6438d918c9263153c0c395b72b21246e15b891a925f0ab41588e2c925b134c2cc492b8c06602a494c4170e7631b2493c2b10cf12496014890492470ac402e80a8924348d4715405d8f2a01743c6491f8bf650ea48ec2ad276a02aa48dc603119d2466399837b0e5d245ea799184922b0a14a5243a3859e0ab43cd87a125b61fcc81e83a305c9188621c88fa86270c4c3104913aa4a02aa461c2b711864b1a467c8cf2bdd01763f988a324660172488c2ab05623e72487c555038222ea486cb870f1a50fa485cebf036a3af2061c21b018504ae0959394920f010c4834909a2de38d4b814903896215540c08902920f0a14a0649038e525cca1eac64707a90cc6198832f00ea1102480c5fb1ce522e621b88b9281d23f621b88b92321031e3cd80c691f722e446a45af8b5e215a47cc4b10e7d23de02a82710b425a2a39fc0330e7d00ae355802a8b5f231c2d78e2a91eb03c485a48f1900e227433548ed96925ebc93048eb80460452474d37328f90e2e0c8966d0715239e0de96ec91bf191cc4844eb8a9206342ee84ea91a300ccb1a48c3802648a200ec029003922f60d897328fbb5e9c3ee800487eb4dccac2405d8562191c16784b3119a095492388c711aa38acb09866f04a2599402e83f5288522ee71588b98f460baa45ad0d922ae06347d348a9905e39aa44fc4b329a1212ebf492952c3511ce285861d08e5210601d96348fc345fc3a5870508311a4ec0080290d250ef699788de843f087c98c41778e3621020bac17502ee0ef43f047a988ea5f32384c54d0e111a8e15786a28e6b153c39a45ad8aca16b20afc55b02bd055e05281568d271a4442544d98d26597a00ec01d09b10f2636987a8874b12641e44219874a086214cc09f053121e61e6842e863f1ac418f487589fa5f6a430d5eb169d1b3e36794ac90af02844744323809a0c8a429c4b531ed2146367923e909f0ab45974295a9ce0a52425c687299d1b263648b22860f1b3418342eb81420baa420c191287120963ac8c6889b3136440a482186ae090a3c4c789157d20766518ca10ea6327a40ac12d0a492006400904921fe06c485548018436402c0da8ff88fff2e545c9875317211f8e41787e28ffb4ee43aa875f17b51f969d39827318e1d9457347e3a92a540419f43a1872a0e8454f40fd81fa1f8600e97368f7f399c0f598c91569175653785d514d91ef6613881d18511ed69dc8b31179d1ec620481ae8f5f40a43d5cbc916e62dba3c4cabd0ea62b02310c50302210e763109403197a1d5c640439381e21e221c6c38d1c32316a1c6c38d073a0e4c627438d98660e3461a47a98d7a1eba3c4d5b502e91df63be8bb8832b07a40ca477f881255b23becbd10eae2f4a3bbd5d92dd51d3e0c3854f0f611cfe02a80988e7b22d40694735830606c425885dd2e7a1ca63e287c30f6648ccadd472780821ae2391c0b1162d08b601c9865045a13749cc4715855a59aa387c5df2d11086e0de821a8e13178438885848e035d7c23446ff8bb604ba374c41d0bc207ea370d8bd2a8603ea2b6d35d14f60dec2b385030ad91b0617e83ae8adb1a0c189856d01e2066408a46b981e200ba35bc4770d6b00dca89844c8d3f5604280c2b90562032211dc17d029e08ec28091a11caa426a280c14f2f7e5c0c130423b8a024bec34f92e50476138a0dfc1bf0c5d1a9630a93728d471c649c9469f8a02053c0884693831a062c8dc467b841200ba32bc0f12699193e38d8e2c8c53153cbcf461b803a5872306c50322d517ce8468f111caa45da2e4c6cf08d5170e21587308b7f0644aaa45b1aaaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc0c394ff0332446c0718594830f563c3c992510f2a206c07880bf08920c8c2c3847b0a8e4c3c0d6911b121205ec39b836d05720eac0f6858882ab279c01980550656061cc5e854f0f2649440aa84dd0b0e481c191c717241505564f3803300aa0cac97791dd030e62f43c987c70f1a48cc3ca889702aa0c8c8ae911b0b2e4b441a7847d240e0adc30190eb114e48a4330807f0af207e2191c03300aa0cac74298bd0f261f1c3c692312466061c0528b31223608440aa856f02c201542cb98432956030407280e707da093c1918137068207da598c03300aa0cacc5e879125be1e3491881550ade029404081370646446c072984293cf4bbc79a8f4d1df2066c4f38ee5165f03dc7a34b2d855a59ac7aa49e7a5de3cd401d84b12a8602643c6806113ce3cfa347d5430d1e1e324a2c94523f92ca68c9940f240d2c9e25981bd232237040974b238a96153440449bd937a463258fc3cb076a0a6a58cc2b72692432a584c49f0b311a3e422923309661a3a506d8d923c92516c6c920a89ff13fc590489b941a5264a4945c98d9a1722349c6490c965582347c5dd0a9206f44a2889b2a4d0e0633f868f07021a4a379c43705d51846379873682cf01440b3861095ef11dc7094967893e12dc2ad913f12ce10624b1c9631e8d1d26b1688d489ef638497a84f68e171d243854af185ca50149f748198e36320a360d8e10e3e1054577889504da2064360934095df638420a959695db107420a872094a712c40de8a53104d2bae15882b71df9000e2a7818d0bc21c5cbf5943910c6000c918984295cf02fc4f84a9f8e6610bc7a48f151e461c641578a9e95cb0284258919b1515126e24d9502943343fc50c917895c73cccc6c8f36948356a43c99251031a1784a7893a3089211ec2a38a41261e4f4c39b4adda752005a56dc18b30b51bbe84a90e70336464a183c061095a00ec21b80a1056258ecaea877507121e3435685fd058e20d417884632c2e4fb426692bd060e221497e87df0dde21f24d8d5a904d11cfe8c9918d1e321cfc87346198e2e178430c43f9895a018495f4261814a09844d883f883bf437c84681df22ed2b3e0c683f8959b1a04281886095970ac415b91289593559c98c8f00922b0104052830f050a245427185fb021a25c41914ac3a6322b0c055497182fa1374a1d43b192e20ec2058cb9f01622ca2391c42f00ca1c8a562c4fd04ad2ad6399842f025e01949cf4ab3808e593a1d9c3b32722269a556c5032b9a2a863998314953f4c6c50b4a9790de4cbcaaa4a8b886e502a544c733085e019400b8a878e2e5b12344c14f03320c4c3444a7b90c62986c3c812e937703c40a78041017e06644dd4a5b8bbe10745c14a538bba2d7251cca610b45219e433844a839b0734b784a3588ee3f4a510c2af1665287ec6c8f4e943363648ef4a17885e1ccc5a64a158a02318a509c7e71529284620a871f07551c8e3918b768b6b06f42ef85b4941f44b40cd9080941b06f4b934a0b8bb63d4a504cee70e323b62433c86729e1281e1b5833e9403105cb9646838d0660524fec4c9179d27ee01998bd258a42324fcd1ef289a456a4fbc501213203224fac4372a7127ce2b0841893e3038c51a49ef83ca2bac49b8b16892b125420c49ed9fd63f847e188e71fcd27967f089e52176056c8f549e993d2060c0c68f8093d361847f049e7896a5c124e3c4c9168e2cfc16e8b26880b10145b0833905b126eea35868981e206640a6952106ee26ecb798689041e4d7c20289c693cb48041588fe093c713246374937826e07d44e64597836206f48604433808e03c449b819727c10c5e0238567032e06eca5b8597070210cc18b49e1855e4e32327d9130c9d277e0d58f751479276e0de97050f8659f24ebc501055e3ab24dfc1a3008e26fa4eac1b110cb060cc3c88650dd1274ea7195cc93a30454a8d96de939b2bc45c181ef1635272e2518a5293274bd4a784887a4a659ba3d7d0fd0076264a3a2ceeb19aa336477b8eef00ba09a2313c0e11e29111665a84c90f5d06ee07881d305b20ce4222405f8c8e0b3c2598415055e13949cb96850fde1fb40de81bb25b648cc423865f30465214923899f118e17f402f8745110e189a4e4c54911f9271e9f887269387623409749c1a66a38b24dfc2bf0f6d26f68c891fa937703c40cc83772a4245ac19e8337163d26e642385ae936f069471e4961896e25824dad88d019126ce8ea93972341057e0d3815e936302940c68260935f062c15c871925e126b651784c91615184630893c49357180cc3b49a9896e107a4d3c4970f3654d24d2ce431c8a248c8bb49a39c92391c49191789343638438f8dcc933f191c337495592aa183cac0497f896e25fa2d7c4b30b5d24260cc890883c3065c0f04195823206524cec0391f7d266601e9738818712c4061493b856a24ea47dc5df2ed9214ec5288528adb577c2b648578966215a429c4a710a513d621c88fb0a8e13d24cbc50126312656215872e8e0b4aac3a587050b31264e6d88db52226248c871411d823a1dba4c6c0390c2e26324c8ccd919aa3bdc4918eea931f191c15b8b2c931b3efc09749639e2a3d1467a8cf1124512ee8aa912b1bc6377c4b18f04809f013c22984550976507a40bc81706e5262e7898f3d19de33b449149899e22339467489231e65261e6d58da72202) (q (ReplayFast.packedGroup 6 0x4454256850b31ce137c349846a821f053c020800104da37bc08790e9223e4434976892707121e5426e82c524f2138c44b802502265be489186451256041c87b410f9bde08440a78041000257bc33c87950f1a13743ed923324f2138c0128053021e044c631817d045a0d3c0ad9239058a0714213835d07760a6a0e2c14f01361324080415ba3e242d42f3983f0be102ce27d848e80034bbc05f814f038a37bc27180b322ea0004a47868903bd0006059815d000245e42f381c51bde45d40c380770a0203240ad85f30ade07b638f8ab48167071493c80530166000403b92470f361e843c792db0fe6228c0ae82cf096609541589567207a267c128961304ee4eac57841c5800207b42f481c483db05740a78afd26b209b40598255000245e4a7991750032077c09a8976838b179c8e98a1923b502ce00080bf25de47748be91e1220653cc15891cf02b642bc72a856701e21a240e291d7234e13640d6966f082a1c7c0bd93d50f29000605985a5000207b2059c5a5000202cc97791008167169400092ef23c246443cd878f25de06f497680b3054a0ab47298e4f228a38b410397bf215a25248ea40b3814a02acb37817f031608ec8a240018962001c03b80b3056200040de9599112e1fcc4518341059e0954466903d0b5e267cb0986a70f1a09442f6956704ee553c3054341a5de06f40e291cf064737bc31b9696838b02fc0ad8913215e062c34491a6838737bc319969680030ac402092ef2206369c6d5805d04aa23344c39567015609b42fd8001219e4c0c92383a321d902ce0598187a5de437a059c07725de02cc8be8555121a191c9fa80c906fa1e348bb95672f7e449a059d2ef0be642348be85490d1e53642ee803909ba0e2c89395cd0191001e05980070066070c0e292ef0646061c4d1898711f2094a0c3c323038a070c003805506820d1c07d818714290d1e07b8341017e029407181c50032001c05983230c8e4bbc0198055025e1cec195837b0e962b04c0c87af1c1a318c1528206868310dc05983230c8e07140e1800709660284872909301ee462cad4818d0f2a1e3498788970fbe06b42a3983905a50cae28085bb25f90c8e0e281c3016612cc84a80f70e7d0b4e4e180c884a7423407b9176830f029405f80fb01c623e40c39090838b070c00380b3038a015401987ad04a64bbc8564253a81e1e6c3c7805500661eb405292ef1ca6393c98c82a5040e188a0e2c0070166503c3cd878f00aa00cc3d6931925da0ab40e28e2d1282087e1528ded1bd6081eb6b856c838b001c059940f0f361e3c98c892f0166001c0e181c5281e1e6c3c79319054a4bb43d1805500661eb425980a1017e42146c88d932e7e08244aa947d2172191454541c5800e02cca07879b0f1e015401987ad0386071439b90bf25da25048ad41c5855a634caf7819125de42ac07b91d28387001c01980b30386071439b8207281e48d4c5d42078386071439b8185000e02cc259930f036243920e2c1c3000e00ccb0a879b0f1e265c0e28e2d317607b6977917a838b58543cd878f2c364c64ac78185024603220e1c0070166070c3c69233113e5854a0790e48387070c0038033317a02cc97781c52c3626948ea41c5a1fa09a487141c3814a02fc07181878bd2069c56f8b3a8133152426b4007800e02647a540078166001c01d809919ee33e44918f16813302cc04c8007030e111c3a2418780761a3c4b1819b037a00ec25980f71dba1fe4ac794870f2a1e340298ee71146211439d85df08e5001e05984b3030e191c9778f3102aa262497780a10002001ca4995390f363b6c40380f72e8905569778eee813302640aa8187a5de3cca0aac09900c210e405980a10c8e4bbc7988eef2a72524c76d879b01ee5d1411c40998076111c03080b309661d14a4481551e963b8c04c80f712c5055622380b30e8a00ec03084390966028432387ad1e2e524ca8e85490aaa258c07b8ed681674bbc4f380b302aa475c8fe84b100aa02fc88a81bd0336318c98790bb054a05f426c80f12d1e0ddc20296f282ab279c977815501ee061c86081c30e6e0614ac7878d2466446ca68920712a6482a0e1c9e725de05540c380f72182029405f81a72236076c2cb817f15cd061e2f4849f01ee061c0d38b3b03862614862821f0562425a0e1c8750e5a069c0e0819b043e0a9488f8dc71b860adcb8c95e721b2183cc654187896203dc0c390a3130a03dc987818b01f5061e25881c103364c3c0c290f682ab03dc8ee90af0962070407b90af261e05fc88140b393ce00cc02a8155030e12c404c80fb13ce4bbc0aa818703da0c8c21b8055096200cc04c81610142447c6e290d9040e180cab282b70f2a1e343c884df09c2087c05987db11de07140e1864b0c9221f442187eb01da094c16987cd04e20a1c1a380048647279c977818703da10dc02a84b1006602642b7911f040e1e343c988ef24a219149a482b989b21994891420784d243a20f6c055096200cc04c9102830f055497789e7218247740c3915d2236481c4538a412415061e0c3818d2235061e90389e725de4774ac78791105a1e349198795112e01340aa90c101e23a0c019818728fe113c23b84dd23e257349a684b5040e1cdc3f183230572198423e8645253a0b14a62418793ce4bbc8ee958f0f2220b496f804d02aa43040788055014a) (ReplayFast.packedGroup 6 0x269c17580090f72610a168c3790c41031e063800d05830054a5442b9a6e6251c34d4277886e060c0d883b284ab11dc22640c78362125c06341ed81e2066423f859083bf0ad4bfb40c580aa0b3cb4d40c38ab6001e1588b3b2fbe05f43868003815648b481e40018006000400380a500bb02fc91e4003818a030c02e803b03be000c000800705621eb41f4805329ca262a062c001000e000c02e80c30bce00ec4b181df0c8e12ccc738ed7307e26440f680c88187017401d81df0006000400380a5017e01543d680190186382c703823b230211dc45380c509760b444159763132d030e05f80a50002001c001805d0076077c02a87ad003208ec2f3864701c64894097898d0e2e0cac97e80c3163206640c685e11485030e00184b331ce00ec6c586e10186361c23b82d08477179c25b882f0336087e0718ade80bb4bbc0ef80030002087c7888ce919ca017446682b10bf62b0cac08ac8843f000c0ef8001000e015401987ad134a006470197750476260c10f937304aa265cc1f89fa84ab000c02a80330f5a12cc3ca878d112e48cc94e82c52cea0b4a11dc98d0005077e0ef822da5de05720efc001000e02fc0ec801903bd076636b833d066e1b4c25b85e70b9a5ea42b381d883bf00ec0ef80030002001c05280bf0bce08b478c899101c6063456f87490336262a116c001000e179c0ef8003014a02fc0718adf033608b4a079235136108b6873812f230a178423b8aba843f185418a95810e65077e0018001000e02fc8c68f451cde39c4a0797750f361e3c976931909760a9449782091d3a5604352947c83875514038d2950dd1000e0008007096e029405f85e701c6132c0018071230e070c24f91eb23ea63648fc419b8bce12dc28e984930660712001c001000e029405f800301c658f2001c1c3000600cc10f948903be066c85780f7141a475a0efc001000e179c0e180030066522425b909722fa03dc2b3847703be463a10fd2ef23c2000c000800715ee179c90081c3000600cca4484770002001c25b95a90f1a591c2b390c4800700040018f5083bf6434ad4400380024bbc79a803b0386000c79f948903be3b940c68b2e8007000400385e71a0e34140e181c5064a61647728ad51e8e000c7aa41c58a3a51d40e241df838600049778f352b1e1e34919803b000e179c25b94892a064a5c77241c380023be40e192ef2205070e0e180718002001ca72807100465a9c28e85e7096e029405f80e315be18d4c2485cd29c214ec2a18409020a2d820e2d803293e5ee20e1d10d21d2447c0cdc477060d06163448ace82cb53ac04c411fac460a82087d195037a43a2060c10d12e2044a000c10f0182140452a80bf021e03040b282b7023e000401d90812196522450794f31595059634485008183047c06080010076439c0b28e55231a1a3cad491930f1a53cc91991852a0606b40ad4165823e439c000803b212a1bbca448916823f043c060814f00020aa4158892f0246248408f90852b025dfc36d81c30e9242ca08fd703043d043e0608001021e0b3caf787950f1a1fcc919924700a649e413682e2821f0304000803b023e439caf7878d2466043c8c294f323261bbc3478e551379043e08f80012bde1e349198e1121ce006401d9489058248e4a81909523260b14087411f823e030400081852196180c3238164830b030400082852bde1e54097973f112e26d20b2d2eb2bdd047e19180c1000257bc3ca889705a6030425986470002028421b95ef0f1a1f7c2a3811f034e2cea08fc0c1000257bc259864713761e5444b814f0076030ca44891529964202061d18131ce423a060c14f00020304061811f0032385c8cc82b70a0244c44a089551229047e01d82a9056224bc8b089412b0243140e1948923e9030e09190e88183000406180c121d2447c86c8ac70f2649443c692330f2a206c6e18dc7029e241cba08285221a008c01292392a06469416281ad2e7e43dc08f911b2eea056c9ca80fb06da06143519122823f261415c91148183030c020800100760c8c08f80c123e2481c8ca9489218239544a240c18002030c19195ef0f1a48c4919814f2eea179c57e819b1cd2453cba08023004a014c8d281c5216a05fc0d89535018211ec1628df702c9071619180c30002066c8a7814f2e82008c8d2802523ea39a48c385e715fa5dd4af787951036010405f8e552e0606ec8f584d9236237dc508419b800257bc3c6923300765224a8181ad0336056c862419b800257bc3c692332a0606b401d9489014a030c19187951036066c89890871caa159cb7f9157116a4d741b68a112279066e00095ef0f1a48cca8181ad24720b1401d9489029e179c57e97750f2a206c0529741050a008c01291a502b6365c84b973f272a428c1b6921b0316284497389e482b7179c25b926a823f066c1608c6311ea19ec8a740c38002030c301911f023e0c8c8fa411fabde1e349198e951d2600ec91c94890582540c16290c5240e043e0d68381096e179c2b381d3023d030e0a780410002029408780c32bde19e491487950f1a1374005834f112e1f6c631800505fa044c07890c5212e4304a79896713ca636486440c3821e00040b0814f008243a488f8dc525da249c91487950f1a13740058203112e1f6c9198835000a0bf4358811301e203ec061911b29e6179c4b3910d0a7a))) (q (ReplayFast.packedGroup 6 0x3f947d98647127a0b3c06387370d123df2033c01903da179c17b814f15fa01040f280670652147c96b95c283cb07b40a785e7029a0bdc57e977506560a440f2837526e60a820f2c32b052207b40a785e7029a02fc17b81d315fa5dd4a79804106d6138c0868341078a0ee40f2827f272a0fbc4f781f313990dae1ba836a852307b40a785e7029a0bdc57e9775008200a4012810d24f20e2414883d307150cae0f6814f0bce053417b8afd2eea0cac1c0838905220f5c1c5c293041e1a6c2b2870a8713179c57e80bf06ea4dcc107829f0d36101c1cb848713510e062f38afd017e23a41df836ba6e64e542038397090e18dc31e89a90bf10cae0be81ed029e179c0a680bf096e0bdc0e98afd2eea53cc0208001014249e4271802506820dd49b9939505420b1420383ef085248e42e984dd0f36151c99782390b0617847f6427fa6e612dc00080a1017e4e5415082c5080e0fbc15292390ba61e6c2a382392b8a3ed20a6c67f1599019e0f68041029e02fc13f927909c6570c0128067029a1b9c18482d9163e0daa0e9c14f15fa0104078813503a64cf40cc893285ef179c0f6814f0ade0004399842f065604d41bc82f505ee350c69185e107190de62f381d30ace053c57e9775008209fcae1850d0dca4dcc13d432b885e01942b78001017e3dd40d58a1713de051c1f782cf167907f60fe81bd0b4a07b42b78001017e0cac7db89ed06f21f0c34489e90dd23fba1bcc1bd0962000491988452926540c211805329f23f62195c1fd037a12c4000832b1f6a46443cf887101323fb2195c1fd037a152425884370142191c4e4880710de026409741fd8a9212c421b800101423e4c7ca8647100e22747c382cf060e3e5a0f6c379096a0e2400080bf03da3ae47558647059e07f475a85e729ca1474071805315be5444b4d41fd80024bbc757843707123ae432384b301421524242880510e2228c1c58eba83db0de41c492ef000207b47e78fad0c8e078c30e96a706563f2a0f6c3890002028421b81ed03fa12cc32381e307023ecc2a4880511462f94097438180320e041bc41fd86f2000405f8d3d047607f2039c0730c5a60b20fec05500023f9c0008fb706f212d41c48f952d2617740de97051fde142c3e1886311ba5dcc20e81fd154a1b64b9041ed86f212d41c480010c3a5a9c236850b03da3f9c9db8f9483db187425a846d0a165a9c21b805500020284259864703da3ecc2a48a8b090a1e8c43896990cd21bfc2d941ed8c8e1874c168073003612d4ae496a7105e0004a0788b90f36151c2a7854925b634c47be93bb03da1cda1bcc38900020e8c1bc861d07663ae47588eab0966191c167866f114a1e8c46a43b387460de430e8389076600047ec81e31f5d0ece1d1803706f218741c484ad08ee0be441b883b10561e2c3d1924f0776574c1d9923887770e2400080a11f6e04bc1f685271f650ece13682cf07d10e8e00095e907124bbc05f8fcf1d5e3eb47e386170c42491c7ce854f0a921e6c7bb8fcb25b6179cc7080e3244a4d247dd4379886e0004af48389074617ec1d98405077620c44148897246611cc23b83791f6e3fbca1382db24710eee01b800108110ece1c4800107750e8e00095e907120ecc13683a3080a0eee22383bb111d10161c48001006e1014414840984aa10247d74405800257a491986b708e50e8e1368437000257a41c480a10c02180c2fe8405006e0e8c919883505e211cc25684770b920be41bc8fb72ba648e43c282c710561894225888909be2c8c34987de86f348cc1c480010142191c1bc940f29860fb47d9447380023f64a078fae8747000423984771fb23ebc1d18fda88e71e0c01b95d28747191c41487ed059e0e8c062875b05cd10160008ea90776223c1c480011d563ae4c7095811d590eee0008eb931d63aaa1d9c0012bd2190c36c8405077620c44148833112e48cc3c58473076620d491984370002028401b940f05e234fc7ec84ad08ee52d417c83492472574c08d823706a20b2c163944288e70e240008447281e3f647f784772472509c16d8bc4888f3ae4c3b8eba8777101400095e907120eec20483b387663ae2204c001006e09547ec8fdb281e4b74c3b4405886e0e240008fb71d563ebc09781470c8e11dc1f68fb30e76176c47788dd0ecd0fb600080bf0bce038c1f68f8687770e2430183bb07d3000405f8eb91fb23fbc7d3847707d2179c7ca80e307db178455d43e9800215bcb9f89ed1f290eee00095e907120e8c1d9cebb071200047539773248e1e8c47243a3800200dca0787a1109a0e8c22584771fb65dcc7c643a3a81e1e84426879b25b622e42a48037000211242ba85710f325dac16f876d1fd23f6c25b85e709e90e26977800101423fac69a8eb71f9a12cc21b80371f6a0b3ca07879b0f421e7441588a325be0e247eb847704aa491422584e109be19ca1c4c0011d6e3fac7da940f0f3e21c43d088a307123f947f6838b8a9212d4259873b14ae176c30e84ef0b650e260008d37070302fc11d437d8bce12dc1bdc5cd0b9e1024244437980023aeca07812e86bb218c4479877151e2a921a7ca05255627fa1a3c54f29b661e21a0c0011f1a3f6c7d78f790bc21074167967e865700047e88eaf0e760312191d2ef1f9d0c1e32393f885a710dca8481de85830b4c00684b305820b4e2a786470966) (q (ReplayFast.packedGroup 6 0x6de2f38161018e019c2b79199025e1c5c4df8ab482c7031c0d881ad02c2019c0b19549212d058e0878161818e019c25081f303da0a840db827102c206f42cb85eb22b905860f982a1036e09bc138816308ee00dc25680c702c2540c1fc92cb2a821e6c3ce86cd046e17b409c882b10722214445844b296a21b442f84df09c21824289869315c90a860f692ef03e6031c03391dd0bba06f4413879f0f8e59f44df91a6836f058c25681f300aa031c01b84770d6a57dc04294c9036e1e143c1882b246620d4225923905f252d426f82c70bda16a431241ed854e179c05f806702c6116c0f98077008e0cc497780c70ade07b41508e5923ca47842f0841d0e2e275485789bf08660c5c64142a182c612b40f980c700ce00dc23b95f7035a06c4aa490c52496421a0f6c06709420a9c0b184ad03e6031c10885eb03da00dc23b95f7054206c486442a782c607cc0638067094215bc13881ed08ee0a9c8b2920d14c610bc03280170e661c7c63542a782c607cc13881ed08ee0a8606385e10bce019c4df852e83db4bbc0638067094247948a385eb23c22754857416383da058c90381ed03e6031c2ee81bd104e1e7c3e3967d04fe38b20f6c0c700ce07b425a82cb0bba276cb8282a110c6137455282a68597058c06380670ade482c20e871713aa43044df81970e6e063c50b42a180ce011c25a81f300aa031c2ee93b713b65c1428587c308de008c15082a7937e005a150c1bd11365f1c0be936284ff26fc03341ed82c6031c03391f111ce26fc8d8416384fe179c03384a102c607b4148416384fe058c0f6c51d23e9058e13f90c5018e0a8420e85e10bce12dc2d280670942153c0c181b103da1ba4b3f87c505964cbc3d987092956058c1b780eb1026204442e88d70a221d1c65c8c77025a4a82150d20d04ff179c25b88a9003209fcb53862b0c6a522cbba819b0a06512a148c4b712c2159c1a9812d0b9909fe06380670ade47e42f0841d0e2e275485a934b085e1ccc64141f3818e019c0f9827f052255dcb7a91f5240e48340de849a852307cc7a841ed818e17840c7854f036222f43e281ed0e5109fe0f9806713823d420f9c0c700ce15bc0f9934b04fe3ca40c784150e3e065c50b427f818e019c07082658ade1ccc217806527922b72119d63903fb1ccc50b842f17d907ce0638067137e07cc77290a32dea239c86041f380ce26fc06389d5002e031c4ea80670e6a482cb7a8f5483db4cbc45041e5937e38b209ac27105c104b62b28703083103f625085ea81e70af48ae40c7826a031c07981e5025a03cc09a80c700ce07b40f98ee921aa503c0f184b70bce1e6c30e92db2d4e03f4c3b90d10bf613d490c847712f907ce0f6812d01e604d4063861705563bd425b80fd303e223c919884710ae38acb1288c683db04b40798135018e019c25080191b42439486580fd135207b41cd90de83db179c25b80c71dd600d402a81350c8e12cc21b86031356223c4499221105a147412a90e0825b03cc09a80c700ce152409685fb243207b40f990cb0c06437a0f9c4b3014225f4a8a88b91dd107b60798135018e0792096c0f3026a031c09681e59dee439c86b805504e2036cb45412d826a191c2a485a501e612cc06380a101fa1c5c39d85db30ee223c42391b52986215c3358437069e437c870861d08e103f609790db0c2e3bea079c06709424cc40cb8067017e5c3409a80c70ade03ec2a780f300eb08242509331057a62bc0248a630e660c5403a935528fa641c9a0824501fa0b64132823280eb01d49b940f39b5a336c6d088b91b7d01d632983a509e203cc08b96a1025a146c03a833327422c9209ac0c700ce12842b780bf1df2371c6e18055026a440c21b81e521b243a453190f7223e10b438f82bd266208240cb83a501f607b488d81db043654e45bd86451c5107b625b97751542123a0f2d0e9026a440c0638ef904e2019c4df90f7054e447c301871f1402448a09ad0e900ce012c250845309ba11542fd8dc31b8e4c8ca10911f21b20aac4d4911b14ce448a063c0c7223e019c0638e3d02fa5bd499a8e2d21ce4464890873b0bb655541de9676818f019cabb80c70bf6486409a8437087243ea09ac067018e17ec90c96f5014204d425981e521fe180c8d690d483cb17ec90c96f52cf60a9432394c3111e607c43185491c7a05f407084a1220a180c86d96b3025e5e2c308413580ce031c2fd92192206180c8d690d8818f019cb7a957700ce38f40be967b054a04d4063843922122a4488741359c7a05f4b3d82a522362a4489140c780ce59ec15280a10966031c2a490f2818f12cc033967b054a038425080a1223a1c5caae854f2d6203ea033c0c700ce000409a92ef1f9e3f347e88fcb0966178439d8549037a16e443988a3118e3eb209ac1ed096e019c00081351a7234dc0e68fcc826b07b425b8067000204d469e8d411f9e07362d6849d09fd04d60f685e7018e019c00080bf25de3f447d685e1059e24f420e967f1f76074c7bb40c780ce07b40008f931a2a3e5468b8f8b093a0114ab88b21284217ec26e8f9730ee22549288aa513523e42033c00103fa019c7c881ed000253cc7c68f951f263e1c16881ed0002179c25b8d150ace07341bc406783fa00040338fe700023edc7f58d3d03da3fbc4ea8f81026a0de2033c1fd03da000405f84b300ce) (ReplayFast.packedGroup 6 0x7644a7879d25be08a43d087f3043602fc56a81db0bd20b3c47b82e70352103449b41e1836200f40ec8ad52aee466478c90e7212a084c8c941b1807a06c40f089b71e3107860d881e1007a088c4db8f50844700f411189b71ded088e167803d009223543d087f3044623543cf88710bd200f425081a501ee492427e89bf1dc63d2c9fe80210b3a2a744af4277818e3d4a111ce3d035251cc71641e1836200f44db8f3c836300f402481b1230a47d413882cf281e1e843f9910b05c207920d8c1b103c107ce24881ec83c307848c9919903e6158484a90e70427209c3cf887103f32a7409741f3807a07b60d28b3a83c3492401e41b1809209c42568035007a53340ae924508ee1e0c55195f724664a6488f81bd165100f600080271fbe17a424f803d1fae5a440d895c11fc906c60008fed1f6a3fac0638f92807b00047f58fb500920b3c7c992390f421fcc3ce80271fbe4d147e6803d00c210e424f8d371a720284a398e2d1fda107406395c505ce3f9410984b70ab626a43b9937701ca4acc98941618e7611dc56040c7a3220b3c0b040498092031a0b1c2ed068901260b184a1004e01249b3918c8093058c15e91c1004e06c47a29201281e1e843f981e11c5a058c8898415059e01248f4920302c20b9c8fd826d30764c020f0c1630942298a0ecc853039f12d441741b1a35a058a024c163235a058c01380492e563d12024c1b102c6012401380bf2d5a07649008e71231a480c88982cf083a571415281cf032e01d20ecd24902c506c60b18027036247ec8c98e91240e2ca488c8e2d0f4210543f995d131dd06c6b86815d006e11dc0d8802724024634901940f059e058488941b1895a058c74885e90362439c88f80db22420b3cb0895c4836310bc0de852f00ca16545be959d0a0e2d0a0b1c0011f6a00047f68001004e3f7c9f38fcd093e02fc0b18eb703623f940719638836300047f5940f0f3e21c43ce883925be1e84451879b105600dc16780271fbe17a439d8a5727f21874240864503623f5c0e0c477069252d49f4844a836300047f584b3004e3f7c24f84b508da15ac2858f7f038216f20b1c0011fd60b3c7c981631fae53cc7f281612a4d058e0008f93083a009c7ef828500863fac16784b30bd2127c69b8d3908b62354ae287a10f3e0a9445187c702c23f942ad963904f61914176867106fa1ce428f8b1d035a058c0be81f7026e238c352938682c712dc24f898104f225fc215860f1c6505863cf88710f42228c259873b0bbe06f4c3393f8821f4acc58440c780023e94063802724924552063c0011f4a435c8ad9161225e46443cf8871004e455405f8223153a458a05ec137171902ee39d85df1909019e023819703c202f2013c0c70176009c087806702c2058c49e82c10e6e06c49a593351dc106c6013810f0176031c49e87370582019c25086170362430cc68915e836302ec087940f0f3a20e496f87a1109a1fcc3cd92db03c6185c16780c7004e1074c3b977305ce17b435082730dbe22dc45f888310b221fcb32860b0c4252d41a4854b0236144a0b1c161021e02ec16780c7004e019c90485e1083a59fc85f81631e96503c3d087f331de0b9c152827122b601240cb87b682c7043c05d82cf004e019cb3d9577054a57148f7416180ce5ab4b7a80c70176043c0b181b103da24f40dd8161021e031c49e80672dea0b3c25981d911aa490cbfe894c83b3191c3d096a903b107b603396f50bce12dc08782cf018e12847a98ee30bc225842b382910c8a147479e806111aa5a6c3cf87390f8e57940d6967d0a1107663d0884d0fe61e6c96d841d2ee661dc17386d90bf625720ddc56f037506c605d810f00ce5ab4063856f036224f413f81bb802e178454441b180ce011c97780bb021e503c3cf87c70f3a20e43cd80552dea058c00c85e7096e0b3c06384b30942028405f81d902ba10dc0d88b392d36201c30e87390a8e5a9c2e695e50a1606b4a5a91f7216617843748221032e06eca5b85771c5a02f41e08c26836302fc0ec80672dea043c250856f0c8a25844df807511ee42120b1c10f018e12cc033854f030606c416087290dd23d4c02a92ef02ba26fc13b88f722c502ee063856f0176179c13f81b68177009c9779179086e031c097810f0966019c05091930c8e0d1c849819700ce1284a3c802725de45e403380a1086e043c32384b3018e04bc1a39093017e0a94c0f888f0fbe151c0f04027817604bc05d8067004e038406381bd0a92043c259873b0132294c43788770f661f2c3d1822111965eb205dc10f018e06f471584b30f3e21c404c80ba82c34d2c77340bb821e031c392827f002d009e06381bd0bba169408784b300ce128405f8161059e38ac392879f0f8e21c404c8163002e5acc013838f057e4d2c05d81db02fa293c52682df03f5009e0138a5082c7031c0b0810f037a38ac3cf87c70bba019cb3d8e3d007e0a940be81f9026e025404d805304da5a2a0b0c06709420584c7280c882c3031c0c781bd021e12cc0978a970131043e0638067094205840b181ed1e36043c8ca80e12cf638f401f84b102fa4bbc8be814f31ca5ac4a1280c9212e07cc898919914f624ec42284dd0846109cbe041f380ce05840b191ad1e3507b6b7a8f1a836f16ec55a416382c606dc063816100ce4654413879f0f8e26fc0648221025d)))) (q (q (ReplayFast.packedGroup 6 0x63f446a969b0f421ce43f985cd1fa214646ca848f1222010c14286230c2a4c0a062c043050a0c445db40b58002019c00e90a11f9502860008f8b00cf492400e8067014226dc7a640a180ce129c02a801d007a12cc32394cd0bd2028439b81a91d2238f47838f3105560a42050d4cd00ce015400e803d01423cc4abb90ff09ca472a050c067003a017c4db8ef480bf015402f803c80cf015405082cf007a00740338737281e1e843f98a21272e007488e40a180aa00f400e8067299a477405091f127fe03cc8e040a1807a007402a8737055e02fc79581d9223643042cb81db0435019e02a84a7003a00f405f81a91d22019c7438e8322ba53342f482ab04e24774b8c93ff0d2a1a048f881d9057e083c474911b0b2e076c5ba40679d2206a42538055003a00f4323940f03c6185c3cd861d1bd2379c96d882b299a17a48a19719006e24044b74055807a031400e80b500aa019ca669179086e17a42538647096602840d291c109fa0a94aaf40c7a436578c14d40c580aa492405ac00100aa00747d984b70ab6127c2f480bf158a5f7c215923d27a25e82033c0011f6e015400e924923290156013918f004e00047d8801d004e462c02a80272dea3c5202ac9bf01920074013918b00aa26fc259803d0bce1ccc21785bb00ca320c6358067271a079c13b92d080cf00f401382b522565c348bb8477230260ec52e96a680ab009c871401d818e128400e80b5007a009c07280550092209c3d087f3137e46e4157841500ce065c998915704e20ba2033c0b5007a009c02a80e5018e012497791d7137e46e4157801d104e1e6c3ea80371cee01dc05f90bb00ea05a48ab80132829015607280c70942007405a80550b4a00f401380bf0c8e031439d81b1086e22e4a9c854700ce42f20d8c0b5003a503c3d087f3007a185c16780e525de031c250802721fa45040c3ca6313650396063801d016a069401e80e503da151c45c861725de128499882a681cb031c00e80b501ee253c3ce92df0bd213f40d292ef008e01540c380e5228e09c401a8081026e53b42f8946481cb031c4df801d016a00f40c384fd018e06942f4859d0e1a4704152804713a203940d890f7227a09c430180652e5906c600e80b5007a061c06380f7129e1e6c3ea84fd034a17a42ce870d23820a940b4908701f609c430184152e5905a600e80b5007a092c0b481810722436413886030009061eb9580c7818e007403b80bf01c6088a063c0b503ca03dc01e80c7086e007402a80010c8e54e4c4980c4818f031c00e802700024bbc7e480f71eee3e2c413879f10e22a747e840c780020c8a05ac0b5003a015401e802700023ec47db92ef01ee191c7d689f51ee502d600e802725de02d44c296fd0f3e21c4063818704a607e48be40c7816a261400e925d2dfa1e8c0f68547017e169407b81db23820a94150909721d226fc10d80c8816b4bbc250801d00aa12c42d2803d004e028405f918f22ee438c3238437104e1e6ca9c88072122151c033401d818e0074258803d0142128497780b5034a47042f484fd1c7a0a9478d8f110c8e10dcaaf40b5818e1284023801d0b4a00f401380bf0c4e463c78a922b313e02d4c728647054a460484880c9235e223cc11812e818f007401380011f624bbc00e84b1007a000405080f7018e3abc75c8ea5086e191c2aa8ea7100e21bc54e8eba818f03dc00092ef0962169401e80a1017e053c0ed96d50af6142c7d68fb71f0e155421b864705d6201c3d1886f164d0076977803d000206c40f280f7003a3abc75c8ea5086e243a00ec1e509fa17a4000814f003a031c7e181a7291e580c43a8f1d1249031e000801d03ca261407b8f811f2a084c481401d83ca053cb6a89850b4a00f400082cf1c561e844518307237e1874b4b801d291e031c7cb421b83021c8a0d8c4b10b4a00f401380a1017e0af40ed821b058210dc16381b12cf638f407081a322665aac4e5804901f643c486986470aaa4e6c16941b1804e3bcc0d88f46858f00f40d291c10bd213f40f68e3d0b3a151c43c88bb1eaa296c77c42c1857a086c05f85a503b60b040d291c10bd213f471e859d10f23bbc52d8f3685830b0416782bd043612c40138f2f2cf60384b4f82a504da54aa160c02723ae26dc79a41b1807a086c250802711fa06c449f85551dbe420c84e80e12d650af625085a5007a009c05f80f72d62019c07085471de63d1c47e8f2e85431bcc01e41bd990a4aac64140c7837a12c401e82a1018e0e0a153d149219e031c89342a1894604d2148c03d0c0610dc050955f09ba197492f950484ff5dac92f844a836300f420a81b084ef4b74bb5422380023edc7ca81bd03ca17a42d280bf1fde10742ef8aaf14262962109c5df1fdd079601380011fc23ec47c780c71fc507863b18ca283630abc01e98ef13721fb209ac2cf2d0901260139114807b00f402480270362463490082cf03c23d14a0787a10fe6444c09a81e483c3009c0d8918d240200f4b7a91fb2226031c90141b1807a06c4abb81d915aa07841098f511dee09dc7a5421383c206c401e81d915aa01241099207137e23da109c27f007a06c40ec821304461554862427f83c20124138897b223d088e02a804903620784138803d03b2253c3ce92df045204dc3cf88710962084cb6a920d0a1616d2109c055009206c40f08271007a) (q (ReplayFast.packedGroup 6 0x355a1c5c0011ab10e260008ebe8707000480b43818002401a1bec00120150de60008f6a86df0004751436b80023db21a7c0011eb90d060008d0e866300047ff432b8002417a191c0011ec10c5e0008f6885ef00047b342eb8002418a170c00120690b66000906a85a7000480a42d180024172167c00120710b2e0009008858f000480742c18002413a15ec00120990ad60008ec6854f000481542a180024142148c00120610a06000901084ef0004765424b8002412211fc00120b1088e0009060843700048324213800240b20fcc001208907b6000900c83d7000483341e780023d6a0f2c0012049078e0009022839b000480241c18002409a0d8c001203d06a60008ed0830f0004823416f800240820b4c0011ad9054e0008d7e826b00046bd411b80023542086c0011abd041e0008d6481ff00046a940f380023432072c0011a9902fe18493b1020d028615896e90cc5019e25590f280c3008c00d810c80bf137c270878080bb12f45a440038562000a02ac00120d1012600e98f1000201149a2902b0002428480380e11eba12dc819849f0ab604bc20c8645007626bc56280c8808b04bc0009031093e1cec2f490070bbe03dc0ed8ff5036a2e5427e8704807b2dac0d0842f00ca321200ec01d004e00048178e0d00325f8a013cf15003b009c01e801d008a48dc00080450086191c8d68f65050a5c34823803b2bde4bf43ca8897290a17ec98184a4808b015402e9339058a0b5402280491f4200ec05487950fe60b94869841d22b1011603184b901be011499c82c53182191c02f96f911321e5c3fa8ac705c634b46978e5080bf0b147e492ed0f2a1fcc17290fd083a4762022c045153655c202ec0010c8e407c7b292ed0f2a225ca4296f90bf655c4823405580025c7c070933520760154399939d31b50156000841720bd01266f2903f228100f6000905b004e037c9ba9339246e0b147378e712086455401f8fdf24b209b404d812502a5009e02f8f2f00023b2425c80271d66037425084cb000200747a280271d66019c44c87f5111e211c76480dd1e9212e401e801b00de48acad98f39063612ac030863b00ba0b1406b95fd00aa012478240618142035c16282e503d64fba02fc001004e3acc2508ec901ba3d1425c801d009649a492d8061144e1fbcad2863b007a0c6c02f8f49058a035c050d5fd2d561efa033c00109423b2406e86472df23c14b598f4930463c8a030c0011d92037491592db144e17ec3318f49057e1c64791405d803a017202fc0011d92009c759801b01ba48ac7a28f49057e2884791405d9e923654779403d80023b240138eb301ba489c01e804b24d2496c9e780ff051600ba01ecf45004e3acc79780011d92037491382c51e9201547829173111e179c423803c80ab00047a484a11d92037446d96b302fa3c8c20b8a9e8093180c57085e70e763d0a013cf450c8e00740138f052ace1e5444b94852df217ec0488f2e804f3d1400e80270f2a225ca4285fb1e92608cac08f22807b0c1c7a14027958e02ac797816f30623bca00ec001054a0074013967b1eca0ac482d4027854a59ec9ba933922e208fc013892f056239c41404027854a59ec8b8823f26724dd47ef8d2f055e0a047de401d9e8a000476482a505620aac759933f1e090006013803d00aa017400080610942012400e82af05563c8c5318f04803b0154024802700c2017400e8f431de63d2420e85e7007a3d1c1678647096663bc09a95c50fda06b479c88472651012602e802700be01248ab8e770002128403080bf0bd601d2024c05d004e00f402f806723ae0154000801d23fa0124902841d055609c430193ff2e5a47ac38c96a7307646e431b896880cf0004250805d003a009c02f91fd1cee39d4050405f80aa0004250805d003a00f4013861700be019c8a991411bc23794050c04b13525082033c05f00aa503c3d087f3059e0004250805d004e5c340c390fc80bf015401e81e30c3a185c00084a100ba007401380a100ce5a9c888805f22a5019e0508055007a078c30e86170002128402e80272296441c02fc05f14c6019a050c03d00aa00dca07879d10724b7c3cd882b003a009c1a494b508ee046c225844d0c02216a033c05d003a009c39b96a72355018602a800100ba007401396f52aee59ec8fe911123ce0a9416795c5083a47fa000c05d003a009c0008fdd1a5a34bc25b806700c207347e4406180aa00f402e802700023f8416780671f1e00747ee94f31fa623543d087f30f364b6c03086472d361ce43d184e51f7a12dc2f38d2f1a5a0a848b985471f42173414280430a323f8c6ca82a5018a2a34bf8930280cf0174013801d00023f7425b85e7007a3f8402a8eb303c6185c30e8fa12d4e3f4cb868fc908ee13d202ec06701ca017405040e5814212dc24f80190bc6156c98a89a926ee4acc05ac14f10c1028600e800100ce00f47f393450142015405a8f9100be1cdc323849f0bd234cc69880e52d2e187431594d52e3206847be40e5803a0004033803d1fce4d140508055016a3e4402f87371faa23543cd92db22e65efc7d140b5803a000403385e91fce01549a280a11d6a00dca07879b0f3a20ac96f8839016a07047ea40b580ce02fc09940a180ce015400e803d000202fc7e78fcb1a4e349432382cf0bc6156c24f84b7014202d407194f31f8e) (ReplayFast.packedGroup 6 0x12840cd933102b607320cdc5e902b612849ad83970716066c0de839103823654162819e837b17a420a8385038210bc4bf8719038205bc2ef873b0379067eb8c865128ed066e21b84a10c8e1fbc3f692db2ed61c344c0819f02de5edc1f6415b82b6066ca858186833753341be85e9299a128427e8e3f24921c140ed824b100208c4160415b82b610dc079864703360e241c093ff2df207b4447829503b22564140419b83e617a421b80f30c8e066c23883d52df21374447955107de5edc92482768337066c0fc821308ee57444cc41f9894204bc2f4829503b2076c3f08291051e0fe20cdc6030c8e0f5415582712df2137411288931132002c96f87d70fea08a400282e9026e0bf4b01806482b7191c00e8473055609c4b7c88990fea0b1cb7b832a81e74bbc99a8e3d032e03cc21b815b2dea59ec152957703f212bc2a4819b07020b2c07d80a32f1507e6150873707d212acbc4419b82b655dc25785490bba066c27b821307f2028c273419b81e610dc0ad86470846028c1a3801681e7056c71e95770346065c079415b80ee26dc00e40f383f20b3c20682a7087212acbd540c5882a1e1c042401580b61ad2000c0f306de135c1bc83170002111c00a814f069e0dac2f080c50146120c20484f72e060ef2062c31706f2191c0008447018a0ee421c84d70956056c0cd840882b703cc1b78015069e053c26b80c507720c5c1bc86470002111cb8183bd2e4a638417b889702b606b411040f389ae03141dc843906f200042238317002a03cc17b92ef064611dc01b82350812091cbcb84e71052274c1de42478002111c9778323046a102406283b908ee0c5c00a894106d61ccc38b89d881e7005407985e709ae03141dc83790002111c18b8477006e08d4204827f106e20ac1238239139e17841b5427f846a10242b384b70bce03141dc8379062e11dc26b8001088e5914285836b1182517a123c5e70002111c00a844b09ba15d42b895cd0e66328211ac0c507720de418b84d7095610e43238001088e028c0cdc34706d5031600a80c501e75c3419140c581e6147417b850b018903ce079928b06de12d418b8001088e0dac38b8379006e11bc00a819b089609fc4188833054a225c3c5980d0bf6516a0cdc0f3096a11b430e819b05ee1374c26419b862e0004223836b0e2e0de421b8647002a1524257873b0cd6227424b8807081227640bacaad123103ce25a823508da187418b83790c8e0004223836b0e2e091c24e832301e60bdc257873b0cd605d444e40f3848e122c07983410335091e1b584b5046a11b430e846f004a006c00a80f306820d7417b85e706f615942b1983b0c5618dc31a82470d361b14a45435d862e0004223871706f2191c257873b0cd62274423932f25b60d74552980d08920c8a11ac2352e1a005211ac51d05ee0004223850b046a176c1b5423586f20c5c19182f70002111c1b581e7895e152438b873b0b6621bc0bad32f25b6605c55240c58002111c26b85dd06f212bc2a48317069e0dac38b873b11f616cc42288dc80d31af44ca4001800209b400a849f01e60d0403496390ab609ec0b180c501c6010c9b981018c2a1cb445840c5893e03cc1a08541227d01a617b83790bd20004136849f09ae0d3c1b5841d0bbe1cec0348c850fc21304557406986f20bdc1b5873b09ae177c24f8015085e1f9c54a9785172a06d420485612fca068443c817480030054080836f050a135c2f48379069e0dac20e800105ee177c39d8bb92f0a2f4a000c4d7069e0de41b5841d062e03141de800100d1031624f801502020dbc0b1855b096e03cc1a082bb018a123a080c07709ae038c2f480152e1a0c8c24f8f2b2c720ee417b836b08ee177c55d4069ab2e608a00ac01525de0c8a00ac4d7069e00541dc843903ce0c5c15583792eaa45cc32383d508ee223c44a84dd06de212403482f72f6e1024080844725ee1a241de4101893e17a4568870d11f60daa034c317069e079c1bc9173112a212400a83b92eaa11dc1b783d509ba135c07984b70bce01a4223849f016b156c20f9377016901a6080836b0db25dca027c1990221005626b804f088e0054191806906de079c18b860306d60d3c138813385565cc2027c0690265005696481e7009e111a007c015001e5e5a027c34f093a03cc1a0837928520c5c32384dd06d60aaca0c889524a22a9402782f680d301a40f38235069e0de41918def0a3e09b43938201044a0c5a28fc409014653cc17b8555069e4bbc19194f305ee079c1bc84af2a2a0c5a110c7c904420daa289c2b10a024d741fc4511831a0df2286c7d92c9914264c9981e8a0f1c340014001800225d2252c0010949140e000857e89ff0004c2544fb8002351a27ac0011ac513c60008d7489df00046b844e5800235ca26cc0011aed135e0008f588977000476644b380023b3a258c00120b512b60008ffa839300040e4449b8002414a248c00120951216000903288fb00048094473800240ba238c0011d8511560008d5c888f00047b2443380024152214c0012081108e0008ff6881b00047fc440980023d5a202c00120010fe60008ff487df000475e43ed80023fca1f4c0011ff90ef60008f5e8777000481d43b980023d8a1d9c00120310e960008ec887470004762439b800240721cbc0011aa90e46000901a871f0004760438d8002))) (q (ReplayFast.packedGroup 6 0x3d3c7478e8b046a03740978fe9012247fc96491df24124b143ca88972f36482c315903d22e61c348af8007062a4f62048c0910376457a048d20b04365f847a7823501ba3fa488e95450f2a225c09782a9241252148b985fb0122477a0ddd20b04365f847a7823501ba3fa488e95450f2a225c10d80dd1fd204bc90482b1290a63842fd9581037508d6097821b2fc23d3c0b58fe9223a3cac8ff95450f2a225c25c806f31823a2c5a485212afa5e6c5b18151097a4bbc8ef920b241245cc132970322bd039607287630eba2f720fec4bb016212ca0f9c11f032612740f3970d1e123c6425d8f530972569420e85d903e6542c75b41f382fe00e415481f30159047e00c8f191ea63d440fe8f3d095612ec0f38e4d02d2060c2f0811f0bce3d2c39d977b109621bc75b8ab3265e16c208fc5e103ce060c25d8e4d083a12e468095a5244a128475b8a43155e24c40d5839f078e0f2c1da84dd053e0b54a4f811e83fb017425d41e79dc64bbc0c981fd1d4a0fbc25c80dd0942569411a8ed71dba17647728ee70c8e12ac20e823b2c7239347708edf03ce1cec38b845f0ed219ac42388dc84773b5c1f797551daa5acc99f88db141210bc18d8c6a83fb07f476b423580de23145a498c1026217020fec23503fa3b7a11acee31dce1fe497781932b1e1e543f9889719a633441588d95058a17a4772903d22e61c345048ed52cea2a3424c8651021d08861a58481084907f677398d91dc5064e79a8f33044200740c982b5046a3abc06e824b03fa3b6c2a780a31e22638411d888e8497064c110801d1e223cc47998647055e091e97b81548327088400e8f11056a064c06e815515c63aba11dd1b529ce3cb2119c2c505e5064e110801d1e223ccc11d8f3103263abc12381550562027c2ee8232848f3c44158809f044200747988549095e191c15a85d902aa59bc3c688452e125abc79641939e3e0ad425c84a109964d2c0c9423b856a12e411a8eaf094207f40c984ca846b0554110801d15c63c42119d66f11fe237a110c2b504424eb475742219e6e05547998f1101ee3b6cad787930f8e05fc001870d093e0ad46758ce72fd23cc429685732fb9084e9df94e10609064e0c985e90039064e2f38edb04263abc0aa8f3103263c42109c5e71e623c4476d8155042600742ec8f37036a12bc25082b501ba1cec04c887331ca2134b3b8f1e84274eb415a419382fe06d44a487c50dd23cda0aacef9027a3bdc11086471dea0e2425c81931de615240aa8ea7094256942ec8efb0fc21cec38b8fc115d2006c399922b07ae56ca0c9cef71df204f41108232827b3be41c4821301ba3bac753812302aa3bcc24f852d0c8a04f4777803b2bde1e5444b8ef725fa1c344c08efb3046069c776413d9dee3be41c4821301ba3a9c0aa8ef31dd6336c66b8193027a5f740be850684273be41098ea702aa3bcc119ce4d0711084e25098e507123bac0fe80fb01463be47768ef721423bcc2a798e1111e46d410941fd894212e40e893bf12c20a5c06b41559dee3bec0aa81fd1dd506263a681d7031108861c480dd1d4e08cc1108ef284673bec1198eef07123bac06e8ea71dea12bc39d849d0246191c1c484b919b6335cb868ee92ace1e5444b88a30cba19ac2fd861d08a239cc28284f327b20fd2119c3891dd6037475381231dea12bc323843700762b1c97e87950f1a225c451964322e603ec7748efb0e320c1cb8d8eec84433bec0aacef51dd6048c2a484af013e1c5caae843702a9084ea738ef083fb191c1c481fd011261f4b39817d06da4cdc77641fd8e2e2b3c00141f9897238c426287e083e71e543c987f30f8e0b94a9b81fa83db4f2c4d841df8476088a0dec4b9096e06f410d84b9037a17741c141c58162088a0dec4b70bb612e42f08280833f10540da85dd26de1f243f982e88337101c0d74189880e035a0b7c635025105a600e8f4681fb4bbc1be40f388ee0052072cbc10eaa2efa058c64702b602c407280fd055603cc01a827115de0624a42816f2e62223c44988951132211c96f87d724a21fd48e3800504560ba400582030836104c04081f5027205a418f87f702a6200a0c4c5fb0c0648644df82ce81e7039407981890bf6180c90c82b4831303cc05880e501fa0aac0ad856f290a22549288189137e0e8c0c7871f082a07f20c4c4a12d620fbcc3c81a882df09c401a82ab2a3e52120b4c5890b065b8c23d87f72fce200a07ec0fd052202c40ad89bf0ade046e2f381b681fb0394058815b0c8e4bbc15389bf01921c7cb2992f503bd039607283b301ca056c07e80f308aa15bc03a40fd81fa0ecc072c0b102b615bc2508647137e03941c8818f0e3e105415792f7046605ba072c0b102b603940dd934281cb02c40ad82af031e1b02058d2ef0162056c079838906fa0e0407281cd137e0f54138860305961374a1187dc81cb03f4058c38102b605a44df80b101ca0aac165871f01f6153c0c4842506f903961f6839b072206242a783f0816305a421b89bf02b612840798647039a0aac30197552df2223c44a92510712039408d80fb059609c423b81892f6e18a40f682810bb258e4c1d81c507d602c20b4c15b0ade03cc08d807482b7066c0ad81b1094217ac0cd816902b606c40798074833706940cf95d10335067ea66815b26b60e6a0cdc15b0942066c99883b28337) (q (ReplayFast.packedGroup 6 0x64c0d3813d02aa577c0f3859d0e1a0064396849f0b363c740bf80ab036a05c4670812f2bce177c4828b1b2c0605440a5810f02c505c60bf811f1096000c7aa411f8096047c75b41638aba579c9d89394827b13f409e415f895e5e6c476861d058a267a09ec35b02d204f426e80ab0096057c7a88f4d1d720ac4275815482bf05a4025815f1d6e059c025815f1d6e04f426e8163125e0aa4784891f2b01058e0b480ab02be3d2c2a4804b1d6e00ec26e80ad0f264944505858282bf05c432384dd027a0f540b480ab0096058c75a8ea90a92268475681550156012c75a84af086e17740af817a82c705c409e84dd07aa05a4055803b0562058caa598651e0e5d8439b417182d204f426e83d5009605c47548155031e060c756817b92823a920b8c16702d104f626e80ab00963c5c7558f191e3604f40b492ef0326058c0b3c18d02a9058e2a484af0c8e027c21b803b15165e5cc0e8797105202b432c844e827b02ac78b8f1b095e3c64323804b1d56137427c8193054210dc0aa813d0dea079c87596431dfa1e3441480ad12b6113a09ec49f08e212e400c8ce10ae627ca08fc0ab1e323d2c4258f52821f10040b881dc8157012c055810f1d66156c24f8ccb199a12dc20f93772566059c09e8163009602ac0878eb32fba1c342ad84b7093e4ddc08f8eab1d72332c666872b091e3ab44eb84152ed622643fa82e904da01340804167809602ac0878eb3093e0004176852c82c7012c055810f1d660c8c02580ab1d5604f475d841d023e3aa41558eb9021e3acc2ad849f1996333425b83d50c0613749bb97dd02c61cac0fe842f05862fa2087c04b0156000409e94e71d623ae4255811f0c8e10e42f3810f1d563aec20e87170bc20c7c0b384c71d4a159c0e8830512c21c0c0bd416782b209920afc0a30a9e536cb94415994862abc1e78ad68157047c05582b1027a140400c815f1e2a11c4b3981e7056e3bf478d8647151a3384a7381671e260bec0c940ab823e04f402580ab08e2038c0d490a131b20e92055c11f027a02ac24f849d03260a840ac812f1e2a063438b85e1015a59a43ca879303ce225c92897eb29e2120433084490bce59cc2974159815612740c9849f091a04f408f8ac70f2a225c3c6809f02d20634c6c8f55000645ccc89834502b2153c8da94e71e8105669a481e68157047c04f813d096e0564055816931b259bc2f394e71eaa3d043c691b50a8e153c0f381d1060a04b40bdd4e10e9a02ce0bd8023245d02ae2f284b70ab60dec08f852d0c8a05640558795112e197c38697dd09a6006498a80b282b304f408f8f1b025e191cc748f150ab6119c15092fd0e1a5f7a055c13d023e56bc05581e702fa05644bf4345823e04f478698d91e09056609e811f158e59bc0c9815902d10ace3a98b0c823f047c26384c91a0233f425b841f056618d431d86e31ce61a6c1a2851906a50ace25d813d023e131c6808cfd00963adc25b841f056606b40e88ee30dea4bbc0c9834f1e8a156c296937705da0d2c34d434f80963adc78c961b0f261f1c3748f528567047c26484b7069e173c159835ba5de064a159c04b1d6e00ec1598f52869f047c26384b7083e12eca738f3d00963adc6808cfd0a323d4c7a884ab25de064c15082b304f64ddcaf2848f0c8a53843a6922f004605ec77198e71e8a0d2e07c80b8856704f408f84c91e32012c75b855b0ace3d1477186f50dc217843c989310f8e137415997c8823f12ec09e963d0326179c25b811f03a24efc18280d70e0e578a1a3d79701210a360aa804b0002027c0f3890b0aaa0a321a0c19111e617740aa432388ce064a18fc0a3068d0c6e2648ca285e71c6c15682f2813312bc04c4317990a132455c42f7955e5aac521410f80960004087813c85e71784110c18d110e16120fec42b249907ce25c8418821f012c0be818301123a9205cc5e9021d012e05c8f1902aa02e41798f171e36191c110816903e607f406e925b054a012cad985dd05ee3b5c0ce834b01910bde110816901720bcc78b8f1b095e191c0f981fd01ba496c152804b2b6605f40da93a5111e607c09742f383fa0374b1e81f2844353340f9c1fd01ba393405c8f15032602e40fe80dd26863bf430184a12b4a176455996b10192085476b40b983fa037405c84a72c1a02e40f98e4d071d02e60f99343094263947828f0902aa3bfc05c8f0b0c8e4bdcb1c8f0683e707f4726816902aa08840f984a12d61088625098e50942088417981931e5245cc44a92512d625ab41ad861085e70884155815524d205f47948e8109ba142400b422183fa12e4155815509420bcc0c984cb0bb21c7c0c7822085e712840fe81550c0612e426585d9042a5ac40f342b5831a255a150c03b0066064a14fc2b125864bf214ad88d22e60eecb3a81b0851f1eec496427f886e1e44416878d0066027c25597f92821092e01b84772c8a11a49f1844b089a0944a28423b8d661cba11ac1a904ee1cec259421b9c5a12c40c7847c837711dcbaa409184363a3c74580912fc63d3a048c1bb1fd2027c904809123e63a3474492ef23be11dc09792c5056251343ca878d0f22022caea919722be225c96f826d09ba17ec30085fd069204dcb0f830f046a47fc07b90c32416155c8da4235802e4824c70920a8377482410d80dd24ba2acc88e91ff04ca04ba048c21b2fc2) (ReplayFast.packedGroup 6 0x8a403385b9032a0b2410182588157017c25792ed0f2e027c54585490f1a211403ac5b300cf199c92c405f8bba11f2028c49b289a014200ac05f0096000400184e504125c3424880151c5a24bc03a849b03be012c033800080eb00cc0548791105a022c3098254802b5c34248820900ea126c23b98cb2e7e17ec136801480eb12d410484d909ca632cb9f83870c2a51f4236851b26e5017e15d804b0002038c02f4067acd6015202fce2d032215bc02a87330e36105c52496ab156d012e0258021016215bc02f89bf0435017e058847d090a15bc02a841d137e38b438d8a1680970084058804b00a34bbc248404b804202c423e804b0bc20152025c0210162121423e81a31c5a05f40cb8331009607142f384150ade1ccc02a842f1031012e21b84150bba12bcb9e87c50f921f0c99787b3092e1fcc42285a32c665dec1ca866705c9008601382d1004200040f581350096542c15e8503032e068c169842900a201d40f28603042901462f082d880970084000804b004e0b4417082d3082a063c0108001004e012c16881eb0e3e0e1450b402780420004013804b937e10a2013c02100020b4c17091c1034a000c20a8027086607642f4924909fa101417581db0b3a06040da8879162d009e0f594cd057a0b840d284a127fe4cc40f2402185c2029401082eb01c607ac16982d931b24284168402185b207ac00192c50f261f1c15880210852029416980e30bbe636420e97e905a2101424f85e92fca29f443c8aae8043012c1758021004d012e1c280a503d6038c169923d04ca0b42013c2ad014a0b4c07184150316009c17585e705ee29f2013c00305a60ab4a3787930f8e105497782bd2d4606b4b9e84050fa60b4438a82d880430b4c2ef82d88007000c0258001097611c415880ab04ee06a401083a325de064c01383a50e2e176cb3483ef12820e3c018c6033009009e24f92ef032610dc0018021074612ec238804b00020ac404f80ab04ee04f42598647095e009c0d3955e804f02ac0018277096612bc25d8647046a127c9778193086e012c00082a100420e8c23882b1027a1764146988f21f1008600184bb0352008432384b280434bbc001804b000212ec38c84710562197c44c87972bde064a007d8d90bba06d4ad7822112924b1c3c687c510de039c0759231001e07ecb1983a90e86204cbbd85b710ba12a428a4003804e012c0018eb3027a00846668ccb006205f40288ea91e4a064c75b86031d560aac0558eb502aa3aec38b9427112a212447d8eb880a3082415d973f061e0134141827d0222110c64340318156012c0138eb51d563adc0018eb3027a017c0c9849d2c92114c2fd80511d520aac018405f8096009c75b8eb90c8e000c75980ab1d6a008409e843700be2a3475d874b0e2e199439d886910c6225cbcb865b13d611244ee405f8156012c75a8eab1d6e3aa4155860300632a4475d4027800605a40b3802700622bac9778193086e0a8404f80ab015a1e3402f80671e0d017e087802725de0a840188aeb015a1e5444b819322e6017a087c02725de0a840188aeb015a1e340c98437013e02ac78b8067af2e017e01380ab00be3c5c50f815480bf3c6c01392ef05420ac4056879324a219947aa4031a5de064c0138021000604f40558209057605a4ae683872b025944bcd85fb02aa079c0188f1b31b23d52018c437013e02ac0188f171e760ac403340318c8e12bcc7340279ea2000c7a2802106b602ac7a5854919fe33ec78c809f070a10dc0aa818d0bba2104ac787950f1a1e4c42694c304821f1c928864d2c9a017c27087a711921c8457686e90e765f240dc876b06aa050a010c35b000600c401380ab0096008475b8eb51d563ab432389d7048d00860018031004e027c010803b021e047c0b380ac823f10dc05587950f1a225cbcb8f1731c21cda087c0030062009c0558f191e9638b438a8f528063000c055804b00623adc78c8f4b1e8a38b42a4815505e63d4a018c003027a02ac025810f032612740b48f4d1e523ae42a4845300620d02087c0030156012c0b48f4d1e523ae45968f1a804324bc2808f188007008497784b90156012c0aa80030bb207e4032842f023e043c75b8eab1d723aec75689d70e76620a087c11f0326127c150810f1e523d4478d8f55109626bc0f3864513e5043e0b88f190192043c097417180ca176409e892f2bde1e5444b81711ea61cec18b41718bb2521498e844913c62aaa08fc0ab00963ad47a587371e9a0244150810f8c8e26ba001c02125de127c09e80ab0096043c0f9859b0b3205f438680031d6a05c47a54003893e04f42cc870d0b3605f4329864502aa02ac032842f0e96047c15080031e523d444d78f548007055405d8f53000604ba08fc04b1d7202ec75d410f82aa00842178adf25de064c2b081e7023e157c055874b0042019405185470932012c08781b502f64c240668065086e04f40258b83047a2e2c2ef85ab0bf63aec7aa84e921e505ee2af855d0ac2515ca179433066a49842928b831716169c5c0410f8156012c75a8f170e6e02447a6817f0e32000a010c13d0096043c6668ccb093e12e40d380210bd22cec43a97191e3a1574396820f120a580c0a8814b2762058c1e082b8821f17a40aa810f034e04f42ce870d2bbe079c0bf92ef0326047c05581719e2e000c7a6410fa5de))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee00a80490002001c140822331b20a42033c0490002009c01d80150a2e001a02bc00d00920004003856f00ab061427f4027809200049778027054d014624282a903c5005602a800700920004977800d029e0b041c1812f2b521e5444b8015038245cc16c4015825e56a43ca881b05620634142801505fa0c3c00b991300ca0eba006c00d000d0126024805501620b62024c9bf01c6001c028842f0ade1ccc23e82231c5a086cb08871b142e065c024833080a302c417080b105a602c40038717085e15bc399841d001a10a403d89e08093076c0da8b88808b0b94174824f059a0d44b5d4027800e4bbc02b4021890a001c2b78733125e38b4b35871b082e088c2f3842f273e11f200ac04109c60304a52400780a2012403380150042011401380a50bd2087c003406780a217a424f814f2f425b5437180670c82053c0209279265a503401281a7102a02862ae828e80cf13f424f84b7158a170c89f404980a213f42f4849f0032012425b80b500290126111805101ee076c01384fd0bd2127c97780a100921c14070847d00ce0b6415e884b0809038607b80e108f9028623e80f7014203860da8e1e814303dc0ed802701ee4bbc23e84910662586c0bf87930f8e02840d38e2d0e1e0152050c027014a27c2013c0f709fa17a424f800124ba492407081db004e088c23e8331036a0084382806784620152013c00124ba0384058802680a34bbc0c384b100a203a4563847280a30284256806700a20004163847325de061c00a823f10960caa050c0a101d3019c00040a181420054028c07700a103062fd80c0814302943ca84b125de061c11f80a101d2180c0d895cd2e06242429a814f043d03a623984b10562225ca4282d0814311cc25884ff01d2129405040e9858e11cc1dd841509fe12c415887930f8e1e54426881b0fe64bbc0c38601065612942ef8a2115b61c3c3b681ff109e093c364407b82fa063403d40e38bce12dc250937d002901ee71e800080af015c1be40798bb206f4265406785a2056c258404980ee0124170405fa96250da02bc2c131b21242028c01d05a100560068021002a58f423384b10162038a025c647053d005600680150962428492480e2802b008405880e30002179c0068003214248942398187058e4b1415887950656225c3f9841d05ca0b1414a400d801a04bc00a8003009600040198717001a01441c0818d0bc250e42a3854f0a25014601080150e2e191c001804b01a20002006c021002a191c0258001000600cc04f92c505624be497e87950f1a1e4438e87130e2e225c3f987db25be1974087800d22e6471c47082710bfe0b8c166815300a2089c005930d01020d3402f80e701fa200c43e883d0a96015a02fd2c50f2a1fcc47082710f224b7c0198081069a4c3415882e3059a191c44b865d0bfe1f6c8b992fd0e2e1c4c38e878d25f2027c21080671046152c41f8057a36a11e2028c03306860144073877880a30d0c21088230ff65baa006c0150042012c00082b10c8e000c9628795112e19742fd803325fa1c5c97c8051001a17f40e0800100064b143ca82b10c8e225c32e85fb25f25604b8682ce80a313d4ac0838c801b000c0258001002a003401080330562191c97e92c50f221e5c3c987c70f2a225c32e87f3021e4be43c6923100a2041c04f854b236a01ec174827305ca0b3402f882d0e3a00cc04f818d00ae01e407584cf01d21f343e7886d0f82182c0e48607089501e62a5843b0ee608143d287d1110204e430581f709be048426840578a96002402b8079064230842bc84d080f7012c000801500064b143c680210c8e041c04f854b236a003415892f90f2a48c402887f3021e225c32e879125be00cc97e871d0f2e017c0c68413083601ec16e80ff10da1dc407380ab0012152c190810d09a102ae2a5843b0066027c040876f03ea133c33b407b88760ac496287950fe6043c32388970cba228c01992fd0e3a1e3404f82e3023a21ec30584df115a01ec09a80ab110a22343b8811f101904d621d88d711b21dc43e7811f81d21dba08ec88311a602aa087c2c904de0b8a086c4df0c15041e010804b001a000400180150562191c97c92c50f2a1e349188051112e19743c987c70f224b7c45187f300664bf4389871d0f02202c404887d10f6236444480ab059a0b24459805f0066027c0c680ff05d2182c13984370f9a04e402b811d03ed03fe16e80fc80bf012c00080150042191c97c82cb00be073207ec41b0f9a039e09c96ce8157191c57882e505c612ac336405f802a008402580010562191c00192c50f2a225cbb4405180020bbc1d680ff021a13ec15d837701c629ca006c021002a191c0258001000600cc04f8549095e014496282b125fa1e543c687970e3a1c4c44b88a3236a530c545865d2fce10f4006843b0bf6017cc3f8107278a03fa02fd2c50f2a1f6c15891c700be5152033c033238e2384138878101020b8c40f834d059a1082028c0030042012c000801500a2019caa280fc80cf0004028806680bf1e0402f406780024bbc160879324a21444332405f907a11e2028c4af0c8e027c54587972a8a0e0200ac48509ca012c0008021000600540f1805125de12440ef805125da1e4425a92df0f1a21143ca87f30f2e09c415484f109de027c2a484af15160ba402f80ab0a1611bc23680530c3a) (q (ReplayFast.packedGroup 6 0x4bbc02c40b3834606540eb829701ad01668bd805922ee02cc06f917d0c8e03747d682a121be04bc4d780c9158a094c02f9178816f12a45c68464816701640e6917680f3069c315971880b3016405b80590bce10e486f80b322fa12ac8bd812f0426191c18f908c80b3437c8bc812f00f2016442280e680f301e47d684a1016606d4b58908c80f304cc03c8002826706e40d68059108a04bc073c09922f901e60c695450f26494403c917a816f07648ba40b3a2f645f432380dd1f5a437c06f80032a8a1e4c9288795109a225c0c6809f00b220d47008dfd016e45d48da805b09565c242a6854b0a9e45e42f3908d03fa086c285873908d6187c09780b329c21784a78871730ee316c3b486ad07ca205a05bd17b01ba3eb486f80df000655143c99251031a07648bc80798cca04ba02cc78d21be016406e80df1f5a55140014059825e437c431917b30f2423404791790a92594cbf580c915663eb201cc0390ec61d945b74039807229242648b6880731d8452384c916cd00d60ab8fb103063dca004c009006a018c02084410072093c13e40398082018c0c980df03ee07240dc84a124560a2c01796392eed00d601c92ef00b203742508ab3008e48acb5880b7054a05f401a910721f643bc07d854f2216180c38f910d0c8e01e470d40358006016406e8047094202dc0be922b054a5ac4559803925de039c13891c9235647a430184150069039e00180dd04ca03741388e2d2166067cb5691ee80b3000c138803900124bbc7e38fd31f1a3f5c30181331fb500e600480211f1a4bbc00480211f8e072c0018fdb1fae09c420e860300690026004800b8396000a004d2ef052a09c401c82a9001257bc14387950f22180c30287f30fb64b7c8d980e70452002c02c82e9109e089c209841b06061fdc73288028013063c07b827100720aa497790a702fe02b43ca878d0f221fcc91892df04520024be291cb05d22b144bc418fa5de0a7c1539545031a1e4c3e397c923a209c4154829f054e551401c818d0f261f1cbe4818f0c0647da153d2ef23920a1c30191e8853f4bbc14ac28721f6180c885429182a2052c0b3428f83be1742072c0e50ef900d6155803505d10a3696292552ded000615a80008427084c0004189831200020afc15f0001058e0b1800083e707cc0004281ad72000213ed7e3000109dec718000817f02fc000425992d60002127c4750001091e2c98000847f1b2c000423d9286000211ac8ed000108c63d4800084471cf40004221a67e000210fc3f30001086e1828000842b4a4c000420f8ab20002102c39f000105ae0b5800083ff5a0400041fdaa660002093c127000107e6bcd800083ef630400041ebb0fa00020f3cd1300010796999800083c760d400041dfa97600020edcb4900010766a73800083af4efc00041d5a79a00020e9d261000107469178000839b393400041cba57600020e4d3390001071ead28000838b55f400041c1990e0002044c089000106f6462800083734dd400040d581aa000206cc0d9000101b6036800080d701ac00041b185aa00020d4c2d70001037e06f800080c7018c00040d781ae0002069c0d300010696913800083470744000419b83ae00020cbc1d50001032e0658000819b033400040cf819e000206ec0dd0001065625f8000832712e4000406f80de000201ac0350fde1fc43ea84d4831f1e54afc8790830f44c47db918f056e063430c41859f6246344c7912a82f728ac554807f14c905e69a38fae82e31c5cbcb873b143901260248171162a1d8c58341718eaa1d745824169961e0acc4d64167a76200020b2c42f0946277a0adc3690d2d0556000806d04ba489a0a9cfb10192063c7c34143864e2d6a09ec0010f62066c06b4135867a0cdc0ee4121873a04843af87590eca325a090c1210eba1d8c662412199261d5464a411f87be340c1f0411d8002033459a4119a1be048c7c5410f980a301c3af8bfe821b12bc39d85df2ef5017e0bf805e820f440423b910a81ff02448f6979723f1017602e800081d743dc39b8307002d03a60bc800081c70ca4a5940e1a2720002059c0010ace0744a7080b324e10306019850c816b0c2402740b1947e259451b408f8002179c109407b800201ac0e580d280cf12bc0b2934e80af12ac18f405588d259140e340518002128406e963880932c3c586875716050116a1883b0804f00049d6800131e2000c01b8019093e14b432284bf0ab6179498a8e4d0ca6194495980b90e1a2b14bba848f004e01147c390e70a024bf2022c70d085a03e400098f1000600dca738019093e14b432285e5159a259c09b889325fa4b7c1a48f8c804f000424f852d0c8a5f7412b83190e1a3e24716817d007614049784021a75a000200ac08b2f020d22006c2b1011d001e13681370bf61374bae4001800e0054013871703d6005402b80550092000400380270e2e003424292ef0922563c3c987c72f921ba408c87950fe6107401084f109de053c03b856f008a1a2448a805080ab001c00a80270e2e11f2013c00d000e0124000856f00aa009c006801500920004003856f00ce01ec2f380b503a6008405881b7070102d601380150092000400380b508fa0cc42f0854f108102d60248001004e00ec00a800701620e041fc85e10ce902c60248001004e00ec00a800705626364978864705a5) (ReplayFast.packedGroup 6 0xa127c2850005053e0a78002807f00fc00140418082000a06fc0df0005010e021800280c7018c001424ba89a092a09dc18d027501e603c81f8801f05fc0074237839e136a10ed2ef23c9085e4fc80148173006405c414d8d0a053205fc2f5017d03c6037977881b7167c06d408981e20222047c08f0fc1056e368815a831306540c441fd832a579206dc0db21cd075e036826a839706542e6409580c6025204bc063012d06de0ca85ce825b0654096419f832a4c520c7c1a326c1061e0ca85d682ef0374915415782861f9c0e041539f0e3e4c1558f84828f0d7c2184131819a38e40ef411d823655143c992510f1a21143ca8897031a00540ed85210a3607640fc862b0c5a142c0e78019023a52448c9988d133a032411e912c823b46643329194823702d406e801500b23e1c08d80c9023a0644ac781d90f26439492885bf025d047605a90e3002a07e430e90e901ba3e1c04f80f70239046e00a80b503f21874874805901ba3e1c04f90e70c8e046c07d811d31ce12bc0ec90e4823b03ec873864700b210dc871812f031e43942aa84af0e7623c208dc0b5003200540fc862d021b0ddc078819926ba047424c82a30462007c23f40efab9a14acb8140ed8bee09e2070c01503b6146c0be80b501ba073c00c80c901da06040c5849f0bd209e42b58f72816b00540b5801500ba07e40e28267003201bc0c981f7039e076c290833f01c20ddc315949f0c1a02d204cc05921d246648988603030d019e097806701321c5c0a3886f2cba439a070c0e1008a0b0c00a8f2b0e6616ec54140ed82a603240c8818b21c5038600a806f032607dc0e281b1003206f40ed9569050604c4c0981cf03b23cac28d86e7025e57ec11e873301c204840ff97bb1121038600a8019038a01bc0d881bd03b6064c0fb956901c2195c02e40bda93e281a044c02301de088a00ac089002a011c91582a50942498c0be98e501925ac405e8059086e04bc2dd8733038e176455f8477230243848c29187211e191c995831e811f04b40c44015802a01647d7808f1f6611dc04481931f6e04bc099969c811f00547da80151f6e3e1c04480ed011e3dca076c647002a3ebc25580bd1f62016421b831f025d02ce0598960802b005405ec089039902debce8348811302dc05e8015802a460487095450f2649448c090e1031a4614044812f30f21994847983f230502268c290e123020324b29811b2305005602c84770112438c8c688a7225603b42fd869f2bde57543ca879109ba206c96f812f002a0bf41879829019103b602c88a7225651fc3ba815712821402044c05b00b211dc07690e7114e432c04486b52f0e27da044c05908ee439c45390cb0bf60224136869f0115022602c90e70bf611dc45390cb00b600dc0978717021a43942f380892b1e22b43c6879109ba20d496f8349026e587c29e830f0a1603244a98464811305f40448156821b01642a485db0b0205dca1c84dd115e0322076c05b00b211dc04f8037086e55140c6878d0f221e4c14c88ad28fe20d442292df24a2137c27097d506920d4409c810d09521774b8485a308c60be42f786550dda2a4c128975f042e210c40687410ede5dec076410d80b255143c892df069204e409b97d504da11dc0c6947f0bf622b427084df09ba016c14c819f2326229c896812f2c3e043418780c8833f04dcaa2879324a21e3441a818d00b6016423b85e70a7a04bc28587092c8a1c0209dd5450f2649443c6809f14725c22086c18d2a8a1e4c92887090f1a20d402d84770b7e228417c84650bda214205ec0dd1f6a043406e8faf00b6016423b8037017a02141368349026e3e1c05b8fb1025e04ec12a8831112e61dc7db413b9f6201642fd86031f320c3cb81961f006a1374433410d81ba3ebc02c84771f0e02dc7d880c91f6a1c7c21780650e6631aa05ec0dd1f5e016423b80b71f6200dc3c2932f1056095405e8fb3021a03240a99555025d04362fd882b1f6a016492795811f3102f63c2932f01ba3e1c05b8fb1017a3dcc5308fb4817b179c7c38fb1307e06da05bc0dd017a02dc7d7805901ee423cb0d87950f1a225c422918501ee423c27e812f230e0434c46918304ae032205bc0bd01ba016401b819308ee016c0cf8785106e020c0428137027604e40e585e909fa02dc7d9855b04ae5f740eb850b2c8a3eda0ebc5cd07ce14fa05bc05b00b211dc05b41cb81ee17a402c847709fa027c02d849f0ade10dc0e581f30b361664322817d034e1c3445682992b1e51fc06486ad0f2a1e3440d81b910b6591423482370d9a094444687e9101a09d4208960e8397156c136805908ee57ac0eb85fb0396575445682a5043a05f40bf944f2101075e2ae849900b20064a3f817d031604442ce80c912a21caa0e5c05900b611dc05b86ad00b211dc2b7885b2c8a46520e4d2310d5a12a48d7963308ca17bc37c86ce83731ab402d84a92c7e11943ef85ed0aa61b3a0cfc82b0f1e016423b80bd006e03dc0cf961b2b1e57bc0be818b054a0324bb29095114e42020cfc0f701ba3dcc0518d1d1a4220ac02c8477006e3ed40cf98870895067e7da82391f6d02f687080bd01ee03ea05ed0e9031e43942aa80dd1f0e027c05e823921cd02f602c847700b6063c87284a9006e1e1441b8083017a11920c7c02700b104ceafd96db01ad039e0b381a480b3))) (q (ReplayFast.packedGroup 6 0x1f1c3fa823e807b012c010827d00b2046c05a8015006e064c24f85e903f21f8431a86310c5601e42178065019203840908461322e2d142c780f903e600f432289ae80f309f400a849f039e17a400c8078807b016413e80b501ba00540ed850b0042127c02581930fc2146c0fc81cf0bd210dc08d80191f663edc25785df0e76191cb898f7313e600f40be80ec814322ac622405f8eaa3192025c55b2fbe178c0e681410ab62cec0ca849f0856017caf194e10e9a0744012946900be00840ca849f08561d340e88025003609f40ec80150e1a012c20e855b03e6191492481cd158a1cc495680c70d7e58bc07c826d2e29017e9738ac507b607340658195093e10ac2ad81f30032178c0cf8731029a05441ff82930261012e2ad849f03e6191413e924925de0a9c1cc80072202046497e4021a5de028401085e9093e006421b827d00be046c0038027013e048c13487950f1a225c8908dcf0122448c323804b2ed612bc3ef97b708ee1c342a380fb221e16640f985690a810286882805f84fa028402c81cd25de03748f18fd1043a00cc32380a32162017c0618090814709f40e680dd01424bbc24f8fd123c6016415880330326087432392fd0e1a39842f48019026a27ca050c5e9014205f427e80b701ee00b400c80a3031605fc48d801712aa4222051c0a102fa13f418c8091016e073406e80f70bd200b424f801904fa3e0c0c08fef002e028c03c8fda816f073406e80a11fda05fc07b90c68143028405b81f91e56037431a8fed2b1e1e4c3e381d90122073c2f4849f003213f407b80790a8a431c7168065026e5e4205bc27d014215bc0e680dd1fda47dc74b920d2b1e016c23b80f70f1a1e44456947f218e20d496f86ad039202dcb1b40a1893e064c13e8037004213f407b812f056a02847ed8f8300b611dc9ff8fef1f52028c0268091158a44fc00b842b055e0314398826d0201028615a80f7025e13f42f4849f0032064cac782b10f2a1e343c88793112e1fcc96f87c7014200b44b387e10122095c43a81a70e1a3c74b70891b119e40f42fd820b22c9095e158827d00ca005c174825706925e4485b4257885e019441a827d0bd2127c09b807f0a7a14bc63682990a1616acac991f881430ad427e80a1034e095c59d855d02df17a40b740a1825e563c3ca889705620ad427e85e9093e18d44b3853b014204a215ac02101ee04bc27e85e9093e00640e781f903b201e40488065002e0abc15a958f0f2a1e4c3f987c7256a08fa15ac5e9086e3e0c31a8fef0a8a191c09b97b70f865e4209ac57315a104ae232864b0d9d00be02682090d7200bc06c813502550a8615080d8836318ac0fc40e986720cec1938333036203a2150c419285e4c22025c2a100950ace1c280b5028e08e41b183c5079a288c5178a29146209c494d427d8bd2127c13e41f1945a2b4c53f81f103ea0b0c52283cb1561054e0918152855b102c10742a7a5de009c7c5404b893e02942f4804b000e09f2025d11921ca048c6db85e9093e00ec04f80190326446cbaa864721aa4c4404b85fb2632575497e804b0f1a137438684990a8e46d4884831d03f24f6431a80910fc21b1c0908311085d0a8624f82690f1a17a414cc03b013e10dc02584af298d08e610284308467162c0904147840a051a109d7970cca4592029c2e3261a0b1402981a4838b0f6c1eb829a815f1c5c2ed8549086e12bc953873b0c8e280ca9e40559fd63f5c0e281f90466076a013cf93000e01547c68477004e3e3c0578f951f22064c26384c31f2e04cc95340af9f223e540c987e11f2e1cec2ed80ae804f3e540038f9100aa127c0c9811b1f1a11dc05180fb0ac227cc9bb86530ac2127c68b80190bd24acc2cd81a1004d028e3238477006e10dc05185552f6e08e43c18829106e0d2422585e927d2591202acf93000e3e4408d8f95095e191c0fc861d00aa3e14b7c888f108e117202acf9503f218ac31681db1f26001c7c8806f1a2e046c00c81930412146c290823d1f12015424f85e90c6a18c43f08f97085e1cec20b812108c2322a02acf89055e12bc21b8f8f06b21524aae80a30d7203ea013cf891f2a3e440c9849f0fc23e5c2178928800f009c07d805503b2001c7c640278bce009c10940558bce009c10985e700a9009e2f38299004e07647c64027828203ec14c80079f26009c7ca854f023611dc9258f8500b6028c01b8437095646d4bc5878310523e2404283490896001c226429f84da04dcbb74027804e3e3a14cc0550283086c2b381a30326131c24494e12712074202ac1d90236048c01382690f2a225c977805508ee041c0a0910680ab046c09195d5232e1ab401382690f224b7c3c688350b4a015488a9107016e591202ac11b0246575426e919701f609a43c892df0f1a20d49188795112e2b3c2a7805522160506886981f221d015608d805b06924f8c09b958d04e614f40a0850b00aa1e9a14bc06d0362069214ac20d03ad0a260bd8a710eae1d6c5378a6d085608ea142c4770b2909460c9806301be099c021825101a509f606f81c684f32fbc5f5875917cd09d600a8fed23c647dca26916284d7644cc348fbc849f068c49a40978086037c127809684cf064c03180df01a9094e031804101a60354128c097081e000a04ac2bb04120e1a03bc0770511000e04a8002812f025c001409b8136) (q (ReplayFast.packedGroup 6 0x4cc00180b502a6023c025c02122e2063405840018112015c02580310086064c00080d3035a000c0108031008602d4003917100e202c60c1809b9efe0aac7b84001804201bc03180b5000e45c40c6800103063dfc9ff8f70809700c4152809b004a012c047409b8062010c02282a5008e064c04d408f808e064c047409b83ee047ca70808f996a0344047408980620a940238043008a07941bb81a90332047a02bc04325de25cc018404380ae00c415280470326010c044801f00961efc11c814710410226021805700620a9402381930412012c12281470f7d010e02b8031054a010c104896c8087064c068801b003e010c0d280d300620a9400c82970096056c0108047013602d401881930c82130c03dc17b05be0a2202bc031054a011c104804b00ae18ec3df4057832601340a38193040a00c415282090615012e01e94e12d49011e02b8031054a011c025822100320a9c68b82508097006401882a5052e011c104808900f6012a044c021066a0cdc19281c10e6501ee01080890e6600840c9807b052e00c4152804700322a3405c830d0e5d02260108031054a011c11081650042011c54692b12b01015e0108031000602d4158804700ae1b6c010817480af00843998021000602d402b958f0f2a1fcc01882a5024610740238a8d01124d4c39782c50d761afcc1582e680af00840188003016a0ac4977805723a902261e183b71479015e0188003016a048c15880470e1a4bbc0c985e1031a551446887930a8e15242a787c724a21ba42c481ad09ba034c06b806b00ae006497781670cae42b202bc1871c95011e01882a500ae011c0bb405780421c3401892ef00ae000c05a82b102461074022897322e202240c685e1035a23440ac81bd0a92179c10b4089804200c409192ef12e645c4038c9b1031a01c202bc03125de25cc0108031009645c4018804b00ae3e9c1558fea80af000c01882a50096006402280b9040e00c402282a70bc2107421b805d01120aac3238f7100ae3e7a044c70d1efe3f5c0c1847702b22aa41178a3e809702d400140418ffa1ed2018c0210062128493180410216040c0c99639027a022402582bf0e6610bc0238281084e1efa020c021006212840e381932c7204f4044804b057e1ccc2178047087e1efa018c0210096064c02080d1016e02f40448031024e14e429b809b0d6610d422c8919022a006c11140318042064c00180b50082034405b80bd0112012c977864102f6105c20e82a7013e00c404d8533098602c4144931905ba09c43ca878d114602fc18790d521a6435c0b890d8817f03acb0840b18042064c0448003016a0444089817d00360134c6981a50f2a1e4c16287f324a20b8c13890d521a6199486b403180421c34359843508b2246405895c70db609840189626817b008402585e701362b7c21a8459039614a42988110816f064c02080d1000602dc05e85e715be190405f80c30a62066c0db40c38da2006414b949e817f008405a92ef02f610740039579157e28c403f8a6e817b064c09940418326038409980e10da6012c00c81930bce030c02096ab040a050c1e2949f00c2150c2e580d28083008402580e1016e179c00180b51272030c91281e70da600649778193052e0aec06285430b96034c06b80230036009416284072bc6059c05f80bd1b9211fc136817d2d060a9c02081f0818b054414881df01ad030e001804b085e09dc06240b78326030c05b40e18042012c00c819301c221e43f285e7086a11642618089017201a408a81110036049c0a880e681c3000c025801903261e243df8205085e050c1248147293e175403f82b3146503461b18238819305541408076818f008439940c580424bbc05a89df02ca001c42a40c38df6062205cc0210cfa1a1c39740b7ace21dfc06b40a3814602dc6598757196102de3ae8763196d028e63a8c730eaa31ba04dc09b15722adc3aa8aae8137026c574876315b1026e3ab875d15ad023e5258a3d0eae2922020c5e102e5000e0a78041000501e621787e7033a422a025c08f150a01e453a875d0eb629f454086410a72012a03cc1930472051c03c408f807a064c04d808f14e9026e01084c314fa1d943b18a8113362a0a047c3d9047201e61b0804b944a297c53b807f013500f60c9808e8043127c2f4804b004200b60c987e08043008427e802c804301e401e81f90032064c02580212bb65c6421587bb0e62028c2be4021807a01e405b802103f2064c025869526ee028c1198128816f07e400c8193009610bc3f382492e321a5434093770a4a028c2a1924106c20fdc0b1407980f200f40fc804b09fa00b409480a3803218ec3718e7326e64f640f940798d161a4434a855d0172069c3dd403d80961b5401e86910d2a1a642ae84ed0172166c3dd81a1032603a4317851b03b500f601e86d50096008400c86310c6a03b40c981f3039a037403c81210b1605bc2a2806f301e08dc14882a080f3006436a804b085e5c640d884fd02dd00f6010803d03e6163c2c686350242151421796ab043e490201ec6d5093217dc32980b9049a1b5424c85f70ca602e40be86530e62124c23086450d661c3401e804b04fa07340b780dd0a8a04dc07c8079014600cc97f40a380961cdc010842f007a09f47e182a7083a02ea03cc03d004209f420b82af01a20a9c32f88951132) (ReplayFast.packedGroup 6 0x5409193190f1a027c020803104da001c0459109005a44340b8910a805b000406f80dd000e00b201cc0210002037c001801501ba4bbc018826d00720a9c0919107011643f2001c041032600c4037807f007a1f840e8800280ff18e40fc40398002037c00a841d0072010e000803109923194635875f0c8231a201cd2ef0002037c00a803104da037401c804300f70ac41464039804200e203cc10700ae0634021c021008500e651a8fc8806b008401a803104da000497780df01ba06ac7ba804500f221540328039054e046c09186390116105c0fc90ee80f300c45a38b4d0ebe19045a540498666083a01ac045006901062638000806b008401a821b00020374a70824e806b01e40188641024100c600080df006a00c40008041009201ec5ec876509922f4203dc0010ec21d8c4fe4049806200045de8bbf0ebe13245dc4041804200d40188041003200f4369800103264bbc06e84c700f20764096801504e609c403d81f300920d4c1f1819b03a2100c28c8023003601fc34e8681037e2d4432186c3022a5fccb3c83850112107400390ce8113023c45580891869023e61b8c930ef63142044c75f115630e203fc0190be901ee0108031006a00f40208001098e01e409695e303b2005406e85670b8a150c29d8109020a01eca7083dd1ee901ee0188001138e00e45a6875f169501e600084c7005901062f3803500021314018802d007b00042648120806b00d402f803d03b2005201ec001007a017c264803100820004263819307fa000a033c437106a00cc04f847703725042030d5450f2220b4060803309be513409d8254806b0084018842f007a5e14030805f0236000400a81d3006a05f4162805901ba5cfc0cc809900ce01c6895918d0c060612033c059086e019c0388fb3133a44b2038c7170c8e1cec25783070a92286cbd14067823642548c981b500cd00d6010800101ba1114974803480c35e14000803d00be00c42648041808201c4030807f00f201ec58a875f162501ee3aa8759162101e602f827104e610bc1c287e706c2029c920845707ee01ec3aa8759173230bc6248c5f05b60bfc37b8079180501ee02f8271085e0e1403d8c4d1156331203dc05f04e209cc21783850ebe30c46258c6117360b6c35583010de2043c03cc7f72d56203c1b887aa80e3017c13882730002132421783850fce1ffc40e807f02d20d84053924108ae0fdc3de82db00f201c40508cbe80f332f44558c4280e310bc1c287530dd631045fd8c590d560c04b5587f716ce203c1b8405f81be000201ec001019a099c00084c90079015e7e684771fad011e0c681c2807b4abc1b08357006200f4023807f00be0fec00080cf00ae018603087550ebe32aa030cca90eb232b202fd2af06ae0d84023807f19424abc1ab8361008e01fc64f92af06ae0d84023807f00021d4c18d83fb0002033c02bc13f009301240004047800203340238b0d15f22bfc58582190ea62bcc5b88b0e808f0fec00080cf019a011c5888759162a04fc024c4c70911011e00087550ebe2bec5898b0116e2086457a403d806201041fd813f255e0d843f3842f007a068c941987a807b150c2e581dc8063011400c804700620d8c3468093255e115c1fb84870ba24d7c4d4803c806301240238045000200640c984c7135200c400195e329c207449af802505460d4c01ec5290a622182018c0450002037c0728031007a1742024c047008a000406f801903261b440cd84c700060394018807f00920da431a805e808f00040238093008a037c00c81930da21d44072803100fe01241b4863500ae017e0668125052a0cfa02bc14b0429011e01080450002037406f801925de064c368833506660c94263863b0fc218d40fc8e73002a1b8c023820900aa10bc072803100fe01242988537009a4de408180f501960e4c7ba886b082e2d145aa8a1680ab082415d81c0808f06a4192801903261b4402392af07ee0364012829b05464e54b558bb3093201842988537022d011e00080df03f2005473981a9008a037400c81930da20394018827100fe012429885370146015c20e805f099a0154200837f008e143c34d405f98ee31e43aa8c7a80af008400080df25de041c86990cf21b202bc86a4055804201548ab90d30176454a02ac0550bb6178486a4055990631fc60c8c85189e31f4354871121b9011e0d480d9081600941ba82c3053901162648000808747a423b91d4807b01fc2988048806300c4635805f18d900c60188ca10eba32b2018c75703c1000e0d7812d0e9900060108031008e010c1528193000205dc595801b007e034c05a805100f2000c0ce816d01b616840328ab70c9e0e8489b4003804200c402182a500022cac0c981770036034c0288079007e02d40fb84a1007a0a5c071949700ee01ea000c003004200040be8031008601140448057032602d40a99171083a178402a80710bce2abc0ac81470e2e29a41388fa480e300840188057011201540f38043016a054c8b885e1083a011400c8193055201c41588c21035a37b4842813701a6035c0b389310046006c184933a80ab00c402180b502a6015415482b122b6212c84240558042010c01880b522e2054c04d854f00aa0aac43281b51f4501560108193026600c402180b502a645c42f08feb1fca058402a4001811200c402181930002)))) (q (q (ReplayFast.packedGroup 6 0x4010803100220194097800b03de06340bf8e3b23da456485e80ef03b500ae000812f001600c4962879125be1e543f982b10022104c20a841b00ca00ec16e808700a607d40f484c917862fc45a9863d07a20f5c1df8c9d187a328462a96eb0de21fdc015880f0e9e5b7201dc001025e002c96287950fe60ac4171826d2e7e00d60108001025e09c4962879324a21e3404f92ef22a245248ac81d9086e06341098090806300040088065137e009c7ed8001137e002c9778fd1025e4ffc0a48fa8804f008400089bf25de3f4421b8fe31a8a00640c9806f03b607640d880730a1602447f785dd0c8e12bcb898f8303320ddc086916b01aa0a44189401d8e26613a008c011003a009c4df82a6804f008c00e80170022009c014402d80020242013c001024657bc3ca88970f1a02940038437013e0e140138647001a40f430085fd068e00840008db11b6a444425782410aa21f7a00ec00125de44140009121003a025c012c00121b50076012803b086e005c091809f01be018c00c81930c0600740169485111e2264bcb8797015a2b3c0f18db704a500b606f80190326371c129401d8042007488a4025802200940c980df0032345c129402581be128401f8aa6802f00040974011800204bc01080010016000c00b802300220a9c1348795112e445c89198e1224100461408011004e00a40108001004a445a014c0012245009e0009120804b000425080dd0bb2638444a92510c5203ec0598090802300840008437222e448c89090db0a9212bcbc5827100220892011c00125de441200bc0210002002c9779105006e445c00191232242552c01380dd0942071a001c0170003008400187330046560400040238042000400186bb151a1cba00fd587048606cc06c40018002037c00084c70042000401692ef00065cbc0c989950d66190c03480450d06008c01280dd0032007c3868031006a00a4019804702a60104025862d009208c401e84950bb6191497e91188097008400186830251011e010802d0046007c0148003008a00d40188193132a1acc0348683004a04a4010803300024bbc001972f032626543598643008a1a0c06e80190e1a01bc3168039011a09c402481d3046206b424a80470c8a45c497e91548093076c29081668073064c02b40298042000c02280350062064c4ca86b300d21a0c000802501ba00641538029025214ec290807304e201bc19f808d07f6015201ac0210002037402c811b013200d42f0811d1f6a02bc7d940318042000c0c98995008a1b92014c021000203749778f9d1f4a3e847d180af1f4d007e01092ef000600b4012801f2e5e076403583270c5e1b9c32140258172000a00fc021032a000c000804b0006007c1e083d7031e21e4152800101ba00649778195004600b4012804902ce0ab415181df0c8a075c2648a790c5a0054018841d011a00a46328825028900a600a827100061c3403c807d25fa3e7423b8178804b007c00c8195004a08340ef828b01b1007e010801925de008c016800300725cbc024805f00d6190c00f8029037e098c12c833e80d700844a5800280bf00840ca80030002012e35984c7132900e6011802d0072012601081970006012c024823a8097008497780032e5e00642f38021032a065c03580d90672000c243828f132a148c3218681242501262b281fc80730084025800300724fcc11d40398042012c97780032e5e1a0c00c8195005a000432184c9098e09ec4ca80690d02076401c862f24260122025c02100320654011802d070a000c322848d0dfa265411d81c102ae059c14d86bf00da091c0eb83c30002037431684c9002a29e4018841d011a012c5ef827111562faa02bd2af00ab115c06c402380061beca7095e326be008400192ab24e20cb40e8801b004601541e983d70d060f2408a4055800649c419992ab03a21b4c19a832d064a00940e0402d800600b4955927103a20ccc192807700c5010e0f697d4806b00840388058805b00b41b3836500690106010911321fa434c88a8603001900f60e981ad03b6142c023812301521e34422803d223e524488c403d824602a43c688450f2a225c001870d303e4c5c11a80f0806b008400180010326132426380690a8900b6136805f005a01dc12d825f04ba00d201cc53b0b8e04a201ac02106760ccc1978193041e00049778003038a00d415283c10d065cbc9ca82a30d7a1acc32281f9002a132453c8039083a00c40d1812880730004264801501ba4bbc001870d05d21fbc96d865f02ba01e4645882518c900d6010800306760ccc1978193041e071400080dd2d1e0a74bde8645047607e400a84c914f200c420e804b04f100c6010800101ba4bbc001870d054e048c1cc92fd0db500b61af814300ee017a001c0030492050c217803106be1f9c36e805f00aa01da001c0350002037c0018015005a107401c85e1150d00d601a800101be000c00a802d083a03749778057008500d600080df00060054016841d007200d4018826d2a8a1e543c887f325be0104bea82e905ce0a948a682c526a65604a70863f0079010600080df00060054016803104da01ec116402d8072000406f8003002a0374977803104da0a9c09193190f224b7c01690fb27c64bbc00080df01ba0a9c00a812326321e5444b9103303e041a016c0390002037c06e82a70006) (q (ReplayFast.packedGroup 5 0x3f8a027c00100424812025c0010042445a024c001004239e2023c00516990116977802100024762021c00123f10106977800123c900fe00282e4807b0014174403b8002443a01ac0011fb500ce00091508063000401091ec805700047d4401d80024592009d2ef00024522008c02100024562007c0011fdd002697780011fa1001e00380210002002422d8015045a003c9018e971d3644840308090800f0004010800f0012116c00a822d08ee016c05285e7000e480c4d8818d0f1a1e44456883525be20b426e8349013a092a004c00123ee0004004920d000207640488001004238b4007985303b6142c9018001001e08b48908001000a15242578437013e1774aa2878d108a530c2d9812f0cce2472004c00103f2448404a8008801f003c977800101ba478c890816b15660a148fb400f80023fb2006d5ef0f2220b496f803308ee0d240459411053e465a002c01100ca0034002809503f10016000801100ca00144df8fed00020044032800d061e0014097800b25de00cc00795430f224b7c416801d0026478a00ec00123ed004e019804304aa0d2414f9410801f000401080052405003600080050016004403289bf25de09d4004c001137e3fb400092ef23c6000400581d9012200242ee80332a861e348b18001086e076404881db0a1604bc0058271001a0004906400d908a152404f94c3095e01d2004c0010042480a002c02100020044097841500ca002c9778031258a1e5444b8013001a00d4004800523b245648b99204800b00040ec8091025e002c962878d108a1e5445187db056200cc97785dd0a9214340af84dd22ca47943018287000a003c09b82fd009e4322004c021000200440058031002601940068035025e4b143ca87db05624bbc8e891ed22a200243019565026e07a400288c309ba0bf402790b6801b0004097800b2b0202542fd81f9001a47e2009c001005604bc0058031258a1e4c928879125be1e34918803325de0044032805b08ee004c8a4801d2f0e020200ec02100020044032830f009a4bbc8ec813703ea07a4b8190b12b725d1ca9f401380420004008803125de002c015847723b2063472f8439006604bc962878d013e016c178879324a21e4496f92310f2a1f6c15880650826105420d8271045207d40f4801d0076004c10082032b7203f4858881103324d741bb96f306e656b40668a3a807700cc00880ab0456089c35785ff0eed00ae0108001025e002c01892c50f2649443c892df0f1a0ac4019809f25de00440328413083600ac21c805b27c60bc4041945504da09bc09c81f503de5cfc8a491591bea57548cb86010bfa0074c62402b8056) (ReplayFast.packedGroup 4 0x191c13f903c801f005c0ec816b001e00b40068007054e008c014809f258a10dc46f400f801a001c00c8027000e00443e2878f258a003a008c011004f001c15582af056201cc0d881db0a3614840e7800300fa00ac06e934b00b9004600680070022003c00cc0dd00ba4d2c132400f83b20034003800f005a191c97b8027000500460ec800d000e4b140c687950fe600fc16281d3035a01942ee802c801b01140068007002e00c4029806f258a0ac40ed804f0f2a191c44b87f300e2197c01f80110e1a0b140ec851b062a0062022c045001a001c06e8281016a00c400882710c0607fc0fc863714d500360228007009211dc22d80150096492c033803700a6004401682b1001a0bf4187800300ea01e41b6806d03d601a2033c2810021012600380490502011423b845b002a492c0084049808a116c00a8477000e12a402d804900a64b1415895d50f1a1e443ba86ad106a20b42fe812b00cd007e0c9801e805f064c06840198032064c0174005800a05ea010c02104d50006010800101fd01fe0108193132901f600c823c80f7064c1114079800a0e9a03bc193024d01d601081d480e30014470406d800a58c2035c005075501a601081aa80cb00140fd406380023a8202fc19301b101660028c6a80af00145544055800a2712029c0210002))) (q (ReplayFast.packedGroup 3 0x6448dd804700d601a41b681eb005a0004020806300c200a200cc42f2e7e003c00a8007002e4b143ca87f3056209b401e4017800e0a04108800f002a00341538009006a11dc00b8265070a0c3c54c8057115600bc55e4017800e0a040078035001211dc02d8037002e09b414180f3010a17ec3c2882b2822137400f95810031007e02681b3085e4abc187801f00be0f2c4754017802e1854010973f085d008600382810012003c01a8477001a131c03f80592e7e644a00bc0070502003c01a800908ee005cb9f80198042031c02c4017809a10bc18782432c0e186c1e5847f007100460078015000e4b143ca8897001a) (q (ReplayFast.packedGroup 2 0x4a2680110039000e000800f002a001c001802b00124ffc01a40038006003c00a800d000e037413282bf269601440bb801b00f60ca403b87e701920012001c0230002003c00a8007007600940dd80288003052400c800f002a001c00b92c50f2a206c44b878d0562027c140800d3226000c063903d00aa) (ReplayFast.packedGroup 1 0x16001c00780150002000c96287950fe600140388012800b003c00a800700064b143ca889700020014019917300850016001800f002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41315 : (runProg 6 (evenMask 217) (s41315,get4 s41315 0) p41315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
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
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4729 := (m.poolC true [61, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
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
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h74 h80 h85 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2904 104) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R Z7066 u119 119),(R u1 Z3 1)⟩,⟨Z830,Z4668,(R (R Z7840 u118 118) u119 119),Z830⟩,⟨(R u91 Z1591 91),Z5496,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2558,(R Z6455 u88 88),Z2558,Z2558⟩⟩,⟨⟨(R Z162 u8 8),Z3783,(R Z7308 u88 88),(R Z162 u8 8)⟩,⟨Z1029,(R Z4810 u8 8),Z1029,Z1029⟩,⟨(R u37 Z1885 37),Z5735,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2932 121),(R Z6681 u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4024 u8 8),(R (R Z7450 u80 80) u118 118),(R u74 Z496 74)⟩,⟨Z1329,Z4988,Z1329,Z1329⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6020 u118 118),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z3138 121),Z6796,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z674,Z4380,(R Z7654 u88 88),Z674⟩,⟨(R u85 Z1493 85),Z5260,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2350 u38 38),(R Z6234 u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3341,(R Z6930 u119 119),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3615,Z7090,(R u65 Z23 65)⟩,⟨Z898,(R Z4733 u8 8),Z898,Z898⟩,⟨Z1629,(R Z5544 u100 100),Z1629,Z1629⟩,⟨Z2610,Z6493,Z2610,Z2610⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3823,(R Z7350 u118 118),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4839 u8 8) u100 100),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z5772 u100 100),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u57 Z2948 57),(R (R Z6711 u119 119) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4100,(R (R (R Z7487 u80 80) u118 118) u128 128),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),Z5073,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2205 108),(R Z6055 u88 88),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3180,Z6830,Z3180,Z3180⟩⟩,⟨⟨Z707,Z4464,Z7691,Z707⟩,⟨Z1515,Z5327,Z1515,Z1515⟩,⟨Z2380,(R (R Z6304 u80 80) u88 88),Z2380,Z2380⟩,⟨Z3388,Z6953,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3656,(R Z7126 u119 119),(R u74 (R u65 Z63 65) 74)⟩,⟨Z930,(R Z4759 u8 8),Z930,Z930⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5635,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 (R u116 Z2691 116) 120),Z6534,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨(R Z321 u8 8),Z3863,(R Z7390 u119 119),(R Z321 u8 8)⟩,⟨Z1138,(R (R Z4867 u8 8) u100 100),Z1138,Z1138⟩,⟨(R u120 (R u104 Z2047 104) 120),Z5852,(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,⟨(R u121 Z2980 121),Z6734,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4188,Z7525,(R (R Z588 u10 10) u44 44)⟩,⟨Z1394,Z5129,Z1394,Z1394⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z6096 u119 119),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3231,(R Z6855 u128 128),Z3231,Z3231⟩⟩,⟨⟨Z739,Z4536,(R Z7726 u128 128),Z739⟩,⟨Z1535,Z5372,Z1535,Z1535⟩,⟨Z2415,(R (R Z6341 u80 80) u119 119),Z2415,Z2415⟩,⟨Z3463,(R Z6989 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R Z7164 u118 118),(R u1 Z101 1)⟩,⟨(R u91 Z973 91),(R Z4785 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1775,Z5706,Z1775,Z1775⟩,⟨(R Z2778 u38 38),(R Z6568 u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u104 Z392 104),Z3890,(R (R Z7425 u80 80) u88 88),(R u104 Z392 104)⟩,⟨(R Z1222 u8 8),(R Z4893 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2134,(R Z5984 u88 88),Z2134,Z2134⟩,⟨(R (R Z3077 u44 44) u52 52),Z6774,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z639,Z4288,(R (R Z7564 u118 118) u119 119),Z639⟩,⟨(R u91 Z1426 91),Z5165,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2311 101),Z6126,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3277,Z6891,Z3277,Z3277⟩⟩,⟨⟨(R Z775 u80 80),Z4592,(R (R Z7766 u118 118) u119 119),(R Z775 u80 80)⟩,⟨Z1551,Z5448,Z1551,Z1551⟩,⟨Z2451,Z6378,Z2451,Z2451⟩,⟨Z3508,(R Z7025 u119 119),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R Z7071 u80 80),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4676,(R (R Z7847 u118 118) u128 128),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1598 91),Z5509,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2563 u52 52),(R Z6470 u88 88),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3789,(R Z7319 u128 128),(R Z167 u8 8)⟩,⟨(R Z1036 u88 88),(R Z4814 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1890 101),Z5741,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2936 121),(R Z6685 u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4043 u8 8),(R Z7456 u80 80),(R u74 Z501 74)⟩,⟨(R u74 Z1345 74),(R Z5020 u100 100),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2162 74),(R Z6026 u128 128),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z3150 121),(R Z6803 u118 118),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z681,Z4412,(R (R Z7659 u88 88) u128 128),Z681⟩,⟨Z1502,Z5266,Z1502,Z1502⟩,⟨(R Z2355 u38 38),(R Z6246 u88 88),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3355,(R Z6935 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7107 u88 88),(R u65 Z31 65)⟩,⟨Z905,(R Z4738 u8 8),Z905,Z905⟩,⟨(R (R Z1653 u80 80) u88 88),Z5571,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2619 u52 52),Z6514,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3833,Z7356,(R (R Z270 u8 8) u38 38)⟩,⟨Z1107,(R (R Z4849 u8 8) u100 100),Z1107,Z1107⟩,⟨(R u37 Z1969 37),(R Z5786 u100 100),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2952 57),Z6717,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4124,(R Z7503 u88 88),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),Z5082,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2252 108),Z6066,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3184,(R Z6837 u119 119),Z3184,Z3184⟩⟩,⟨⟨Z717,Z4480,(R Z7696 u128 128),Z717⟩,⟨Z1523,Z5338,Z1523,Z1523⟩,⟨Z2389,(R Z6310 u80 80),Z2389,Z2389⟩,⟨Z3433,(R Z6958 u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,Z7132,(R u65 Z67 65)⟩,⟨Z934,(R Z4766 u8 8),Z934,Z934⟩,⟨Z1726,Z5650,Z1726,Z1726⟩,⟨(R u37 Z2706 37),Z6551,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z326,Z3873,(R (R Z7397 u119 119) u128 128),Z326⟩,⟨Z1155,(R Z4874 u8 8),Z1155,Z1155⟩,⟨(R u120 (R u104 Z2057 104) 120),(R Z5946 u119 119),(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6742,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4220,(R Z7530 u128 128),(R u74 Z593 74)⟩,⟨(R u27 Z1398 27),Z5142,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2278 37),Z6106,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3253,(R Z6873 u128 128),Z3253,Z3253⟩⟩,⟨⟨Z750,Z4552,Z7735,Z750⟩,⟨Z1539,Z5383,Z1539,Z1539⟩,⟨Z2424,(R (R Z6345 u80 80) u128 128),Z2424,Z2424⟩,⟨Z3473,Z6995,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3747,(R (R Z7171 u118 118) u128 128),(R u65 Z118 65)⟩,⟨(R u91 Z982 91),(R Z4792 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1789,(R Z5714 u100 100),Z1789,Z1789⟩,⟨Z2824,(R Z6594 u119 119),Z2824,Z2824⟩⟩,⟨⟨(R u1 Z421 1),Z3950,(R (R (R Z7432 u80 80) u88 88) u119 119),(R u1 Z421 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4903 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2141 u10 10) u44 44),Z5991,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z3105,(R Z6779 u80 80),Z3105,Z3105⟩⟩,⟨⟨Z644,Z4312,(R Z7634 u88 88),Z644⟩,⟨(R u91 Z1430 91),Z5176,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2320 101),Z6134,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3288 u56 56),(R Z6898 u118 118),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z783,Z4616,(R Z7784 u118 118),Z783⟩,⟨(R u27 Z1559 27),Z5458,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6384,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3515,(R Z7030 u128 128),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R Z7077 u80 80),(R u1 Z13 1)⟩,⟨Z883,Z4700,Z883,Z883⟩,⟨Z1609,Z5521,Z1609,Z1609⟩,⟨Z2577,(R (R Z6484 u88 88) u118 118),Z2577,Z2577⟩⟩,⟨⟨Z179,Z3811,(R Z7337 u88 88),Z179⟩,⟨(R u85 Z1073 85),(R Z4820 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1895 101),Z5746,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2940 121),(R (R Z6701 u118 118) u119 119),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4060,(R Z7474 u80 80),(R u74 Z508 74)⟩,⟨Z1351,Z5054,Z1351,Z1351⟩,⟨(R Z2191 u44 44),Z6038,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3161,(R Z6819 u88 88),Z3161,Z3161⟩⟩,⟨⟨Z691,Z4428,(R (R Z7677 u88 88) u128 128),Z691⟩,⟨Z1506,Z5295,Z1506,Z1506⟩,⟨Z2367,(R Z6282 u118 118),Z2367,Z2367⟩,⟨Z3375,(R Z6941 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R Z7113 u88 88),Z35⟩,⟨Z910,(R Z4749 u8 8),Z910,Z910⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5585,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u120 (R u116 Z2674 116) 120),(R Z6523 u118 118),(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩⟩,⟨⟨Z287,Z3840,(R Z7361 u128 128),Z287⟩,⟨Z1111,(R Z4853 u8 8),Z1111,Z1111⟩,⟨(R u37 Z1973 37),Z5800,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2956 57),Z6722,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4148,(R (R Z7510 u88 88) u119 119),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),Z5095,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2259 108),Z6082,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R (R Z3206 u118 118) u128 128),Z6843,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z726,Z4504,(R Z7703 u119 119),Z726⟩,⟨Z1527,Z5350,Z1527,Z1527⟩,⟨Z2401,(R Z6325 u80 80),Z2401,Z2401⟩,⟨Z3441,(R Z6976 u88 88),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7140,(R u65 Z71 65)⟩,⟨(R u27 Z945 27),(R Z4770 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1759 u100 100),Z5660,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6559 u118 118),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z343,Z3879,(R Z7402 u80 80),Z343⟩,⟨Z1167,(R Z4882 u8 8),Z1167,Z1167⟩,⟨Z2086,Z5966,Z2086,Z2086⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6747 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4244,(R Z7538 u128 128),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1402 27),(R Z5148 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2287 37),(R Z6112 u80 80),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R (R Z3262 u119 119) u128 128),(R (R Z6881 u118 118) u119 119),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨Z765,(R Z4564 u100 100),(R Z7740 u128 128),Z765⟩,⟨Z1543,Z5401,Z1543,Z1543⟩,⟨Z2431,(R Z6354 u88 88),Z2431,Z2431⟩,⟨Z3486,(R Z7000 u128 128),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3754,(R Z7296 u80 80),(R u65 Z129 65)⟩,⟨Z1001,(R Z4798 u8 8),Z1001,Z1001⟩,⟨(R Z1814 u100 100),Z5722,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2830 u56 56),(R Z6664 u118 118),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z3992 u8 8),(R Z7438 u80 80),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4930,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6005,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z3112 57),(R Z6784 u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z660,(R Z4332 u100 100),(R (R Z7641 u88 88) u119 119),Z660⟩,⟨Z1470,Z5191,Z1470,Z1470⟩,⟨Z2330,(R Z6157 u118 118),Z2330,Z2330⟩,⟨Z3319,Z6918,Z3319,Z3319⟩⟩,⟨⟨Z790,Z4628,(R Z7789 u119 119),Z790⟩,⟨(R u27 Z1566 27),(R Z5466 u100 100),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2497 57),(R Z6394 u119 119),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3547,(R Z7053 u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3602,(R Z7083 u88 88),(R u1 Z18 1)⟩,⟨Z892,Z4728,Z892,Z892⟩,⟨Z1622,Z5535,Z1622,Z1622⟩,⟨Z2587,(R (R Z6489 u88 88) u128 128),Z2587,Z2587⟩⟩,⟨⟨(R Z191 u100 100),Z3817,(R (R Z7342 u88 88) u128 128),(R Z191 u100 100)⟩,⟨(R u85 Z1086 85),(R (R Z4828 u8 8) u100 100),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u101 Z1901 101),(R Z5760 u100 100),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2944 121),(R (R Z6706 u118 118) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4080,(R (R Z7480 u80 80) u118 118),(R u27 Z518 27)⟩,⟨(R u27 Z1363 27),Z5065,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2197 108),Z6046,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3173,(R (R Z6826 u88 88) u118 118),Z3173,Z3173⟩⟩,⟨⟨(R u74 Z703 74),Z4444,(R (R (R Z7685 u88 88) u118 118) u119 119),(R u74 Z703 74)⟩,⟨Z1511,Z5310,Z1511,Z1511⟩,⟨Z2376,(R Z6290 u128 128),Z2376,Z2376⟩,⟨Z3382,(R Z6947 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z7118,(R u1 Z41 1)⟩,⟨Z922,(R Z4753 u8 8),Z922,Z922⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5606,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2682 116),(R Z6529 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3859,(R Z7385 u118 118),(R Z296 u69 69)⟩,⟨Z1115,(R Z4858 u8 8),Z1115,Z1115⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5822,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2976 121),(R Z6729 u119 119),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z570,Z4168,Z7517,Z570⟩,⟨(R u91 Z1390 91),Z5100,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2268 108),(R Z6092 u118 118),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3211,Z6850,Z3211,Z3211⟩⟩,⟨⟨Z731,Z4520,(R Z7721 u119 119),Z731⟩,⟨Z1531,Z5366,Z1531,Z1531⟩,⟨Z2406,(R (R Z6337 u80 80) u118 118),Z2406,Z2406⟩,⟨Z3449,(R (R Z6981 u88 88) u128 128),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,Z7158,(R u1 Z91 1)⟩,⟨Z959,(R Z4777 u8 8),Z959,Z959⟩,⟨Z1763,Z5690,Z1763,Z1763⟩,⟨Z2771,(R Z6564 u119 119),Z2771,Z2771⟩⟩,⟨⟨(R Z352 u69 69),Z3883,(R (R Z7409 u80 80) u119 119),(R Z352 u69 69)⟩,⟨(R (R Z1199 u88 88) u119 119),(R Z4888 u8 8),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R u121 Z2106 121),(R Z5971 u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3052,Z6768,Z3052,Z3052⟩⟩,⟨⟨Z628,Z4272,(R Z7556 u128 128),Z628⟩,⟨(R u91 Z1422 91),Z5158,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2296 37),Z6116,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3270,(R Z6886 u80 80),Z3270,Z3270⟩⟩,⟨⟨(R Z771 u80 80),(R Z4581 u100 100),(R Z7758 u128 128),(R Z771 u80 80)⟩,⟨Z1547,Z5415,Z1547,Z1547⟩,⟨Z2435,Z6363,Z2435,Z2435⟩,⟨Z3493,(R Z7007 u119 119),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z149,Z3763,(R Z7302 u80 80),Z149⟩,⟨(R Z1014 u52 52),(R Z4804 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5730,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z2926 57),(R Z6669 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4012 u8 8) u100 100),(R (R Z7443 u80 80) u128 128),(R u74 Z486 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4972,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2154 108),Z6011,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z3123 57),(R (R Z6791 u80 80) u119 119),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4360,(R Z7647 u88 88),(R Z669 u69 69)⟩,⟨(R u85 Z1482 85),Z5216,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2341,(R Z6162 u119 119),Z2341,Z2341⟩,⟨Z3331,Z6923,Z3331,Z3331⟩⟩,⟨⟨(R Z799 u8 8),Z4652,(R (R Z7796 u119 119) u128 128),(R Z799 u8 8)⟩,⟨(R u91 Z1584 91),Z5488,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2537,(R Z6450 u88 88),Z2537,Z2537⟩,⟨Z3564,Z7058,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7067 u128 128),(R u1 Z5 1)⟩,⟨(R u1 Z833 1),Z4669,(R (R Z7841 u118 118) u128 128),(R u1 Z833 1)⟩,⟨(R u91 Z1592 91),Z5506,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2560,(R Z6456 u88 88),Z2560,Z2560⟩⟩,⟨⟨(R Z163 u8 8),Z3784,Z7314,(R Z163 u8 8)⟩,⟨(R u116 Z1030 116),(R Z4811 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1886 37),Z5736,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u121 Z2933 121),(R Z6682 u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4028 u8 8),(R (R Z7451 u80 80) u119 119),(R u74 Z497 74)⟩,⟨(R Z1330 u10 10),Z5005,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6021 u119 119),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z3142 121),Z6797,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z675,(R Z4384 u100 100),(R Z7655 u88 88),Z675⟩,⟨Z1496,Z5261,Z1496,Z1496⟩,⟨(R Z2351 u38 38),(R Z6236 u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3351,(R Z6931 u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3616,(R Z7092 u118 118),(R u65 Z25 65)⟩,⟨Z901,(R Z4735 u8 8),Z901,Z901⟩,⟨Z1630,(R Z5550 u100 100),Z1630,Z1630⟩,⟨Z2613,Z6494,Z2613,Z2613⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3824,(R Z7351 u119 119),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4840 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1936 101),(R Z5773 u100 100),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2949 57),Z6713,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4112,(R (R (R Z7488 u80 80) u119 119) u128 128),(R u91 Z541 91)⟩,⟨(R u91 Z1378 91),Z5077,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2214,Z6058,Z2214,Z2214⟩,⟨Z3181,Z6833,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z714 74),Z4468,Z7692,(R u74 Z714 74)⟩,⟨Z1516,Z5329,Z1516,Z1516⟩,⟨Z2381,(R Z6306 u80 80),Z2381,Z2381⟩,⟨Z3390,Z6954,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R Z7127 u128 128),(R u65 Z64 65)⟩,⟨Z931,(R Z4761 u8 8),Z931,Z931⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5636,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6545,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3864,(R Z7391 u128 128),(R Z322 u8 8)⟩,⟨(R (R Z1147 u88 88) u118 118),(R Z4869 u8 8),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5862,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u121 Z2981 121),(R Z6736 u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4204,Z7526,(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1395 27),(R Z5138 u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z6098 u128 128),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3233,Z6869,Z3233,Z3233⟩⟩,⟨⟨Z742,Z4544,(R (R Z7730 u118 118) u119 119),Z742⟩,⟨Z1536,(R Z5375 u100 100),Z1536,Z1536⟩,⟨Z2418,(R (R Z6342 u80 80) u119 119),Z2418,Z2418⟩,⟨Z3469,(R Z6990 u119 119),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3742,(R Z7165 u119 119),(R u65 Z115 65)⟩,⟨(R u91 Z977 91),(R Z4787 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1786,(R Z5708 u100 100),Z1786,Z1786⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6590 u118 118),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3891,(R (R Z7428 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4896 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2138 u44 44),Z5986,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z6776 u118 118),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z640,Z4292,(R (R Z7565 u118 118) u128 128),Z640⟩,⟨(R u91 Z1427 91),Z5171,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2313 101),Z6127,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3280,Z6892,Z3280,Z3280⟩⟩,⟨⟨Z778,Z4596,(R (R Z7767 u118 118) u128 128),Z778⟩,⟨Z1553,(R Z5454 u100 100),Z1553,Z1553⟩,⟨(R u108 Z2462 108),Z6379,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3509,(R Z7026 u128 128),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3578,(R Z7072 u80 80),(R u1 Z10 1)⟩,⟨(R u65 Z866 65),Z4684,(R (R Z7848 u119 119) u128 128),(R u65 Z866 65)⟩,⟨Z1603,Z5510,Z1603,Z1603⟩,⟨(R Z2565 u52 52),(R Z6471 u88 88),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z172,Z3791,(R Z7332 u88 88),Z172⟩,⟨(R u85 Z1069 85),(R Z4815 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1891 101),Z5742,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2937 121),(R Z6686 u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4044 u8 8),(R (R Z7458 u80 80) u118 118),(R u74 Z504 74)⟩,⟨(R u74 Z1347 74),Z5039,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2170,(R Z6028 u128 128),Z2170,Z2170⟩,⟨Z3155,(R Z6804 u119 119),Z3155,Z3155⟩⟩,⟨⟨Z685,Z4416,(R Z7673 u88 88),Z685⟩,⟨Z1503,Z5267,Z1503,Z1503⟩,⟨Z2361,(R Z6247 u88 88),Z2361,Z2361⟩,⟨Z3359,(R Z6936 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R Z7108 u88 88),(R u65 Z32 65)⟩,⟨Z906,(R Z4740 u8 8),Z906,Z906⟩,⟨(R (R Z1654 u88 88) u128 128),Z5578,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2623 116),Z6516,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3835,Z7357,(R (R Z271 u8 8) u38 38)⟩,⟨Z1108,(R Z4850 u8 8),Z1108,Z1108⟩,⟨(R u37 Z1970 37),(R Z5787 u100 100),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2953 57),(R Z6719 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4136,(R Z7506 u88 88),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),Z5086,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2253 108),Z6068,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3194,(R Z6838 u128 128),Z3194,Z3194⟩⟩,⟨⟨(R Z721 u80 80),Z4488,Z7699,(R Z721 u80 80)⟩,⟨Z1524,Z5339,Z1524,Z1524⟩,⟨Z2390,(R Z6311 u80 80),Z2390,Z2390⟩,⟨Z3434,(R Z6971 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R Z7134 u118 118),(R u65 Z68 65)⟩,⟨Z935,(R Z4767 u8 8),Z935,Z935⟩,⟨(R Z1734 u38 38),Z5651,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 Z2708 37),Z6552,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z331,Z3874,(R (R Z7399 u80 80) u88 88),Z331⟩,⟨Z1156,(R Z4875 u8 8),Z1156,Z1156⟩,⟨(R u104 (R Z2059 u100 100) 104),Z5954,(R u104 (R Z2059 u100 100) 104),(R u104 (R Z2059 u100 100) 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6743,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4224,Z7533,(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1399 27),Z5145,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2281 37),(R Z6109 u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z6875 u118 118),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z761,(R Z4556 u100 100),Z7736,Z761⟩,⟨Z1540,Z5388,Z1540,Z1540⟩,⟨Z2427,(R (R Z6346 u80 80) u128 128),Z2427,Z2427⟩,⟨Z3475,Z6996,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3749,(R (R Z7172 u119 119) u128 128),(R u65 Z125 65)⟩,⟨Z985,(R Z4793 u8 8),Z985,Z985⟩,⟨Z1791,(R Z5715 u100 100),Z1791,Z1791⟩,⟨(R Z2827 u56 56),(R Z6596 u119 119),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3976 u8 8),(R (R (R Z7433 u80 80) u88 88) u128 128),(R u1 Z424 1)⟩,⟨Z1254,Z4904,Z1254,Z1254⟩,⟨(R (R Z2143 u10 10) u44 44),Z5992,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z3106 57),(R (R Z6781 u80 80) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z645,Z4320,(R Z7637 u88 88),Z645⟩,⟨Z1446,Z5177,Z1446,Z1446⟩,⟨(R u101 Z2322 101),Z6146,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3289 u56 56),(R Z6899 u119 119),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z784,Z4617,(R Z7785 u119 119),Z784⟩,⟨(R u27 Z1560 27),Z5461,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2488,(R Z6390 u118 118),Z2488,Z2488⟩,⟨Z3538,(R (R Z7034 u118 118) u119 119),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R (R Z7079 u80 80) u118 118),(R u1 Z15 1)⟩,⟨Z884,Z4704,Z884,Z884⟩,⟨Z1614,Z5529,Z1614,Z1614⟩,⟨(R u116 Z2581 116),(R (R Z6485 u88 88) u119 119),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z184,Z3813,(R Z7338 u88 88),Z184⟩,⟨(R u85 Z1075 85),(R Z4821 u8 8),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u101 Z1896 101),Z5750,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2941 121),(R (R Z6702 u118 118) u119 119),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4064,(R (R Z7476 u80 80) u118 118),(R u74 Z509 74)⟩,⟨(R u74 Z1352 74),Z5055,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2193 u44 44),Z6040,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3166,(R Z6820 u88 88),Z3166,Z3166⟩⟩,⟨⟨(R Z694 u10 10),(R Z4432 u100 100),(R (R Z7679 u88 88) u118 118),(R Z694 u10 10)⟩,⟨Z1507,Z5296,Z1507,Z1507⟩,⟨Z2368,(R Z6284 u118 118),Z2368,Z2368⟩,⟨Z3376,(R (R Z6943 u80 80) u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R (R Z7115 u88 88) u118 118),(R u1 Z36 1)⟩,⟨Z918,(R Z4750 u8 8),Z918,Z918⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5591,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2677 116),(R Z6524 u118 118),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z290,Z3841,(R Z7367 u118 118),Z290⟩,⟨Z1112,(R Z4854 u8 8),Z1112,Z1112⟩,⟨(R u37 Z1974 37),Z5801,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2973 121),Z6725,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4152 u100 100),(R (R Z7511 u88 88) u128 128),(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),Z5096,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2261 108),Z6084,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R (R Z3208 u118 118) u128 128),(R Z6845 u118 118),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z727,Z4508,(R Z7704 u128 128),Z727⟩,⟨Z1528,Z5352,Z1528,Z1528⟩,⟨Z2403,(R Z6326 u80 80),Z2403,Z2403⟩,⟨Z3443,(R Z6977 u88 88),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3712,(R Z7142 u118 118),Z88⟩,⟨(R u27 Z947 27),(R Z4773 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R Z1760 u100 100),Z5662,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6560 u118 118),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z348 u69 69),Z3880,(R Z7405 u80 80),(R Z348 u69 69)⟩,⟨(R Z1170 u21 21),(R Z4883 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2093 121),Z5968,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6764 u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4248,Z7552,(R u108 Z611 108)⟩,⟨(R u27 Z1403 27),(R Z5150 u100 100),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2290 37),Z6113,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3265,(R (R Z6882 u118 118) u128 128),Z3265,Z3265⟩⟩,⟨⟨Z766,(R Z4568 u100 100),Z7754,Z766⟩,⟨Z1544,Z5402,Z1544,Z1544⟩,⟨Z2432,Z6358,Z2432,Z2432⟩,⟨Z3488,Z7003,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3755,(R Z7297 u80 80),(R u65 Z130 65)⟩,⟨Z1006,(R Z4801 u8 8),Z1006,Z1006⟩,⟨(R Z1815 u100 100),Z5723,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2831 u56 56),(R Z6665 u119 119),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z3995 u8 8),(R Z7439 u80 80),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4959,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2148,Z6006,Z2148,Z2148⟩,⟨(R u57 Z3116 57),(R Z6787 u80 80),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4336,(R (R Z7642 u88 88) u128 128),(R Z665 u69 69)⟩,⟨(R Z1473 u21 21),Z5192,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2332,(R Z6158 u118 118),Z2332,Z2332⟩,⟨Z3321,(R Z6920 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z793,Z4640,(R Z7790 u128 128),Z793⟩,⟨(R u27 Z1570 27),(R Z5472 u100 100),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2499 57),(R Z6398 u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3550,Z7054,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3603,Z7084,(R u65 Z19 65)⟩,⟨Z894,Z4729,Z894,Z894⟩,⟨Z1623,Z5537,Z1623,Z1623⟩,⟨(R Z2592 u118 118),(R (R Z6490 u88 88) u128 128),(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R Z192 u100 100),Z3818,Z7343,(R Z192 u100 100)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4832 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5767 u100 100),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2945 121),(R (R Z6707 u118 118) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4084 u100 100),(R (R Z7481 u80 80) u119 119),(R u27 Z522 27)⟩,⟨(R u27 Z1365 27),Z5066,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2198 108),Z6048,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3174,(R (R Z6827 u88 88) u119 119),Z3174,Z3174⟩⟩,⟨⟨(R u74 Z704 74),Z4448,(R (R (R Z7686 u88 88) u118 118) u128 128),(R u74 Z704 74)⟩,⟨Z1512,Z5311,Z1512,Z1512⟩,⟨Z2377,(R Z6292 u128 128),Z2377,Z2377⟩,⟨Z3384,Z6948,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z7122,(R u1 Z42 1)⟩,⟨Z924,(R Z4756 u8 8),Z924,Z924⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5607,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u120 (R u116 Z2684 116) 120),(R Z6530 u128 128),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨(R Z297 u69 69),Z3860,(R Z7386 u119 119),(R Z297 u69 69)⟩,⟨(R u85 Z1126 85),(R (R Z4861 u8 8) u100 100),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1995 101),Z5841,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2977 121),(R Z6730 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z582,Z4172,(R Z7519 u118 118),Z582⟩,⟨(R u91 Z1391 91),Z5101,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z6093 u119 119),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3219,Z6851,Z3219,Z3219⟩⟩,⟨⟨Z732,Z4524,(R Z7722 u128 128),Z732⟩,⟨Z1532,Z5368,Z1532,Z1532⟩,⟨Z2407,(R (R Z6338 u80 80) u118 118),Z2407,Z2407⟩,⟨Z3452,Z6982,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,(R Z7160 u118 118),(R u1 Z92 1)⟩,⟨(R u91 Z964 91),(R Z4778 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1765,Z5691,Z1765,Z1765⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6565 u128 128),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z380,Z3886,(R (R Z7410 u80 80) u128 128),Z380⟩,⟨Z1202,(R Z4889 u8 8),Z1202,Z1202⟩,⟨Z2112,(R Z5972 u80 80),Z2112,Z2112⟩,⟨(R (R Z3073 u44 44) u52 52),Z6769,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z630,(R Z4276 u100 100),(R Z7558 u118 118),Z630⟩,⟨(R u91 Z1423 91),Z5159,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2304 101),(R Z6122 u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3271,Z6887,Z3271,Z3271⟩⟩,⟨⟨(R Z772 u80 80),(R Z4584 u100 100),(R Z7760 u118 118),(R Z772 u80 80)⟩,⟨Z1548,Z5416,Z1548,Z1548⟩,⟨Z2438,Z6364,Z2438,Z2438⟩,⟨Z3495,(R Z7008 u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z151,Z3775,(R (R Z7304 u80 80) u118 118),Z151⟩,⟨Z1018,(R Z4805 u8 8),Z1018,Z1018⟩,⟨(R u37 Z1879 37),Z5731,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2929 57),(R Z6670 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4016 u8 8),(R Z7444 u80 80),(R u74 Z488 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4976,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2155 108),(R Z6017 u118 118),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z3132 121),(R (R Z6792 u80 80) u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4364,(R (R Z7649 u88 88) u118 118),(R Z670 u69 69)⟩,⟨Z1483,Z5220,Z1483,Z1483⟩,⟨Z2342,(R Z6164 u119 119),Z2342,Z2342⟩,⟨Z3333,Z6926,Z3333,Z3333⟩⟩,⟨⟨(R Z801 u8 8),Z4656,(R Z7834 u118 118),(R Z801 u8 8)⟩,⟨(R u91 Z1585 91),Z5491,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,(R Z6452 u88 88),Z2541,Z2541⟩,⟨Z3566,Z7062,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R Z7068 u80 80),(R u1 Z6 1)⟩,⟨(R Z852 u21 21),Z4671,(R (R Z7842 u119 119) u128 128),(R Z852 u21 21)⟩,⟨(R u91 Z1596 91),Z5507,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2561,(R Z6458 u88 88),Z2561,Z2561⟩⟩,⟨⟨(R Z164 u8 8),Z3786,(R Z7317 u118 118),(R Z164 u8 8)⟩,⟨(R u116 Z1031 116),(R Z4812 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5737,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2934 121),(R Z6683 u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4032 u8 8),(R (R Z7452 u80 80) u128 128),(R u74 Z498 74)⟩,⟨(R Z1331 u10 10),Z5010,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2160,(R Z6022 u119 119),Z2160,Z2160⟩,⟨(R u121 Z3143 121),Z6800,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z679,Z4396,(R (R Z7657 u88 88) u118 118),Z679⟩,⟨Z1500,Z5262,Z1500,Z1500⟩,⟨(R Z2353 u38 38),Z6238,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3352,(R Z6932 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R Z7093 u119 119),(R u65 Z26 65)⟩,⟨Z903,(R Z4736 u8 8),Z903,Z903⟩,⟨Z1631,Z5569,Z1631,Z1631⟩,⟨(R Z2616 u52 52),Z6495,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z247,Z3825,(R Z7352 u128 128),Z247⟩,⟨Z1095,(R Z4843 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1938 101),(R Z5778 u100 100),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2950 57),Z6715,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4116,(R Z7501 u88 88),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),Z5079,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2222,Z6062,Z2222,Z2222⟩,⟨Z3182,Z6834,Z3182,Z3182⟩⟩,⟨⟨(R u74 Z715 74),Z4472,(R Z7694 u118 118),(R u74 Z715 74)⟩,⟨Z1518,Z5333,Z1518,Z1518⟩,⟨Z2382,(R Z6308 u80 80),Z2382,Z2382⟩,⟨Z3408,(R Z6956 u118 118),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,Z7128,(R u65 Z65 65)⟩,⟨Z932,(R Z4762 u8 8),Z932,Z932⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5637,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2700,Z6547,Z2700,Z2700⟩⟩,⟨⟨(R Z323 u8 8),Z3866,(R (R Z7395 u118 118) u119 119),(R Z323 u8 8)⟩,⟨Z1148,(R Z4870 u8 8),Z1148,Z1148⟩,⟨(R u104 Z2052 104),Z5872,(R u104 Z2052 104),(R u104 Z2052 104)⟩,⟨(R u121 Z2982 121),Z6737,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4208,(R Z7528 u118 118),(R Z590 u44 44)⟩,⟨(R u27 Z1396 27),Z5139,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z6100 u128 128),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3234,(R Z6871 u118 118),Z3234,Z3234⟩⟩,⟨⟨Z744,Z4547,(R (R Z7731 u118 118) u128 128),Z744⟩,⟨Z1537,(R Z5376 u100 100),Z1537,Z1537⟩,⟨Z2420,(R (R Z6343 u80 80) u119 119),Z2420,Z2420⟩,⟨Z3470,(R Z6991 u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3743,(R Z7166 u128 128),(R u65 Z116 65)⟩,⟨(R u91 Z979 91),(R Z4788 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1787,(R Z5710 u100 100),Z1787,Z1787⟩,⟨Z2817,(R Z6591 u118 118),Z2817,Z2817⟩⟩,⟨⟨Z406,Z3892,(R (R Z7429 u80 80) u88 88),Z406⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4901 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2139 u10 10) u44 44),Z5989,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u108 Z3094 108),(R Z6777 u119 119),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z642,Z4304,(R (R Z7566 u119 119) u128 128),Z642⟩,⟨(R u91 Z1428 91),Z5172,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2316 101),Z6129,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3283,Z6895,Z3283,Z3283⟩⟩,⟨⟨Z780,Z4604,(R (R Z7768 u119 119) u128 128),Z780⟩,⟨(R u27 Z1554 27),Z5455,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u104 Z2463 104),Z6380,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3510,(R Z7028 u118 118),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3579,(R Z7073 u80 80),(R u1 Z11 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4688,(R (R (R Z7852 u118 118) u119 119) u128 128),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1606,Z5518,Z1606,Z1606⟩,⟨(R u116 Z2570 116),(R Z6472 u88 88),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z173,Z3792,(R Z7333 u88 88),Z173⟩,⟨(R u85 Z1070 85),(R (R Z4816 u8 8) u100 100),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1892 101),Z5744,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2938 121),(R Z6687 u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4048 u8 8),(R (R Z7459 u80 80) u119 119),(R u74 Z506 74)⟩,⟨Z1348,Z5040,Z1348,Z1348⟩,⟨Z2181,Z6030,Z2181,Z2181⟩,⟨Z3158,(R Z6805 u128 128),Z3158,Z3158⟩⟩,⟨⟨Z686,Z4420,(R (R Z7675 u88 88) u118 118),Z686⟩,⟨Z1504,(R Z5270 u100 100),Z1504,Z1504⟩,⟨Z2362,Z6250,Z2362,Z2362⟩,⟨Z3372,(R Z6937 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R Z7109 u88 88),(R u65 Z33 65)⟩,⟨Z908,(R Z4745 u8 8),Z908,Z908⟩,⟨(R (R Z1655 u80 80) u128 128),Z5579,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2630 116),(R Z6521 u118 118),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3837,(R Z7359 u118 118),(R Z272 u38 38)⟩,⟨Z1109,(R Z4851 u8 8),Z1109,Z1109⟩,⟨(R u37 Z1971 37),(R Z5788 u100 100),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2954 57),Z6720,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4140,(R Z7507 u88 88),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),Z5090,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2255 108),Z6078,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3203,Z6839,Z3203,Z3203⟩⟩,⟨⟨Z724,Z4492,Z7700,Z724⟩,⟨Z1525,Z5340,Z1525,Z1525⟩,⟨Z2392,(R Z6312 u80 80),Z2392,Z2392⟩,⟨Z3436,(R Z6972 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3706,(R Z7135 u119 119),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u27 Z938 27),(R Z4768 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1735 u38 38),Z5652,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2712 37),(R Z6557 u118 118),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z334,Z3875,(R Z7400 u80 80),Z334⟩,⟨Z1157,(R Z4876 u8 8),Z1157,Z1157⟩,⟨(R u57 Z2067 57),Z5956,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6745 u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4228,(R Z7536 u118 118),(R u74 Z605 74)⟩,⟨(R u27 Z1400 27),Z5146,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2284 37),(R Z6110 u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z6876 u119 119),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z763,(R Z4560 u100 100),(R Z7738 u118 118),Z763⟩,⟨Z1541,Z5397,Z1541,Z1541⟩,⟨Z2429,(R (R Z6347 u80 80) u128 128),Z2429,Z2429⟩,⟨Z3479,(R Z6998 u118 118),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3750,(R Z7293 u80 80),(R u65 Z126 65)⟩,⟨Z989,(R Z4796 u8 8),Z989,Z989⟩,⟨(R Z1812 u100 100),(R Z5716 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2828 u56 56),(R Z6598 u128 128),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R Z429 u10 10),(R Z3980 u8 8),(R Z7434 u80 80),(R Z429 u10 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4910,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2144 108),Z5993,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z3110 57),(R Z6782 u80 80),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z647,Z4324,(R Z7638 u88 88),Z647⟩,⟨Z1447,Z5181,Z1447,Z1447⟩,⟨Z2325,Z6148,Z2325,Z2325⟩,⟨(R Z3290 u56 56),(R Z6900 u128 128),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z787,Z4620,(R Z7786 u128 128),Z787⟩,⟨(R u27 Z1564 27),Z5462,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2490 57),(R Z6392 u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3545,(R (R Z7035 u118 118) u128 128),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R (R Z7080 u80 80) u119 119),(R u1 Z16 1)⟩,⟨Z885,Z4708,Z885,Z885⟩,⟨Z1620,Z5530,Z1620,Z1620⟩,⟨(R u116 Z2582 116),(R (R Z6486 u88 88) u119 119),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R Z189 u100 100),Z3814,(R (R Z7340 u88 88) u118 118),(R Z189 u100 100)⟩,⟨(R u85 Z1077 85),(R Z4825 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1898 101),Z5751,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2942 121),(R (R Z6704 u118 118) u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4068,(R (R Z7477 u80 80) u119 119),(R u74 Z510 74)⟩,⟨(R u74 Z1353 74),Z5056,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2194 u44 44),(R Z6042 u80 80),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3169,(R Z6823 u88 88),Z3169,Z3169⟩⟩,⟨⟨(R Z697 u10 10),Z4436,(R (R Z7680 u88 88) u119 119),(R Z697 u10 10)⟩,⟨Z1509,Z5297,Z1509,Z1509⟩,⟨Z2371,(R Z6285 u119 119),Z2371,Z2371⟩,⟨Z3378,(R (R Z6944 u80 80) u119 119),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R (R Z7116 u88 88) u119 119),(R u1 Z38 1)⟩,⟨Z920,(R Z4751 u8 8),Z920,Z920⟩,⟨Z1659,Z5601,Z1659,Z1659⟩,⟨(R u120 (R u116 Z2678 116) 120),(R Z6525 u119 119),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R Z294 u69 69),Z3854,(R Z7368 u119 119),(R Z294 u69 69)⟩,⟨Z1113,(R Z4856 u8 8),Z1113,Z1113⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5805,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2974 121),Z6726,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z560,Z4160,Z7512,Z560⟩,⟨(R u91 Z1388 91),Z5097,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2262 108),(R Z6089 u118 118),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R Z3209 u118 118),(R Z6846 u119 119),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z728,Z4512,Z7718,Z728⟩,⟨Z1529,Z5357,Z1529,Z1529⟩,⟨Z2404,(R Z6327 u80 80),Z2404,Z2404⟩,⟨Z3446,(R (R Z6979 u88 88) u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R Z7143 u119 119),(R u1 Z89 1)⟩,⟨(R u27 Z953 27),(R (R Z4774 u8 8) u100 100),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R Z1761 u100 100),(R Z5665 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2758,(R Z6561 u119 119),Z2758,Z2758⟩⟩,⟨⟨(R Z349 u69 69),Z3881,(R Z7406 u80 80),(R Z349 u69 69)⟩,⟨(R u85 Z1186 85),(R Z4886 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2096 121),(R Z5969 u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6765,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z618,Z4252,(R Z7554 u118 118),Z618⟩,⟨(R u27 Z1404 27),(R Z5155 u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2291 37),Z6114,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3267,(R (R Z6883 u119 119) u128 128),Z3267,Z3267⟩⟩,⟨⟨Z768,(R Z4572 u100 100),(R Z7756 u118 118),Z768⟩,⟨Z1545,Z5405,Z1545,Z1545⟩,⟨Z2433,Z6361,Z2433,Z2433⟩,⟨Z3489,Z7004,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R Z7298 u80 80),Z139⟩,⟨(R Z1011 u52 52),(R Z4802 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1817,Z5724,Z1817,Z1817⟩,⟨(R u57 Z2915 57),(R Z6666 u119 119),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4000 u8 8),(R (R Z7441 u80 80) u118 118),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4963,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2150 74),Z6007,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z3117 57),(R Z6788 u80 80),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4344,(R Z7643 u88 88),(R Z666 u69 69)⟩,⟨(R u85 Z1475 85),Z5193,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2335,(R Z6159 u118 118),Z2335,Z2335⟩,⟨Z3322,Z6921,Z3322,Z3322⟩⟩,⟨⟨Z796,Z4644,(R (R Z7794 u118 118) u119 119),Z796⟩,⟨(R u27 Z1572 27),Z5474,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2519 121),(R Z6399 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3551,(R Z7056 u88 88),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7085,(R u65 Z21 65)⟩,⟨Z896,Z4731,Z896,Z896⟩,⟨Z1626,Z5540,Z1626,Z1626⟩,⟨Z2594,(R (R Z6491 u88 88) u128 128),Z2594,Z2594⟩⟩,⟨⟨(R Z193 u100 100),Z3820,Z7347,(R Z193 u100 100)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4836 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 (R u101 Z1932 101) 104),(R Z5768 u100 100),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z2946,(R (R Z6709 u119 119) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u27 Z524 27),Z4088,(R (R Z7482 u80 80) u128 128),(R u27 Z524 27)⟩,⟨(R u27 Z1372 27),Z5067,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2201 108),(R Z6053 u88 88),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3175,(R (R Z6828 u88 88) u128 128),Z3175,Z3175⟩⟩,⟨⟨Z705,Z4452,(R (R (R Z7687 u88 88) u119 119) u128 128),Z705⟩,⟨Z1513,Z5316,Z1513,Z1513⟩,⟨Z2378,(R Z6294 u80 80),Z2378,Z2378⟩,⟨Z3385,Z6949,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,Z7123,(R u1 Z45 1)⟩,⟨Z927,(R Z4757 u8 8),Z927,Z927⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5610 u100 100),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u120 (R u116 Z2686 116) 120),(R Z6531 u128 128),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨(R Z298 u69 69),Z3861,(R Z7387 u128 128),(R Z298 u69 69)⟩,⟨(R u85 Z1127 85),(R (R Z4865 u8 8) u100 100),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1997 101),Z5850,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2978 121),Z6732,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z586 u10 10),Z4180,(R Z7520 u119 119),(R Z586 u10 10)⟩,⟨(R u91 Z1392 91),Z5104,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z6094 u119 119),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3220,(R Z6853 u118 118),Z3220,Z3220⟩⟩,⟨⟨Z733,Z4528,(R Z7724 u118 118),Z733⟩,⟨Z1533,Z5370,Z1533,Z1533⟩,⟨Z2408,(R (R Z6339 u80 80) u118 118),Z2408,Z2408⟩,⟨Z3456,Z6986,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R Z7161 u119 119),(R u1 Z99 1)⟩,⟨(R u91 Z967 91),(R Z4783 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1771,Z5696,Z1771,Z1771⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6566 u128 128),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u104 Z383 104),Z3887,(R (R Z7423 u80 80) u88 88),(R u104 Z383 104)⟩,⟨Z1206,(R Z4891 u8 8),Z1206,Z1206⟩,⟨Z2117,Z5974,Z2117,Z2117⟩,⟨(R Z3074 u52 52),Z6770,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z631,Z4280,(R Z7559 u119 119),Z631⟩,⟨(R u91 Z1424 91),Z5162,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2307 101),(R Z6124 u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3274,(R Z6889 u88 88),Z3274,Z3274⟩⟩,⟨⟨(R Z773 u80 80),(R Z4585 u100 100),(R Z7761 u119 119),(R Z773 u80 80)⟩,⟨Z1549,Z5417,Z1549,Z1549⟩,⟨Z2439,Z6366,Z2439,Z2439⟩,⟨Z3496,Z7022,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z157,Z3776,(R (R Z7305 u80 80) u119 119),Z157⟩,⟨(R u116 Z1019 116),(R Z4806 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1880 37),Z5732,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2930 121),(R Z6672 u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4020 u8 8),(R Z7447 u80 80),(R u74 Z491 74)⟩,⟨Z1307,Z4978,Z1307,Z1307⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6018 u118 118),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z3136 121),(R Z6794 u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z671,Z4368,(R (R Z7650 u88 88) u119 119),Z671⟩,⟨(R u85 Z1487 85),(R Z5258 u100 100),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2345,(R Z6166 u128 128),Z2345,Z2345⟩,⟨Z3337,Z6927,Z3337,Z3337⟩⟩,⟨⟨(R Z802 u8 8),Z4664,(R Z7835 u119 119),(R Z802 u8 8)⟩,⟨(R u91 Z1586 91),Z5492,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2547,(R Z6453 u88 88),Z2547,Z2547⟩,⟨Z3568,Z7063,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R (R Z7070 u80 80) u88 88),(R u1 Z7 1)⟩,⟨(R u65 Z859 65),Z4672,(R (R Z7846 u118 118) u119 119),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),Z5508,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2562 u52 52),(R Z6469 u88 88),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R Z166 u8 8),Z3787,(R Z7318 u119 119),(R Z166 u8 8)⟩,⟨(R u116 Z1035 116),(R Z4813 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1889 101),Z5740,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2935 121),(R Z6684 u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4040 u8 8),(R Z7455 u80 80),(R u74 Z499 74)⟩,⟨Z1344,Z5011,Z1344,Z1344⟩,⟨(R u74 Z2161 74),(R Z6024 u119 119),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z3144 121),Z6801,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z680,Z4404,(R (R Z7658 u88 88) u119 119),Z680⟩,⟨Z1501,Z5265,Z1501,Z1501⟩,⟨(R Z2354 u38 38),(R Z6245 u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3353,(R (R Z6934 u80 80) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R Z7094 u128 128),(R u65 Z27 65)⟩,⟨Z904,(R Z4737 u8 8),Z904,Z904⟩,⟨Z1632,Z5570,Z1632,Z1632⟩,⟨(R Z2618 u52 52),Z6510,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3830,Z7353,(R (R Z269 u8 8) u38 38)⟩,⟨Z1106,(R Z4847 u8 8),Z1106,Z1106⟩,⟨(R u101 Z1940 101),(R Z5782 u100 100),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2951 57),(R Z6716 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4120,(R Z7502 u88 88),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),Z5081,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2250 108),Z6064,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3183,(R Z6836 u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u74 Z716 74),(R Z4476 u100 100),(R Z7695 u119 119),(R u74 Z716 74)⟩,⟨Z1521,Z5337,Z1521,Z1521⟩,⟨Z2388,(R Z6309 u80 80),Z2388,Z2388⟩,⟨Z3432,(R Z6957 u119 119),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3666,Z7131,(R u74 (R u65 Z66 65) 74)⟩,⟨Z933,(R Z4765 u8 8),Z933,Z933⟩,⟨Z1712,Z5641,Z1712,Z1712⟩,⟨(R u37 Z2703 37),Z6549,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3868,(R (R Z7396 u118 118) u128 128),(R Z324 u8 8)⟩,⟨Z1154,(R Z4873 u8 8),Z1154,Z1154⟩,⟨(R u120 (R u104 Z2053 104) 120),(R Z5943 u118 118),(R u120 (R u104 Z2053 104) 120),(R u120 (R u104 Z2053 104) 120)⟩,⟨Z2998,Z6738,Z2998,Z2998⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4212,(R Z7529 u119 119),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1397 27),Z5141,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2276,Z6105,Z2276,Z2276⟩,⟨Z3237,(R Z6872 u119 119),Z3237,Z3237⟩⟩,⟨⟨Z749,Z4548,(R (R Z7732 u119 119) u128 128),Z749⟩,⟨Z1538,(R Z5381 u100 100),Z1538,Z1538⟩,⟨Z2421,(R (R Z6344 u80 80) u119 119),Z2421,Z2421⟩,⟨Z3472,Z6992,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R (R Z7170 u118 118) u119 119),(R u65 Z117 65)⟩,⟨(R u91 Z980 91),(R (R Z4789 u8 8) u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1788,(R Z5712 u100 100),Z1788,Z1788⟩,⟨Z2821,(R Z6593 u119 119),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z417 1),Z3930,(R (R (R Z7431 u80 80) u88 88) u118 118),(R u1 Z417 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4902 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z2140 u10 10) u44 44),Z5990,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z6778 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z643,Z4308,(R Z7633 u88 88),Z643⟩,⟨(R u91 Z1429 91),Z5175,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2317 101),Z6130,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3285 u56 56),Z6896,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z781,Z4612,Z7782,Z781⟩,⟨(R u27 Z1558 27),Z5457,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6382,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3512,(R Z7029 u119 119),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z7076 u80 80),(R u1 Z12 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4692,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1608,Z5519,Z1608,Z1608⟩,⟨(R u116 Z2571 116),(R (R Z6482 u88 88) u118 118),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z178,Z3810,(R Z7334 u88 88),Z178⟩,⟨(R u85 Z1072 85),(R Z4818 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1894 101),Z5745,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2939 121),(R Z6688 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4052,(R (R Z7460 u80 80) u128 128),(R u74 Z507 74)⟩,⟨(R u74 Z1350 74),Z5041,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2188,Z6032,Z2188,Z2188⟩,⟨Z3160,(R Z6818 u88 88),Z3160,Z3160⟩⟩,⟨⟨Z687,Z4424,(R (R Z7676 u88 88) u119 119),Z687⟩,⟨Z1505,(R Z5276 u100 100),Z1505,Z1505⟩,⟨Z2365,Z6258,Z2365,Z2365⟩,⟨Z3373,(R Z6940 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3637,(R Z7112 u88 88),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,(R Z4748 u8 8),Z909,Z909⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5584,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2646 u119 119),(R Z6522 u118 118),(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z285,Z3839,(R Z7360 u119 119),Z285⟩,⟨Z1110,(R Z4852 u8 8),Z1110,Z1110⟩,⟨(R u37 Z1972 37),Z5796,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2955 57),Z6721,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4144,(R (R Z7509 u88 88) u118 118),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),Z5093,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2256 108),Z6080,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3205 u118 118) u128 128),Z6842,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨Z725,Z4496,(R Z7702 u118 118),Z725⟩,⟨Z1526,Z5341,Z1526,Z1526⟩,⟨Z2398,(R Z6314 u80 80),Z2398,Z2398⟩,⟨Z3437,(R Z6973 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3707,(R Z7136 u128 128),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u27 Z941 27),(R Z4769 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1737 u38 38),Z5656,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2714 37),(R Z6558 u118 118),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z335,Z3876,(R Z7401 u80 80),Z335⟩,⟨Z1158,(R Z4881 u8 8),Z1158,Z1158⟩,⟨(R u57 Z2074 57),Z5958,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6746 u119 119),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4232,(R Z7537 u119 119),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1401 27),Z5147,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2285 37),(R Z6111 u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3260 u128 128),(R Z6877 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z764,(R Z4561 u100 100),(R Z7739 u119 119),Z764⟩,⟨Z1542,Z5400,Z1542,Z1542⟩,⟨Z2430,(R (R Z6348 u80 80) u128 128),Z2430,Z2430⟩,⟨Z3483,(R Z6999 u119 119),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3752,(R (R Z7295 u80 80) u88 88),(R u65 Z127 65)⟩,⟨Z995,(R Z4797 u8 8),Z995,Z995⟩,⟨(R Z1813 u100 100),Z5718,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2829 u56 56),(R Z6662 u118 118),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3987 u8 8),(R Z7435 u80 80),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4914,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2145 108),Z5995,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z3111 57),(R Z6783 u80 80),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z656,Z4328,(R (R Z7640 u88 88) u118 118),Z656⟩,⟨(R Z1469 u21 21),Z5190,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2329,Z6150,Z2329,Z2329⟩,⟨Z3317,(R Z6917 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z789,Z4624,(R Z7788 u118 118),Z789⟩,⟨(R u27 Z1565 27),Z5463,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2493 57),(R Z6393 u119 119),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3546,(R (R Z7036 u119 119) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R (R Z7081 u80 80) u128 128),(R u1 Z17 1)⟩,⟨Z887,Z4724,Z887,Z887⟩,⟨Z1621,(R Z5532 u100 100),Z1621,Z1621⟩,⟨(R u116 Z2583 116),(R (R Z6488 u88 88) u119 119),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z190 u100 100),Z3816,(R (R Z7341 u88 88) u119 119),(R Z190 u100 100)⟩,⟨(R u85 Z1083 85),(R Z4827 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1899 101),Z5752,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2943 121),(R (R Z6705 u118 118) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4072,(R (R Z7478 u80 80) u128 128),(R u74 Z511 74)⟩,⟨Z1355,Z5062,Z1355,Z1355⟩,⟨(R Z2195 u44 44),(R Z6044 u80 80),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3172,(R Z6824 u88 88),Z3172,Z3172⟩⟩,⟨⟨(R u74 Z702 74),Z4440,(R (R Z7681 u88 88) u128 128),(R u74 Z702 74)⟩,⟨Z1510,Z5301,Z1510,Z1510⟩,⟨Z2374,(R Z6286 u119 119),Z2374,Z2374⟩,⟨Z3380,(R (R Z6945 u80 80) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R (R Z7117 u88 88) u128 128),(R u1 Z39 1)⟩,⟨Z921,(R Z4752 u8 8),Z921,Z921⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5605,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 (R u116 Z2680 116) 120),(R Z6526 u119 119),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R Z295 u69 69),Z3858,(R Z7369 u128 128),(R Z295 u69 69)⟩,⟨Z1114,(R Z4857 u8 8),Z1114,Z1114⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5816,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2975 121),(R Z6728 u118 118),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z565,Z4164,Z7516,Z565⟩,⟨(R u91 Z1389 91),Z5099,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2265 108),(R Z6090 u118 118),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R (R Z3210 u118 118) u128 128),(R Z6847 u128 128),(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨Z729,(R Z4516 u100 100),(R Z7720 u118 118),Z729⟩,⟨Z1530,Z5361,Z1530,Z1530⟩,⟨Z2405,(R Z6332 u80 80),Z2405,Z2405⟩,⟨Z3447,(R (R Z6980 u88 88) u119 119),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R Z7144 u128 128),(R u1 Z90 1)⟩,⟨(R u27 Z954 27),(R Z4776 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1762 u100 100),(R Z5671 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2762,(R Z6562 u119 119),Z2762,Z2762⟩⟩,⟨⟨(R Z350 u69 69),Z3882,(R (R Z7408 u80 80) u118 118),(R Z350 u69 69)⟩,⟨(R u85 Z1188 85),(R Z4887 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2100 121),(R Z5970 u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6767 u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z621,Z4264,(R Z7555 u119 119),Z621⟩,⟨(R u91 Z1421 91),(R Z5156 u100 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2294 37),Z6115,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3268,Z6885,Z3268,Z3268⟩⟩,⟨⟨Z770,(R Z4580 u100 100),(R Z7757 u119 119),Z770⟩,⟨Z1546,Z5407,Z1546,Z1546⟩,⟨Z2434,Z6362,Z2434,Z2434⟩,⟨Z3491,(R Z7006 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3757,(R Z7301 u80 80),Z141⟩,⟨(R Z1013 u52 52),(R (R Z4803 u8 8) u100 100),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1822,Z5725,Z1822,Z1822⟩,⟨(R u57 Z2917 57),(R Z6668 u119 119),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4008 u8 8),(R (R Z7442 u80 80) u119 119),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4968,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2152 74),Z6009,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z3118 57),(R (R Z6790 u80 80) u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4348,(R Z7646 u88 88),(R Z668 u69 69)⟩,⟨(R u85 Z1481 85),Z5211,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2339,(R Z6160 u118 118),Z2339,Z2339⟩,⟨Z3327,Z6922,Z3327,Z3327⟩⟩,⟨⟨(R Z798 u8 8),Z4648,(R (R Z7795 u118 118) u128 128),(R Z798 u8 8)⟩,⟨(R u91 Z1580 91),Z5479,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2525 121),(R Z6449 u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3563,Z7057,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7089,(R u65 Z22 65)⟩,⟨Z897,Z4732,Z897,Z897⟩,⟨Z1627,Z5541,Z1627,Z1627⟩,⟨Z2606,(R (R Z6492 u88 88) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3822,Z7348,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4838 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R Z5771 u100 100),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u57 Z2947 57),(R (R Z6710 u119 119) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4096,(R (R (R Z7486 u80 80) u118 118) u119 119),(R u27 Z528 27)⟩,⟨(R u27 Z1374 27),Z5072,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2203 108),(R Z6054 u88 88),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3178,Z6829,Z3178,Z3178⟩⟩,⟨⟨Z706,Z4460,Z7688,Z706⟩,⟨Z1514,Z5321,Z1514,Z1514⟩,⟨Z2379,(R (R Z6302 u80 80) u88 88),Z2379,Z2379⟩,⟨Z3386,Z6950,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R Z7125 u118 118),(R u65 Z62 65)⟩,⟨Z929,(R (R Z4758 u8 8) u100 100),Z929,Z929⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5616 u100 100),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2688 116),(R Z6532 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z300,Z3862,(R Z7389 u118 118),Z300⟩,⟨(R u85 Z1129 85),(R (R Z4866 u8 8) u100 100),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1999 101),Z5851,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2979 121),(R Z6733 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4184,(R Z7521 u128 128),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1393 91),Z5108,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2272 108),(R Z6095 u119 119),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3221,(R Z6854 u119 119),Z3221,Z3221⟩⟩,⟨⟨Z734,Z4532,(R Z7725 u119 119),Z734⟩,⟨Z1534,Z5371,Z1534,Z1534⟩,⟨Z2414,(R (R Z6340 u80 80) u118 118),Z2414,Z2414⟩,⟨Z3460,Z6987,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R Z7162 u128 128),(R u1 Z100 1)⟩,⟨(R u91 Z971 91),(R Z4784 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1773,Z5705,Z1773,Z1773⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6567 u128 128),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u104 Z386 104),Z3888,(R (R Z7424 u80 80) u88 88),(R u104 Z386 104)⟩,⟨Z1212,(R Z4892 u8 8),Z1212,Z1212⟩,⟨Z2122,(R Z5982 u88 88),Z2122,Z2122⟩,⟨(R (R Z3076 u44 44) u52 52),Z6773,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z634,Z4284,(R Z7560 u128 128),Z634⟩,⟨(R u91 Z1425 91),Z5163,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2310 101),Z6125,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3276,Z6890,Z3276,Z3276⟩⟩,⟨⟨(R Z774 u80 80),(R Z4588 u100 100),(R Z7762 u128 128),(R Z774 u80 80)⟩,⟨Z1550,Z5432,Z1550,Z1550⟩,⟨Z2445,Z6377,Z2445,Z2445⟩,⟨Z3505,(R Z7024 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z161,Z3780,(R (R Z7306 u80 80) u128 128),Z161⟩,⟨(R u116 Z1025 116),(R Z4807 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1883 37),Z5733,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2931 121),(R Z6678 u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4023 u8 8),(R Z7448 u80 80),(R u74 Z492 74)⟩,⟨(R Z1328 u10 10),Z4984,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u108 Z2157 108),(R Z6019 u118 118),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3137 121),Z6795,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z673,Z4372,(R (R Z7651 u88 88) u128 128),Z673⟩,⟨(R u85 Z1488 85),Z5259,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2348,(R Z6167 u128 128),Z2348,Z2348⟩,⟨Z3339,(R Z6929 u118 118),Z3339,Z3339⟩⟩,⟨⟨(R Z803 u8 8),Z4667,(R Z7836 u128 128),(R Z803 u8 8)⟩,⟨(R u91 Z1590 91),Z5493,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2548,(R Z6454 u88 88),Z2548,Z2548⟩,⟨Z3569,(R Z7065 u118 118),Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41315 ok41315)
