import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s17498 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577511494) (lf 57349) (lf 57349)) (node (lf 33538661720085) (lf 130854501072956) (lf 33538661720085) (lf 33538661720085)) (lf 16443547813) (lf 3522881)) (node (node (lf 1237015) (lf 8707800028486463782924) (lf 1237015) (lf 1237015)) (lf 139100905971885) (lf 13503584176538450182222) (lf 9150593950447406153752)) (node (node (lf 121508719730837) (lf 8117459189826991996954) (lf 121508719730837) (lf 121508719730837)) (lf 7315628109) (lf 9298276040562678857908) (lf 9298239971626505338924)) (node (node (lf 12416524453) (lf 8781713116566119088160) (lf 12416524453) (lf 12416524453)) (lf 105181121531399715726983244) (lf 70927023808625) (lf 9150612004428334268512))) (node (node (node (lf 1376408) (lf 7674512144379207122956) (lf 1376408) (lf 1376408)) (node (lf 2023591) (lf 1044949469739286608) (lf 2023591) (lf 2023591)) (lf 66527500754985) (lf 3391829)) (node (node (lf 828750302635278484) (lf 84672327663636) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115557171377) (lf 70926084202545) (lf 8855274910680699322396)) (node (node (lf 10625756967207516209176) (lf 140747824168986) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 14295916691) (lf 8523833403) (lf 9298167918430513791028)) (node (node (lf 3020201997) (lf 8560226089090658467876) (lf 3020201997) (lf 3020201997)) (lf 1135030266232520860) (lf 141304358969585) (lf 9372063014101892137072))) (node (node (node (lf 5436219425) (lf 8117288045344570212364) (lf 5436219425) (lf 5436219425)) (node (lf 138001394393243) (lf 9445795929609149972560) (lf 138001394393243) (lf 138001394393243)) (lf 136905372803273) (lf 3260781)) (node (node (lf 15944730714125) (lf 8117459186528457113620) (lf 15944730714125) (lf 15944730714125)) (lf 1630279) (lf 141303419363537) (lf 8855301938875533361192)) (node (node (lf 1017911383462019235) (lf 846764696781946912) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1761367) (lf 114852675792889672658419772) (lf 9298122889031309770816)) (node (node (lf 130304007577765) (lf 8560181059691454447664) (lf 130304007577765) (lf 130304007577765)) (lf 141302345474209) (lf 3326221) (lf 1112518859728715788))) (node (node (node (lf 83418980840616371656237074) (lf 96766418878476) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35738221977629) (lf 140753461313646) (lf 35738221977629) (lf 35738221977629)) (lf 110016824881924623630434348) (lf 3473791)) (node (node (lf 88521223397517) (lf 87971265249306) (lf 88521223397517) (lf 88521223397517)) (lf 1908937) (lf 2056419) (lf 7084387488397454164012)) (node (node (lf 1026919682362613922) (lf 9445669802431304302624) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 66526963769369) (lf 9445872513900345131196) (lf 9150666034429723279432)) (node (node (lf 15973351590) (lf 129754184122416) (lf 15973351590) (lf 15973351590)) (lf 64328745951333) (lf 3227941) (lf 16577200160)))) (node (node (node (node (lf 286727) (lf 1112516665268830288) (lf 286727) (lf 286727)) (node (lf 134702591025317) (lf 8117504250012521594950) (lf 134702591025317) (lf 134702591025317)) (lf 131407277777095) (lf 3293511)) (node (node (lf 14429659287) (lf 9395961868) (lf 14429659287) (lf 14429659287)) (lf 9298023808194401632412) (lf 16040943847) (lf 6641602571436743295004)) (node (node (lf 8117414157133615939732) (lf 114359544709146) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7449747535) (lf 2023655) (lf 9372080991117006307372)) (node (node (lf 15637881001) (lf 8117360116132747804708) (lf 15637881001) (lf 15637881001)) (lf 105181121517887267174711324) (lf 70927023743041) (lf 9150666047623862812768))) (node (node (node (lf 13423149208) (lf 5903651734897633214476) (lf 13423149208) (lf 13423149208)) (node (lf 3825639449) (lf 120960238452816) (lf 3825639449) (lf 3825639449)) (lf 66527500738601) (lf 3195229)) (node (node (lf 1270064576834273307) (lf 8117288049742616723476) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 141300197728417) (lf 62129722695729) (lf 8855301932278463594524)) (node (node (lf 12953329817) (lf 7305649331493499338784) (lf 12953329817) (lf 12953329817)) (lf 981902380739747986) (lf 16980598971) (lf 9298239976024551850036)) (node (node (lf 7315234829) (lf 1071946878650351652) (lf 7315234829) (lf 7315234829)) (lf 53332555800657) (lf 141304224686273) (lf 1112473779751305228))) (node (node (node (lf 10134659219) (lf 6493992581253686394892) (lf 10134659219) (lf 10134659219)) (node (lf 137451504287898) (lf 15570108504) (lf 137451504287898) (lf 137451504287898)) (lf 7449976939) (lf 3244399)) (node (node (lf 51129237069837) (lf 114359142055956) (lf 51129237069837) (lf 51129237069837)) (lf 14362935495) (lf 8892402629997261095088) (lf 8855464068462118993960)) (node (node (lf 88255274378863047984037892) (lf 8781496943784004911136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1108003719927611542) (lf 139105067180221) (lf 9298167925027583557696)) (node (node (lf 103915460010125) (lf 8117504237917893689392) (lf 103915460010125) (lf 103915460010125)) (lf 140752589652128) (lf 3227925) (lf 1112485875318915098))) (node (node (node (lf 117108257235091) (lf 8117414146134136815628) (lf 117108257235091) (lf 117108257235091)) (lf 33538661785629) (lf 130307900350637) (lf 1080962874132160564)) (node (node (lf 121506572230805) (lf 7305649328194964455450) (lf 121506572230805) (lf 121506572230805)) (lf 876621) (lf 8121131093) (lf 9298023798844391161900)) (node (node (lf 1384615) (lf 1062937480238137376) (lf 1384615) (lf 1384615)) (lf 12765696388745191374874) (lf 9445872510601273245884) (lf 8855401042256591503444)) (node (node (lf 11216124835161333661736) (lf 8781695110963702595632) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 15638241507) (lf 3162411) (lf 1112497971423395888)))) (node (node (node (node (lf 1335443) (lf 16577790056) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424759956) (lf 9445669823322025230406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9076843046387410583718) (lf 3293515)) (node (node (lf 1253401) (lf 127552744914956) (lf 1253401) (lf 1253401)) (lf 8523341883) (lf 62129856946281) (lf 8855211860285916020764)) (node (node (lf 1319067) (lf 1044919782925336602) (lf 1319067) (lf 1319067)) (lf 101553901350691461298487368) (lf 141303956185273) (lf 9297996781644673400884)) (node (node (lf 163834346553388) (lf 103365099356196) (lf 163834346553388) (lf 163834346553388)) (lf 139103053766869) (lf 70926889590849) (lf 9372063005305799114848))) (node (node (node (lf 11544002701) (lf 7674539165976971395084) (lf 11544002701) (lf 11544002701)) (node (lf 16711622837) (lf 127557308317776) (lf 16711622837) (lf 16711622837)) (lf 108807456308923179341512744) (lf 3514795)) (node (node (lf 14698127515) (lf 7674584206371291693076) (lf 14698127515) (lf 14698127515)) (lf 1153027620096835744) (lf 70926084153425) (lf 8412724189696705167388)) (node (node (lf 123705863938201) (lf 90170691190816) (lf 123705863938201) (lf 123705863938201)) (lf 14832804051) (lf 16846250171) (lf 9298023806540972556346)) (node (node (lf 33538393350157) (lf 130852890460196) (lf 33538393350157) (lf 33538393350157)) (lf 53332555735073) (lf 9482770506747171569856) (lf 936847138179645452))) (node (node (node (lf 14161240211) (lf 90169349013516) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026781) (lf 127558113624156) (lf 35738222026781) (lf 35738222026781)) (lf 15906726115) (lf 3482023)) (node (node (lf 51129505521685) (lf 8560280123490093989908) (lf 51129505521685) (lf 51129505521685)) (lf 1646665) (lf 111830139851395718072385586) (lf 9150666016837537234984)) (node (node (lf 125905424130211) (lf 8707755003485306273824) (lf 125905424130211) (lf 125905424130211)) (lf 66526426882133) (lf 141304224653533) (lf 9298239982621621616704)) (node (node (lf 846773498580074636) (lf 8781587024572645507120) (lf 846773498580074636) (lf 846773498580074636)) (lf 15504023779) (lf 3162395) (lf 1112485875721568288))) (node (node (node (lf 117108525703317) (lf 8117459182130410602508) (lf 117108525703317) (lf 117108525703317)) (lf 95509714830349899919622172) (lf 1135039063399416036) (lf 7084360455804573614104)) (node (node (lf 88521223348365) (lf 7674638252865355120666) (lf 88521223348365) (lf 88521223348365)) (lf 876611) (lf 16712114389) (lf 8855446056262632734764)) (node (node (lf 1892519) (lf 9445723845626832846880) (lf 1892519) (lf 1892519)) (lf 14698569883) (lf 140754603163894) (lf 9298185950421209350228)) (node (node (lf 1080969475564863656) (lf 8707755018878469062716) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 15369789605) (lf 3309867) (lf 12013928496)))) (node (node (node (node (lf 2483200005) (lf 5682263784414951669772) (lf 2483200005) (lf 2483200005)) (node (lf 1515687) (lf 129755660517446) (lf 1515687) (lf 1515687)) (lf 66527500755045) (lf 3244369)) (node (node (lf 10805780631) (lf 6936669407425293664276) (lf 10805780631) (lf 10805780631)) (lf 70922862567457) (lf 70926084202601) (lf 7084360458003596869660)) (node (node (lf 1318945) (lf 8781641055673546145818) (lf 1318945) (lf 1318945)) (lf 16107962577) (lf 1121531563521933496) (lf 9298023803242437673012)) (node (node (lf 4094042157) (lf 108862657576996) (lf 4094042157) (lf 4094042157)) (lf 139103322218653) (lf 70926620958785) (lf 9150666049822886068324))) (node (node (node (lf 11544002701) (lf 6051252709085342334988) (lf 11544002701) (lf 11544002701)) (node (lf 12416524441) (lf 8707908152260916215888) (lf 12416524441) (lf 12416524441)) (lf 128108608659625) (lf 3342697)) (node (node (lf 18143888236565) (lf 96766955749396) (lf 18143888236565) (lf 18143888236565)) (lf 1736904) (lf 132507192107241) (lf 8855473069064303984668)) (node (node (lf 1335331) (lf 96767761055776) (lf 1335331) (lf 1335331)) (lf 14832803989) (lf 70926889492573) (lf 7896161332227578953792)) (node (node (lf 59926403915789) (lf 7674737344151785357360) (lf 59926403915789) (lf 59926403915789)) (lf 70925010280481) (lf 3195149) (lf 1112510063635562508))) (node (node (node (lf 46732801155093) (lf 7305703363693911605260) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860085) (lf 129757942218856) (lf 68723570860085) (lf 68723570860085)) (lf 1941613) (lf 3219847)) (node (node (lf 33537050976269) (lf 130851816718356) (lf 33537050976269) (lf 33537050976269)) (lf 57730333810761) (lf 2007251) (lf 7084360466799689891884)) (node (node (lf 125905692598437) (lf 114359947362336) (lf 125905692598437) (lf 125905692598437)) (lf 66526426882073) (lf 139104664527037) (lf 9372081002112122585152)) (node (node (lf 8707709976289488437388) (lf 1071953475720118320) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15772442787) (lf 3178785) (lf 1112510064977739808))) (node (node (node (lf 954848893111279762) (lf 936825694213242892) (lf 954848893111279762) (lf 954848893111279762)) (lf 139101174472885) (lf 1135039063399366828) (lf 8265096191712208519192)) (node (node (lf 121506840682637) (lf 8781442897289941483546) (lf 121506840682637) (lf 121506840682637)) (lf 1917146) (lf 16980549813) (lf 8486529189186280128556)) (node (node (lf 11879653543) (lf 140748226822176) (lf 11879653543) (lf 11879653543)) (lf 68725987057749) (lf 70927023841401) (lf 8855473100950141190230)) (node (node (lf 1466531) (lf 8560280145480326545468) (lf 1466531) (lf 1466531)) (lf 15638241445) (lf 3359031) (lf 12617932860))))) (node (node (node (node (node (lf 155653) (lf 1112510068198965328) (lf 155653) (lf 155653)) (node (lf 93091568007182266614972436) (lf 140750105870396) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 9003074085041039229092) (lf 3547567)) (node (node (lf 5838675991) (lf 8781587004781436207116) (lf 5838675991) (lf 5838675991)) (lf 139100905906333) (lf 16175194347) (lf 8855473066865280729112)) (node (node (lf 121508719730829) (lf 108861986488346) (lf 121508719730829) (lf 121508719730829)) (lf 6241755149) (lf 1040503) (lf 9372026947921477763116)) (node (node (lf 15637749925) (lf 7305703376888051138596) (lf 15637749925) (lf 15637749925)) (lf 105180088500219139439820828) (lf 70927023808609) (lf 9298185957018279116896))) (node (node (node (lf 1638552) (lf 666609716570521612) (lf 1638552) (lf 1638552)) (node (lf 2023575) (lf 1062963868517204048) (lf 2023575) (lf 2023575)) (lf 66528037642341) (lf 3227993)) (node (node (lf 1269787) (lf 6936696429023057936404) (lf 1269787) (lf 1269787)) (lf 106115557171361) (lf 62129856716849) (lf 9297996768450533867548)) (node (node (lf 10805813401) (lf 8781695098869074690074) (lf 10805813401) (lf 10805813401)) (lf 14698602707) (lf 17114833147) (lf 8855473082258443518004)) (node (node (lf 7315234853) (lf 8707800041680603316260) (lf 7315234853) (lf 7315234853)) (lf 1135028616763703452) (lf 141304358969569) (lf 9372081028500401651824))) (node (node (node (lf 149538950348812) (lf 87970325725196) (lf 149538950348812) (lf 149538950348812)) (node (lf 103366643826842) (lf 9445804936808404729936) (lf 103366643826842) (lf 103366643826842)) (lf 132506789159081) (lf 3309933)) (node (node (lf 33537051025429) (lf 108861583835156) (lf 33537051025429) (lf 33537051025429)) (lf 47834058006599) (lf 141303419347121) (lf 8855446054063609479208)) (node (node (lf 1351717) (lf 8117414157129253093408) (lf 1351717) (lf 1351717)) (lf 48934106587207) (lf 141304224768221) (lf 8486511185782886891584)) (node (node (lf 103915728511117) (lf 8707755012281399296048) (lf 103915728511117) (lf 103915728511117)) (lf 141302345375905) (lf 3457297) (lf 1112485874916261908))) (node (node (node (lf 83418980840616371454885892) (lf 8560081960708442816524) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311925) (lf 8781713156148537688168) (lf 68723839311925) (lf 68723839311925)) (lf 110016824868412175078228012) (lf 3211649)) (node (node (lf 121506840682651) (lf 8560009910810986151962) (lf 121506840682651) (lf 121506840682651)) (lf 15638077641) (lf 2056403) (lf 8855274919476792344620)) (node (node (lf 1026919682631049378) (lf 990879885126467616) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 103972048137830297449857048) (lf 9445872513900345000124) (lf 9298239987019668127816)) (node (node (lf 1450033) (lf 130853695766576) (lf 1450033) (lf 1450033)) (lf 59930430971941) (lf 3260709) (lf 1112516662047604768)))) (node (node (node (node (lf 286739) (lf 1112518864292118608) (lf 286739) (lf 286739)) (node (lf 103915996881045) (lf 114362497499206) (lf 103915996881045) (lf 103915996881045)) (lf 131407143297191) (lf 3162443)) (node (node (lf 1237139) (lf 1044912086343942156) (lf 1237139) (lf 1237139)) (lf 9298010295745849426076) (lf 17114718443) (lf 6862963500321660567580)) (node (node (lf 8117414157133615939724) (lf 8560226083593100328986) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7449731143) (lf 2023639) (lf 7084387492795500675124)) (node (node (lf 8560118009301034123428) (lf 96768029491236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105181121531399715324264476) (lf 70927023611969) (lf 9298240000213807661152))) (node (node (node (lf 1155085) (lf 6493947545257412608012) (lf 1155085) (lf 1155085)) (node (lf 8120639541) (lf 8560280156475442823248) (lf 8120639541) (lf 8120639541)) (lf 66528037642281) (lf 3277149)) (node (node (lf 10404369013426366930962) (lf 87970862596116) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 141300197695649) (lf 70926084186193) (lf 9298023790048298139676)) (node (node (lf 15100813465) (lf 7674584212968361459744) (lf 15100813465) (lf 15100813465)) (lf 1744981) (lf 17114816747) (lf 7896071256936496496698)) (node (node (lf 33538393350181) (lf 120957285662756) (lf 33538393350181) (lf 33538393350181)) (lf 70925010313305) (lf 141303419248833) (lf 1112477078286237708))) (node (node (node (lf 10403094675) (lf 7305649320498383061004) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 15838576728) (lf 1548349) (lf 1548349)) (lf 893035) (lf 3285391)) (node (node (lf 51131384569883) (lf 8560226080294565445652) (lf 51131384569883) (lf 51131384569883)) (lf 15436677319) (lf 9445818464107209818288) (lf 9150611973642008690728)) (node (node (lf 88255274414894044026257412) (lf 7674737335355692335136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 135254360244374) (lf 139105067049149) (lf 9371954901322555981888)) (node (node (lf 130304812884133) (lf 114361021104176) (lf 130304812884133) (lf 130304812884133)) (lf 1153045214430625952) (lf 3277077) (lf 1112503467505221658))) (node (node (node (lf 117108525670547) (lf 103363488743436) (lf 117108525670547) (lf 117108525670547)) (lf 68723570810925) (lf 132507057823917) (lf 7822122132363240767512)) (node (node (lf 103914386186381) (lf 7674584209669826576410) (lf 103914386186381) (lf 103914386186381)) (lf 745551) (lf 7852433461) (lf 8855337969871575646252)) (node (node (lf 15503532199) (lf 120957017227296) (lf 15503532199) (lf 15503532199)) (lf 14832853203) (lf 2089087) (lf 9150548947436481200212)) (node (node (lf 11879686313) (lf 8781713125362212110384) (lf 11879686313) (lf 11879686313)) (lf 128108474425509) (lf 3195179) (lf 1112503468981616688)))) (node (node (node (node (lf 1327250) (lf 16577822828) (lf 1327250) (lf 1327250)) (node (lf 9002839869819446395028) (lf 13288276038) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9076870068535266164902) (lf 3342667)) (node (node (lf 48930482233365) (lf 129751768203276) (lf 48930482233365) (lf 48930482233365)) (lf 1581121) (lf 70926084202605) (lf 9297933718055750565916)) (node (node (lf 1319063) (lf 1071941381092212762) (lf 1319063) (lf 1319063)) (lf 132506252353737) (lf 1153058410315284712) (lf 7896071253637961613364)) (node (node (lf 1342130966965354530) (lf 7674737337554715590692) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 121510733455517) (lf 70926889525313) (lf 9372081019704308629600))) (node (node (node (lf 1278093) (lf 8117261023746805940236) (lf 1278093) (lf 1278093)) (node (lf 12953526441) (lf 129756331606096) (lf 12953526441) (lf 12953526441)) (lf 108807751488355205487591464) (lf 3211625)) (node (node (lf 14698373275) (lf 8117306064141126238228) (lf 14698373275) (lf 14698373275)) (lf 1153027619828400288) (lf 70926084153393) (lf 8486511165991677591580)) (node (node (lf 123708011454621) (lf 7674638256163890004000) (lf 123708011454621) (lf 123708011454621)) (lf 121510330785941) (lf 16846119099) (lf 9298167921729048674362)) (node (node (lf 59927477755949) (lf 8781713118765142343716) (lf 59927477755949) (lf 59927477755949)) (lf 70925010313249) (lf 9482761497348356702400) (lf 1112503466565697548))) (node (node (node (lf 7748434236364146507923) (lf 8560027917512914272268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 129757136912476) (lf 68723839311931) (lf 68723839311931)) (lf 16846266603) (lf 3506547)) (node (node (lf 33537319477261) (lf 8781641052375011262484) (lf 33537319477261) (lf 33537319477261)) (lf 48933703852103) (lf 2023669) (lf 9298239969427482083368)) (node (node (lf 125905692565667) (lf 8781541979780278698016) (lf 125905692565667) (lf 125905692565667)) (lf 48934106603545) (lf 141304224653501) (lf 9372026958916594040896)) (node (node (lf 1062952877965025444) (lf 990888681219489840) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 15369789603) (lf 3277083) (lf 1112492472791433248))) (node (node (node (lf 117110136316053) (lf 108861046964236) (lf 117110136316053) (lf 117110136316053)) (lf 139100906021045) (lf 1080994218402152620) (lf 7896071238244798824472)) (node (node (lf 103914654638229) (lf 96767358402586) (lf 103914654638229) (lf 103914654638229)) (lf 876635) (lf 16712114357) (lf 9150593961442522431532)) (node (node (lf 1384489) (lf 127554087092256) (lf 1384489) (lf 1384489)) (lf 16846119067) (lf 140754603131118) (lf 8855473099850629562452)) (node (node (lf 434227) (lf 114361826410556) (lf 434227) (lf 434227)) (lf 134706081112293) (lf 3326251) (lf 16577331248)))) (node (node (node (node (lf 4764917767) (lf 5903624713299868942348) (lf 4764917767) (lf 4764917767)) (node (lf 1515671) (lf 130855172161606) (lf 1515671) (lf 1515671)) (lf 57731273498665) (lf 3260753)) (node (node (lf 10805780629) (lf 7305604288900155785236) (lf 10805780629) (lf 10805780629)) (lf 70922862469153) (lf 62129856913489) (lf 8855247889082935050268)) (node (node (lf 4362346525) (lf 127553684439066) (lf 4362346525) (lf 4362346525)) (lf 5839167571) (lf 1153058410315186360) (lf 8855337974269622157364)) (node (node (lf 3288702989) (lf 936838888352776228) (lf 3288702989) (lf 3288702989)) (lf 139103053717661) (lf 70926084087873) (lf 9298240002412830916708))) (node (node (node (lf 3288604685) (lf 6936696424625011425292) (lf 3288604685) (lf 3288604685)) (node (lf 16711622825) (lf 8781695128555888640080) (lf 16711622825) (lf 16711622825)) (lf 136905372803301) (lf 3178861)) (node (node (lf 18143888236557) (lf 8117414150532183326740) (lf 18143888236557) (lf 18143888236557)) (lf 1867976) (lf 141303419363565) (lf 9150666010240467468316)) (node (node (lf 303139) (lf 8560081971703559094304) (lf 303139) (lf 303139)) (lf 134705007206549) (lf 70926889492541) (lf 8855392024062220468288)) (node (node (lf 59927477723149) (lf 891809489148756016) (lf 59927477723149) (lf 59927477723149)) (lf 70925010214945) (lf 3244301) (lf 12013633548))) (node (node (node (lf 46732801187861) (lf 7674638245168773726220) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064438813) (lf 130857453863016) (lf 33539064438813) (lf 33539064438813)) (lf 110016824881924623630630988) (lf 3416479)) (node (node (lf 51129237020685) (lf 140747421515796) (lf 51129237020685) (lf 51129237020685)) (lf 15638012103) (lf 2056439) (lf 8486313016404165951532)) (node (node (lf 125906229469349) (lf 8560226086891635212320) (lf 125906229469349) (lf 125906229469349)) (lf 66526963769429) (lf 139104664395965) (lf 8855392028460266979400)) (node (node (lf 1450151) (lf 120958090969136) (lf 1450151) (lf 1450151)) (lf 1053968771944571042) (lf 3211553) (lf 10737836064))) (node (node (node (lf 954862087250813074) (lf 8117504218126684389388) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115557073053) (lf 1957999) (lf 9150539907251877609496)) (node (node (lf 121508719763613) (lf 8117414153830718210074) (lf 121508719763613) (lf 121508719763613)) (lf 6241787981) (lf 16443547861) (lf 8855464070661142249516)) (node (node (lf 15637749927) (lf 8707908125872637149216) (lf 15637749927) (lf 15637749927)) (lf 53332555767837) (lf 70927023841393) (lf 9150666042126304673878)) (node (node (lf 1466515) (lf 8781641074365243818044) (lf 1466515) (lf 1466515)) (lf 16443613413) (lf 3178813) (lf 16577429564))))) (node (node (node (node (node (lf 286725) (lf 13960110160) (lf 286725) (lf 286725)) (node (lf 103916265447589) (lf 8781695117560772362300) (lf 103916265447589) (lf 103916265447589)) (lf 61029942616135) (lf 3162439)) (node (node (lf 10268893331) (lf 9445669791436188024844) (lf 10268893331) (lf 10268893331)) (lf 7084401006900703232156) (lf 140203907735783) (lf 9150666008041444212760)) (node (node (lf 6936696433977169445004) (lf 8707755000186771390490) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7315496973) (lf 2040055) (lf 9298276000423524368428)) (node (node (lf 12416589993) (lf 7674638258362913259556) (lf 12416589993) (lf 12416589993)) (lf 105181121531399715726983196) (lf 70927023808577) (lf 8855473106447699329120))) (node (node (node (lf 1638568) (lf 8117234002149041668108) (lf 1638568) (lf 1638568)) (node (lf 1107986675349635222) (lf 1071971067906162768) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 62129454227529) (lf 3490139)) (node (node (lf 1270046982634954770) (lf 7305631310497920057364) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 106115557105825) (lf 70926084186217) (lf 7822284264148849655836)) (node (node (lf 12953329821) (lf 8781713113267584204826) (lf 12953329821) (lf 12953329821)) (lf 14430134419) (lf 16980599019) (lf 9298194940028278063156)) (node (node (lf 4094009357) (lf 8781587017975575740452) (lf 4094009357) (lf 4094009357)) (lf 1135030266232471708) (lf 141304224751809) (lf 9372081032898448162936))) (node (node (node (lf 1204243) (lf 8560009903114404757516) (lf 1204243) (lf 1204243)) (node (lf 137451571470514) (lf 14764703832) (lf 137451571470514) (lf 137451571470514)) (lf 9150634525732254580904) (lf 3342701)) (node (node (lf 51129237069845) (lf 936830092259754004) (lf 51129237069845) (lf 51129237069845)) (lf 98531217821735768226848834) (lf 132507057660081) (lf 9150593959243499175976)) (node (node (lf 55528357437477) (lf 103364830920736) (lf 55528357437477) (lf 55528357437477)) (lf 135254360342726) (lf 141304224768189) (lf 8855446067257749012544)) (node (node (lf 130304812916909) (lf 8781541988576371720240) (lf 130304812916909) (lf 130304812916909)) (lf 140752589652176) (lf 3178773) (lf 936847138716516372))) (node (node (node (lf 83418980840616371656237060) (lf 8707655913298387664908) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 35738221912093) (lf 110016824881924623227781164) (lf 3277185)) (node (node (lf 86322065875085) (lf 8781370839695903424538) (lf 86322065875085) (lf 86322065875085)) (lf 647245) (lf 1859795) (lf 9297996777246626889772)) (node (node (lf 1026919682631073957) (lf 10738139168) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1794139) (lf 9445872513899808129212) (lf 9372026963314640552008)) (node (node (lf 4362477609) (lf 140749300564016) (lf 4362477609) (lf 4362477609)) (lf 64328477483045) (lf 3309861) (lf 1112518861070893088)))) (node (node (node (node (lf 548883) (lf 1153057308252569680) (lf 548883) (lf 548883)) (node (lf 6936804533563976614036) (lf 8707800060372300988486) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076870068535266394310) (lf 3195211)) (node (node (lf 14429642899) (lf 1062926485121859596) (lf 14429642899) (lf 14429642899)) (lf 9298023808193998979228) (lf 1144046262788374758) (lf 7084324429206577840156)) (node (node (lf 8117414155484147122316) (lf 8707800036183045177370) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1712209) (lf 70926621024345) (lf 8264979113515059462196)) (node (node (lf 163831125213218) (lf 8707655926492527198244) (lf 163831125213218) (lf 163831125213218)) (lf 123709890978005) (lf 70926889590897) (lf 9372026976508780085344))) (node (node (node (lf 3020136461) (lf 6936669403027247153164) (lf 3020136461) (lf 3020136461)) (node (lf 12416622761) (lf 8707854109065387671632) (lf 12416622761) (lf 12416622761)) (lf 62129453998121) (lf 3293533)) (node (node (lf 10537361555) (lf 8560009907512451268628) (lf 10537361555) (lf 10537361555)) (lf 869298094524989600) (lf 70926084186161) (lf 8855337961075482624028)) (node (node (lf 15101075617) (lf 738678305724858400) (lf 15101075617) (lf 15101075617)) (lf 51133264076821) (lf 17114816731) (lf 8265006138411358617658)) (node (node (lf 26941055082509) (lf 8781641061171104284708) (lf 26941055082509) (lf 26941055082509)) (lf 53332555800609) (lf 9482770506747171700960) (lf 1112485874379390988))) (node (node (node (lf 14161191059) (lf 7674584201973245181964) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026805) (lf 15972810840) (lf 35738222026805) (lf 35738222026805)) (lf 909419) (lf 3309935)) (node (node (lf 18143888187405) (lf 8707800032884510294036) (lf 18143888187405) (lf 18143888187405)) (lf 126458200129735) (lf 9445818464106941382832) (lf 8855473075661373751336)) (node (node (lf 88255274414894044227608580) (lf 108862389141536) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1108003719927611542) (lf 141304224719069) (lf 8855473088855513284672)) (node (node (lf 130303739076749) (lf 8560226095687728234544) (lf 130303739076749) (lf 130303739076749)) (lf 140752589553824) (lf 3293461) (lf 12013748250))) (node (node (node (lf 117110136283283) (lf 7674737324360576057356) (lf 117110136283283) (lf 117110136283283)) (lf 68723570745373) (lf 139104396091565) (lf 6641602569237720039448)) (node (node (lf 121506572230797) (lf 738675007189975066) (lf 121506572230797) (lf 121506572230797)) (lf 876623) (lf 16980582645) (lf 8855392013067104190508)) (node (node (lf 1368227) (lf 8560280130087163756576) (lf 1368227) (lf 1368227)) (lf 16846135515) (lf 115457138711704186634747966) (lf 8412724220483030745172)) (node (node (lf 12953460905) (lf 8117459208518689669180) (lf 12953460905) (lf 12953460905)) (lf 15906676963) (lf 3244331) (lf 135801497911344)))) (node (node (node (node (lf 1409392645) (lf 16577839214) (lf 1409392645) (lf 1409392645)) (node (lf 9002857884217955877012) (lf 120959567364166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1908841) (lf 3178833)) (node (node (lf 84628054252200188107210772) (lf 130851279847436) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738221944865) (lf 62129856946257) (lf 9371720694350722990108)) (node (node (lf 1269911) (lf 120956614574106) (lf 1269911) (lf 1269911)) (lf 15034097864) (lf 9445854497302812360888) (lf 8265006135112823734324)) (node (node (lf 1417261) (lf 891802892078989348) (lf 1417261) (lf 1417261)) (lf 139103322218709) (lf 70926621089889) (lf 8855473108646722584676))) (node (node (node (lf 1409165) (lf 84671790792716) (lf 1409165) (lf 1409165)) (node (lf 12953526425) (lf 130855843250256) (lf 12953526425) (lf 12953526425)) (lf 108807751488355205353373736) (lf 3228009)) (node (node (lf 981886983818403986) (lf 7305703368091958116372) (lf 981886983818403986) (lf 981886983818403986)) (lf 581699) (lf 62129454063665) (lf 8855446047466539712540)) (node (node (lf 123708011454617) (lf 792721501253402656) (lf 123708011454617) (lf 123708011454617)) (lf 14295916693) (lf 9372081034554964132026) (lf 9298239979323086733370)) (node (node (lf 59926672416781) (lf 103365904662576) (lf 59926672416781) (lf 59926672416781)) (lf 70925010280529) (lf 3318163) (lf 98415686647820))) (node (node (node (lf 1220629) (lf 8707601870102859120652) (lf 1220629) (lf 1220629)) (node (lf 33539064504365) (lf 130856648556636) (lf 33539064504365) (lf 33539064504365)) (lf 16040943843) (lf 3252619)) (node (node (lf 51129505521677) (lf 127553281785876) (lf 51129505521677) (lf 51129505521677)) (lf 57729796874311) (lf 2056437) (lf 9372026945722454507560)) (node (node (lf 125906229436579) (lf 936836689329520672) (lf 125906229436579) (lf 125906229436579)) (lf 66526963769431) (lf 141304224522429) (lf 9298276011418640646208)) (node (node (lf 1062946280693858444) (lf 11811881008) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15772475619) (lf 3293467) (lf 1112497970349654048))) (node (node (node (lf 117110136348821) (lf 8560181039900245147660) (lf 117110136348821) (lf 117110136348821)) (lf 106115557138605) (lf 1135039063399415980) (lf 8855337958876459368472)) (node (node (lf 121506840682645) (lf 8560081968405024210970) (lf 121506840682645) (lf 121506840682645)) (lf 12175328519692063703106) (lf 16980549861) (lf 9298167914032467279916)) (node (node (lf 57727649128485) (lf 129753110380576) (lf 57727649128485) (lf 57727649128485)) (lf 1126020867820241050) (lf 140204511772910) (lf 9150666041026793046100)) (node (node (lf 1482931) (lf 12617187388) (lf 1482931) (lf 1482931)) (lf 15906709733) (lf 3211569) (lf 1112516663121346608)))) (node (node (node (node (lf 4765048839) (lf 6493920523659648335884) (lf 4765048839) (lf 4765048839)) (node (lf 2023609) (lf 990906273405534288) (lf 2023609) (lf 2023609)) (lf 66528037642343) (lf 3293521)) (node (node (lf 12416393365) (lf 7674539170375017906196) (lf 12416393365) (lf 12416393365)) (lf 96718788228421268288241712) (lf 62129856913457) (lf 9297969746852769595420)) (node (node (lf 6509830169) (lf 129752707727386) (lf 6509830169) (lf 6509830169)) (lf 14430150867) (lf 8523849851) (lf 8486511179185817124916)) (node (node (lf 7315267629) (lf 8117504231320823922724) (lf 7315267629) (lf 7315267629)) (lf 1135030266232520916) (lf 116061638501487749844697152) (lf 9150666050922397696102))) (node (node (node (lf 5436088333) (lf 7305631306099873546252) (lf 5436088333) (lf 5436088333)) (node (lf 16711622809) (lf 9445777915210640457808) (lf 16711622809) (lf 16711622809)) (lf 132506789388457) (lf 3195245)) (node (node (lf 33537319477275) (lf 103364025614356) (lf 33537319477275) (lf 33537319477275)) (lf 15302557896) (lf 132507192107185) (lf 9372026939125384740892)) (node (node (lf 11208532131) (lf 8707655924293503942688) (lf 11208532131) (lf 11208532131)) (lf 16443416725) (lf 70926889361469) (lf 8855401031261475225664)) (node (node (lf 103915728511141) (lf 8117459201921619902512) (lf 103915728511141) (lf 103915728511141)) (lf 141302345474257) (lf 3260685) (lf 16577036300))) (node (node (node (lf 83417800140907063963435012) (lf 792710506137124876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860077) (lf 130857722298476) (lf 68723570860077) (lf 68723570860077)) (lf 110016824881924623630630956) (lf 3539325)) (node (node (lf 51131384569877) (lf 6936696432321592819738) (lf 51131384569877) (lf 51131384569877)) (lf 1646791) (lf 2023651) (lf 8855247897879028072492)) (node (node (lf 125906229502117) (lf 8707800039481580060704) (lf 125906229502117) (lf 125906229502117)) (lf 53332287332377) (lf 139104127525053) (lf 8855446071655795523656)) (node (node (lf 1958065) (lf 8560280138883256778800) (lf 1958065) (lf 1958065)) (lf 1876069) (lf 3277089) (lf 12013797408))) (node (node (node (lf 954862087519248530) (lf 114358605185036) (lf 954862087519248530) (lf 954862087519248530)) (lf 139101174472877) (lf 110621361578709332567834702) (lf 8265105198911463276568)) (node (node (lf 103914386137229) (lf 103364428267546) (lf 103914386137229) (lf 103914386137229)) (lf 7315529805) (lf 16443547829) (lf 9150611975841031946284)) (node (node (lf 101716705222821) (lf 8781695102167609573408) (lf 101716705222821) (lf 101716705222821)) (lf 68725987057693) (lf 70927023841377) (lf 9298239994716249522262)) (node (node (lf 1482805) (lf 127555966140476) (lf 1482805) (lf 1482805)) (lf 134706081079461) (lf 3350935) (lf 936857586157355078))))) (node (node (node (node (node (lf 155655) (lf 16577593424) (lf 155655) (lf 155655)) (node (lf 103916265447573) (lf 8781713131959281877052) (lf 103916265447573) (lf 103916265447573)) (lf 131407277777123) (lf 3227975)) (node (node (lf 1253527) (lf 990868890010189836) (lf 1253527) (lf 1253527)) (lf 9298023808194401697948) (lf 17114734831) (lf 9298239960631389061144)) (node (node (lf 8117288054694580748428) (lf 936833390794637338) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 5436465223) (lf 2089207) (lf 9372062976718496792620)) (node (node (lf 15637815465) (lf 792723700276658212) (lf 15637815465) (lf 15637815465)) (lf 105181121531399715726917660) (lf 70927023743073) (lf 9150621011627589025888))) (node (node (node (lf 13423149208) (lf 81373255860236) (lf 13423149208) (lf 13423149208)) (node (lf 1515577) (lf 1153035862406791248) (lf 1515577) (lf 1515577)) (lf 62129454227497) (lf 3178845)) (node (node (lf 1270064574820999186) (lf 7674566191972782178324) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 141300197728433) (lf 62129722695761) (lf 8486367050803601473564)) (node (node (lf 15100813469) (lf 6493992592248802672672) (lf 15100813469) (lf 15100813469)) (lf 14698569875) (lf 16980599003) (lf 9150666023434607001652)) (node (node (lf 7315365933) (lf 9445669804630327558180) (lf 7315365933) (lf 7315365933)) (lf 1843297) (lf 141304224686305) (lf 1112470481216372748))) (node (node (node (lf 1812111379) (lf 9445453618654073847820) (lf 1812111379) (lf 1812111379)) (node (lf 1126003273486450842) (lf 1062970465587003480) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 9150666052578913616040) (lf 3211631)) (node (node (lf 33537051025421) (lf 8117504222524730900500) (lf 33537051025421) (lf 33537051025421)) (lf 98531217785703672605851654) (lf 9445818464107210014928) (lf 8486529186987256873000)) (node (node (lf 88253503491431971867082756) (lf 8560136014899087638560) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 135254360342678) (lf 139105067180253) (lf 9150593972437638709312)) (node (node (lf 130304007577741) (lf 936845485422542896) (lf 130304007577741) (lf 130304007577741)) (lf 123709823778976) (lf 3195157) (lf 1112503467102568468))) (node (node (node (lf 86321931657363) (lf 8781442889593360089100) (lf 86321931657363) (lf 86321931657363)) (lf 68723839311917) (lf 139104127639781) (lf 774704902311346204)) (node (node (lf 103914386186389) (lf 6493992588950267789338) (lf 103914386186389) (lf 103914386186389)) (lf 745549) (lf 9224480056518695862450) (lf 8855301941074556616748)) (node (node (lf 11342766243) (lf 1044923081460219936) (lf 11342766243) (lf 11342766243)) (lf 6241869851) (lf 9335178535360133824700) (lf 8265105231896812109908)) (node (node (lf 7583834161) (lf 8707908134668730171440) (lf 7583834161) (lf 7583834161)) (lf 130307766132963) (lf 3326245) (lf 16577232932)))) (node (node (node (node (lf 548899) (lf 16577691740) (lf 548899) (lf 548899)) (node (lf 9002857885867424759972) (lf 8781587036667273412678) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076870068535266394278) (lf 3260747)) (node (node (lf 1761431) (lf 120955675049996) (lf 1761431) (lf 1761431)) (lf 8523358271) (lf 1974385) (lf 8264916049926136627228)) (node (node (lf 8117414157133615890572) (lf 8781587012478017601562) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7583965257) (lf 141303956283577) (lf 8855274923874838855732)) (node (node (lf 163834346438690) (lf 8117414159328276348964) (lf 163834346438690) (lf 163834346438690)) (lf 123709890977949) (lf 70926889590881) (lf 9298276029010826690656))) (node (node (node (lf 9887797121271134789636) (lf 7305604284502109274124) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12416622745) (lf 8781641085360360095824) (lf 12416622745) (lf 12416622745)) (lf 108807751488355205487820872) (lf 3318163)) (node (node (lf 12550643867) (lf 8707583860102396117012) (lf 12550643867) (lf 12550643867)) (lf 1153027620096901296) (lf 62129722499121) (lf 8412670146501176623132)) (node (node (lf 106113677893785) (lf 8117306070738196004896) (lf 106113677893785) (lf 106113677893785)) (lf 102762974726248130400632852) (lf 17114816699) (lf 8855301948771138011194)) (node (node (lf 59926672416805) (lf 127554355527716) (lf 59926672416805) (lf 59926672416805)) (lf 70925010313297) (lf 9482770506747171700928) (lf 1112497969007476748))) (node (node (node (lf 14161207443) (lf 738667310608580620) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026797) (lf 17180917848) (lf 35738222026797) (lf 35738222026797)) (lf 16040960235) (lf 3342703)) (node (node (lf 33537319477269) (lf 8781587009179482718228) (lf 33537319477269) (lf 33537319477269)) (lf 15436792007) (lf 9445818463007429755056) (lf 9150620980841263448104)) (node (node (lf 95119098552483) (lf 8560181050895361425440) (lf 95119098552483) (lf 95119098552483)) (lf 53332287348821) (lf 141304224719037) (lf 9150666030031676768320)) (node (node (lf 130304812884109) (lf 8707800048277673082928) (lf 130304812884109) (lf 130304812884109)) (lf 1153045214430625952) (lf 3408153) (lf 16577151002))) (node (node (node (lf 99516339658901) (lf 891789697939456012) (lf 99516339658901) (lf 99516339658901)) (lf 95507501207548606221221916) (lf 139104127590573) (lf 8855211858086892765208)) (node (node (lf 121508719730843) (lf 7305703371390492999706) (lf 121508719730843) (lf 121508719730843)) (lf 745539) (lf 16712114405) (lf 8855401020266358947884)) (node (node (lf 15503515811) (lf 8707854082677108604960) (lf 15503515811) (lf 15503515811)) (lf 14832853147) (lf 141304358985967) (lf 9150593983432754987092)) (node (node (lf 106114751766697) (lf 108864268189756) (lf 106114751766697) (lf 106114751766697)) (lf 130307497681061) (lf 3260715) (lf 1112510066051481648)))) (node (node (node (node (lf 2483134469) (lf 17181892736) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123072213014) (lf 127556637229126) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 62129454243941) (lf 3211601)) (node (node (lf 10268893333) (lf 140746884644876) (lf 10268893333) (lf 10268893333)) (lf 70922862567473) (lf 62129856946225) (lf 6862999529118679597084)) (node (node (lf 10738679958) (lf 8560280126788628873242) (lf 10738679958) (lf 10738679958)) (lf 16107839688) (lf 1153058410315284664) (lf 8486367063997741006900)) (node (node (lf 3288703013) (lf 8117459195324550135844) (lf 3288703013) (lf 3288703013)) (lf 123709890928797) (lf 70926621089857) (lf 9150621013826612281444))) (node (node (node (lf 11544002701) (lf 8781343810401557757964) (lf 11544002701) (lf 11544002701)) (node (lf 16711688377) (lf 140751448047696) (lf 16711688377) (lf 16711688377)) (lf 128108608659657) (lf 3309929)) (node (node (lf 1286173) (lf 7674638249566820237332) (lf 1286173) (lf 1286173)) (lf 15369674953) (lf 70926083956785) (lf 9298185919634883772444)) (node (node (lf 1008911880453062808) (lf 8117360113933724549152) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 16443482325) (lf 2072701) (lf 9298059838636526469184)) (node (node (lf 33538124849165) (lf 8707709976285125509168) (lf 33538124849165) (lf 33538124849165)) (lf 53332287299617) (lf 3178765) (lf 135799081992204))) (node (node (node (lf 29139004497941) (lf 8781388846397831544844) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504349) (lf 140752253354076) (lf 33539064504349) (lf 33539064504349)) (lf 16846282987) (lf 3187075)) (node (node (lf 51131384602653) (lf 129752305074196) (lf 51131384602653) (lf 51131384602653)) (lf 57730333745223) (lf 2007267) (lf 6862999537914772619308)) (node (node (lf 99517413531813) (lf 8117504229121800667168) (lf 99517413531813) (lf 99517413531813)) (lf 53332287348761) (lf 139104664527069) (lf 9372062987713613070400)) (node (node (lf 1062952877965025420) (lf 1044931877553242160) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 15504007331) (lf 3326235) (lf 1112503467907874848))) (node (node (node (lf 810733705035423890) (lf 8707754992490189996044) (lf 810733705035423890) (lf 810733705035423890)) (lf 106115557138589) (lf 1135037413930598572) (lf 7896161310237346398232)) (node (node (lf 103914654638221) (lf 8707655920994969059354) (lf 103914654638221) (lf 103914654638221)) (lf 1925339) (lf 16980549845) (lf 9371954890327439704108)) (node (node (lf 11342766245) (lf 130852622024736) (lf 11342766245) (lf 11342766245)) (lf 1810525) (lf 2105473) (lf 9150593984532266614870)) (node (node (lf 1532083) (lf 120958896275516) (lf 1532083) (lf 1532083)) (lf 16443580645) (lf 3391797) (lf 1112518862144634928)))) (node (node (node (node (lf 13490266265) (lf 6936642381429482881036) (lf 13490266265) (lf 13490266265)) (node (lf 1368215) (lf 13959364688) (lf 1368215) (lf 1368215)) (lf 62129454243881) (lf 3342673)) (node (node (lf 12416458905) (lf 8117261028144852451348) (lf 12416458905) (lf 12416458905)) (lf 96718788228421268288241696) (lf 70926084202577) (lf 7084387479601361141788)) (node (node (lf 6510092321) (lf 130852219371546) (lf 6510092321) (lf 6510092321)) (lf 14698586323) (lf 8389615707) (lf 8855446060660679245876)) (node (node (lf 4094009381) (lf 114360215797796) (lf 4094009381) (lf 4094009381)) (lf 1008927827197329564) (lf 141304359002353) (lf 9298276037806919712880))) (node (node (node (lf 5436219405) (lf 7674566187574735667212) (lf 5436219405) (lf 5436219405)) (node (lf 4094124059) (lf 8781713142954398154832) (lf 4094124059) (lf 4094124059)) (lf 136904835899561) (lf 3244397)) (node (node (lf 51129505521691) (lf 7674737328758622568468) (lf 51129505521691) (lf 51129505521691)) (lf 1867988) (lf 132507192074449) (lf 8412490009113151242280)) (node (node (lf 15235063971) (lf 7305757417884556427296) (lf 15235063971) (lf 15235063971)) (lf 1098999269653364884) (lf 68726792364093) (lf 9150548936441364922432)) (node (node (lf 97318390243469) (lf 108863462883376) (lf 97318390243469) (lf 97318390243469)) (lf 123709890896033) (lf 3293453) (lf 1112516660705427468))) (node (node (node (lf 83418980732527781374738436) (lf 8117360102938608271372) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738221977645) (lf 140753327095916) (lf 35738221977645) (lf 35738221977645)) (lf 110016382146554406048989228) (lf 3383707)) (node (node (lf 51131384569869) (lf 8117288053041151606810) (lf 51131384569869) (lf 51131384569869)) (lf 1712329) (lf 2023635) (lf 9297969755648862617644)) (node (node (lf 1026915284316102818) (lf 8781587015776552484896) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 66526426865689) (lf 9445872513900345131228) (lf 8855473093253559795784)) (node (node (lf 1958055) (lf 127555160834096) (lf 1958055) (lf 1958055)) (lf 59930430972003) (lf 3178789) (lf 10738393120))) (node (node (node (lf 954862087519273109) (lf 8560226075896518934540) (lf 954862087519273109) (lf 954862087519273109)) (lf 103915996946589) (lf 13503521126143666995278) (lf 9150548914451132366872)) (node (node (lf 121506572181645) (lf 7674737332057157451802) (lf 121506572181645) (lf 121506572181645)) (lf 5436448781) (lf 16443416757) (lf 9150666019036560490540)) (node (node (lf 11879653541) (lf 9445777888822361391136) (lf 11879653541) (lf 11879653541)) (lf 68725718556701) (lf 70927023841345) (lf 8855464099248444571744)) (node (node (lf 31339638464533) (lf 129754989428796) (lf 31339638464533) (lf 31339638464533)) (lf 15906676901) (lf 3375425) (lf 1112503470458011718))))))
set_option maxRecDepth 524288 in
private def p17498 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20a246fc841018e237a585c53d16152c8617682eb05ca14fc56f46798a0a19e2585c3b30e9109160fb82448e6f075c37442c38ea21d0418982c30e6d2bf657d846095e317a418389f3161617a41838afd15e204444848a99019628a2578cb0b15fa17a418382ed05d60b940888a3312122a640cc8a290a7e2bc21a4c50b06912bf658585e9060e0bac0cc811110fa24240638afc961717a41838b0b13e52c7e0c08b1d813a008256fcadf08c12c2e2f4830705da0bac1728b0b145228cc4ac853f01ae06cc23086410c9618ac1c383ad143d07a60b981e8963702ac00581928bb32acc04985d10bb20482245c48b05f12c661708ac8962f02f4067889c96172c5c0f18b0a962f17a41838b1590fa2c4e01d8958961f021c56345e98bd227ba57bc38315eb18a430b483d8c7a196430b45e98bd220f457a45c78cb2171a41ecaf7107a2c3c019839716230b7c15c4b0f8c0620f2570cae107392bde41e8af716070b7c5814b0d82d20782570c33710ef0cc457345c98caa172241ec5e903c620f4570887715322c2e019803501da045c0e98b09810e022c56ec14f0041176632b85d88be317c456e4ae18bd22b8457aca150a7e2862570c83d15322b82573c2f9141b115c22a84e690ef283429f8a08907b2b9c175883d160e2b94436811110ee2bf447f45118556089428885b2907b2bd401f804110792c1e50586218612286a2e7c5cf0c412c160eb86e696070efc18a4ae389ae13842b34ad983ae090c37149518a5209122f4c5e913dd190e053800b031d17a632185e9016e00ca2f4c5e912a2044448149518bd2190c07888c315b22acc535863a8bd325444a682950c862b8c57481e3141600cc2f481150162039456c863d0cb2176c2fa81e902e6008404880a1024208641d3831903c2241624182f88bd30bb4172890508c218f432c85f503d205cc2f449518c862ba44a8829504e12c0611a82ac8bd30b7c0124271847e2b7413885e90cae17ea575caeb08c125463218ae912a22bae31d86570bd22b72321c9ef15ee190c0888aea90ef02dc0f180df018e036448088ff11360efc04d8319026e0084260882f84660aba321caf715ce0bb417582e50222190c43b8af1105d190e17682e515fe2414002c4610c76190c32b862f00092bfe1758afd95ba17c4317823f0baa02a257dc2eb05ca18ec32186570c5e17442df80a7000600ba002c5e90b7e001257cca910c7500160178005031d2bde4a6803b10e52bd64a5803b10d92bce2eb84610bfa191255dc3c315752ace1758ab295e3118431d8aef8cae174411f80a895db026c0114aeb90e6031c4814ae9832a00d2573c1b3036221da571cae1022227bc56c89030c76195c2e88ae315cb00fc4394ae385d608fc05480cb0186285454b88c295c301044a645dd8c961772314c6590c512b7e3208a8d070d2b76176823f03212b6e06b838695b30bb41728a1915b227ba4a8c2ed05ca254449f8ad9836611822e9c64b0ba5153e2a2854f09cd2b5e16e82ca95ab2b0431642ab85560892569c1fb03f2004a534ca6908c12b4656883a9076e25aa568ca4507622592567c09f0045102644783a911110b6e20482db05952b362d984870b612b2e5658acd0752295a566ca3715970ed41d58a28884f109c1654ac986720ae2563c025004608e40504ac582260892561c305002a00bc534845e958318bc3214abf811a0d1a2b8c5070ae12af602580129577130418c4ab9866a139a309c61305e917062e085fd0c3d145e28285168a37141428d4ab78cb218f2541c50515052ad611e8a82826704cc1584ab3808e029a558c6050c7519760538a6b0b6d180e16f83148c031804301865c955f12dc25684a1147d2ab606e8832842b07d410a48999132032445d465b89f2158a28ac50509e608c428a45cf8cb6173a2fbc5f70b9d2aae1e884108bef196c2fb420f83ea083a109c1f504252aa60d081a310c9172e4c681a9109115a618281a9089611822b2c64b0b9508360fa820c89ab15a426a8564954f142c044831d068d13be28284ef0cf52a8627a856709c2100a121c1f7048517fe2828aa08bf313dc2b34217842e17e42ff46778a0a19da552c50902de0f5c2074aa389aa138c19f4a7385ea00bc539860a954308ec2788518953f1d2c3c685970f212a763a7879f0afe1e8254dc0f506720e7a54cc0f9006503c607880328c6f01c401945b58b6a18da0e6c1cd00692a5e07f80328d0308dc28d467f8a0a08ec28d467d8c7a196431941bf837e00d20b5c16b082519ee11d851886b70d6c33d867f069e1a0233cc23d0a3519de11e851886b70d5433e83510cf10d561aa835b0ced2a56277851295270094011808f0472109a548c6570bd12a3e2de8a8d8c9618aa545c44f02da050420883ff091a0afc238852d09ee0c7c2734a898b6a17c2543c44f05f1179631785e48bd719642f54a85889a063a541c4ed0a2d2a060c3802494ff00940118a7d8472062a53dc2350565181632b860494f3125c22f465f8896117a2fcc65f0bf129de0bf802494eb17a4539c6570b6d29c60c18024898b131418b4a6f87fe11ca536c099044929ae32b85d094d3190c31785be94cf16ec2f0c6550bc11b3e1f1845e80cf019c00944278a1205ac112441b8a5e091a20bc4170f3a109c3674417882e106c3684a6582d6103a0a7c14f0025) (ReplayFast.packedGroup 6 0x1bd615c84fb89f6100a340c3010a7212b4230467b8572008c55382c88cbb19740c746658c4e0e0a32ec5f30c250fae09f83ea8cb30d9c054465781b60054017465587e21004273465380160522328c2e1057919365358367014e0034305464b880a0b1a304c2c708fe13d4304447d8ad611f231ac17f004118c619c82be87d70fac20383da8c430dac1b683f109cd05e60bc8185044917f6004818e8be300542f84361832e2aa21aac36106a915b6281856c858b0ad416242c7856a0b1a101c1f3040507de0fb8950877b0ef418386208be717f42f945e78bfa179a2ebc5fd0bad183632c860c86d318c41b445c38ca2170a312c64b0cc9188e32a86348c1f195431146078caa181a305c6570c15134632984d086d318941b442f58c1e0bd2306c60d05e9184630882f48c17182c17a463d8a0a2ad2192c325157d18be2848aaa8c57141454a46038a0a1a022fac5050cf505ae284816a849307dc12445758a0e15d228cc5050a31144e28285128ae7141c2b9405383f6014a108c1f5042110462848410881b142420644ef8a122992207c509081d104e2848412828307e40a043458a160d121a3c50b068d0d2e285834a887f10fc27745f18182011c32e802e8bd30b7401245db866e176620082be877f0db41df45d185ba008a2dcc09b004206140bc8ac48a23076c11244f58c5e193220dc3e907ee139a1c7c44b03522b0a138c09b00410626202842e82470e6c5704005824627cc0028307095e27c2091c005071e048c51984ad146d048e002838f024606240cc8111121209c454c8a2901962bfa138c909033221f406381e704e106260918005071e0ef429b841b0782077c2478805100e28cc2548a3102261442091c005071e0ef40cc8123083625645148a33052a035c2548a3104e20454403880503be08940c482e1004909c61388908898313d42b344bf822a089220dca290a7e28ca091c005071e06644ac8b15152e232409188331211048e067812315650f0e01d887c877f0dac27343bd960e0c2c51a438f860e12bc50c431983120892176c19105872a242ea41238baa18bc2f84005800a2bc42f4830b024602dc500803310d60b0c17689f701920c62176c0b715760bb445e80c10633044447e42ed877e078c04d8137105e0082175c2eb0176035447d42eb9286032446e4123800a2bc42f4830b05da0bac17289ff14020e3c57483bd13ee048c0788abb117a280c29c84610c82192c3158389065a27d2091c9f713fe2ba417682eb05ca048c1d385db097d048e4a289f713fe078c18c84c109aa280c1588122877b0e3c0198a97153203b445e894511fa180c1d383bd13ea280c14d85d8871f27fc17682eb05ca21ac0da841b13ee0e3c30183a7078612fe501853915bd106e581838e879319642dc438f90d60b0e01d894482470a6c1d985390e9102f60fb841a800b001457885e9061602f405b82c3024600cc088838f1126031c48e438f822207a41df81b3022202dc0ef838f018e03643e687cf1142026c0108ac5046604da1c7c2ed05ca225c41a853b15d50b0e55d812283d307a444780cb106907a606380df1229048e05b838f018e044448f40bd95e200142f4830b017a2c0c0918a5303d200cc5748abb01c2297c48e82970a7a09c20f4ca5303c6224c0d88abb09aa297c14b853d03ae1ba4092869282470c2c05e8b0305da0b940d982c301e200cc0708abb097e118431d863d0cae19642e885f502460f24010829703d1198e29685708793248455988da858706cc18580bd1606078c08881d7157613541e484870cc614ec16181270d25198e17682e514ae225c490853f15f90f260eb8ad90d221c0409282530dcd0d3629f8460858706cc0f182970a761ba438486f5055e160c11b8704817b0bb417582e514ba06cc5818a550a7e1184320864b0c560e241958b10800b001405e80b70586034c06b8033111d0b0e05b896b01be00cc42140bd800a2bc42f4830b03c602f414a82c314ba0d342ed83c8869b294c18c84c1056213545858a5e85872bc42f4830b000a02f414a81e30366180c1d38b2114aa203c2ed82b109aa295c29d82c30ea2241404783230699176e26082df062d12fe29d853f14ad02f64b5897712ea06cc59083a7063213044bc83ab12c900162f4830b15e200142ed80b703c60bb417280330e6e0a5406980bd019e1eec4498835104e06cc1b7804b016a1f741d383bd11120ac444b8b050a7612fc23088910c7a143432c86630b391f764a883a08e6f078c5788005016e00cc3ee89751086180c0d980c701b20ef447088ab056225e41b7804b052e14ec05a89510e6d176e05b897701a60e3e0198894800b2bc42f488df0616078c1de82b10bb60e9c002803301fe03b41cc838f14c225d452588d7123a0a542ec4a61874e298448282950ea214ec52788db0bb22482530c1b315e500160028893007625d2002c30b03c60ef415885db074e0bb417281b3000a0a5458284bf14c214ec230863d0cb2198c2ce803b16472224286889094c300ec44b400583660bb4172884312f214ec00245db877a0e9c17682e512ee29745268a61052a06cc29d84610c7a19642ed803b112a2a5c46c809302412bce17682e5115623844bc8ab30a762bca46fc60315e1091e0fb8246906703b401948299052034c05e80d7106520a646f80df0196)) (q (ReplayFast.packedGroup 6 0x1c125d5c3670196184258fc4a7092a27a2531c4a3096a298a25fcb1f097d2ea6226847e974f0c94009465f833a197a5d2c36717492d3622484971699002e0058062974b02fc1c14ba38eee185257ec04110b101de02580e700ed20a61b78afc85d700ac41482ea870f0d9c06483868a170bdc23a42cf8a12142c16748a39746037c06d88a29747250c06c88a8972b0c2424f83b50621254e184830712a52c761d78978830f25b406d88ac82f305e40ed8b8300422b4c04e8b1d172a14241674179830a061c0ed81dd15a62e541678509154a05e25d0c47105ee0e72102c30909360c420bec17d04092e7e1b3890894af0eec52b4b9d822a14425cdc18100412e6602580e7041601f230fc5f30c3d08161028164972f13f41074b958a16023c112461b8c360c420bcc73702f12e0e04b802096e3021c0504b638416059214fc57f053d053600c814c8daf06645c142518dae09423bbc2fd16c5003e1b38b70801b003c006465787821dda22ac3030cad0fae22a83ea864b142c1924193889a064a5c9c36f05f110e61b780e307410f461e8843909dd2e461fc82bc971f0b7415d4b8d85be0aea5c5c36f01de0e8a5c4c1cf0069145e04d8634862f10f418b423d847a145a540c2e115012e1e1968382970b03840194b5f8bc217b2541c4f10a250e36198838d15cd1eee16e82b8816702cc3dd4601863a0d1218ac2df02570c5409580228a831124248845e8a3b009421e8b66853f14742a0829e8b4b13fc0398b048a8318042a042378b4a08dc54146e589da144a143c249050d064655186e481572a445358191031a0bcc00580aa94cf299c0a544f38aaa0e82109c22d09fa056c109427f84fe075a118c4f30462146233fc1a90cf30c140174169804600945af8b0f013a05a41124319804a2d7c18c467789e219da014c6790cfe00a25c1c367047e2dc41618b789703087c0f04239847208925bfc1030071110e011844300412a1609d8a848ab7156c2734b7d8cee04da5bdc1c900692bbe1b38aee8073072401c4b79889a06425bbc5a9026d0836117820c85e30504009418f889a04ec0d0847f05e2063a57acaf5070d2dd60db802e96e72a94165464f88fe0bc62f9864e85df0f44206400d85de00341788b71047e1754544819296e308fc06580aa806303dc0184b6f81e60aa41464b6d8092025c03d4b6b84fa1352308c44b034e08fc17a86110ba62a24055800b105d00de0e78036814f0d9c05f80a696d320f422f4b6785c20aea5b2c3ed07f60efc1ce4b5382762caa028c05106512a3e06a8a8f005d2d462a9847885430a840be81f0865f08a45a9431b86360cba374c01102c11b961ca84f70abd1b86081803886930b2c1a4406980d2004a36bc26504d2096c385426184c20944344824d0d190946130825104ae1b62130c68b0dae0984370428981f60a2236fcb510dd21b7c12686e496a32d4437082590db12d4612982630dad1196042801288bb117417484648eef03ec2aa83a48edf05d4364461b8ba6186a0a6c175040205323b5c4bb16a10f9e1f383be811b02340094767860a17c21aec2f7097611c21adc2f706af1424283848c86ab0d6c1aa835d06ae0d4c3b7435d8ed60d743bb435586be0d541ac876696c71124184860a96c303241b380a6951f2a3c1c14b5f810e008a5aec023004a05a453e41f783ee02d2534c30514d200ba5adc09f0a211f361b387cc96b300cc07e81d296af16dc0174b55813a081c03b482f8896064a0b6c01315a605b411245258a4a20ba14fc57f051e0a7a5a9c05901292d462278474969f148c2b84b4d8c1618ec2304b4b889e11c25a4c2f708e52d1e071836f073d2ae619e8ab8968b14dc1d04b4387f20afa229c39d08a3114c228833716830cc42734b3f83460bf4253844b07c62cf622f8b3b0c8b179c3224ae987fe2ba259dc13b029118361b3860c96730f441654b37830205dc0a7804904492cd658e81eb1667021c01046438896184c2eb85f30c8529b61858a6c9663117c5608610965f112c3054adf85c22b7a596c0e500652cae225818e8cf70424019429d85ba19ea10bc21705392ca61b9837107da0fec2734b0f961e008a593c2dd15912a4e16e8a92963b14440bc8b1c964b0ce4318807900fa13f404e820e962b2c741124b0b811e0d2a53cc44914f10c660bd831895270b2454982ca960f0ca42734b05845e0842581c1df04492bf6074804b016905560aa801295e70dcc1b88aeb8caa0afa325c30b0c952ba60e081648aaf0cb4049805e8677155c19d83a294c3298427344bd87fe12f2570c3ff0c612b7e1fa82ba95b308cc0c54abf83be2b1255dc30b080a0b1255ac45308a2139a559c4fd04292aae1ff81c102fe0afc0b284ff0042026c04f8210952b0efc273845305f129b6226860c94cb11cc23b855109992986026832894bf00440af446787da0fec15b83bf0746119c17c48db88e2155c46d44bd889e070425e4a19951217324f8c47f0c8e19242f58607150a0b1e00482c692a305e401049218aa211c246fc2dd11bb0ffc15d41c7838e00d22bac3ff057d14be297857491b70efc17c44bd897a11ca417c52705f1203e04f8a6c885f0fec23b84f7057d05162198145085d1f7627b85628f9f0c8402947cd808e031405347bb8a66091a39bc08b00251c261808539095a1192382c13b031d) (ReplayFast.packedGroup 6 0x296c0e3803510660b5452e819515a2025a0c2c837038e24920bcc1eb003607744bb803d028b077451a409788960f8c2538b690621006e569801b0dfa025a05dc033004601c415c4097803616e404b817910e6253432e803d1415025e32e8a8103e60ad40ff80bb10fa210c444883505aa0edc04b888f05f60d9c1028a6d0c2d025e32e80bb10fa07cc54081ff05aa101400d863107ba197443e849b106a214404e8173030a04ec21880970c66178c43585eb12c502ee0f98a810cba07fc20280bb126223844ac8965002e0bfc24d82d5042e2b444b5820506ce032430b861d0c2a0f2431485b50c0a00bc1c18145051b0d4455d421780362a0432e81ff0176256416a849b080a18c41ee8931002e02740b981a1167610c42f38638817700f40f9865d121202ec32e899f002e07cc484830b056a29d4226821714520c0c53942178276197400d8631013a0f740b981851676025c2ef89f31522258a0ffc1ff1121084e00b8b74812f0ce408080970a2107ce00d81f3013b00845c1809d0a2107fe4d08a3083e706145ce401b803607ae0898b5b12a1006e00d803503d600840198b71010e086408b8833015a004c0e2c14109ca135c1e9833f057d006e32e81c510a22a4c0e2801b10e5061e286878880372a040c3801b038a210c16081dd03b6104c43e889111260b5424d8405061611340cf847f0c92188c0a288270032222408dc2d509360c2c202844d08fe1924303864b000e2aec32385c7012614341a8886b112e017c26182a702361d320e2c1f3038a29d400d41f38342006a02ec3cd12f214341da878680372a04549801b061201740f9884b10a60b5424d8405089a253c23f41f380ba006c5408a93112221cc24d83090241017600d805d038b00f4498405d80360174549803d12990176540818700360c2402e849b02431014216405d802e0bfc01e897b115a259c226870505a62a242df861d005e2e5405b80d912fe251c2618553038a07c45a882a704260a3200dc87d0036267a00ec44d0b7e16dc54486050bf9006e30f8a930b9e0b941748a0b12b2101400b87050bda17bc2f585c90bc2181c2ee864708fe120424c84251576192c003801d0036232400b81e3019a287c281809317da017402f81f303fe0d3c090828f042d173e4ac8017089a1c1454485bf0b9e00ba216c44d0c9e2a12212c425085a2cea0c3ca8108922a4c32e81870346265418482fd092a06a4425883910a60b542028b3d040a187427a847e967b0edc427499583522132422c61d108a0c4232ec2df02d1061e5498a81030e26bc32e89951096101416a849108922cf24caca93168a0b6416a8994968b2d1401e8928968b12442248405167b0c6c4a7c6470c9217ac30385fd8bfa192a32ec84d125622c44c98305002a033401785bf09ea1244224830b080a11fa0c3c449129e12441f1818705fa19720c3c94f07c61244540818702e6112443e8017060a2cf24a7ca810c3e2684448461f950228c20c3c02505ba187c0c34845876e222230fc3e30892211417e861f17c921161f18491089221144368a85061610143274845860a197622f861f8c762a443824187804a0b7416881868ab70cac15f418788b2156c18482fd092a061c445861f1089061e24a82fd0612112400b803d129e0ad409d8a850cba2a2454883650b7e187431d802f06222f9c05b8187074e2d122adc87f002e156a271c4e30ac12fb600c80cf17d9187e1db8a850c3e0c425f6c20100b90226044834a832704ec0c94b358402052a533c0d90402299c01748fb83462cea37ecb350069178e0cf886a8acb15942f146f98612225235fc6f90d7e108437e489f818223ea44cc899018e037c44f4b1597062c520f8c1c503e129d60d0899e934300f44b941f1898607c2077c55d01dd156e51c88cb12b62684066867f14ea2eb22a5c54b0ab5295e1d88a5694c30ecc514463d846a028203cc333009a01e20fec17f02ca18d40fe8bec846f18f411b813686770cec1d1854714c12fd61ca847096a307145a8427384e601f25b0c555051901160228b609783157423b41fb978220f45ca407b83f601ea5f9c0cd005d07c615381f097e30dd417c45158a2a1b9c38185850dfd2f0629d8bc082fb06f40be4bef951a0e225f6c09100c9124e224849308b52fae17983808b8317041884bc189262f025f4cad3101d2f9e224849508c12f96224849508bd29ce1b38a7296af08fc06380ab16ad03be1b780ef074101de105807697c70d1426c831d012e2db4079820e97c32f4455f4bc780922f1a1d2c0f507492f7e06d853914d12f7624b84a914752f6e09f801280f707d403d45cf819a232218dc30917b5025604a85cf06352de611f8b7897b7112423f4ad595aa11725ecc83d062100c60e4803082af055c03f4bd7889a04ec32e4bd5847e1a2a5e9c6c303ca1d125e8c09f17352f3e1888bcd907a1172308c3670c212f261958bc897970a5c4b04bc9819e017a305c4490616182a577c0cb15dd258e11f81929283258c29f8940978f012c08b4bc5827e0f6a5e1c44b033a11825e0c44908c12efe1b3877697472e8c18842ed85da02925dec0eb03a52eee0fa81f902c12ee618389be976f086c0c54bb58206074a5d4c40517512ece02089c2812f025c0248078976306040bb8224816b039c05a4baf85de1d7a5d6c44b0346))) (q (q (ReplayFast.packedGroup 6 0x2a4c47e89f713ea27bc17d82d907520c1c30d87cc87e70f544f981c7136a03c4020894487cf139420143e18536280a1efc4e509ae0cfa1eac7fb0ff205e21e4c01b13690e1e1b48a9d07070da41c14373870e2a741b48372870f16042c4857b0ea90e0e2c987a486d3165c2c2836886e716042bc875086d316443d1434f8af2160c3a442a3854604da0dec48902e206f205ac37301690b1e5c782dd16720b1a19dc3bf0675098602580e906722c941308b8a801f003c313434387ba0afa174c1cf0dc10b9607e8032858f2e3c27d87ba858b0c0c1c3426f847e02ac2fd826e84e705bc1eb841084c304040258273105108a60cb8bd684072f8c1a5405984520164101425184c209441628697049e1a62162c25f04aa1a7a153c2a7058a1d1c2c48790858b161c2cd8756854f165c2ca85810e95058e1058162854b21a440f80c510590a865658a4f143e0ebc522428f811602b403587ce85130ffc0af42418bae17cc58d423581ee00da10bc18b004107fe1fa847083e307c434c41f3839607ca0fec26304a61c3a0fcc259105d07d609d8019166901ee19c807a83e707e40fa83ff02c507c635582590d3d003e535800e83b70c0431d862708be0e0c0e0c3dd06560af205ac04b048202d200ec0d7003906f61ea840e83270ea4188418f928e1844471418587e60f9a0bfc1011592119c318411b86560ae2051c2ff014502961818a2c81470ea42e08454813b011c11f819300e717bc2e980a480bb192c558845e803b14fc1c5401b83ba007440a801d003607740df889500e6017400e81dd030901ce00e81dd15a605e451a401d803a0b3c400801d013a204c00d80730a2e007426f84db09a615d40e08aab067e0a942ae811104920a2204ec01b003a06fc3de80a3092a006c53b82d1013a2a04408801c8147006c00e8a7705be201a039c01d059e006c53b82df037e01cc3d787d5007a1ffa039c01b0c6a05fc00e821d044629dc0508073037e0b7c051880b0fca00f43e040a38616007400d8a77037e0b7c54082d101460bf424a811b0f561edc3df83b702fb1014188861d09ea0c6a08dc01b14ee0b4400e8a8105be06fc0518495007a1f8c04ec4050139028e40487b3080a124404ec1a9012f1124185847f0c8e19242f58607058e2caa00ec01d00bb006c31a81db17d1007600e801b037e210c00d81bf14ee0b7400e887315a6027400d8a7705a2025c02e849b080a0c2405182e908fe1924303864b000e000432385c705ba077454081db082605f40df801d0c6a02440bf818f1112092c20281bf061a0edc449882715d207c408d8231079a1e1a0c7c893104e21ac5e485748147017400d81bf14ee0074168849b080a0c2422680a308fd05f600d8a77003a0b740df8873003a017400d8a77037e025c20282fd092a0c24168831b014713d44224097803606fc540801d1121017600e8ad302f2006c0df887c803b006c53b82dd003a025c4a6401d803a006c31a817f03ba2a04051809702fa1014186897512ca15d40e083ff15d2057c11885a5154a07c402e417d950225ca0a2cab51781028e569809d012e007400d8a7715020b4431a81dd092a024445580150146238402380c1071e19fc1ee85bb0b92156c02f40a3915625cc3ed87df12ca116418680a302fa02dc06c80db128a05144b5417d802a10140d4849508920ad417f8309071e19fc53483df07c216dc1e486050eee185c162851f040a0d0c26883a906d1051604381bd01420a8411a822f16c2131a04bc03d003b006c53b82dd003a2b4c0bc8a0a803b0074182830315a605e40a2809712b105165698179003628cc5708a28812f00741828145080a006c569817915020c0c31a817f03ba28cc51481c107fe176c0be8b0502c90076569817912b22b4c0bc801b02fe18d400e818f012e28cc039c57503820ffc0398164831f00740a2840500362b4c0bc8a8102fe07740ca81a513e605f65198a1f07fe07c40af817d146e0f3428d8aa50a1a0ee43c3409795a605e400d8a33119215d40e083ff002a033404b832b0b7617240fe401d828a2b4c0d4801d013b006c0bf809c803b2b4c0bc801b14ee0b44464801d012d051656981790c3d025e00a8bf28037077400d8815003605143de801b059e200400d82cf1502025c40381dd077a204424d8405031e1f9a0a2ca810036137c26e84d30442088c0e380330806050415f801300d60cfc4198052812f2a0400d84dd09a60b7c5c684c50805006e5698097003607745498a1a812f006c0ee82c1150205e404b85b9077a051451a89771362296c52681f3076e07ae16a81c385fa0a3a0a2c179012e16e400d81dd028a061601e8976828b05e400d814482f30c5432e409783d6006c0ee88d902f2006c0ee80970386061417e81f3912a071c52e418583ba061410b41c3934a215c17e81c71365061644181c7106628fc1808a2e812f05e400d81dd136207cc10b809703ba293204bc3071502077416982a7038e00cc01a80b7032a070c04b81851302281c02381fe812f04ec00c844b012e0b944be894907c6129c100814b0c8a117a172c04702760edc049828f140a08fc5f68a19105d025e4728923076e025a153c1dd11290a3e0d18096842f0774441895f121e00d402380b9032a070c51289f303ff024c11f8bed015617120f9ca810582077444a83bd146a) (ReplayFast.packedGroup 6 0xbf44b7414b889e157c46d411b8a7e0bf42308b2117b1029e23181f90295002e2e4800a80cb1bd415d406180ca038429f830101ae1fcc3f88179006a0a744e5819500c22ee41d880a713c608e416882e113be112c2538bd908c5029e1808495090219045608a8d0c3a0e2c08d831080cb1fcc2d2893905ca00cc5c488b9020603ac4f089db11e60c042258367008e05e414e89cb137e2ee415a82f50ba6029a030c42313960ec41ee82bf06560aec168830105c20b744ef8bb9094e0f8c188898b0c2e0724314801d01c1000e032800300c1056e116815b172d05be0b78012881f198c20785708c130b741644607855216ca2fec21b055917ee10e82ac8bbf119c4e6847f1471119e233845f13cd171609a8a7a8b2b141428385ae836f00640db412b825605a22c4c19916f113c607d84f081fb0bec07e41a78602069a2abc2b50b89134613384d0870716241c1435b8aee155a0c7c301031d02e61ad8a8a813b02e404e41b7836e299a2c3c01517bd07ee17e81fa8707123c1c14557861a0a82068c0d10aad0076180801c829b06ac0a6431386260f3a220c441150507b611981ec84df006c4f28041007e211a0a3c4ff042902ae11f813b04de07940a380ab0bbd10c62188a1e86f721ec420804106f50c86190833e8427036410944e386de2a1a246c4d909c50fd61b380c507e9122625889e481bb037424480d301ae033c412417182e218bc24645818bf6161c37b85810de5161e2c385950e0d17ee37f87030b061bc21c4c30105720aec19583dd15aa0e222fbcab70c520bf41d7853917d61a022f3c30b0c11037645184891036037442044898bee12242f388688bef228c41d44c18036275a21bc43705dd104617082dd082107b60f682b288df11bc26045f3873617e2288c3090a2107be11981ef055d17be0978b008bdb08cc0f782ac82e305c424645e781a2035c40f45e384e6004a1b0c44f097212320bbc25f02ee0d8442a45dd84b21a222ebc44f06ae0efc543455f830a2a1a23cc1cb08f1146e292855e89f318c454d85db0c410e9619c83a4828b072c0a2404d8c62013432a44f386da14941d141638a9215642ba83ff066a146c0b144f1878213ca066c4f116f9030606684f9003603022c8c62b15060afa2a5c2e116ce0ae41f483f706620efc2a583a086330b8418c40c1818200fc47940cd819a030418a88e089f3030448444918f221e4c2c8874a840b0efc43b40fd85b20ea4102403981fa00e222dc2c1080a0bbc3ce41638396058a215c2f308b5102e27c821080df01bc1064333880a26ba026c04d0202082c199807c8597102c165439385f62bdc188438d8e6e045a04bc405012d0d3627b831f067d0cbe170842b161d028623280a0834f112c0d3834c82470e5c1c9812280bb112424882d700b9025619b838c81070d4c04183cd078a04641bb8094847b13c411e405980b217dc19745cf86560d0a2e5c035176a00ca0bdc023004a05ec40745c5889a0c2c30945c180361fc21c3c373070e1d622dcc3e30a05169607b80328ad70b4c188452b8a5615ac3e8803f0fad166e26f833e84bf067412f45978b56133a2c9c167031515ee49d89cd007a218a1bdc01b10bd0de61bd83788ad700ec01e87ea8ab70dbc1b5805282ef066c12f415f82ee057a295c7ab0f5a01043d9451f889e11da1bcc6b70d5e0de4358439d8a4a196a1bfc0e1033221921bec36f07390dee1bf837b06fa1dc21bfc76d06fe1e0a28dc13f09cd10660d28b5682bf04f40af42a588320a9444c80db113d0a9620c82a4883b141428385ac8833106420e88190196209220ec0c31559106606c8898882f106420b8799083a1e5a28bc155172d046e168811a8a230bf45d144ed977e18ec24044d788ae0be2215c2e101750b161d58539058910a6289862b09da11c211cc1df00460094043823882cf059c00943d387a6004a054c4d70151108e1ee8b8c88430f4c0a0441f8e4209343a443d98282139427083d917e1107620f86ca8833107421086c908321b32210c42908421e5220ec42b083a108c36343d782de0f5c0a0403781fa00da281c8fb0c8a197a27dc2e1161d017e31f85c90bc2194c02f44eb8cb2135e161818c84db00cc01a80f703a509ae070853b0a7a291a12ec25d04aa09ac13486a284bb097434b826d0e21097612e825b0d391346135825d0e15131e2c285890da1097e55485ca849f093c133825f0e211316153836986e62a741b4875287a30b742e88025154e0f44166438186560e02261c2dd004d122606a80cd11750f560d283d486e715ac1b9434f8b0a0d3a240c2fd17c911fe2578bdc88cf12bc531445f895e2c7a218c11915a110b61d88b1c884b065c542405989d601620bccad302f1103e29582f887eb0bec1d48b868637125418d43f3856a182a1eac1a9033626da1e4cacf157d03861e483d513e6038401f886a81c31fe40708a9313dd038600d89b501c20fcc4ff8035032a07344c883d513e60c24251842d080a2b7c4fe43f3803626d407083d513e61fe417e8a93006627bc05b82b50082251454c80f1170a27dc4fa88bd11fa0ea41968367177e19920dfc2e114e103860708a0107e606fc4da43f387aa27cc3fd87f900822f844a240e181c2006c07cc1d3006903860e389b507aa27cc3fc8adf13fa12d41f988bd008200cc4a280e101f2)) (q (ReplayFast.packedGroup 6 0x14ac4f981d1016614242e4810a8b77006c1608adf0b7617ce0fc8361006600d40ef83d989ee0afc14783d90025175627181168b77084c16085658072006c2b1c03d008221822a4c21b042f021c10b4517879e255c41f896112aa068410c8562869b0f143ae421384260d341facad3100e2f821a6c213039a2b4c1a6835d807e106a1a6c21315a612f43f98be08157030c055421384260d34079844f05f207740ef8adf058204441388aed01360f842ea818b045a08cc09b807f0a920f1415b835c869b084c22782f90547077c0888ad30226145c07d855b0026050421084dd057e2b1440780950545084e07081dd042603c40e8844f05f2077c56f82c1022209c41f082430baa062c11682330a4a09443b586df024e0a84268824f0e91084e0ee81df036f113c17c81110226145c2ad801308420afc1c88a990699003e00783f4829b085427f83fb057d002e1008213036e002c2dd4063803208040a6856500c5175e300834506d60e8a258c3af09620c421a6c1d108ed07fe0ff834c8ba7161435e40ab832e02aa2abc041007114b600b801511610d8654c8ad306c1031e06080c711390f86569807904e208740c540e387c212ec1f783fd0bad01e604d80f500f20ce4318834501c508d63e387c509cd07fe0ff85750a4a2ae2058c1f903ea08d40588a86869b0be40ff834d0ae91426227842f08e611dc25d855689ef11ac05c43b3839613f205ccad3150e0fb41d980b90ba501b62278357150e0ffc2ba850908e20c7c56984f700da0cfa1d9c44f150e2b4c1ab81710a5a2ca41ba421987560ecc4aa416d843e0864029816c8bab0dd41ec85d3864e004a2e7c5090fba15d22e4cb2905f1157e2af89f28ac71434379455f85322f2c49945578a4a158a058c03303be02c408481130a2f0f64009832700a5142e1ef82be89fb15d4227842f09f9131626289e68a13113c0e58a6e88f30ffc23c407d82aa01f2024c0490a2d02d605a8ab91731058e2ba833d066a2ad41ff816289bf2f8426d84de80db15d419e844f07fe14942b18ab9097604fc5ed8a6f166e01b40b044df97c22a1c26f811106e913f619f831f150d13ce04d807688f3157423c404d867213cc02644fb83962f021f0c4bb07c111d62ed82bf178a2d02229c7b70f6a2f8220dc7bd17c1101e3d68be087b70b54169888a86771f045f04241894e0902191c323068907de2a883c10a161074229847481df0f0407740e387f60fb419d40118782038c1b78b47074213c41988543141a106c273840707b600440fb43c9887e16ca178c2e102222b4c1e48aed0226077c26e84df00a60bc2208c543074105be0b7841089db040c01944eb880a06f2262c4a7093627aa25fc3b10071111627e82be83eb2e2433d41578136055c13840cb819607d20c2c1cb16c500760c285cf003910ae4488adf1125108e226860c830b14fc215844482f3113c25c81dd150e0d5c0bc81850845122e00d85ca87c3113c490414b889e12e41ab814a85330f844f2829901c1120610c816c88c7006c0198bbd0069111629f8ada87c30a541f044238aba11c201cc01b0071058e0e5816308ed0f962848505088900e601c8938831f063c25f8477071b14941ba4039807e00e218cc0c911c102a62258bad15f202a214fc7890e8e11ac23684870f021e3c24883e5053d00e601c884285d7064c41e81a6858710b44b841bd833211344f8417989722a1c0c281d11691042e47082eb02162f52054c2fd094e1b3a01cc01b15a600e401a8033015220cc1b085cb15a605e415f87e1024505e60a9838c815300cc05b8035032a02a41728b8916f603ac0bc88e1058606f449b42c386ce0c6421188a512521f341618bac88470ad41838642863322bc3e6896914d6189c1fa41bd95a61f64497896f11520c6400c896d02ea2cfa054c039006a00cc18680a903f202c405681d305f2122c009814f037e115c0de848302a6008415f8b010cee0f1c2f984170b5e13144bf40a9807200d401981df15a6238408480a902f2074c0c787d50fb21f943e982b5060e2eaa0c7cb37162902a64708033016e00d40ca8459015224dc070818f031b08fc09d84ea815300cc4708039016e00d40ca80a9060e2bfc49f40a9806a065401980b711c2073454383650152042405d82e105a2108c11f8aef0cb218542ea8a89031a04ec4d7892d096a064a211c1cd0066042405d82e103be2b4c3e98423162902a64a1892f047e04ec05444238316086c08b43619066077c0e681170436088c043814b042d07e654380b1006500e60fc895300722532039c00d175500e601980b7006a065422c8039152e20cc2e5810311c206fc22f897700e624d449d82d3012d01ce1208947115a162411f804700e500e649c8033006a11642578977007203ac0e981bf048225ca01cc4af056a0654470803905ca0d845df84ed0c2a0f7415d8b6705a2064c120896686c313ec1b0403991c20ad40ca82fd08b2074c08481bf06c22efc1b380390c2a2d3407e894086c312bc120896c85eb0b440ed4241833a0b5404b41f992ea24e44a98977129a128c0e68adf006a06540fc893083270bec0c940ab8032080405541f9824225ca0a5c44f150e12e40a58185080e11c44908b4f06c107d62268367047e09042ab418f927a073449340e5833e07d201cc0b7007203940c7417985f6) (ReplayFast.packedGroup 6 0x28cc51884a904c603840d9834f133e2a841f186fb068e07621a7c5250ace17e42ec4347806a149423785f9057d098e29b89cb146212a41a7899f035e0f8c22e863b1522267c4e581af16a5056e51a8a29139628cc51884a9146e098c070853f03661c041a3899f03b205d41f186d30f36056c3948201119203c42f683c707910d1e5188a3704c60fd41a3435783ae1c021a3ca331452038429f89cb095225641e38a1f075a1e2a131ca3314520c044e58a310952098c1a7899f02ea0f8c1a383c684c7098c1a7c3f5139625645bd83c284c728cc5148301139628c4254899f02ea0f8c13183478b4a21f418fc0170a05098e4e589590786272c518899f02ea28cc0d784a912b228cc518899f07c628a450f83ad0efe1bc4361843f04c609ec019431396ca2e82178cb8f07a21eea16dc577008a15cc0fc42a38aee0a8c2b98603045d0a8e2bb857305450b0e48480e1047e090c397429992b221f401d89ca84d30f3415882990e89096e00d898a84af2f44157414b8d82131c36a40dd81ba052c16189cc84ab095434886dd04ae1b8a12ac25504d2096c38742558d42095434d42cb8b0a1b9a153c2a7040a0b2c2cc858b0f410b2e10282a70ea6160c3a7426584ca096c39742c3894228ea144c2a1078a0812139c6bb0ba61aa20ffc7610eca15e43b1414b893212cc4e840dd896e037424f89e8816702cc17c406d950615d2022c06d097201141f5844f15a60d5c0a581fe84bf117c262425d85f612c2127c49d175107ce00d81e0838f071c2454073860201ca0cbc3011755025e0ce80968243065c09041c7838e0d820d1c1bf05e1058e0f981628153068c054419f95a62f820c2c47b08b5059622c825e812f125c04b4121893a048204ec4950a21022e0cf809c80ef2994036cad3008a022c03b84bb0aa201b203bcad3011601142ba807707222a1a03bc0450aea2b4c045807703961f742938a8680ef011446e857502ca0974569808b150e1424292831f06ea13f400f807682cb09741618ad30116011422782cb08da05941448273030a151c2ae863108ea08742054185808a2b4c04582cb04ba093c0c283b285972b4c04580450aea2a1c29283910b9d09be01c894a848f1ba4280821997b62c1a045c08b097609745a5408b808a0734123804504de138c10c82c301162c2408b82cb17c109be123821905860114045844f08ee0fbc1fe8a8705960efa123c045039a086416180450116113c12e82db0396137c1e581ed056215d423884871506091c13742db84ba147a165c7af0fd200fc3ff426f84de2842161c8df008907b60f682c314c22562117c789045e1e2a0f6c1ed146d0b0e1dd842d12d50a8e3c6878b0afe1d1214fc2ad16022e6a149c25113e5098e1e385b284bb0ffc022422f8af21e320c0c181045e0082127c46d073a0592126c5fd0c79091e248834f0f1e15fc3a34233844e107c3994227844e098c12c872c844f1c34129871483fb07f4394824d0e69086625e80448427097434985dd0d1508161538a9f0f1216143a241f183e21b7c268871904aa1cc20fcc373070e0da41c1858d0ead07c6149824f0dbd07b652b82c283bb27944ee850d13a506364f283af076a274a0bcc3c50f1102c601e8038808b022c00d80b1008a07e41b08033006a06540e789f302f20a744c94179816e0a7447f818d1411042e00d81df03b9011614e80b10036022c4dc886d0ffa01140bc81ed03be2a1c00d83e102150116058808b1326006c4dc886d035a005c504804503db00ec4a5404586061ffc3fe8111157e23fc5cf80c90be2106401788bf13e616dc0798a6b008a2d520eec549022d06de02089828163022c0db801b06c202c407881dd0082006c0f6829d15be27020f6c415053a006c2f941dd853a00e20dbc29d0116006c0c7c873007e26fa085c2a3036d038e43f88790a1a221204ac2db0129037625a848881732a9c1a38bb70985025616e85d10bd20b2c53e400f808e003a045c2130172073400d852b15a615d404a84e30bb6081408b808b17b5025604a844f05f202e42ba831f07fe084c0e6801b0a562b4c0ef806d031e12ec1d980dd021e2a8c19f855f0fba0ac44f980b309fe07c204ac44f05f202e41ff85750426073400d852b15a60b0401c8041007a21741db810b09c6038c1b6809509f6091c41582b105321cb411f80e08217084c1608039003602e40e68041007a21741db8307089e0be41b28575063e0cac1ff852b15a605a416881df00da063c1bd848f076603741c940b9817200d401981dd06c207e456f81df05820f6205cc21303ba077c56f85490baa084c0ee852b15a62b7c0ef854902160afc1958b03089e0be41b282390b7602e40f68219097611041898233130a216c0d08226846700ec426887f06f621e44428175075a0a6c28686c504661d1a113c98510b6271c4e48017075a0c0c5474219863e11cc23882830ab20cfc5e38b5483db0744284410b889e172408b40b9842607742958ad315be077c2a48b03044e08e42dd82c1089e24ac4ad8957126625540ba810b049602e425d8961079e086428681ed085e144c28b41ed8976123c22c84f7057e110414f81ed0d8902e6125821312aa255c56f895b0582113c22c80b908e611c413e855312c20f3c21484b30432143414f410b842616ec41f81dd126624ac0d6844f05f2)))) (q (q (q (ReplayFast.packedGroup 6 0x3c40e68b8515be02e403d88bf11fe02ac4c9407b80f628ac090899c80f7030c03d80cd093a101416b81bc819b01e448540c39196048445840b9919e01fe48780ab134901ee462890700f3011c36b406380120114178800900f601fc430845915a610ac44b87bd078215440668079062610e407088270656114441a80c31242011c1ee83ff00c6214203fc07b10c201fc03d800915be011422c80b9035a22242158895111e21cc41382d9096a1014196875f0ee6180415b87790586008433b8416817301fc03d800915be011422c809b111210ac44a888f10e60b6425a80fd080a036203fc87d00f7002403d8ad3017200fc4f283c10aa203340fb841d00fd02e603d800915be011401f80b901da06b44f189db13be27544df88b9093610141d480db0f0a049c35c40b9801201ec01f8adf008a026c05c89e313b6277c4ea89bf0936101407e836901b3185457680210c0a05ac1618aba80f7002406c807b13ca1fc43f5812e80f7002406c807b15be28dc4028807146223241e08551019a0c4c21c89f30656114406089091242011c1ee83ff00c6267a097c3c10aa203340fb807f8626114449083ff03a101ee318809b15c20ce4593807b01ea0fec03c807f043a14144068193041d03664e5800915be011406c8a1f01da06b451a8a29141628c4464849d05ae101406d832d0ebe1dcc3008779058604bc01040ed85ba1eec5c783fb01da0cfa0d6c2ef0a161032097c6b90d9a04bc0f2874c81b3002456f8045013602e406c8a35143e282c518849d080a2bb4010816b05861de2017c017035a00ba05ccadf05ba1eec5c784c311be0cd41f684ef059a0d2410f80b881b318042ba80d8864b0dcc0e3430f85a20c3c1c44261930e070c4eb40cd855215542ca80cc840f0aa4088827101e6077c0ea818b040e2dbc1428545049103a60798136819b0f0407d854b019901f63188261067203a4025807c863b0b6416a89ba8637026c4624131804217bc0988bd28527134c2cd42419532155a11cc19f02221ea2101c3db05b221d2076c31d059103361e080fb0552064c066865681b30d2c10d820281132874039890680cb0ae41ef80648103058415f40598696020404483250c020d040a1808d02aa054c0ce80d90dba19bc076805883270f042aa860682c313641f3415b90f620841968878827f0c14180887a812b1eec5c780350bd202541e840bb806a0aec05d802500462b1c0ac821f14f903fe1f1876e80af015c38d409582b20252076c34509b2139420180890696086c046851902a61bfc1af866e81b31bb43b48153174d0186295816880bf0a14149405d83aa1bc2005c1af036a2132004c00900be002c4f289e113be129c02e8061006603c45c28a990b4a02dc45c88f3006a276c0708367032a14fc1c482d105ba2ee40b089d480c327844ef8939094e0bf4030829d0066276c5dc89bf01fe03b408182d5117223cc07089d50126011c1db83110c2e171c5f68373131501762e0886100ba277c25387f3053a2ee44df89d506d202a44c5819f17a2278c224840502b6276c2ed813f078213e428c80e1035222e400a80d914d219e429b85bf0b5a13d423e415b8326187427a831a80bf002401f805f0016056c52c8893096a2a6401980f1170a169414e8a53016e235c48e8af114960da41b3816082b70024005805f095e0bac54c80f1170a169401980b70472038414e8af101f2056c15a8375048229540cb891e86eb2a640cf8347102e1074096859486d30b6416a8a128473294446a891b053a0d9c50b8af104722922175c03f15a6224414e88730152214420d824111290b0e00f868306a60d643b985ff0f39056e25780e1142e284c50a8af105b20baa008c2dd06ea1822005c009001600440ad89e110c20b840d181bf053a278c4c589d5137e12540dc82d30533075437540118022056c005423985a605861d4832d0725056e01a85a5037e074a008c00900160b8401f8ad30f7a05ea005c00b00be00444ed893900c2278202fc009053a155a02ec5631271002e004829d0ac600e2004c009146e0174519800b002306fc2e5400b939621f40da8299078206fc4cf800b146a125c2248807100a0b8458c8b67057223241ee83e907ee0cc456183bf09ce02dc208400b853221f41828017100e20141708b1916ce0ae446483dd07d20fdc19583bf002213c4060800b01c101760048a3300ba28a44e58301100e20140df82e116ce267c15c83dd035e0cac01980b70472009401180bb146a05cc04888c914f2006402f405d80120a64403880505c205ea004c05d146628c451b815b00120da454c85cb139612a44e580e112b20a54419829f0585002651a8449139628c42548807100a21f418281b50012267c0b080e1007625641e084f91192036400a8a690cf214dc2df8439151216244844161939628c443e8305146a00244cf8807100a2c4c09fc5550bb60aa4278865707820db41b583bf0b66195409f82310bfe05821bacb73174d056e02e815b038e2a641b9c03510662c2408b436996fe172a0adca33139621f41828a310952056c4cf8175063f0f8c18f415b939621f4403819f1625017602e815a86c30a74505405d86c228ca004c1b502ea0f8c00b85410c7e0a742f08a0b143e0524004805c86c3272c518829d1416287c131c2d7012d056e0ad8a351396) (ReplayFast.packedGroup 6 0x44406088c50a1a232a0a5c6ff0b3a09f40ac81e50295015e02b86f0829300340058027037e15dc2c88055012e0e9c06382a704fa06742c0409781f612b42bb879f012e1e2c09cc0c7025a07e2063c507033e15ca04bc577074e160c1d086630f45015600684ad004e15dc00585db13e601542b08529012e2c9c2f48b8f0f762f4410881590736095204bc00b004e06fc00685770b2212b402a85db0ac2148c24689f3052e06cc04b813902222f4415782a70dce0e641ca8157018e1aa209cc57710f2038c3c4874f072a04d41894055801a27cc14b857700a9025e4f981b3004e00342bb800b037e16442ed83a7012e158429181d70b01025e00684ad012d037e2bb83a10cc608ba06dc5370aee0e9c2c7857d0742198c3d040298a1a05e2013c00d005215dc005802701b612ac2c8818d078a1e244ea850d13bd036e00685770016009c014885b1392271c4e68539094a143406d85910f3e1aec26a828303521bfa06dc0c901b6037c47888b709e627ca014c00d0aee002c01382eb0051026610183db10dd009e1708026812f06741ab4029801a12b400580990a72200c01482d105ba0b845048a2b012e067c5174029943a15dc0138029145614343b082d7053a282204cc099001a12b42bb8139033a0a841e286f1050608da09cc4ad0aee0a8404fc3c50f15026600684ad001615dc26a89f30a760a5c02ac2570ea1009e0c183f91722111c11e8026801709b4005401f85fa046c59082f315ea0c42005c00b10c2002c4c58055001a007c255800b0aee06e400b805d013e0b8458c8b6703460ae4011802507ba15cc1988099047a05cc09c853703f204d4117413988ba18fc2f081490272004c088805282c3070c4e0409f8152277a02ec3b513a9015614e800d003e12ac17e800b0aee063402e885d1092217c42c80ff0c2e18a455b81650a7212ac17e805508ba118443183dd05e60b841c082bc80bb007c005800d0aee063425582fd00ba26244c3898301fe185c31482c50222239a02ec00d003e12ac0058577031a06e41e2805c80ab0c1c16a833e803f272c005c29d003e214402a801f0016003404f82e105d5027e256857715920aec15c83dd0046009411e8173013e0ed45ae81a30ae60584169887282c31d741ca81fe813f0bf441180190a05015600f8851053a06bc02a82e105d6002a02ac01f00160034256857700aa21c444382d3013d0156005801f05fa003425683af1112015430b887301ff0c1c2b54055956e07042fb401f807e002e00684ad0aee015416e82e10b22002c43c884d10fe038c16380ff056e007c0b0400b80aa0b8400685770b2212b4005829903220c7c00684ad00aa0b8414c801f032215dc1c38a308323026c2968305133628840c885b885330154170800d0aee0b742c884ad00160a640b08301063f26bc286831b83aa1bfa0b0c5770b220afc0b08313868a28c428686850eea0d4c3bd430185c215dc2c884ad056e28c4163c50d07c61e6214cc30505c212b44cd8a21063e06464cd81751441056e0ba85b880ab002c00684ad00aa0a6204fc2a10699015602a87b10f6621e40bd82c710fe0b5c4364055933e003402a82bb07ba005418284ad004a05cc281405784fa0a9a02ac05500ae2b24464405795da231a02ac00b001a12b4180831b00aa0b44189405586360154006853906ee002c2568577069221e40ad83ab00ae1d8c3ad81910eb9015e006831b00ae002c1a487b10132027c19a84270bd10cd643c87b30f6221b416b817b10fd015e18d800d095a002c1bb8335060214e41a0805706270b841bd831308aa0cb42df899b14422b041f1870880af19d437580570ec50d2618084ad0626115419585bf057a2b041ee870886370034256857706920dd404d831b11620eac1c182e1003e232c1c3c50d01fd0e0e1bb800d095a15dc1a6437586920034256800b06ee0cd41c188c51162008c17088cb02ea14341ba43838a720ddc00584ad143e0eac0798577078a1e2c11b86f086f7002c2568577109a21fc071817506eb0f8c21a867d0e1103fe0ba80ff0c561b421a4c341013623221a0c2d1004507060e0870880af0a0c14080570d590cd62bb89f30a76076419a433f87c60cfa11bc577046e2dac5a782a6867f12ac29c8bcd04b90cd626a87008627036c29c84550b0e16f41798bee861f2cbc31d8bc284f315dc14082790a290b2e165870281ef0c3c18e836711e903a65d782ba818b0ea41968367018a0e4a03dc09b01d1018e24e85de801b018c04a807b0012018c01a8195006603dc54c80f1170a0114006819393b6038445c8193059b26fc065c2fb019623ca0c9c9d9001e23e2006c009008a0ef403d8063006603dc54c80f1039a2e1456f800d017203640c989ed03ef265c0558900832701141de8193131e04844fc40d9918222cc09088d0817327ec4d688d301562462006cadf01e2073401980f7029a00d40ca8b8503ee0b0c07084a305f60b3405c80d9001a19a410088e8859b128c17d80cb059a0b4c0de840512350b36488812111d90b0e07082fb0586226c05c800d01b10b0e17d80cb114107de01980f7039a2e140fb80e1041f083c007891e841f26a4055891283ef03c446c4193922a02ac4d5412f922e02ac4d740d98452266205cc367120501ee03189cb012a002402283bd00c600cc07b89f31532)) (q (ReplayFast.packedGroup 6 0x9c16083bd0085009e00584c9000a0ffc0e5815f03e50056002800b001a0aa400a80fb0aaa195c1e081370cee2b3200ac04500160034002802b00b204440cd8a29100e24245cf819f0be2081c464400580160014170851c800b0014005800d0782009c01884c90aa210e402e807901c22a6400a886080ff0bbc20985e3057e087c3e7401585fe22e400a841911e501e6070805d000a0a7454c8ae5001600c42648005053a0ef402e807911ba0b4454c848f007e025c44a407995320a745728a99007e2254039c8910242214202ec9cb13e6002c01884c9053a123c02e808311b90176018829d077a282c021c079146900c60058005001a009c54c8ad3008a0444241811305f20d942ad80130062067c021805d01c2101c3fb87c30f920bfc0dd85f080bb001454c80450222002c24182f906ca067c0218ad306b9010e4f987b310161fac3e387cb03621d9a018c11303be0f040a0842109ba0afc40782ab024604da013c3c1013603d401683a4800b002c569800505c2003e0138025087a0af4149817a800b0a74005848f000a13241de800f139600c404482d100862e1401a81950325010e4ed80e1117221844ea81a5014500c64ed80f10222038414e8091034a0b344f1400f853a002c00284c9077a123c0188b8501e2073401a8089032a0b4402180e1001e02e406c81f709d604ba007c05d1186240c0078a1280bb017416184eb135e02ac48d405d841e2362021c3bd13e601cc021805c80f328c4090899e80bb23fc45f8079141d010e02e807f09d60332018c29d0016001426483bd008600c404482d101c2123c01f8895007e21cc04bc4eb112100c6021829d000a0ef400580e1053a2bb41688111091e00fc018888e8123123c14e811115da0b44018c1e9112a21cc4488889081220d407e803106ce18541c986050519010e14e80050016132424789f300860224041c2d101050226011802505760ae446e8a7d07f60c840b34083877a282c51a84eb1461010e002804280e7282451584eb145d010e5868270800b0a7400289cb00e6010c1b489de80e7002c00680450106001443040438016123c0068045010600144f080e1139604441ea89d513b607a400f4005808a002c0068083053a2c2c2438111048611ec2bb848f023200140398043007e0384088810d0486077c044819f0472114c3dc800f0f4d02260eb809101120082048c20d02520942021c2a5008627ca039c07301c1020e019834701f204940938055833e1414566404383ae0154086868b0d2a199c29082910ada19842e1804300b228a411f8b9f121a14fc1874073808a0a740028b0b0222090c0ef800b001a2b4c04d80f104e2075c02a8083007e02240cf8239067601cc3dc408983ae0224427888b01522232041c29d1616044412181df008a002c00680830112067c405880300e61f2a044c18b15b208ec11681f104a22b8c2d3814106aa0a3c00940838112288a036cb8f07da026c26184ef15ad017606188ce803f14fc1d4801e80b30c14052405789ca050202ac19d07aa0dfa016c5a716ed009e04d8442801b133c02284cc8017002c02282f1005a002c022800d0aee2b7c06e802700ba2ee44ef836913aa26fc4f1850d0062097418889db05fe2a644304031880a187430c85b50c1e062421983dd02e60afc010832b01220d8a016c9cb004f002c022800d0aee2b7c06e802715a600b42ba83ff039a01b401f803111121ef459183b508a22fd43c4402d80160114013800d0aee2b7c06e803f00622a642c8885110e622544488b23005900c6013803f001600342bb80450ae62b7c06e835b078a0a8c37282890f122c8c01985a5006a07bc098402780160114006857715be0374013857500da15cc5e8803108f20abc16d8395054d00c62bb806d078a0a845188187143d009e013800a805b10140ba802c804f2b7c0228027077a267c5058121146100b63ce816b0da100a6090884c804f011451a400b801627840138a990051009e0068027096e002c2bb80290b4a038426a835b00aa14f45294029804e002c01f8892804f28cc005c00d0aee002c0138a9900662e1404a8031037e00d42c880b709aa065401480e10a7600b4255818d0f3e077407b801e805b27244e389cd137223c41d584a5056a2c840cb40298016009c01a8195153200342bb803109aa06fc2c88095170a00cc2568af1005a0d6c02a85390a7609ac01489f880ab00342bb809e805b12b42bb89f30a760a5c044879f0ea214340998a2b07561e2a013c29d00aa009c0068577001606fc2c885db00ae12ac063805d17a22ee402c802d0a6e07e4096822e805b06fc2bb8591095627544df80fb00ba031c04180fb00ba12ac17e8577037e164407f8617156e00b4286856910c500b63f886bb0f120e5415f83dd08ba124c016840710cd020e3cf85d703f208bc3be81350d0e0d644ea405989560bf42bb80e1055e14ec0fc82050ac20e641ca852904e60ae415f826505a20f745e740579396015602a800b037e0baa02ac00d095a009c2bb800b037e164402a85370a7627cc07d80db0272037a02ac29d00aa0034013800b029221f42bb80c7037e164404b80fb095a04640da827900ae0e5415f83dd00b2117432086250296030413e81350d221bb436e86ef0cde13a402d822b010503062bb80c701f609cc16580fb02ae) (ReplayFast.packedGroup 6 0x5441040c1802a229a05dc015116d02e600a8a348167005451740b1802a290a055c015139502a600a8960814b00544ab40a3802a255204fc015144d027600a88ea813700544e64099802a28c204bc01512b5024600a8a3c8117005445f4089802a264a041c01510d9020600a8a0880ff00544dc407b802a284203cc015130901ce00a89a680db00544954065802a22c202cc0151099015600a89a4809b005442d4041802a21fa01ec0150f6500e600a8005126500ae2f280e4803b16ac0064015803a0c3400d8005002a011414e80390082278200ec29d0039009e56b82dd05920f5c5d3401d803600f400e401f8202013200ec30d0036001401c8041003a006c4dd801f003a0c3400d800500720c1c01a8033032a02dc032802709820ec422584a7063a046c13081c901c1009e00a830d0036001419289d2803f0074186801b000a00e4020801b10b90076186801b000a00e4020801d061a0054022801b004d0076036830d0036001401a8033032a02dc00e81bf16f6038401580bb05a2007c4ed402b80360074186800506e5007601a801b061a001400a8045003a0cbc0ef802903a6118c0e28737005500760e3801585e2006c00a830d000a007401c403d861a001414e80b0802b005418680790582015400d8005007200f41748562807b01e4160830d0036001401c8055007a07342b1403d80f20b04186801b000a00e4020803d002a016454b886080b301e4160830d0036001401c804101c2015456f8015029a01ec0198833006a02ec16889d513be01e4202849b00aa0b0400a801b061a001401c8adf008201fc1db898b00b2080445c4059816e2b7c039871d08d6016203dc01500f2015400d82c1061a001401c804101c2053401e8ad315be14ac2bd885d0132212440e849b080a0edc10080cf00e613342a881d100f60bbc36d87250e3a099c2d5871680f70afc228847680e703a4391871f0d3610dc02cc397057d015603c82c1002a0c3400d800500720164019810300f606fc2648055061a0014039407b80f2006c00a85cb00b30b041868005007200f40208ad310ca217403d80590af501ee160830d000a00e41db82d3092a0c2417e817c80f30054178801b00f22a5c0c7407980f20bc400d807b039a063a03dc01500f20bc400d807b061a001401c818f048220cc4c188b511de022c070407b85d2063a03cc30d00360014178803917660c3400d801500f606fc26482f100f22dfc120803513762704070819505b207ec004407b803600542e5807980360bc40c74073801215dc1dd8268802b0a7400a830d0036001401c804113b50196186801b000a0cba00ac29d061a006c0028039002a007602089e2802b0a74186801b000a12fc01c801500ca0104070801d15be01b40e68035078e06540658b2d029a06b445c89df04b61014100871c803b0a74186801b000a00e40208073003a0cbc12f401d80360c34002801500e60a7401c8041097e00d400d80e106120bec186800503a606fc05d82d10622185c3148ab7003a2782039c29d00db0c3400d80050ac9019614e801b061a001401c8041137d005614e830d0036001401c8041007a00545c4806c80b30b840304015853a0c3400d80050072016401e8041056a12fc032801516f601b600d8860802b006c4c68849006a00cc2318195016e00544734065853a0c3400d80050072016401e8041056a0c2425f814300da01cc172846300ca0b4402a830905f60c4430b844d0c1a23d40e188f680e70c34002857b03d62192036c30d0036001419782e1061a017600d800515a6018202cc29d061a006c0028039007a0a7402c830d0036001401c805d16f606da02cc05917120a7402e4059853a006c036805506120c3400d8005097e0bec02c80bb05a20c4430b85eb084a05844e1406d861a006c002832f00b30c3402c405d861a006c02cc00515fa00e202ac49b08cd014e2bb800880872a440ed403f842a0cdc2224031840219b2016c1e1022a02b4240402b8066077c5bd81c50026014c147808080532d6401a4027861a123c2558008802b112424a8367177e0bd404e400f848a14c4059400b8bda17bc0104005802a002c56f8ad3000a003c17082bb07ee0fa421d80270346132a013c2a90aaa13c41e085b10a0e0efa007c01500160b84569800e802b0a740148015000a1694015804510c2225401388730b4a1be4039402b800a1694014800b09922b4c20d80050b4a00a400a8891112602a44284029800a002c006802b0992154c014865701de0f041d28331005900a6018800b0056132407680310052002c01584c9002a0ef404482d1091e276c08888b911e603144ea4031801600ac264806d000a0034014801505fe0aa424783bd15da044403d82d1074e0c4430b8615006227144de88ef089a03243264031856a276c479842313c500b60f9822102d900ae14e800b000a0034015803100520054247802d0222067c5dc87ef0fea1f0c3e487e9007e1fb2016c00b000a003401584f3041603cc04d82a9033e00b426d8286807f0b540624031855215541e080548057011400a802913c2277c054825a805300fc00ac361000a169400a885b10fe00ac441830b004e00a2015c0050b4a00543d9887f10b6002c00680451102067c0ce8207109a112c410801982ea0f8c00c870516be23ea00ac9cb002a))) (q (q (ReplayFast.packedGroup 6 0x924193801302aa054c5b68285006a041a01fc01b001a05c201cc22305f22834027808f0651007e15c82e1003e00e410d801b000a0acc2c8800d007e006c00680050ae60f3415380cc807f086c00d80050566011400483cd00c500e601c80450aee007c15c82e1057e2b4c00d8005007e15545c580090216088c2ed83f1077e241201fc01f04360afc01f804916d900fe01c800f008a15dc00d803f0906002201fc01b003e086c00282ad008a088c56982f917260db41b58aeb038e076401f810500bd00e600f801b1701007e15c82e10036007c01c8577001a164400d80050aee0ac402d8063881e0a9a02dc01b000a15dc1e64039803e04b415c82e10f760afc569801b000a00e41a5811710660dbc03e805100e601ec02280c90aea15441f683fb086e00fc1d180af0112022c234800b0b2a139c29a85a300b6018c0f380aa80c7006c0028063019601bc03f405b83fa016c39d83510e9d022e0f885fb1529022623585ab03e101ee03e836f1066006c09682b905c20afc00485970b4e003c0eb83a303e202b40aa803e80e701f41b78833057e0f74569801b06fa0e7c2a1854d0aa202dc056800907a6123c2738135025e0e3c01e406f8076020a02dc7410b5e14bc395805b04b201bc38940638156026405c849d080a1d3202dc73f0ce60d7c39c40398036279415c82e101221eec03d809f0b220034002801f026e0ac401c80fb09521cec3a7835116161cf201cc0450aea02c40908072803f007c276801b000a00e408889e5007602a201cc5551716045a00fc4ed05720b843dd801b0aee16440318039003e016c04d850d01dd016e15c82e10036001402d850d0305016e01d8096807303740228081020212b404d401f8f760ae417084ed0aee1644031801b001a0afc3ba801f0116032200fc5910036003427683dd15a60014081803904de025c0cd81850dfe046c02280f70112007c0ae844b01821c9c02d8ac28117006c2bb800d000a0ee41e6878880c7006c2bb800d000a038c08a804d0082048c1dc806309661e243a78775161617143bd83530d0902260bb831a810312cc25280f280eb006c0554063809a0a6c088401f82fe007c0ea404b8952056a021c44b0276029a01bc045000100be0bc813e805b0b8c5c683170049000600d80c9000a000405980e9003a025419780350102036c16b802d025a073c13180de805b03a405980db093a053200ec0a501d200ec070400181560324002801d000200b40758032805b001406580078076033a000c01d0002032c1d6800700660cbc01a8283099205841e382a30011001e065802f000200b4065800702d60eb401d829d0186044c041832d06ce05245d2402d803a032c172802d005f00ec093402d8002007417280cb075a2b4c0168161078e00bc0ce803701aa033a01bcabd0096039c34786b503aa053c26480b502a60b841f2402f82d604bc09280b501aa00bc07f402d85ca05ac1d680bf000e00ec016829d037e020c1318040805b044c1b3819d092e11240c3805905ba010c212401180760162003c03b02490006055801d0022032c0c68b8901da2b7c061812701060104202849d05ae11340af85e70c8e000400385c701a1004600e803715be0044093803d0082058c02c812105e2020a008c03b003a046c081816315be01b404b8011024209ba00ec0ab003a063c09680cb075a0a540678033065e00d4264800b078e1d14031847f02610076055818f025a05b41d6829500ea007401a803303ea073400583c7005a0cbc0b381ad0e2a1d0c045820100aa0ccc044408b818a01940458121021900b6167802c803b04b414a80d7075a049c08780c3065a024c05e83df15be03b4206804101061274202801c817b19ac12686a480eb05b40c483c7017204b414a83ad006600d40058b2d02960cbc04c849d0e8a11ac236800d057e1d2431b8075044e008405e85f50b610626096818f024e2b7c14e80410312020a00ec6b90d4e0074359416d831e04540b6811a831f02ac0c6c03b0195062624e82d7029b10140a64187822601640418367056a0c2c114402f805e16fc5448424830700ec051417d88962cc20b9c173001105ee06a831882e705ec0b94171881e05c20bdc48f095a00220bcc62d15822f0a0bac38d05f102d60258bdb016903661d680d88033067400c4173894a026a0b6c1cd15be01b404b8121012a09ba031c47b00c502fe05f80d5022505ae1bb8303002a04920b3cab3042a13fc15f4161891e2abc0b041659776091a005c27b001505860f1800882bf0c2c127405186e201420abcad30431053618581bc82970fec19e82be82930fcc313413f87160b9c1c24139837619e2090c30b024100c60498030802b005409f405f802a017a09bc0150abd038e00a80e2826b005411a4133802a2c5a098c015147d04be00a880a825b00544f94129802a1ec2093c0151105049600a88808247005443c411b802a257a08ac015107d044e00a883082230054442410d802a232a081c0150fad040600a8a3881ff00544d140fd802a28ca07dc015148103de00a895c81eb005446640f3802a273a078c015144503be00a89c681d300544e440e5802a1faa070c01510f5037e00a8a2c81b7005451540d9802a28a2067c01510f9033600a8a36819700544ac40c9802a287a063c0151191031600a88ce8187) (ReplayFast.packedGroup 5 0x46401981cd006a002c0008aa305260f1c2fc824516122c0c0c0823301b210c2009c01b032a00d40d281990099003600d807904960004022803b01f20162001c24b0232050c00180010012006c022800d1546051c2fc81d3006a091400a810f042500360a18001008a0464569801b049600340ec81df178e004c0a084dd09c22b8c0b48b15048a0b842c98ad9045a07c2006c01b0051000e08c80090036000c54b883300660e5c1cd80350016092c0a18009028e04641218233023e047406382010ce2021c08b400380120ce400d800d0496050c004814703a2007c00b801d0192034c1958ad315be008407280bb08a20804049807700060f7401585cc8043092c0a1814703a200ec00f401d8496046407a80f3003a03c200bc0d3002d007e006824b0232030c0268123003b08040188295049a1b6200bc01b002e04e42df8ac10bca2a2400e83dd07c62d9c01d809a803b0c1400b8042802b034c06b80e0801b06840d5804c8013006c002801f002a002401982bf006a2dec0a981590026008405680670211002600a8b4300360014004809b012e00ec02040098686007c00d8005003a01d406780150aea006c0028009007603da004c0cf0012123c14e80150aea05ac00d8005033a00340bd803b04de238432f82b506ce2bec0be400d802a15d402480090072006c5a1800d00ba0a74013801f15a600145798bb1078e0d2c028804f00961684242859f0ade1afc1bc827f02c9012e5798051009e2ec45a1857500961ba452f823103ae0a0413a85b0809f1004573404b80a22ec4579801317b605bc09e82250096143c573404b89ae2f6c2ba865502ae1afc10481d70a9e0592004c009002a15d400d805280130a740248015168615d400f801b000a0f3c00481ed01021dfc200862b0a3605c411784570ae1012600f8000802b0ae400f802705c2005201cc01b000a14aa00ac001008a006c002811708c603f400a801b000a00e4036803f802201e201cc01b0072026402580aa8073005c06740278072007c043821f0436006c0028027078e013c01f8355166610fc328818a807f006c00280ef01460124197803e809f087c04680570689012601c801b0436087c10b4039803e00e4000403f8076048a01ccb430aea088c10d801f15a6006c00287bb057e10041e3851900720bdc5798323007e15dc00480490b52013c02f815308ca016a02fc01b000a17f410d8b43057e100428c801f078e00d402f810704ee2db202fc28b02aa021402dc3550191013e299824880932d0c3dd82bf15a6100400f801b000a0f1c10d851900720bdc01f8acd15a6088c57982f7057e15d4292834f02ea)) (q (ReplayFast.packedGroup 3 0xc09682e5019d001e01d80748007000c005800d001e001c03a4011824a01040918263024d003e08c8372801b006c12580790332003454b883300ca02740998035047e011c0e9804500aa1134176400d803600fa005c0030016003400d80790022006c01b8028801b002c004800d006600d4035807115b9003601b81bf00120cac00a800d001e03840208125024605ac29f84a9075a00ba007c1bf006e00ec006c01500120cac00d80e901e603bc29f83ad027e18b456081a7091e05ca005c003001a004c125811900160054087801b049600dc0eb801b04960a7c1a7800f0d1a1a4c129868a80172b4c00d80090496) (q (ReplayFast.packedGroup 2 0xc096800b000213b4094800b024e006c026803d00020024001812d06620cdc00682e105ba0adc0208083002205140908058801b04a400d811900c1002e0058003025a0464006800f0186016402281250036013401e8ad302d20b8422580190081003e019832f01d6042a006c003025a2dec067400b800e) (ReplayFast.packedGroup 1 0x5000600040654005862a0b7c012802d00362b4c0958b8d16220874110802314fe054403480a08007006c0024001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17498 : (runProg 6 (evenMask 217) (s17498,get4 s17498 0) p17498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h47 h68 h71 h85 h98 h102 h103 h108 h111
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u4 := (R u68 Z141 68)
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u79 := (R (R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72) u103 103)
  have u87 := (R (R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72) u103 103)
  have u15 := (R u79 Z724 79)
  have u23 := (R u87 Z1148 87)
  have u95 := (R u91 (R u87 (R u79 Z1596 79) 87) 91)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s17498 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6584 u47 47) u111 111),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1324,(R (R Z7725 u47 47) u111 111),Z1324,Z1324⟩,(R u98 Z2587 98),Z3619⟩,⟨⟨Z512,Z7013,Z512,Z512⟩,Z1544,(R Z2832 u23 23),Z5039⟩,⟨⟨Z716,Z7364,Z716,Z716⟩,(R u37 Z1913 37),Z2998,Z5504⟩,⟨⟨(R u68 Z1029 68),Z7486,(R u68 Z1029 68),(R u68 Z1029 68)⟩,Z2350,Z3269,Z5840⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z6909,(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨(R u91 Z1391 91),(R Z7799 u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2656,Z3708⟩,⟨⟨(R Z614 u108 108),(R (R Z7183 u47 47) u111 111),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1643,Z2868,Z5134⟩,⟨⟨(R Z800 u15 15),(R (R Z7391 u47 47) u111 111),(R Z800 u15 15),(R Z800 u15 15)⟩,(R u121 Z2100 121),(R u57 Z3118 57),Z5636⟩,⟨⟨(R u21 Z1101 21),Z7542,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R Z2379 u102 102),Z3295,Z5870⟩⟩,⟨⟨⟨(R u8 Z373 8),Z6940,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1483,Z7816,Z1483,Z1483⟩,Z2690,Z3814⟩,⟨⟨Z676,Z7259,Z676,Z676⟩,Z1765,Z2893,Z5369⟩,⟨⟨(R Z878 u85 85),(R Z7437 u108 108),(R Z878 u85 85),(R Z878 u85 85)⟩,Z2170,Z3180,Z5730⟩,⟨⟨Z1134,Z7656,Z1134,Z1134⟩,Z2477,Z3380,Z6092⟩⟩,⟨⟨⟨Z482,(R (R Z6977 u47 47) u111 111),Z482,Z482⟩,⟨Z1512,(R (R Z7848 u47 47) u111 111),Z1512,Z1512⟩,Z2777,Z3884⟩,⟨⟨Z699,(R (R Z7302 u47 47) u111 111),Z699,Z699⟩,(R u98 (R u68 Z1860 68) 98),(R u121 Z2939 121),Z5443⟩,⟨⟨(R Z933 u66 66),Z7467,(R Z933 u66 66),(R Z933 u66 66)⟩,Z2242,Z3206,Z5783⟩,⟨⟨(R (R u87 (R Z1196 u85 85) 87) u95 95),(R (R Z7679 u47 47) u111 111),(R (R u87 (R Z1196 u85 85) 87) u95 95),(R (R u87 (R Z1196 u85 85) 87) u95 95)⟩,Z2552,Z3491,(R (R Z6332 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1348,Z7770,Z1348,Z1348⟩,Z2626,Z3649⟩,⟨⟨(R u91 Z548 91),(R (R (R Z7017 u47 47) u108 108) u111 111),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1550,(R u87 Z2845 87),Z5089⟩,⟨⟨Z720,(R (R Z7372 u47 47) u111 111),Z720,Z720⟩,(R u37 Z1961 37),(R u121 (R u91 Z3040 91) 121),Z5508⟩,⟨⟨(R u68 Z1035 68),Z7506,(R u68 Z1035 68),(R u68 Z1035 68)⟩,Z2354,Z3273,Z5847⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),Z6917,(R (R u68 (R Z192 u67 67) 68) u72 72),(R (R u68 (R Z192 u67 67) 68) u72 72)⟩,⟨(R u27 Z1397 27),(R (R Z7803 u47 47) u111 111),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2662,Z3743⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z7196,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1648,Z2872,Z5144⟩,⟨⟨(R u79 Z809 79),Z7402,(R u79 Z809 79),(R u79 Z809 79)⟩,(R Z2112 u97 97),(R u121 Z3138 121),Z5648⟩,⟨⟨(R u21 Z1105 21),(R Z7550 u108 108),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2446,Z3305,Z6040⟩⟩,⟨⟨⟨(R u65 Z434 65),Z6947,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1499 u85 85) u95 95),(R (R (R Z7823 u47 47) u108 108) u111 111),(R (R Z1499 u85 85) u95 95),(R (R Z1499 u85 85) u95 95)⟩,(R u37 Z2703 37),Z3821⟩,⟨⟨Z680,(R (R Z7267 u47 47) u111 111),Z680,Z680⟩,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2908,Z5404⟩,⟨⟨Z906,Z7442,Z906,Z906⟩,(R Z2220 u108 108),Z3193,Z5736⟩,⟨⟨Z1138,Z7661,Z1138,Z1138⟩,(R (R Z2484 u108 108) u111 111),Z3415,Z6248⟩⟩,⟨⟨⟨Z489,Z6986,Z489,Z489⟩,Z1517,Z2786,Z4455⟩,⟨⟨Z704,Z7311,Z704,Z704⟩,(R u37 Z1876 37),(R u57 Z2949 57),Z5462⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R Z7471 u108 108),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,(R Z2299 u47 47),Z3210,Z5792⟩,⟨⟨(R Z1223 u23 23),Z7683,(R Z1223 u23 23),(R Z1223 u23 23)⟩,(R u98 Z2570 98),Z3517,Z6460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6676 u47 47) u111 111),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1356,Z7775,Z1356,Z1356⟩,Z2644,Z3668⟩,⟨⟨Z565,(R (R Z7027 u47 47) u111 111),Z565,Z565⟩,(R u27 Z1566 27),Z2860,Z5098⟩,⟨⟨(R u79 (R u71 Z752 71) 79),(R Z7379 u108 108),(R u79 (R u71 Z752 71) 79),(R u79 (R u71 Z752 71) 79)⟩,Z2032,Z3096,Z5596⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u23 23),(R (R Z7517 u47 47) u111 111),(R (R u21 (R Z1066 u5 5) 21) u23 23),(R (R u21 (R Z1066 u5 5) 21) u23 23)⟩,Z2361,Z3277,Z5851⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z6924,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u91 Z1424 91),(R (R Z7808 u47 47) u111 111),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2670,Z3763⟩,⟨⟨(R u79 Z648 79),Z7207,(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z1656 u95 95),Z2876,Z5172⟩,⟨⟨Z816,(R (R Z7406 u47 47) u111 111),Z816,Z816⟩,(R u98 Z2148 98),(R u121 Z3149 121),Z5661⟩,⟨⟨Z1109,(R (R Z7559 u47 47) u111 111),Z1109,Z1109⟩,Z2450,Z3313,Z6070⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z6954 u47 47) u111 111),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1503,(R (R Z7833 u47 47) u111 111),Z1503,Z1503⟩,(R u101 Z2732 101),Z3830⟩,⟨⟨Z684,Z7279,Z684,Z684⟩,Z1818,(R u57 Z2929 57),Z5412⟩,⟨⟨Z913,Z7458,Z913,Z913⟩,Z2226,Z3198,Z5748⟩,⟨⟨(R Z1142 u85 85),Z7665,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u121 Z2516 121),Z3441,Z6304⟩⟩,⟨⟨⟨Z498,Z7003,Z498,Z498⟩,Z1524,(R Z2800 u102 102),Z4980⟩,⟨⟨Z708,Z7335,Z708,Z708⟩,(R u37 Z1883 37),(R u121 Z2975 121),Z5490⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z7478,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,(R u101 Z2320 101),(R (R Z3260 u95 95) u111 111),Z5805⟩,⟨⟨(R Z1253 u72 72),Z7702,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u98 Z2577 98),Z3524,(R (R Z6474 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6901,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1380 91),(R (R Z7788 u47 47) u111 111),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2649,Z3691⟩,⟨⟨(R u68 Z596 68),Z7177,(R u68 Z596 68),(R u68 Z596 68)⟩,Z1622,Z2864,Z5116⟩,⟨⟨Z777,Z7386,Z777,Z777⟩,(R (R (R Z2061 u72 72) u102 102) u103 103),(R Z3102 u108 108),Z5606⟩,⟨⟨(R u21 Z1097 21),(R (R Z7534 u47 47) u111 111),(R u21 Z1097 21),(R u21 Z1097 21)⟩,Z2371,Z3283,Z5857⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z6932,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R u91 Z1428 91),Z7812,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2677,Z3800⟩,⟨⟨Z672,(R (R Z7233 u47 47) u111 111),Z672,Z672⟩,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z2886,Z5183⟩,⟨⟨Z830,(R (R Z7429 u47 47) u111 111),Z830,Z830⟩,(R u98 Z2161 98),Z3172,Z5717⟩,⟨⟨Z1114,Z7652,Z1114,Z1114⟩,Z2454,Z3373,Z6080⟩⟩,⟨⟨⟨Z475,Z6973,Z475,Z475⟩,⟨Z1507,(R (R Z7843 u47 47) u111 111),Z1507,Z1507⟩,Z2753,Z3868⟩,⟨⟨Z688,(R (R Z7285 u47 47) u111 111),Z688,Z688⟩,Z1835,(R u121 Z2933 121),Z5432⟩,⟨⟨Z922,(R (R Z7463 u47 47) u111 111),Z922,Z922⟩,Z2233,Z3202,Z5752⟩,⟨⟨Z1147,(R Z7671 u108 108),Z1147,Z1147⟩,(R u121 Z2532 121),Z3469,Z6328⟩⟩,⟨⟨⟨(R Z507 u66 66),(R Z7009 u108 108),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1539,(R Z2805 u102 102),Z5022⟩,⟨⟨Z712,Z7341,Z712,Z712⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R u121 Z2979 121),Z5494⟩,⟨⟨(R u68 Z1021 68),(R (R Z7482 u47 47) u111 111),(R u68 Z1021 68),(R u68 Z1021 68)⟩,Z2341,Z3265,Z5828⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z7719,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u98 Z2583 98),Z3572,(R (R Z6514 u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6608,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1331,(R (R Z7726 u47 47) u111 111),Z1331,Z1331⟩,Z2589,Z3620⟩,⟨⟨(R u27 Z522 27),Z7014,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1546,(R u87 Z2836 87),Z5047⟩,⟨⟨Z717,(R (R Z7365 u47 47) u111 111),Z717,Z717⟩,(R u37 Z1914 37),(R u57 (R u27 Z3012 27) 57),Z5505⟩,⟨⟨(R u68 Z1031 68),Z7503,(R u68 Z1031 68),(R u68 Z1031 68)⟩,Z2351,Z3270,Z5841⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R Z6910 u108 108),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨(R u91 Z1392 91),(R Z7800 u108 108),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2658,Z3727⟩,⟨⟨Z618,Z7191,Z618,Z618⟩,Z1644,Z2869,Z5136⟩,⟨⟨(R u79 Z804 79),Z7393,(R u79 Z804 79),(R u79 Z804 79)⟩,(R u121 Z2102 121),(R u121 Z3132 121),Z5643⟩,⟨⟨(R u21 Z1102 21),Z7543,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2380 u102 102),Z3296,Z5871⟩⟩,⟨⟨⟨(R u8 (R (R Z375 u4 4) u7 7) 8),(R (R Z6941 u47 47) u111 111),(R u8 (R (R Z375 u4 4) u7 7) 8),(R u8 (R (R Z375 u4 4) u7 7) 8)⟩,⟨(R (R Z1494 u85 85) u95 95),Z7817,(R (R Z1494 u85 85) u95 95),(R (R Z1494 u85 85) u95 95)⟩,Z2692,Z3816⟩,⟨⟨Z677,(R (R Z7260 u47 47) u111 111),Z677,Z677⟩,Z1770,Z2900,Z5399⟩,⟨⟨Z883,Z7438,Z883,Z883⟩,Z2172,Z3187,Z5733⟩,⟨⟨Z1135,Z7657,Z1135,Z1135⟩,Z2481,Z3395,Z6188⟩⟩,⟨⟨⟨Z484,Z6978,Z484,Z484⟩,⟨Z1513,Z7849,Z1513,Z1513⟩,Z2778,Z3888⟩,⟨⟨Z701,Z7303,Z701,Z701⟩,(R u68 Z1863 68),(R u121 Z2940 121),Z5450⟩,⟨⟨(R Z934 u66 66),(R Z7468 u108 108),(R Z934 u66 66),(R Z934 u66 66)⟩,Z2249,Z3207,Z5784⟩,⟨⟨Z1201,(R (R Z7680 u47 47) u111 111),Z1201,Z1201⟩,Z2554,Z3493,Z6336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1350,(R (R Z7771 u47 47) u111 111),Z1350,Z1350⟩,Z2639,Z3661⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z7018 u108 108),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,Z1551,(R u87 Z2847 87),Z5090⟩,⟨⟨Z721,Z7373,Z721,Z721⟩,(R u37 Z1970 37),(R u121 (R u91 Z3041 91) 121),Z5587⟩,⟨⟨Z1037,(R (R Z7507 u47 47) u111 111),Z1037,Z1037⟩,Z2355,Z3274,Z5848⟩⟩,⟨⟨⟨Z247,Z6920,Z247,Z247⟩,⟨(R u27 Z1398 27),Z7804,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2665,Z3746⟩,⟨⟨(R Z643 u5 5),(R (R Z7197 u47 47) u111 111),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1651,Z2873,Z5146⟩,⟨⟨(R u79 Z810 79),Z7403,(R u79 Z810 79),(R u79 Z810 79)⟩,Z2117,(R u121 Z3142 121),Z5655⟩,⟨⟨Z1106,(R (R Z7552 u47 47) u111 111),Z1106,Z1106⟩,Z2447,Z3310,Z6044⟩⟩,⟨⟨⟨(R u65 Z437 65),Z6950,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,(R (R (R Z7824 u47 47) u108 108) u111 111),Z1500,Z1500⟩,(R u37 (R u21 Z2710 21) 37),Z3823⟩,⟨⟨Z681,Z7268,Z681,Z681⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2909,Z5405⟩,⟨⟨Z908,Z7453,Z908,Z908⟩,(R (R Z2221 u108 108) u111 111),Z3194,Z5737⟩,⟨⟨Z1139,(R (R Z7662 u47 47) u111 111),Z1139,Z1139⟩,(R Z2485 u111 111),Z3417,Z6264⟩⟩,⟨⟨⟨Z492,(R (R Z6987 u47 47) u111 111),Z492,Z492⟩,Z1518,Z2792,Z4912⟩,⟨⟨Z705,Z7312,Z705,Z705⟩,(R u37 Z1879 37),(R u57 Z2956 57),Z5469⟩,⟨⟨(R u91 Z971 91),(R (R Z7474 u47 47) u111 111),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z2307 101),Z3211,Z5793⟩,⟨⟨(R u87 Z1228 87),Z7685,(R u87 Z1228 87),(R u87 Z1228 87)⟩,Z2571,Z3519,Z6464⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R Z6680 u47 47) u111 111),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨Z1357,(R (R (R Z7777 u47 47) u108 108) u111 111),Z1357,Z1357⟩,Z2645,Z3670⟩,⟨⟨Z578,(R (R Z7028 u47 47) u111 111),Z578,Z578⟩,Z1606,Z2861,Z5100⟩,⟨⟨(R u79 (R u71 Z755 71) 79),(R Z7381 u108 108),(R u79 (R u71 Z755 71) 79),(R u79 (R u71 Z755 71) 79)⟩,Z2054,(R Z3099 u108 108),Z5600⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z7531,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2362,Z3279,Z5852⟩⟩,⟨⟨⟨(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102),Z6926,(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102),(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1425 91),(R (R Z7809 u47 47) u111 111),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2672,Z3794⟩,⟨⟨(R u79 Z660 79),Z7209,(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z1657 u95 95),Z2877,Z5173⟩,⟨⟨Z819,Z7426,Z819,Z819⟩,Z2150,(R u121 Z3150 121),Z5691⟩,⟨⟨Z1110,Z7564,Z1110,Z1110⟩,Z2451,Z3316,Z6072⟩⟩,⟨⟨⟨Z455,Z6955,Z455,Z455⟩,⟨Z1504,(R (R Z7834 u47 47) u111 111),Z1504,Z1504⟩,(R u101 Z2734 101),Z3840⟩,⟨⟨Z685,Z7281,Z685,Z685⟩,Z1823,(R u121 Z2930 121),Z5413⟩,⟨⟨Z916,Z7459,Z916,Z916⟩,Z2227,Z3199,Z5749⟩,⟨⟨(R Z1143 u85 85),(R Z7667 u108 108),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u121 Z2523 121),Z3446,Z6308⟩⟩,⟨⟨⟨Z501,(R (R Z7004 u47 47) u111 111),Z501,Z501⟩,Z1533,(R Z2802 u102 102),Z5004⟩,⟨⟨Z709,(R (R Z7338 u47 47) u111 111),Z709,Z709⟩,(R u37 Z1885 37),(R u121 Z2976 121),Z5491⟩,⟨⟨Z989,(R (R Z7479 u47 47) u111 111),Z989,Z989⟩,(R u101 Z2322 101),(R (R Z3262 u95 95) u111 111),Z5807⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7707 u47 47) u111 111),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2578,Z3525,(R (R Z6476 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z6902,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1381 91),(R (R Z7789 u47 47) u111 111),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2651,Z3692⟩,⟨⟨(R u68 Z602 68),Z7179,(R u68 Z602 68),(R u68 Z602 68)⟩,Z1626,Z2865,Z5123⟩,⟨⟨(R u8 Z791 8),(R (R Z7388 u47 47) u111 111),(R u8 Z791 8),(R u8 Z791 8)⟩,(R u57 Z2067 57),(R Z3103 u108 108),Z5613⟩,⟨⟨(R u21 Z1098 21),(R Z7539 u108 108),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2374,Z3284,Z5858⟩⟩,⟨⟨⟨(R u8 Z367 8),Z6935,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1429 91),Z7813,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2684,Z3810⟩,⟨⟨Z673,Z7242,Z673,Z673⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z2887,Z5187⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z7430,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z2162,Z3173,Z5721⟩,⟨⟨Z1115,(R Z7653 u108 108),Z1115,Z1115⟩,Z2455,Z3375,(R (R Z6082 u47 47) u111 111)⟩⟩,⟨⟨⟨Z478,Z6974,Z478,Z478⟩,⟨Z1508,(R (R Z7844 u47 47) u111 111),Z1508,Z1508⟩,Z2774,Z3875⟩,⟨⟨Z689,(R (R Z7286 u47 47) u111 111),Z689,Z689⟩,(R u98 Z1847 98),(R u121 Z2935 121),Z5438⟩,⟨⟨Z924,Z7464,Z924,Z924⟩,Z2235,Z3203,Z5757⟩,⟨⟨(R u87 (R u71 Z1180 71) 87),(R (R Z7673 u47 47) u111 111),(R u87 (R u71 Z1180 71) 87),(R u87 (R u71 Z1180 71) 87)⟩,(R Z2537 u97 97),Z3470,(R (R Z6329 u47 47) u111 111)⟩⟩,⟨⟨⟨(R Z509 u66 66),Z7010,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1540,Z2806,Z5026⟩,⟨⟨Z713,Z7347,Z713,Z713⟩,(R u37 Z1907 37),(R u121 Z2980 121),Z5495⟩,⟨⟨(R u68 Z1025 68),Z7483,(R u68 Z1025 68),(R u68 Z1025 68)⟩,Z2342,Z3266,Z5832⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z7721,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u98 Z2584 98),Z3598,(R (R Z6516 u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6610 u47 47) u111 111),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1344,Z7728,Z1344,Z1344⟩,Z2600,Z3642⟩,⟨⟨(R u91 Z541 91),Z7015,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1547,Z2837,Z5051⟩,⟨⟨Z718,Z7367,Z718,Z718⟩,(R u37 Z1915 37),(R u121 (R u91 Z3029 91) 121),Z5506⟩,⟨⟨(R u68 Z1032 68),Z7504,(R u68 Z1032 68),(R u68 Z1032 68)⟩,Z2352,Z3271,Z5843⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),Z6911,(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z7801 u108 108),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,Z2659,Z3739⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z7193,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1646,Z2870,Z5139⟩,⟨⟨(R u79 Z806 79),Z7395,(R u79 Z806 79),(R u79 Z806 79)⟩,(R u121 Z2106 121),(R u121 Z3136 121),Z5645⟩,⟨⟨(R u21 Z1103 21),Z7544,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R Z2381 u102 102),Z3303,Z5872⟩⟩,⟨⟨⟨Z406,Z6942,Z406,Z406⟩,⟨(R (R Z1495 u85 85) u95 95),(R (R (R Z7818 u47 47) u108 108) u111 111),(R (R Z1495 u85 85) u95 95),(R (R Z1495 u85 85) u95 95)⟩,Z2697,Z3817⟩,⟨⟨Z678,(R Z7265 u108 108),Z678,Z678⟩,Z1786,Z2901,Z5400⟩,⟨⟨Z896,(R (R Z7439 u47 47) u111 111),Z896,Z896⟩,(R (R Z2217 u108 108) u111 111),Z3188,Z5734⟩,⟨⟨Z1136,Z7658,Z1136,Z1136⟩,(R (R Z2482 u108 108) u111 111),Z3412,Z6202⟩⟩,⟨⟨⟨Z485,Z6979,Z485,Z485⟩,Z1514,Z2779,Z3890⟩,⟨⟨Z702,Z7305,Z702,Z702⟩,(R u37 Z1873 37),(R u121 Z2942 121),Z5452⟩,⟨⟨(R Z935 u66 66),(R (R (R Z7469 u47 47) u108 108) u111 111),(R Z935 u66 66),(R Z935 u66 66)⟩,Z2276,Z3208,Z5785⟩,⟨⟨(R u8 Z1218 8),(R (R Z7681 u47 47) u111 111),(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2556,Z3495,Z6340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6628,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1354,Z7773,Z1354,Z1354⟩,Z2641,Z3663⟩,⟨⟨(R u91 Z554 91),(R Z7019 u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1552,(R Z2853 u103 103),Z5091⟩,⟨⟨Z722,Z7374,Z722,Z722⟩,Z2011,Z3069,Z5591⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u23 23),Z7509,(R (R u21 (R Z1063 u5 5) 21) u23 23),(R (R u21 (R Z1063 u5 5) 21) u23 23)⟩,Z2356,Z3275,Z5849⟩⟩,⟨⟨⟨(R u8 Z261 8),Z6921,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u91 Z1422 91),Z7805,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2666,Z3747⟩,⟨⟨(R u79 Z645 79),Z7198,(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1653 u95 95),Z2874,Z5153⟩,⟨⟨(R u79 Z813 79),(R Z7404 u108 108),(R u79 Z813 79),(R u79 Z813 79)⟩,Z2130,(R u121 Z3143 121),Z5656⟩,⟨⟨Z1107,Z7555,Z1107,Z1107⟩,Z2448,Z3311,Z6056⟩⟩,⟨⟨⟨(R u65 Z441 65),Z6951,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1501,(R (R (R Z7825 u47 47) u108 108) u111 111),Z1501,Z1501⟩,(R u37 (R u21 Z2716 21) 37),Z3824⟩,⟨⟨Z682,Z7269,Z682,Z682⟩,(R (R Z1815 u67 67) u97 97),Z2910,Z5408⟩,⟨⟨Z909,(R (R Z7456 u47 47) u111 111),Z909,Z909⟩,(R Z2222 u111 111),Z3196,Z5743⟩,⟨⟨Z1140,Z7663,Z1140,Z1140⟩,(R (R Z2486 u108 108) u111 111),Z3418,(R (R Z6274 u47 47) u111 111)⟩⟩,⟨⟨⟨Z495,Z7001,Z495,Z495⟩,Z1520,Z2794,Z4953⟩,⟨⟨Z706,(R Z7313 u108 108),Z706,Z706⟩,(R u37 Z1880 37),(R u121 Z2973 121),Z5477⟩,⟨⟨(R u91 (R u87 Z973 87) 91),Z7475,(R u91 (R u87 Z973 87) 91),(R u91 (R u87 Z973 87) 91)⟩,(R u101 Z2310 101),Z3233,Z5796⟩,⟨⟨(R u87 Z1232 87),Z7699,(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u98 Z2573 98),Z3521,(R Z6468 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6684 u47 47) u111 111),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1358,(R (R Z7782 u47 47) u111 111),Z1358,Z1358⟩,Z2647,Z3689⟩,⟨⟨Z588,(R (R Z7029 u47 47) u111 111),Z588,Z588⟩,Z1620,Z2862,Z5101⟩,⟨⟨(R u79 (R u71 Z761 71) 79),(R (R Z7383 u47 47) u111 111),(R u79 (R u71 Z761 71) 79),(R u79 (R u71 Z761 71) 79)⟩,(R (R (R Z2059 u72 72) u102 102) u103 103),Z3100,Z5601⟩,⟨⟨Z1095,(R Z7532 u108 108),Z1095,Z1095⟩,Z2367,Z3281,Z5853⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102),(R (R Z6927 u47 47) u111 111),(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102),(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1426 91),(R (R Z7810 u47 47) u111 111),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2673,Z3795⟩,⟨⟨(R Z669 u69 69),Z7229,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u37 (R u1 Z1672 1) 37),Z2878,Z5174⟩,⟨⟨Z822,(R Z7427 u108 108),Z822,Z822⟩,(R u98 Z2152 98),Z3155,Z5703⟩,⟨⟨Z1111,(R (R Z7638 u47 47) u111 111),Z1111,Z1111⟩,Z2452,Z3326,(R Z6074 u108 108)⟩⟩,⟨⟨⟨Z459,Z6956,Z459,Z459⟩,⟨Z1505,(R (R Z7835 u47 47) u111 111),Z1505,Z1505⟩,(R u101 Z2738 101),Z3854⟩,⟨⟨Z686,(R (R Z7283 u47 47) u111 111),Z686,Z686⟩,Z1824,(R u121 Z2931 121),Z5414⟩,⟨⟨Z918,(R Z7461 u108 108),Z918,Z918⟩,Z2229,Z3200,Z5750⟩,⟨⟨(R Z1144 u85 85),(R (R (R Z7668 u47 47) u108 108) u111 111),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u121 Z2525 121),Z3447,Z6316⟩⟩,⟨⟨⟨Z504,Z7005,Z504,Z504⟩,Z1537,(R Z2803 u102 102),Z5017⟩,⟨⟨Z710,Z7339,Z710,Z710⟩,(R u37 (R Z1888 u5 5) 37),(R u121 Z2977 121),Z5492⟩,⟨⟨Z1002,(R (R Z7480 u47 47) u111 111),Z1002,Z1002⟩,(R Z2325 u111 111),(R (R Z3263 u95 95) u111 111),Z5811⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7713 u47 47) u108 108) u111 111),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u98 Z2579 98),Z3546,Z6480⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z6905,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1382 91),(R Z7797 u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2652,Z3694⟩,⟨⟨(R u68 Z605 68),Z7180,(R u68 Z605 68),(R u68 Z605 68)⟩,Z1628,Z2866,Z5125⟩,⟨⟨(R u8 Z795 8),(R (R Z7389 u47 47) u111 111),(R u8 Z795 8),(R u8 Z795 8)⟩,(R u121 Z2093 121),(R u57 Z3106 57),Z5633⟩,⟨⟨(R u21 Z1099 21),Z7540,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R Z2376 u102 102),Z3290,Z5863⟩⟩,⟨⟨⟨(R u8 Z368 8),Z6937,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u91 Z1430 91),Z7814,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2686,Z3811⟩,⟨⟨Z674,(R (R Z7243 u47 47) u111 111),Z674,Z674⟩,(R u98 (R (R Z1762 u66 66) u97 97) 98),Z2889,Z5189⟩,⟨⟨(R u65 Z859 65),Z7431,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u98 Z2163 98),Z3174,Z5728⟩,⟨⟨Z1132,Z7654,Z1132,Z1132⟩,Z2475,Z3376,(R (R Z6084 u47 47) u111 111)⟩⟩,⟨⟨⟨Z480,(R Z6975 u108 108),Z480,Z480⟩,⟨Z1509,(R (R Z7846 u47 47) u111 111),Z1509,Z1509⟩,Z2775,Z3879⟩,⟨⟨Z690,Z7296,Z690,Z690⟩,(R u98 (R u68 Z1848 68) 98),(R u121 Z2936 121),Z5439⟩,⟨⟨Z927,Z7465,Z927,Z927⟩,Z2236,Z3204,Z5770⟩,⟨⟨(R u87 (R u71 Z1184 71) 87),Z7674,(R u87 (R u71 Z1184 71) 87),(R u87 (R u71 Z1184 71) 87)⟩,Z2541,Z3472,(R (R Z6330 u47 47) u111 111)⟩⟩,⟨⟨⟨(R Z510 u66 66),(R (R Z7011 u47 47) u111 111),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1541,Z2827,Z5029⟩,⟨⟨Z714,(R (R Z7348 u47 47) u111 111),Z714,Z714⟩,(R u37 Z1908 37),(R u121 Z2981 121),Z5496⟩,⟨⟨Z1026,Z7484,Z1026,Z1026⟩,Z2345,Z3267,Z5833⟩,⟨⟨Z1307,(R (R Z7723 u47 47) u111 111),Z1307,Z1307⟩,Z2585,Z3613,Z6570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6612 u47 47) u111 111),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1345,Z7730,Z1345,Z1345⟩,Z2621,Z3645⟩,⟨⟨(R u91 (R u79 Z544 79) 91),(R Z7016 u108 108),(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,Z1549,(R u87 Z2841 87),Z5052⟩,⟨⟨Z719,(R Z7370 u108 108),Z719,Z719⟩,(R u37 Z1959 37),(R u121 (R u91 Z3038 91) 121),Z5507⟩,⟨⟨(R u68 Z1034 68),(R Z7505 u108 108),(R u68 Z1034 68),(R u68 Z1034 68)⟩,Z2353,Z3272,Z5844⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),(R (R Z6912 u47 47) u111 111),(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1394,(R Z7802 u108 108),Z1394,Z1394⟩,Z2660,Z3742⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z7194,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1647,Z2871,Z5143⟩,⟨⟨(R u79 Z807 79),Z7399,(R u79 Z807 79),(R u79 Z807 79)⟩,(R u121 Z2109 121),(R u121 Z3137 121),Z5647⟩,⟨⟨(R u21 Z1104 21),Z7545,(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2435,Z3304,Z6036⟩⟩,⟨⟨⟨(R u1 Z411 1),Z6945,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1496 u95 95),(R Z7820 u108 108),(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2699,Z3820⟩,⟨⟨Z679,Z7266,Z679,Z679⟩,Z1788,Z2906,Z5403⟩,⟨⟨Z904,Z7440,Z904,Z904⟩,(R (R Z2219 u108 108) u111 111),Z3192,Z5735⟩,⟨⟨Z1137,(R Z7660 u108 108),Z1137,Z1137⟩,(R (R Z2483 u108 108) u111 111),Z3413,Z6204⟩⟩,⟨⟨⟨Z486,Z6980,Z486,Z486⟩,Z1515,Z2784,Z4131⟩,⟨⟨Z703,Z7308,Z703,Z703⟩,(R u37 Z1875 37),(R u121 Z2945 121),Z5460⟩,⟨⟨(R u91 Z964 91),(R Z7470 u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u37 Z2285 37),Z3209,Z5789⟩,⟨⟨(R u8 Z1221 8),Z7682,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2568,Z3496,(R (R Z6384 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6656 u47 47) u111 111),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1355,Z7774,Z1355,Z1355⟩,Z2642,Z3666⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R (R Z7022 u47 47) u111 111),(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,(R u27 Z1560 27),Z2859,Z5095⟩,⟨⟨Z723,Z7375,Z723,Z723⟩,(R u8 Z2030 8),Z3091,Z5594⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u23 23),Z7516,(R (R u21 (R Z1065 u5 5) 21) u23 23),(R (R u21 (R Z1065 u5 5) 21) u23 23)⟩,Z2359,Z3276,Z5850⟩⟩,⟨⟨⟨(R Z272 u5 5),Z6923,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u91 Z1423 91),Z7806,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2668,Z3756⟩,⟨⟨(R u79 Z647 79),Z7199,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1654 u95 95),Z2875,Z5159⟩,⟨⟨Z815,Z7405,Z815,Z815⟩,Z2140,(R u121 Z3144 121),Z5659⟩,⟨⟨Z1108,(R (R Z7557 u47 47) u111 111),Z1108,Z1108⟩,Z2449,Z3312,Z6068⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z6952 u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1502,(R (R (R Z7826 u47 47) u108 108) u111 111),Z1502,Z1502⟩,(R u101 Z2729 101),Z3825⟩,⟨⟨Z683,Z7270,Z683,Z683⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2911,Z5409⟩,⟨⟨Z910,Z7457,Z910,Z910⟩,Z2224,Z3197,Z5747⟩,⟨⟨Z1141,Z7664,Z1141,Z1141⟩,(R Z2487 u108 108),Z3433,(R (R Z6276 u47 47) u111 111)⟩⟩,⟨⟨⟨Z497,(R Z7002 u108 108),Z497,Z497⟩,Z1521,Z2797,Z4962⟩,⟨⟨Z707,Z7334,Z707,Z707⟩,(R u37 Z1882 37),(R u121 Z2974 121),Z5484⟩,⟨⟨(R u91 Z977 91),Z7476,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z2311 101),Z3239,Z5799⟩,⟨⟨Z1238,(R (R Z7700 u47 47) u111 111),Z1238,Z1238⟩,Z2574,Z3522,Z6472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6688 u47 47) u111 111),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z1377 27),(R (R Z7787 u47 47) u111 111),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2648,Z3690⟩,⟨⟨(R u68 Z593 68),(R (R Z7030 u47 47) u111 111),(R u68 Z593 68),(R u68 Z593 68)⟩,Z1621,Z2863,Z5115⟩,⟨⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z7384,(R (R (R u79 Z773 79) u95 95) u111 111),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,(R (R (R Z2060 u72 72) u102 102) u103 103),(R Z3101 u108 108),Z5603⟩,⟨⟨(R u21 Z1096 21),Z7533,(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2368,Z3282,Z5854⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z6930,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1427 91),(R (R Z7811 u47 47) u111 111),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2676,Z3799⟩,⟨⟨Z671,Z7230,Z671,Z671⟩,(R u98 Z1752 98),Z2879,Z5181⟩,⟨⟨(R Z829 u72 72),Z7428,(R Z829 u72 72),(R Z829 u72 72)⟩,(R u98 Z2160 98),Z3158,Z5715⟩,⟨⟨Z1112,Z7640,Z1112,Z1112⟩,Z2453,Z3372,(R Z6076 u108 108)⟩⟩,⟨⟨⟨Z471,Z6957,Z471,Z471⟩,⟨Z1506,(R (R Z7836 u47 47) u111 111),Z1506,Z1506⟩,(R u101 Z2740 101),Z3866⟩,⟨⟨Z687,(R (R Z7284 u47 47) u111 111),Z687,Z687⟩,Z1826,(R u121 Z2932 121),Z5431⟩,⟨⟨Z920,Z7462,Z920,Z920⟩,Z2230,Z3201,Z5751⟩,⟨⟨(R Z1145 u85 85),(R Z7669 u108 108),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u121 Z2529 121),Z3449,Z6320⟩⟩,⟨⟨⟨(R Z506 u66 66),Z7006,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1538,(R Z2804 u102 102),Z5021⟩,⟨⟨Z711,Z7340,Z711,Z711⟩,(R u101 Z1901 101),(R u121 Z2978 121),Z5493⟩,⟨⟨(R u68 Z1018 68),(R (R Z7481 u47 47) u111 111),(R u68 Z1018 68),(R u68 Z1018 68)⟩,Z2329,Z3264,Z5820⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7718 u47 47) u111 111),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u98 Z2581 98),Z3564,Z6484⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z6906,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u91 Z1390 91),(R (R (R Z7798 u47 47) u108 108) u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2654,Z3696⟩,⟨⟨(R u68 Z608 68),Z7182,(R u68 Z608 68),(R u68 Z608 68)⟩,Z1629,Z2867,Z5127⟩,⟨⟨(R u8 Z797 8),(R (R Z7390 u47 47) u111 111),(R u8 Z797 8),(R u8 Z797 8)⟩,(R u121 Z2096 121),(R u57 Z3111 57),Z5634⟩,⟨⟨(R u21 Z1100 21),(R (R Z7541 u47 47) u111 111),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R Z2377 u102 102),Z3292,Z5869⟩⟩,⟨⟨⟨(R u8 Z369 8),Z6938,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u21 Z1455 21),Z7815,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2688,Z3813⟩,⟨⟨Z675,Z7257,Z675,Z675⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),Z2891,Z5321⟩,⟨⟨(R u65 Z866 65),Z7435,(R u65 Z866 65),(R u65 Z866 65)⟩,(R Z2166 u108 108),Z3178,Z5729⟩,⟨⟨Z1133,(R (R Z7655 u47 47) u111 111),Z1133,Z1133⟩,Z2476,Z3378,Z6088⟩⟩,⟨⟨⟨Z481,Z6976,Z481,Z481⟩,⟨Z1511,(R (R Z7847 u47 47) u111 111),Z1511,Z1511⟩,Z2776,Z3881⟩,⟨⟨Z691,Z7301,Z691,Z691⟩,(R u98 (R u68 Z1857 68) 98),(R u121 Z2937 121),Z5441⟩,⟨⟨(R Z932 u66 66),Z7466,(R Z932 u66 66),(R Z932 u66 66)⟩,Z2239,Z3205,Z5779⟩,⟨⟨(R u87 (R u71 Z1193 71) 87),(R (R Z7678 u47 47) u111 111),(R u87 (R u71 Z1193 71) 87),(R u87 (R u71 Z1193 71) 87)⟩,Z2542,Z3488,(R (R Z6331 u47 47) u111 111)⟩⟩,⟨⟨⟨(R Z511 u66 66),Z7012,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1543,(R Z2829 u23 23),Z5033⟩,⟨⟨Z715,Z7362,Z715,Z715⟩,(R u37 Z1909 37),(R u121 Z2982 121),Z5503⟩,⟨⟨(R u68 Z1027 68),Z7485,(R u68 Z1027 68),(R u68 Z1027 68)⟩,Z2348,Z3268,Z5839⟩,⟨⟨Z1321,(R (R Z7724 u47 47) u111 111),Z1321,Z1321⟩,(R u98 Z2586 98),Z3614,Z6572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17498 ok17498)
